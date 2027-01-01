prelude
import Init

/-!
Memory at a compulsory station. A prefix may reach several hidden poses
and a suffix may start at several. Exactness means that some common pose
exists precisely for allowed pairs. An index counts a whole class of poses
within which unrestricted splicing is valid, not a visible control or bit.

All claims are local to one cut. No simultaneous realization of several
cuts, geometry, additive prices, or continuity is assumed.
-/

namespace StationMemory

variable {A B S : Type} {n m : Nat} {R : A → B → Prop}

structure Station (A B : Type) (m : Nat) where
  arrive : A → Fin m → Prop
  depart : Fin m → B → Prop

variable {D : Station A B m}

def Via (D : Station A B m) (a : A) (b : B) (s : Fin m) :=
  D.arrive a s ∧ D.depart s b

def Exact (D : Station A B m) (R : A → B → Prop) :=
  ∀ a b, R a b ↔ ∃ s, Via D a b s

/-- Once both prefix and suffix are known there is at most one pose. -/
def Unambiguous (D : Station A B m) :=
  ∀ a b i j, Via D a b i → Via D a b j → i = j

/-- The prefix alone fixes the pose, if it has an arrival at all.
This permits prefixes with no legal continuation to be absent. -/
def Deterministic (D : Station A B m) :=
  ∀ a i j, D.arrive a i → D.arrive a j → i = j

theorem Deterministic.unambiguous (h : Deterministic D) : Unambiguous D :=
  fun a _ i j hi hj => h a i j hi.1 hj.1

/-- Concrete landing states can be grouped whenever a prefix landing
at x and a suffix starting at y may be spliced inside their class. -/
def group (code : S → Fin m) (enter : A → S → Prop) (leave : S → B → Prop) :
    Station A B m where
  arrive a i := ∃ x, code x = i ∧ enter a x
  depart i b := ∃ y, code y = i ∧ leave y b

theorem factor (code : S → Fin m) (enter : A → S → Prop) (leave : S → B → Prop)
    (compulsory : ∀ a b, R a b → ∃ x, enter a x ∧ leave x b)
    (splice : ∀ a b x y, code x = code y → enter a x → leave y b → R a b) :
    Exact (group code enter leave) R := by
  intro a b
  constructor
  · intro ok
    obtain ⟨x,hx,hy⟩ := compulsory a b ok
    exact ⟨code x,⟨x,rfl,hx⟩,⟨x,rfl,hy⟩⟩
  · rintro ⟨_,⟨x,hx,u⟩,⟨y,hy,v⟩⟩
    exact splice a b x y (hx.trans hy.symm) u v

/-- Each state covers a rectangle. In particular its two crossed
concatenations must also be admissible. -/
theorem rectangle (ok : Exact D R) {a c : A} {b d : B} {s : Fin m}
    (x : Via D a b s) (y : Via D c d s) : R a d ∧ R c b :=
  ⟨(ok a d).mpr ⟨s,x.1,y.2⟩,(ok c b).mpr ⟨s,y.1,x.2⟩⟩

private def old (i : Fin n) : Fin (n+1) := ⟨i.val,by omega⟩
private def last (n : Nat) : Fin (n+1) := ⟨n,by omega⟩

/-- Elementary finite pigeonhole principle, allowing many witnesses
per request. Remove one used slot and shift larger indices down. -/
theorem capacity (E : Fin n → Fin m → Prop) (served : ∀ i, ∃ s, E i s)
    (separate : ∀ i j s, E i s → E j s → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,hp⟩ := served (last n)
    have avoid (i : Fin n) (s : Fin m) (h : E (old i) s) : s.val ≠ p.val := by
      intro eq
      have hit : s = p := Fin.ext eq
      subst s
      have bad : i.val = n := congrArg Fin.val (separate _ _ _ h hp)
      omega
    let shrink (x : Nat) := if x < p.val then x else x-1
    let F (i : Fin n) (j : Fin (m-1)) :=
      ∃ s, E (old i) s ∧ shrink s.val = j.val
    have live (i : Fin n) : ∃ j, F i j := by
      obtain ⟨s,hs⟩ := served (old i)
      have diff := avoid i s hs
      have lt : shrink s.val < m-1 := by dsimp only [shrink]; split <;> omega
      exact ⟨⟨_,lt⟩,s,hs,rfl⟩
    have apart : ∀ i j s, F i s → F j s → i = j := by
      rintro i j t ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
      have dx := avoid i x hx
      have dy := avoid j y hy
      have eq : x = y := by
        apply Fin.ext
        dsimp only [shrink] at ex ey
        split at ex <;> split at ey <;> omega
      subst y
      exact Fin.ext (congrArg (fun i : Fin (n+1) => i.val) (separate _ _ _ hx hy))
    have bound : n ≤ m-1 := ih F live apart
    have pos := p.isLt
    omega

/-- A list of n admissible pairs with at least one forbidden cross
for any two distinct entries. The two crosses need not both fail. -/
structure Fooling (R : A → B → Prop) (n : Nat) where
  pre : Fin n → A
  post : Fin n → B
  yes : ∀ i, R (pre i) (post i)
  cross : ∀ i j, R (pre i) (post j) → R (pre j) (post i) → i = j

theorem foolingBound (ok : Exact D R) (test : Fooling R n) : n ≤ m := by
  apply capacity (fun i s => Via D (test.pre i) (test.post i) s)
  · intro i
    exact (ok _ _).mp (test.yes i)
  · intro i j s hi hj
    have both := rectangle ok hi hj
    exact test.cross i j both.1 both.2

def matching (n : Nat) : Station (Fin n) (Fin n) n where
  arrive i s := i = s
  depart s j := s = j

/-- Equal entrance and exit labels require precisely n poses, even with
arbitrary nondeterministic choices of which pose to use. -/
theorem matchingMinimum (n : Nat) :
    Exact (matching n) Eq ∧ Deterministic (matching n) ∧
    ∀ m (D : Station (Fin n) (Fin n) m), Exact D Eq → n ≤ m := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact ⟨fun eq => ⟨i,rfl,eq⟩,fun ⟨_,a,b⟩ => Eq.trans a b⟩
  · exact fun _ _ _ a b => Eq.trans (Eq.symm a) b
  · intro m D ok
    exact foolingBound ok ⟨id,id,fun _ => rfl,fun _ _ h _ => h⟩

structure Rows (R : A → B → Prop) (n : Nat) where
  pre : Fin n → A
  live : ∀ i, ∃ b, R (pre i) b
  separate : ∀ i j, (∀ b, R (pre i) b ↔ R (pre j) b) → i = j

theorem rowBound (ok : Exact D R) (fixed : Deterministic D) (rows : Rows R n) :
    n ≤ m := by
  have same (a c : A) (s : Fin m) (ha : D.arrive a s) (hc : D.arrive c s)
      (b : B) (h : R a b) : R c b := by
    obtain ⟨t,ht,exit⟩ := (ok _ _).mp h
    have eq := fixed a t s ht ha
    subst t
    exact (ok _ _).mpr ⟨s,hc,exit⟩
  apply capacity (fun i s => D.arrive (rows.pre i) s)
  · intro i
    obtain ⟨b,h⟩ := rows.live i
    obtain ⟨s,enter,_⟩ := (ok _ _).mp h
    exact ⟨s,enter⟩
  · intro i j s hi hj
    exact rows.separate i j fun b => ⟨same _ _ _ hi hj b,same _ _ _ hj hi b⟩

/- Exponential gap. The prefix marks any subset of n keys. A suffix
names one key and succeeds exactly when it was marked. -/

abbrev Marks (n : Nat) := Fin n → Bool

def Selected (a : Marks n) (b : Fin n) := a b = true

def guess (n : Nat) : Station (Marks n) (Fin n) n where
  arrive a s := Selected a s
  depart s b := s = b

def singletons (n : Nat) : Fooling (@Selected n) n where
  pre i j := decide (i = j)
  post := id
  yes _ := decide_eq_true rfl
  cross _ _ h _ := of_decide_eq_true h

/-- A successful pair has exactly one possible pose. A prefix can
still have several different poses depending on its eventual suffix. -/
theorem guessMinimum (n : Nat) :
    Exact (guess n) Selected ∧ Unambiguous (guess n) ∧
    ∀ m (D : Station (Marks n) (Fin n) m), Exact D Selected → n ≤ m := by
  refine ⟨?_,?_,fun _ _ ok => foolingBound ok (singletons n)⟩
  · intro a b
    constructor
    · exact fun h => ⟨b,h,rfl⟩
    · rintro ⟨s,hs,eq⟩
      change s = b at eq
      subst s
      exact hs
  · exact fun _ _ _ _ hi hj => Eq.trans hi.2 (Eq.symm hj.2)

/- A bijection between bit vectors and [0, 2^n). No cardinality
library is needed. The all-false vector is the only dead prefix. -/

def encode : (n : Nat) → Marks n → Nat
  | 0, _ => 0
  | n+1, a => 2 * encode n (fun i => a (old i)) + (a (last n)).toNat

def decode : (n : Nat) → Nat → Marks n
  | 0, _, i => Fin.elim0 i
  | n+1, k, i =>
    if h : i.val < n then decode n (k/2) ⟨i.val,h⟩ else decide (k%2 = 1)

theorem encodeBound (a : Marks n) : encode n a < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have bound := ih (fun i => a (old i))
    rw [encode,Nat.pow_succ]
    cases a (last n) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem decodeEncode (a : Marks n) (i : Fin n) : decode n (encode n a) i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have half : encode (n+1) a / 2 = encode n (fun i => a (old i)) := by
      rw [encode]
      cases a (last n) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have bit : decide (encode (n+1) a % 2 = 1) = a (last n) := by
      rw [encode]
      cases a (last n) <;> simp <;> omega
    rw [decode]
    split
    · rw [half,ih]
      rfl
    · rename_i h
      have eq : i = last n := Fin.ext (show i.val = n by omega)
      rw [bit,eq]

theorem encodeDecode (n k : Nat) (bound : k < 2^n) : encode n (decode n k) = k := by
  induction n generalizing k with
  | zero =>
    change k < 1 at bound
    rw [encode]
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    have init : (fun i : Fin n => decode (n+1) k (old i)) = decode n (k/2) := by
      funext i
      rw [decode]
      simp [old,i.isLt]
    have bit : decode (n+1) k (last n) = decide (k%2 = 1) := by
      rw [decode]
      simp [last]
    rw [encode,init,bit,ih (k/2) (by omega)]
    by_cases h : k%2 = 1 <;> simp [h] <;> omega

private theorem zeroCode (n : Nat) : encode n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encode,ih]

private theorem positiveCode (a : Marks n) (i : Fin n) (hit : Selected a i) :
    0 < encode n a := by
  by_cases h : encode n a = 0
  · have eq := decodeEncode a i
    rw [h] at eq
    have miss := decodeEncode (n := n) (fun _ => false) i
    rw [zeroCode,eq] at miss
    change a i = true at hit
    rw [hit] at miss
    contradiction
  · omega

private theorem liveOfPositive (a : Marks n) (positive : 0 < encode n a) :
    ∃ i, Selected a i := by
  induction n with
  | zero => simp [encode] at positive
  | succ n ih =>
    cases eq : a (last n) with
    | true => exact ⟨last n,eq⟩
    | false =>
      rw [encode,eq,Bool.toNat_false] at positive
      obtain ⟨i,hi⟩ := ih (fun i => a (old i)) (by omega)
      exact ⟨old i,hi⟩

private theorem bitEq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> revert h <;> decide

def activeRows (n : Nat) : Rows (@Selected n) (2^n-1) where
  pre i := decode n (i.val+1)
  live i := by
    apply liveOfPositive
    rw [encodeDecode _ _ (by omega)]
    omega
  separate i j h := by
    have eq : decode n (i.val+1) = decode n (j.val+1) := funext fun k => bitEq (h k)
    have codes := congrArg (encode n) eq
    rw [encodeDecode _ _ (by omega),encodeDecode _ _ (by omega)] at codes
    exact Fin.ext (Nat.succ.inj codes)

def remember (n : Nat) : Station (Marks n) (Fin n) (2^n-1) where
  arrive a s := encode n a = s.val+1
  depart s b := Selected (decode n (s.val+1)) b

theorem rememberExact (n : Nat) : Exact (remember n) Selected := by
  intro a b
  have read (s : Fin (2^n-1)) (eq : encode n a = s.val+1) :
      (remember n).depart s b ↔ Selected a b := by
    change decode n (s.val+1) b = true ↔ a b = true
    rw [← eq,decodeEncode]
  constructor
  · intro hit
    have pos := positiveCode a b hit
    have bound := encodeBound a
    let s : Fin (2^n-1) := ⟨encode n a - 1,by omega⟩
    have eq : encode n a = s.val+1 := by dsimp only [s]; omega
    exact ⟨s,eq,(read s eq).mpr hit⟩
  · rintro ⟨s,eq,finish⟩
    exact (read s eq).mp finish

/-- The very same relation costs 2^n - 1 poses if each prefix must
commit to a single pose before the suffix is known. -/
theorem deterministicMinimum (n : Nat) :
    Exact (remember n) Selected ∧ Deterministic (remember n) ∧
    ∀ m (D : Station (Marks n) (Fin n) m),
      Exact D Selected → Deterministic D → 2^n-1 ≤ m := by
  refine ⟨rememberExact n,?_,fun _ _ ok fixed => rowBound ok fixed (activeRows n)⟩
  intro a i j hi hj
  change encode n a = i.val+1 at hi
  change encode n a = j.val+1 at hj
  exact Fin.ext (Nat.succ.inj (hi.symm.trans hj))

end StationMemory
