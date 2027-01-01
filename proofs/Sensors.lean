prelude
import Init

/- Passive readers on complete finite histories. Every edge emits one
   symbol. Hidden state includes all memory used by the mission. -/
namespace Sensors

structure Machine (S E : Type) where
  initial : S → Prop
  step : S → E → S → Prop
  terminal : S → Prop
  win : S → Bool

variable {S E O P : Type} {M : Machine S E} {read : E → O}

inductive Walk (M : Machine S E) : S → List E → S → Prop where
  | stay (x) : Walk M x [] x
  | go {x u v e w} : M.step x e u → Walk M u w v → Walk M x (e::w) v

def Complete (M : Machine S E) (s : S) (w : List E) (t : S) : Prop :=
  M.initial s ∧ Walk M s w t ∧ M.terminal t

/-- An exact scorer is constrained only on reports from complete runs. -/
def Exact (M : Machine S E) (read : E → O) : Prop :=
  ∃ score : List O → Bool, ∀ s w t, Complete M s w t →
    score (w.map read) = M.win t

/-- A path in the synchronous product ending in a terminal disagreement. -/
inductive Conflict (M : Machine S E) (read : E → O) : S → S → Nat → Prop where
  | done {x y} : M.terminal x → M.terminal y → M.win x ≠ M.win y →
      Conflict M read x y 0
  | next {x y u v e f n} : M.step x e u → M.step y f v → read e = read f →
      Conflict M read u v n → Conflict M read x y (n+1)

theorem pair {x y u v : S} {a b : List E}
    (wa : Walk M x a u) (wb : Walk M y b v) (eq : a.map read = b.map read)
    (tu : M.terminal u) (tv : M.terminal v) (ne : M.win u ≠ M.win v) :
    Conflict M read x y a.length := by
  induction wa generalizing y b with
  | stay =>
    cases wb with
    | stay => exact .done tu tv ne
    | go => simp at eq
  | go h _ ih =>
    cases wb with
    | stay => simp at eq
    | go k tail =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact .next h k eq.1 (ih tail eq.2 tu ne)

theorem unpair {x y n} (bad : Conflict M read x y n) :
    ∃ a b u v, Walk M x a u ∧ Walk M y b v ∧
      a.map read = b.map read ∧ a.length = n ∧ b.length = n ∧
      M.terminal u ∧ M.terminal v ∧ M.win u ≠ M.win v := by
  induction bad with
  | done tx ty ne => exact ⟨[],[],_,_,.stay _,.stay _,rfl,rfl,rfl,tx,ty,ne⟩
  | @next x y u v e f n h k eq _ ih =>
    obtain ⟨a,b,i,j,wa,wb,r,la,lb,endA,endB,ne⟩ := ih
    exact ⟨e::a,f::b,i,j,.go h wa,.go k wb,by simp [r,eq],
      by simp [la], by simp [lb], endA,endB,ne⟩

def Clear (M : Machine S E) (read : E → O) : Prop :=
  ∀ x y, M.initial x → M.initial y → ∀ n, ¬ Conflict M read x y n

theorem product : Exact M read ↔ Clear M read := by
  constructor
  · rintro ⟨score,h⟩ x y ix iy n bad
    obtain ⟨a,b,u,v,wa,wb,eq,_,_,tu,tv,ne⟩ := unpair bad
    apply ne
    rw [← h x a u ⟨ix,wa,tu⟩, ← h y b v ⟨iy,wb,tv⟩, eq]
  · intro ok
    letI := Classical.propDecidable
    let good := fun r : List O =>
      ∃ x a u, Complete M x a u ∧ a.map read = r ∧ M.win u = true
    refine ⟨fun r => if good r then true else false, ?_⟩
    intro y b v complete
    change (if good (b.map read) then true else false) = M.win v
    by_cases h : good (b.map read)
    · rw [if_pos h]
      obtain ⟨x,a,u,c,eq,w⟩ := h
      rw [← w]
      apply Classical.byContradiction
      intro ne
      exact ok _ _ c.1 complete.1 _ (pair c.2.1 complete.2.1 eq c.2.2 complete.2.2 ne)
    · rw [if_neg h]
      exact Eq.symm (Bool.eq_false_iff.mpr (fun w => h ⟨y,b,v,complete,rfl,w⟩))

/-- Forgetting some of the fine report reconstructs the original score. -/
theorem refineReport (fine : E → P) (forget : P → O)
    (recover : ∀ e, forget (fine e) = read e) (ok : Exact M read) : Exact M fine := by
  obtain ⟨score,h⟩ := ok
  refine ⟨fun w => score (w.map forget), ?_⟩
  intro s w t c
  have eq : forget ∘ fine = read := funext recover
  change score ((w.map fine).map forget) = M.win t
  rw [List.map_map,eq]
  exact h _ _ _ c

theorem flip {x y n} (bad : Conflict M read x y n) : Conflict M read y x n := by
  induction bad with
  | done tx ty h => exact .done ty tx h.symm
  | next h k eq _ ih => exact .next k h eq.symm ih

theorem least (F : Nat → Prop) (n : Nat) (h : F n) :
    ∃ m, F m ∧ ∀ k, k < m → ¬ F k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : ∃ k, k < n ∧ F k
    · obtain ⟨k,lt,g⟩ := p
      exact ih k lt g
    · exact ⟨n,h,fun k lt g => p ⟨k,lt,g⟩⟩

/-- A table may store one orientation of each unordered pair. -/
def Represents (p : S × S) (x y : S) : Prop := p = (x,y) ∨ p = (y,x)

def Listed (table : List (S × S)) (x y : S) : Prop :=
  ∃ p, p ∈ table ∧ Represents p x y

theorem orient {p : S × S} {x y n} (hp : Represents p x y)
    (h : Conflict M read x y n) : Conflict M read p.1 p.2 n := by
  rcases hp with e | e
  · rw [e]; exact h
  · rw [e]; exact flip h

/-- Every nonempty suffix consumes a distinct unordered pair. With extra = 1,
    reserve a pair for the empty suffix as well. -/
theorem shortest (extra : Nat) (small : extra ≤ 1) {x y n} (h : Conflict M read x y n)
    (min : ∀ k, k < n → ¬ Conflict M read x y k)
    (table : List (S × S))
    (cover : ∀ u v k, k ≤ n → 0 < k + extra → Conflict M read u v k → Listed table u v) :
    n + extra ≤ table.length := by
  induction h generalizing table with
  | @done x y a b ne =>
    by_cases pos : 0 < 0 + extra
    · obtain ⟨p,mem,_⟩ := cover x y 0 (by decide) pos (.done a b ne)
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      simp [eq]
      omega
    · omega
  | @next x y u v e f n a b eq tail ih =>
    obtain ⟨p,mem,rep⟩ :=
      cover x y (n+1) (Nat.le_refl _) (by omega) (.next a b eq tail)
    obtain ⟨l,r,split⟩ := List.append_of_mem mem
    have shorter : ∀ k, k < n → ¬ Conflict M read u v k :=
      fun k lt z => min (k+1) (by omega) (.next a b eq z)
    have remaining : ∀ i j k, k ≤ n → 0 < k + extra → Conflict M read i j k → Listed (l ++ r) i j := by
      intro i j k le pos bad
      obtain ⟨q,m,same⟩ := cover i j k (by omega) pos bad
      refine ⟨q,?_,same⟩
      rw [split,List.mem_append,List.mem_cons] at m
      rw [List.mem_append]
      rcases m with left | mid | right
      · exact Or.inl left
      · subst q
        have z := orient same bad
        apply False.elim
        apply min k (by omega)
        rcases rep with e | e
        · rw [e] at z; exact z
        · rw [e] at z; exact flip z
      · exact Or.inr right
    have len := ih shorter _ remaining
    rw [split,List.length_append,List.length_cons]
    rw [List.length_append] at len
    omega

theorem bounded (table : List (S × S)) (cover : ∀ x y, Listed table x y) :
    Exact M read ↔
      ∀ x y, M.initial x → M.initial y →
        ∀ n, n < table.length → ¬ Conflict M read x y n := by
  rw [product]
  constructor
  · exact fun h x y i j n _ => h x y i j n
  · intro test x y i j n h
    obtain ⟨m,bad,min⟩ := least (Conflict M read x y) n h
    exact test x y i j m (shortest 1 (by decide) bad min table (fun u v _ _ _ _ => cover u v)) bad

def triangle : List S → List (S × S)
  | [] => []
  | s :: xs => ((s :: xs).map fun t => (s,t)) ++ triangle xs

theorem triangleCover (states : List S) {x y : S}
    (hx : x ∈ states) (hy : y ∈ states) : Listed (triangle states) x y := by
  induction states with
  | nil => simp at hx
  | cons s xs ih =>
    rw [triangle]
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact ⟨(s,y),List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨y,hy,rfl⟩)),Or.inl rfl⟩
    rcases List.mem_cons.mp hy with k | k
    · subst y
      exact ⟨(s,x),List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨x,hx,rfl⟩)),Or.inr rfl⟩
    obtain ⟨q,mem,r⟩ := ih h k
    exact ⟨q,List.mem_append.mpr (Or.inr mem),r⟩

theorem triangleSize (states : List S) :
    2 * (triangle states).length = states.length * (states.length+1) := by
  induction states with
  | nil => rfl
  | cons s xs ih =>
    simp only [triangle,List.length_append,List.length_map,List.length_cons,
      Nat.mul_add, Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

theorem horizon (states : List S) (all : ∀ x, x ∈ states) :
    Exact M read ↔
      ∀ x y, M.initial x → M.initial y → ∀ n,
        n < states.length * (states.length+1) / 2 → ¬ Conflict M read x y n := by
  have size := triangleSize states
  have eq : states.length * (states.length+1) / 2 = (triangle states).length := by omega
  rw [eq]
  exact bounded (triangle states) (fun x y => triangleCover states (all x) (all y))

/-- A terminal with no outgoing steps cannot occur in a positive-length
    conflict except as its final state. The list need only cover nonterminals. -/
theorem firstHit (live : List S) (all : ∀ x, ¬ M.terminal x → x ∈ live)
    (stop : ∀ x e y, M.step x e y → ¬ M.terminal x) :
    Exact M read ↔
      ∀ x y, M.initial x → M.initial y → ∀ n,
        n ≤ live.length * (live.length+1) / 2 → ¬ Conflict M read x y n := by
  rw [product]
  constructor
  · exact fun h x y i j n _ => h x y i j n
  · intro test x y i j n h
    obtain ⟨m,bad,min⟩ := least (Conflict M read x y) n h
    have cover : ∀ u v k, k ≤ m → 0 < k + 0 → Conflict M read u v k →
        Listed (triangle live) u v := by
      intro u v k _ pos conflict
      cases conflict with
      | done => omega
      | next a b _ _ => exact triangleCover live (all _ (stop _ _ _ a)) (all _ (stop _ _ _ b))
    have len := shortest 0 (by decide) bad min _ cover
    have size := triangleSize live
    exact test x y i j m (by omega) bad

/-- Distances to a disagreement may be certified by local inequalities. -/
structure Potential (M : Machine S E) (read : E → O) (d : S → S → Nat) : Prop where
  finish : ∀ x y, M.terminal x → M.terminal y → M.win x ≠ M.win y → d x y = 0
  edge : ∀ x y u v e f, M.step x e u → M.step y f v → read e = read f →
    d x y ≤ d u v + 1

theorem lower {d : S → S → Nat} (cert : Potential M read d)
    {x y n} (h : Conflict M read x y n) : d x y ≤ n := by
  induction h with
  | done a b ne => exact Nat.le_of_eq (cert.finish _ _ a b ne)
  | next a b eq _ ih =>
    exact Nat.le_trans (cert.edge _ _ _ _ _ _ a b eq) (Nat.succ_le_succ ih)

namespace Sharp

inductive Pos where
  | a | b | c

inductive Event where
  | left | right | resetA | resetB

inductive Mark where
  | left | right | reset

def sense : Event → Mark
  | .left => .left
  | .right => .right
  | .resetA | .resetB => .reset

inductive Step : Pos → Event → Pos → Prop where
  | aa : Step .a .left .a
  | bc : Step .b .left .c
  | ab : Step .a .right .b
  | cc : Step .c .right .c
  | ca : Step .c .resetA .a
  | cb : Step .c .resetB .b

def game : Machine Pos Event where
  initial x := x = .a
  step := Step
  terminal
    | .a => False
    | _ => True
  win
    | .c => true
    | _ => false

def d : Pos → Pos → Nat
  | .a,.a => 5
  | .b,.b => 4
  | .c,.c => 3
  | .a,.b | .b,.a => 2
  | .a,.c | .c,.a => 1
  | _,_ => 0

theorem certificate : Potential game sense d := by
  constructor
  · intro x y u v z
    cases x <;> cases y <;> simp [game,d] at *
  · intro x y u v e f p q eq
    cases p <;> cases q <;> simp [sense,d] at *

/-- With three states, the first ambiguous record can require all five steps. -/
theorem attained :
    Conflict game sense .a .a 5 ∧
    ∀ n, Conflict game sense .a .a n → 5 ≤ n := by
  constructor
  · exact .next .ab .ab rfl (.next .bc .bc rfl
      (.next .ca .cb rfl (.next .aa .bc rfl
        (.next .ab .cc rfl (.done True.intro True.intro (by decide))))))
  · exact fun _ h => lower certificate h

end Sharp

namespace Matchgate

inductive Place (A : Type) where
  | idle
  | held (pin : A)
  | endAt (result : Bool)

variable {A B C D : Type}

inductive Step (pay : A → A → Bool) : Place A → Sum A A → Place A → Prop where
  | out (i : A) : Step pay .idle (.inl i) (.held i)
  | back (i j : A) : Step pay (.held i) (.inr j) (.endAt (pay i j))

def board (pay : A → A → Bool) : Machine (Place A) (Sum A A) where
  initial x := x = .idle
  step := Step pay
  terminal
    | .endAt _ => True
    | _ => False
  win
    | .endAt b => b
    | _ => false

def view (g : A → B) (h : A → C) : Sum A A → Sum B C
  | .inl i => .inl (g i)
  | .inr j => .inr (h j)

theorem play (pay : A → A → Bool) (i j : A) :
    Complete (board pay) .idle [.inl i,.inr j] (.endAt (pay i j)) :=
  ⟨rfl,.go (.out i) (.go (.back i j) (.stay _)),True.intro⟩

theorem forms {pay : A → A → Bool} {s w t}
    (c : Complete (board pay) s w t) :
    ∃ i j, w = [.inl i,.inr j] ∧ t = .endAt (pay i j) := by
  obtain ⟨start,walk,finish⟩ := c
  change s = .idle at start
  subst s
  cases walk with
  | stay => cases finish
  | go first tail =>
    cases first with
    | out i =>
      cases tail with
      | stay => cases finish
      | go second rest =>
        cases second with
        | back _ j =>
          cases rest with
          | stay => exact ⟨i,j,rfl,rfl⟩
          | go impossible _ => cases impossible

/-- The two readings must determine every entry of the payoff matrix. -/
theorem matrix (pay : A → A → Bool) (g : A → B) (h : A → C) :
    Exact (board pay) (view g h) ↔
    ∀ i i' j j', g i = g i' → h j = h j' → pay i j = pay i' j' := by
  constructor
  · rintro ⟨score,c⟩ i i' j j' e f
    have p := c _ _ _ (play pay i j)
    have q := c _ _ _ (play pay i' j')
    simp only [List.map_cons,List.map_nil,view,board,e,f] at p q
    exact p.symm.trans q
  · intro agree
    apply product.mpr
    intro x y ix iy n bad
    obtain ⟨a,b,u,v,wa,wb,eq,_,_,tu,tv,ne⟩ := unpair bad
    obtain ⟨i,j,rfl,rfl⟩ := forms ⟨ix,wa,tu⟩
    obtain ⟨i',j',rfl,rfl⟩ := forms ⟨iy,wb,tv⟩
    simp [view] at eq
    exact ne (agree i i' j j' eq.1 eq.2)

def Separates (g : A → B) : Prop := ∀ i j, g i = g j → i = j

variable [DecidableEq A]

def matchPin (i j : A) := decide (i = j)

theorem twoReaders (g : A → B) (h : A → C) :
    Exact (board matchPin) (view g h) ↔ Separates g ∧ Separates h := by
  rw [matrix]
  constructor
  · intro pay
    constructor
    · intro i j e
      have z := pay i j j j e rfl
      simpa [matchPin] using z
    · intro i j e
      have z := pay i i i j rfl e
      simpa [matchPin] using z
  · rintro ⟨u,v⟩ i i' j j' e f
    rw [u _ _ e,v _ _ f]

/-- Memory after the outward report must itself distinguish every pin. -/
theorem memory (g : A → B) (h : A → C) (save : B → D) (finish : D → C → Bool)
    (correct : ∀ i j, finish (save (g i)) (h j) = matchPin i j) :
    Separates (fun i => save (g i)) := by
  intro i j eq
  have z := correct i j
  change save (g i) = save (g j) at eq
  rw [eq,correct] at z
  simpa [matchPin] using z

end Matchgate
end Sensors
