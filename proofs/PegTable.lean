/-!
Every row of the capacity table in research/words/peg_codes.md, checked in Lean.
Append to PegCodes.lean and check with Lean 4.12 and --stdin.

A row has two short certificates. A packing is a list of order strings,
no two of which share a noncrossing pairing of the passes. A hitting
list is a list of pairings such that every balanced string uses one of
them. A packing is never longer than a hitting list, and for two, four,
six, eight and ten passes the two lists below have equal length. A sign
string which does not alternate has too few pairings to matter.
-/
namespace PegTable
open PegCodes PegCodes.Tree

deriving instance DecidableEq for PegCodes.Shape

/-! ## Reading a pairing against a string -/

/-- Remove from the front of a string the part joined by a pairing. The
answer is none when some pair of the pairing joins two equal bits. -/
def eat : Shape → List Bool → Option (List Bool)
  | .empty, w => some w
  | .split _ _, [] => none
  | .split p q, x::w =>
    match eat p w with
    | some (y::v) => if y = !x then eat q v else none
    | _ => none

def fits (p : Shape) (w : List Bool) : Bool := eat p w == some []

theorem eat_iff {p : Shape} {w v : List Bool} :
    eat p w = some v ↔ ∃ u, w = u ++ v ∧ Binary u p := by
  induction p generalizing w v with
  | empty =>
    constructor
    · intro h
      exact ⟨[],by simpa [eat] using h,rfl⟩
    rintro ⟨u,rfl,h⟩
    rw [show u = [] from h]
    rfl
  | split p q i j =>
    cases w with
    | nil =>
      refine ⟨fun h => by simp [eat] at h,?_⟩
      rintro ⟨u,e,x,y,a,b,rfl,_⟩
      simp at e
    | cons x w =>
      constructor
      · intro h
        unfold eat at h
        split at h
        · rename_i y r e
          split at h
          · rename_i ne
            obtain ⟨a,rfl,f⟩ := i.mp e
            obtain ⟨b,rfl,g⟩ := j.mp h
            exact ⟨x::(a ++ y::b),by simp,x,y,a,b,rfl,ne,f,g⟩
          · contradiction
        · contradiction
      rintro ⟨u,e,x',y,a,b,rfl,ne,f,g⟩
      obtain ⟨rfl,e⟩ := List.cons.inj e
      have first : eat p w = some (y::(b ++ v)) := i.mpr ⟨a,by simpa using e,f⟩
      have second : eat q (b ++ v) = some v := j.mpr ⟨b,rfl,g⟩
      unfold eat
      rw [first]
      simp only [ne,if_true,second]

theorem fits_iff {p : Shape} {w : List Bool} : fits p w = true ↔ Binary w p := by
  unfold fits
  rw [beq_iff_eq,eat_iff]
  constructor
  · rintro ⟨u,rfl,h⟩
    simpa using h
  exact fun h => ⟨w,by simp,h⟩

/-! ## All pairings compatible with one string -/

/-- Every pairing of a front part, together with what remains. The
number bounds the number of pairs opened one after another or nested. -/
def parses : Nat → List Bool → List (Shape × List Bool)
  | 0, w => [(.empty,w)]
  | _+1, [] => [(.empty,[])]
  | n+1, x::w => (.empty,x::w) :: (parses n w).bind fun a =>
      match a.2 with
      | [] => []
      | y::v => if y = !x then (parses n v).map fun b => (.split a.1 b.1,b.2) else []

theorem parses_all {p : Shape} {u v : List Bool} (h : Binary u p) {n : Nat}
    (le : u.length ≤ n) : (p,v) ∈ parses n (u ++ v) := by
  induction p generalizing n u v with
  | empty =>
    rw [show u = [] from h]
    cases n with
    | zero => exact List.mem_singleton.mpr rfl
    | succ n => cases v <;> simp [parses]
  | split p q i j =>
    obtain ⟨x,y,a,b,rfl,ne,f,g⟩ := h
    change y = !x at ne
    cases n with
    | zero => simp at le
    | succ n =>
      simp only [List.length_cons,List.length_append] at le
      rw [List.cons_append,parses]
      refine List.mem_cons_of_mem _ (List.mem_bind.mpr ⟨(p,y::(b ++ v)),?_,?_⟩)
      · have := i (v:=y::(b ++ v)) f (n:=n) (by omega)
        simpa using this
      simp only [ne,if_true]
      exact List.mem_map.mpr ⟨(q,v),j g (by omega),rfl⟩

def matchings (s : List Bool) : List Shape :=
  ((parses s.length s).filter fun a => a.2.isEmpty).map (·.1)

theorem matchings_all {s : List Bool} {p : Shape} (h : Binary s p) : p ∈ matchings s := by
  refine List.mem_map.mpr ⟨(p,[]),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
  simpa using parses_all (v:=[]) h (Nat.le_refl _)

/-! ## A packing is no longer than a hitting list -/

/-- If each tag of a packing uses a pairing from a list, and no two tags
share one, the packing is no longer than the list. -/
theorem hitting {s : Signs} {bs : List Tag} (h : Pack s bs) (H : List Shape)
    (hit : ∀ b ∈ bs, ∃ p ∈ H, P s b p) : bs.length ≤ H.length := by
  induction h generalizing H with
  | nil => exact Nat.zero_le _
  | @cons b bs _ sep _ ih =>
    obtain ⟨p,mem,v⟩ := hit b (List.mem_cons_self _ _)
    have len := (List.perm_cons_erase mem).length_eq
    have le := ih (H.erase p) (by
      intro c hc
      obtain ⟨q,hq,w⟩ := hit c (List.mem_cons_of_mem _ hc)
      refine ⟨q,(List.mem_erase_of_ne ?_).mpr hq,w⟩
      rintro rfl
      exact sep c hc ⟨q,v,w⟩)
    rw [List.length_cons,len,List.length_cons]
    exact Nat.succ_le_succ le

theorem tagged {s : Signs} {b : Tag} {p : Shape} :
    P s b p ↔ Binary s p ∧ Binary (mask s b) p := xor_view s b p

theorem live_all {s : Signs} {bs : List Tag} (h : Pack s bs) : ∀ b ∈ bs, Live s b := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons l _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact l
    exact ih b hb

/-- The pairings of the signs alone always form a hitting list. -/
theorem few {s : Signs} {bs : List Tag} (h : Pack s bs) :
    bs.length ≤ (matchings s).length := by
  refine hitting h _ fun b hb => ?_
  obtain ⟨p,v⟩ := live_all h b hb
  exact ⟨p,matchings_all (tagged.mp v).1,v⟩

/-! ## Checking a whole packing by computation -/

/-- The order string which turns a given balanced string w into a tag. -/
def tag (s : Signs) (w : List Bool) : Tag := fun i => xor (w.getD i false) (s.getD i false)

def live (M : List Shape) (w : List Bool) : Bool := M.any fun p => fits p w
def apart (M : List Shape) (v w : List Bool) : Bool := M.all fun p => !(fits p v && fits p w)

def packs (M : List Shape) : List (List Bool) → Bool
  | [] => true
  | w::ws => live M w && ws.all (apart M w) && packs M ws

theorem packs_sound {s : Signs} {M : List Shape} (sub : ∀ p ∈ M, Binary s p)
    (sup : ∀ p, Binary s p → p ∈ M) {ws : List (List Bool)}
    (fix : ∀ w ∈ ws, mask s (tag s w) = w) (h : packs M ws = true) :
    Pack s (ws.map (tag s)) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [packs,Bool.and_eq_true,live,List.any_eq_true,List.all_eq_true] at h
    obtain ⟨⟨⟨p,mem,f⟩,sep⟩,rest⟩ := h
    refine .cons ⟨p,tagged.mpr ⟨sub p mem,?_⟩⟩ ?_
      (ih (fun v hv => fix v (List.mem_cons_of_mem _ hv)) rest)
    · rw [fix w (List.mem_cons_self _ _)]
      exact fits_iff.mp f
    intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    rintro ⟨q,a,b⟩
    have a' := (tagged.mp a).2
    have b' := (tagged.mp b).2
    rw [fix w (List.mem_cons_self _ _)] at a'
    rw [fix v (List.mem_cons_of_mem _ hv)] at b'
    have no := sep v hv
    simp only [apart,List.all_eq_true] at no
    have := no q (sup q (tagged.mp a).1)
    rw [fits_iff.mpr a',fits_iff.mpr b'] at this
    contradiction

/-! ## One finite test for a row of the table -/

def alternating : List Bool → Bool
  | x::y::w => y == !x && alternating (y::w)
  | _ => true

def even (w : List Bool) : Bool := balance w == 0

/-- For strings of length n, the list H meets every balanced string and
uses only pairings of alternating signs. Every other balanced string of
signs has fewer than H.length pairings. -/
def upper (n : Nat) (H : List Shape) : Bool :=
  (bits n).all fun s => !even s || (H.any (fun p => fits p s) &&
    (if alternating s then H.all (fun p => fits p s)
      else Nat.blt (matchings s).length H.length))

def lower (s : Signs) (ws : List (List Bool)) : Bool :=
  let M := (matchings s).filter fun p => fits p s
  packs M ws && ws.all fun w => mask s (tag s w) == w

theorem mask_length (s : Signs) (b : Tag) : (mask s b).length = s.length := by
  unfold mask
  rw [List.length_map,List.enum_length]

theorem upper_sound {n : Nat} {H : List Shape} (h : upper n H = true)
    {s : Signs} (len : s.length = n) {bs : List Tag} (pack : Pack s bs) :
    bs.length ≤ H.length ∧ (bs.length = H.length → bs ≠ [] → alternating s = true) := by
  have all : ∀ w : List Bool, w.length = n → balance w = 0 →
      (∃ p ∈ H, Binary w p) ∧
      (if alternating w then ∀ p ∈ H, Binary w p else (matchings w).length < H.length) := by
    intro w l e
    have mem : w ∈ bits n := l ▸ enumerated w
    have t := List.all_eq_true.mp h w mem
    simp only [even,e,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      List.any_eq_true] at t
    obtain ⟨⟨p,hp,f⟩,t⟩ := t
    refine ⟨⟨p,hp,fits_iff.mp f⟩,?_⟩
    split at t
    · rename_i a
      rw [if_pos a]
      exact fun q hq => fits_iff.mp (List.all_eq_true.mp t q hq)
    · rename_i a
      rw [if_neg a]
      exact Nat.blt_eq.mp t
  cases bs with
  | nil => exact ⟨Nat.zero_le _,fun _ h => (h rfl).elim⟩
  | cons b bs =>
    obtain ⟨p,v⟩ := live_all pack b (List.mem_cons_self _ _)
    have bal := matched_balance s (tagged.mp v).1
    have t := (all s len bal).2
    split at t
    · rename_i a
      refine ⟨hitting pack H ?_,fun _ _ => a⟩
      intro c hc
      obtain ⟨q,w⟩ := live_all pack c hc
      have z := matched_balance (mask s c) (tagged.mp w).2
      obtain ⟨r,hr,f⟩ := (all (mask s c) ((mask_length s c).trans len) z).1
      exact ⟨r,hr,tagged.mpr ⟨t r hr,f⟩⟩
    · have le := few pack
      exact ⟨by omega,fun e => by omega⟩

theorem lower_sound {s : Signs} {ws : List (List Bool)} (h : lower s ws = true) :
    Pack s (ws.map (tag s)) := by
  simp only [lower,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  refine packs_sound (M:=(matchings s).filter fun p => fits p s) ?_ ?_ h.2 h.1
  · exact fun p hp => fits_iff.mp (List.mem_filter.mp hp).2
  exact fun p hp => List.mem_filter.mpr ⟨matchings_all hp,fits_iff.mpr hp⟩

/-! ## The five rows

Strings and pairings are written as binary numbers of fixed width. In a
pairing 0 opens a pair and 1 closes the last open one. -/

def word (n x : Nat) : List Bool := (List.range n).map fun i => x.testBit (n-1-i)

def read : Nat → List Bool → Shape × List Bool
  | 0, w => (.empty,w)
  | n+1, false::w =>
    let p := read n w
    let q := read n (p.2.drop 1)
    (.split p.1 q.1,q.2)
  | _+1, w => (.empty,w)

def pairing (n x : Nat) : Shape := (read n (word n x)).1

def signs (n : Nat) : Signs := (List.range n).map fun i => i % 2 == 1

/-- A row of the table. With n passes the largest working tree of nested
groups has exactly 2^k pegs, a tree shape is possible exactly when its
depth is at most k, and only alternating signs reach the maximum. -/
structure Row (n k : Nat) : Prop where
  bound : ∀ s : Signs, s.length = n → ∀ t, Wins s t → (skeleton t).pegs ≤ 2^k
  attained : ∃ t, Wins (signs n) t ∧ (skeleton t).pegs = 2^k
  shapes : ∀ p : Shape, (∃ s : Signs, s.length = n ∧ ∃ t, skeleton t = p ∧ Wins s t) ↔ p.depth ≤ k
  only : ∀ s : Signs, s.length = n → ∀ t, Wins s t → (skeleton t).pegs = 2^k →
    alternating s = true

theorem signs_length (n : Nat) : (signs n).length = n := by
  unfold signs
  rw [List.length_map,List.length_range]

/-- Equal lists on both sides settle a row. -/
theorem row {n : Nat} {H : List Shape} {ws : List (List Bool)} (up : upper n H = true)
    (low : lower (signs n) ws = true) (bal : even (signs n) = true)
    (same : ws.length = H.length) (pos : 0 < ws.length) : Row n ws.length := by
  have bal : balance (signs n) = 0 := (beq_iff_eq _ _).mp bal
  have cap : ∀ s : Signs, s.length = n → ∀ k, Optimal s k →
      k ≤ ws.length ∧ (k = ws.length → alternating s = true) := by
    intro s len k opt
    obtain ⟨bs,pack,e⟩ := opt.1
    obtain ⟨le,alt⟩ := upper_sound up len pack
    refine ⟨by omega,fun h => alt (by omega) ?_⟩
    rintro rfl
    simp at e
    omega
  have most : ∀ k, Optimal (signs n) k → k = ws.length := by
    intro k opt
    have a := (cap _ (signs_length n) k opt).1
    have b := opt.2 _ (lower_sound low)
    rw [List.length_map] at b
    omega
  have grow : ∀ {a b : Nat}, 2^a ≤ 2^b → a ≤ b := fun h =>
    (Nat.pow_le_pow_iff_right (by decide)).mp h
  refine ⟨?_,?_,?_,?_⟩
  · intro s len t h
    obtain ⟨k,opt,_,le,_⟩ := final_capacity s ((wins_iff s t).mp h).1
    exact Nat.le_trans (le t h) (Nat.pow_le_pow_right (by decide) (cap s len k opt).1)
  · obtain ⟨k,opt,_,_,t,h⟩ := final_capacity (signs n) bal
    rw [most k opt] at h
    exact ⟨t,h⟩
  · intro p
    constructor
    · rintro ⟨s,len,t,e,h⟩
      obtain ⟨k,opt,all,_⟩ := final_capacity s ((wins_iff s t).mp h).1
      exact Nat.le_trans ((all p).mp ⟨t,e,h⟩) (cap s len k opt).1
    intro le
    obtain ⟨k,opt,all,_⟩ := final_capacity (signs n) bal
    rw [← most k opt] at le
    exact ⟨signs n,signs_length n,(all p).mpr le⟩
  intro s len t h e
  obtain ⟨k,opt,_,le,_⟩ := final_capacity s ((wins_iff s t).mp h).1
  have c := cap s len k opt
  have := le t h
  rw [e] at this
  exact c.2 (Nat.le_antisymm c.1 (grow this))

def hits2 : List Nat := [0b01]
def tags2 : List Nat := [0b01]
def hits4 : List Nat := [0b0011,0b0101]
def tags4 : List Nat := [0b0011,0b0110]
def hits6 : List Nat := [0b000111,0b001101,0b010011]
def tags6 : List Nat := [0b000111,0b001110,0b011100]
def hits8 : List Nat := [0b00001111,0b00011101,0b00110011,0b01000111,
  0b00011011,0b00100111,0b00101101,0b01001011]
def tags8 : List Nat := [0b00001111,0b00011110,0b00111100,0b01111000,
  0b00011011,0b00111001,0b01001110,0b01101100]
def hits10 : List Nat := [0b0000011111,0b0000111101,0b0001110011,0b0011000111,0b0100001111,
  0b0000110111,0b0001001111,0b0001101101,0b0001100111,0b0010011101,
  0b0011010011,0b0011001101,0b0100110011,0b0100100111,0b0100011011]
def tags10 : List Nat := [0b0000011111,0b0000111110,0b0001111100,0b0011111000,0b0111110000,
  0b0000110111,0b0001111001,0b0010001111,0b0001101110,0b0011110010,
  0b0100011110,0b0011011100,0b0110111000,0b0111000011,0b0111100100]

/-- With no passes at all, two pegs satisfy every rule vacuously. -/
theorem zero_passes : Row 0 1 :=
  row (H := [.empty]) (ws := [[]]) (by decide) (by decide) (by decide) rfl (by decide)

theorem two_passes : Row 2 1 :=
  row (H := hits2.map (pairing 2)) (ws := tags2.map (word 2))
    (by decide) (by decide) (by decide) rfl (by decide)

theorem four_passes : Row 4 2 :=
  row (H := hits4.map (pairing 4)) (ws := tags4.map (word 4))
    (by decide) (by decide) (by decide) rfl (by decide)

set_option maxRecDepth 100000 in
theorem six_passes : Row 6 3 :=
  row (H := hits6.map (pairing 6)) (ws := tags6.map (word 6))
    (by decide) (by decide) (by decide) rfl (by decide)

set_option maxRecDepth 100000 in
theorem eight_passes : Row 8 8 :=
  row (H := hits8.map (pairing 8)) (ws := tags8.map (word 8))
    (by decide) (by decide) (by decide) rfl (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ten_passes : Row 10 15 :=
  row (H := hits10.map (pairing 10)) (ws := tags10.map (word 10))
    (by decide) (by decide) (by decide) rfl (by decide)

/-- The headline of the note. Ten passes hold exactly 32,768 pegs. -/
theorem ten_hold :
    (∀ s : Signs, s.length = 10 → ∀ t, Wins s t → (skeleton t).pegs ≤ 32768) ∧
    ∃ s : Signs, s.length = 10 ∧ ∃ t, Wins s t ∧ (skeleton t).pegs = 32768 :=
  ⟨ten_passes.bound,_,signs_length 10,ten_passes.attained⟩

theorem parity (s : Signs) : (balance s - s.length) % 2 = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [balance,List.length_cons]
    cases x <;> simp <;> omega

/-- An odd number of passes cannot release a single peg. -/
theorem odd_passes (s : Signs) (odd : s.length % 2 = 1) (t : Tree) : ¬ Wins s t := by
  intro h
  have a := ((wins_iff s t).mp h).1
  have b := parity s
  rw [a] at b
  omega

theorem at_most_ten (s : Signs) (le : s.length ≤ 10) (t : Tree) (h : Wins s t) :
    (skeleton t).pegs ≤ 32768 := by
  have cases : s.length % 2 = 1 ∨ s.length = 0 ∨ s.length = 2 ∨ s.length = 4 ∨
      s.length = 6 ∨ s.length = 8 ∨ s.length = 10 := by omega
  rcases cases with c|c|c|c|c|c|c
  · exact (odd_passes s c t h).elim
  · exact Nat.le_trans (zero_passes.bound s c t h) (by decide)
  · exact Nat.le_trans (two_passes.bound s c t h) (by decide)
  · exact Nat.le_trans (four_passes.bound s c t h) (by decide)
  · exact Nat.le_trans (six_passes.bound s c t h) (by decide)
  · exact Nat.le_trans (eight_passes.bound s c t h) (by decide)
  exact Nat.le_trans (ten_passes.bound s c t h) (by decide)

end PegTable
