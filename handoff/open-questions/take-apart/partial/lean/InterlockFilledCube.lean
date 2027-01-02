-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace Interlock

/-- A place, or a shift, in the grid of unit cubes. -/
@[ext] structure V where
  (u y w : Int)
deriving DecidableEq

namespace V
instance : Add V := ⟨fun a b => ⟨a.u + b.u, a.y + b.y, a.w + b.w⟩⟩
instance : Sub V := ⟨fun a b => ⟨a.u - b.u, a.y - b.y, a.w - b.w⟩⟩
instance : Neg V := ⟨fun a => ⟨-a.u, -a.y, -a.w⟩⟩
instance : OfNat V 0 := ⟨⟨0, 0, 0⟩⟩
/-- `t` steps of the shift `a`. -/
def times (t : Int) (a : V) : V := ⟨t * a.u, t * a.y, t * a.w⟩
@[simp] theorem add_u (a b : V) : (a + b).u = a.u + b.u := rfl
@[simp] theorem add_y (a b : V) : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_w (a b : V) : (a + b).w = a.w + b.w := rfl
@[simp] theorem sub_u (a b : V) : (a - b).u = a.u - b.u := rfl
@[simp] theorem sub_y (a b : V) : (a - b).y = a.y - b.y := rfl
@[simp] theorem sub_w (a b : V) : (a - b).w = a.w - b.w := rfl
@[simp] theorem neg_u (a : V) : (-a).u = -a.u := rfl
@[simp] theorem neg_y (a : V) : (-a).y = -a.y := rfl
@[simp] theorem neg_w (a : V) : (-a).w = -a.w := rfl
@[simp] theorem zero_u : (0 : V).u = 0 := rfl
@[simp] theorem zero_y : (0 : V).y = 0 := rfl
@[simp] theorem zero_w : (0 : V).w = 0 := rfl
@[simp] theorem times_u (t : Int) (a : V) : (times t a).u = t * a.u := rfl
@[simp] theorem times_y (t : Int) (a : V) : (times t a).y = t * a.y := rfl
@[simp] theorem times_w (t : Int) (a : V) : (times t a).w = t * a.w := rfl
@[simp] theorem sub_mk (a b c x y z : Int) : (⟨a, b, c⟩ : V) - ⟨x, y, z⟩ = ⟨a - x, b - y, c - z⟩ := rfl
@[simp] theorem neg_mk (a b c : Int) : -(⟨a, b, c⟩ : V) = ⟨-a, -b, -c⟩ := rfl
end V
open V

/-- One cube along one of the six directions. -/
def Unit (d : V) : Prop :=
  d = ⟨1,0,0⟩ ∨ d = ⟨-1,0,0⟩ ∨ d = ⟨0,1,0⟩ ∨ d = ⟨0,-1,0⟩ ∨ d = ⟨0,0,1⟩ ∨ d = ⟨0,0,-1⟩

theorem Unit.neg {d : V} (h : Unit d) : Unit (-d) := by
  rcases h with h | h | h | h | h | h <;> subst h <;> simp [Unit, Neg.neg] <;> decide

/-- Which parts are still there, and how far each one has been shifted from home. -/
structure State where
  here : Int → Prop
  at_ : Int → V

/-- The assembled puzzle with the parts `1, ..., n`. -/
def home (n : Int) : State := ⟨fun p => 1 ≤ p ∧ p ≤ n, fun _ => 0⟩

/-- Part `p` is wholly outside the room. The room is carried along with part `n`. -/
def Outside (solid : Int → V → Prop) (room : V → Prop) (n : Int) (s : State) (p : Int) : Prop :=
  ∀ c, solid p c → ¬ room (c + s.at_ p - s.at_ n)

/-- One step. A group `G` of parts moves together by one cube. No two parts that are there share a
cube afterwards. Then every part that is wholly outside the room is gone. -/
def Step (solid : Int → V → Prop) (room : V → Prop) (n : Int) (s s' : State) : Prop :=
  ∃ (G : Int → Prop) (d : V), Unit d ∧
    (∀ p, (G p → s'.at_ p = s.at_ p + d) ∧ (¬ G p → s'.at_ p = s.at_ p)) ∧
    (∀ p q x, s.here p → s.here q → solid p (x - s'.at_ p) → solid q (x - s'.at_ q) → p = q) ∧
    ∀ p, s'.here p ↔ s.here p ∧ ¬ Outside solid room n s' p

/-- The states that can be reached from home. -/
inductive Reach (solid : Int → V → Prop) (room : V → Prop) (n : Int) : State → Prop
  | home : Reach solid room n (home n)
  | step {s s' : State} : Reach solid room n s → Step solid room n s s' → Reach solid room n s'

/-- The parts before `i` are gone, part `i` is pulled out by `t` steps, and the parts after `i`
have not moved against each other. -/
def Line (e : Int → V) (n i t : Int) (s : State) : Prop :=
  (∀ p, s.here p ↔ i ≤ p ∧ p ≤ n) ∧
  (∀ p, i < p → p ≤ n → s.at_ p = s.at_ n) ∧ (i < n → s.at_ i = s.at_ n + times t (e i))

/-- What a key chain needs. Part `i` leaves along `e i` and is gone after `T i + 1` steps. All
conditions speak about two parts only. -/
structure Chain (solid : Int → V → Prop) (room : V → Prop) (e : Int → V) (T : Int → Int)
    (n : Int) : Prop where
  unit : ∀ i, 1 ≤ i → i < n → Unit (e i)
  apart : ∀ p q c, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n → solid p c → solid q c → p = q
  inside : ∀ i t, 1 ≤ i → i < n → 0 ≤ t → t ≤ T i → ∃ c, solid i c ∧ room (c + times t (e i))
  last : ∃ c, solid n c ∧ room c
  some : ∀ i, 1 ≤ i → i < n → 0 ≤ T i
  leaves : ∀ i c, 1 ≤ i → i < n → solid i c → ¬ room (c + times (T i + 1) (e i))
  free : ∀ i q t c, 1 ≤ i → i < q → q ≤ n → 0 ≤ t → t ≤ T i + 1 → solid i c →
    ¬ solid q (c + times t (e i))
  held : ∀ i t d, 1 ≤ i → i < n → 0 ≤ t → t ≤ T i → Unit d → d ≠ e i → (d = -e i → t = 0) →
    ∃ c q, i < q ∧ q ≤ n ∧ solid i c ∧ solid q (c + times t (e i) + d)
  stops : ∀ i t, 1 ≤ i → i + 1 < n → 0 ≤ t → t ≤ T i →
    ∃ c, solid (i+1) c ∧ solid i (c + e (i+1) - times t (e i))
  stopped : ∀ i t, 1 ≤ i → i + 1 < n → 0 ≤ t → t ≤ T i →
    ∃ c q, i + 1 < q ∧ q ≤ n ∧ solid i c ∧ solid q (c + times t (e i) + e (i+1))

/-- Moving a group is the same as moving the other parts the other way. So hold part `n` still. -/
theorem hold {solid : Int → V → Prop} {room : V → Prop} {n : Int} {s s' : State}
    (h : Step solid room n s s') : ∃ (M : Int → Prop) (d : V), Unit d ∧ ¬ M n ∧
      (∀ p, (M p → s'.at_ p - s'.at_ n = s.at_ p - s.at_ n + d) ∧
        (¬ M p → s'.at_ p - s'.at_ n = s.at_ p - s.at_ n)) ∧
      (∀ p q c, s.here p → s.here q → solid p c →
        solid q (c + (s'.at_ p - s'.at_ n) - (s'.at_ q - s'.at_ n)) → p = q) ∧
      ∀ p, s'.here p ↔ s.here p ∧ ¬ Outside solid room n s' p := by
  obtain ⟨G, d, ud, mv, ok, gone⟩ := h
  have ok' : ∀ p q c, s.here p → s.here q → solid p c →
        solid q (c + (s'.at_ p - s'.at_ n) - (s'.at_ q - s'.at_ n)) → p = q := by
    intro p q c hp hq a b
    apply ok p q (c + s'.at_ p) hp hq
    · have : c + s'.at_ p - s'.at_ p = c := by ext <;> simp <;> omega
      rw [this]; exact a
    · have : c + s'.at_ p - s'.at_ q = c + (s'.at_ p - s'.at_ n) - (s'.at_ q - s'.at_ n) := by
        ext <;> simp <;> omega
      rw [this]; exact b
  by_cases g : G n
  · refine ⟨fun p => ¬ G p, -d, ud.neg, fun k => k g, ?_, ok', gone⟩
    intro p
    constructor
    · intro k; rw [(mv p).2 k, (mv n).1 g]; ext <;> simp <;> omega
    · intro k; rw [(mv p).1 (Classical.not_not.mp k), (mv n).1 g]; ext <;> simp <;> omega
  · refine ⟨G, d, ud, g, ?_, ok', gone⟩
    intro p
    constructor
    · intro k; rw [(mv p).1 k, (mv n).2 g]; ext <;> simp <;> omega
    · intro k; rw [(mv p).2 k, (mv n).2 g]

/-- The parts behind part `i` are at home and part `i` is pulled out by `t'` steps. Then part `i` is
gone exactly when `t'` is one more than `T i`, and the other parts stay. -/
theorem settle {solid : Int → V → Prop} {room : V → Prop} {e : Int → V} {T : Int → Int} {n : Int}
    (C : Chain solid room e T n) {i t' : Int} (i1 : 1 ≤ i) (iln : i < n) {s s' : State}
    (hr : ∀ p, s.here p ↔ i ≤ p ∧ p ≤ n)
    (rest : ∀ p, i < p → p ≤ n → s'.at_ p = s'.at_ n)
    (pos : s'.at_ i = s'.at_ n + times t' (e i)) (t0 : 0 ≤ t')
    (gone : ∀ p, s'.here p ↔ s.here p ∧ ¬ Outside solid room n s' p) :
    (t' = T i + 1 → Line e n (i+1) 0 s') ∧ (t' ≤ T i → Line e n i t' s') := by
  have stays : ∀ p, i < p → p ≤ n → ¬ Outside solid room n s' p := by
    intro p a b o
    have z : ∀ c : V, c + s'.at_ p - s'.at_ n = c := by
      intro c; rw [rest p a b]; ext <;> simp <;> omega
    by_cases pn : p = n
    · obtain ⟨c, hc, rc⟩ := C.last
      exact o c (pn ▸ hc) (by rw [z]; exact rc)
    · obtain ⟨c, hc, rc⟩ := C.inside p 0 (by omega) (by omega) (by omega)
        (C.some p (by omega) (by omega))
      refine o c hc ?_
      rw [z]
      have : c + times 0 (e p) = c := by ext <;> simp
      rw [this] at rc; exact rc
  have place : ∀ c : V, c + s'.at_ i - s'.at_ n = c + times t' (e i) := by
    intro c; rw [pos]; ext <;> simp <;> omega
  constructor
  · intro off
    refine ⟨?_, fun p a b => rest p (by omega) b, fun a => ?_⟩
    · intro p
      rw [gone, hr]
      constructor
      · intro ⟨a, b⟩
        refine ⟨?_, a.2⟩
        apply Classical.byContradiction
        intro k
        have pi : p = i := by omega
        subst pi
        exact b fun c hc => by rw [place, off]; exact C.leaves p c i1 iln hc
      · intro a
        exact ⟨⟨by omega, a.2⟩, stays p (by omega) a.2⟩
    · rw [rest (i+1) (by omega) (by omega)]; ext <;> simp
  · intro off
    refine ⟨?_, rest, fun _ => pos⟩
    intro p
    rw [gone, hr]
    constructor
    · exact fun a => a.1
    · intro a
      refine ⟨a, ?_⟩
      by_cases pi : p = i
      · subst pi
        intro o
        obtain ⟨c, hc, rc⟩ := C.inside p t' i1 iln t0 off
        exact o c hc (by rw [place]; exact rc)
      · exact stays p (by omega) a.2

/-- From a place on the line every step leads to a place on the line. -/
theorem stay {solid : Int → V → Prop} {room : V → Prop} {e : Int → V} {T : Int → Int} {n : Int}
    (C : Chain solid room e T n) {i t : Int} (i1 : 1 ≤ i) (iN : i ≤ n) (t0 : 0 ≤ t)
    (tT : i < n → t ≤ T i) {s s' : State} (L : Line e n i t s) (h : Step solid room n s s') :
    ∃ i' t', 1 ≤ i' ∧ i' ≤ n ∧ 0 ≤ t' ∧ (i' < n → t' ≤ T i') ∧ Line e n i' t' s' := by
  obtain ⟨M, d, ud, Mn, mv, ok, gone⟩ := hold h
  obtain ⟨hr, same, out⟩ := L
  have rel : ∀ p, i < p → p ≤ n → s.at_ p - s.at_ n = 0 := by
    intro p a b; rw [same p a b]; ext <;> simp <;> omega
  -- the parts after `i` do not move
  have rest : ∀ k : Nat, ∀ p, p = n - k → i < p → ¬ M p := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p pk ip m
      have pn : p ≠ n := fun c => Mn (c ▸ m)
      have later : ∀ q, p < q → q ≤ n → ¬ M q := by
        intro q a b
        have z := Int.toNat_of_nonneg (show 0 ≤ n - q by omega)
        exact ih (n - q).toNat (by omega) q (by omega) (by omega)
      have relp : s'.at_ p - s'.at_ n = d := by
        rw [(mv p).1 m, rel p ip (by omega)]; ext <;> simp
      have relq : ∀ q, p < q → q ≤ n → s'.at_ q - s'.at_ n = 0 := by
        intro q a b; rw [(mv q).2 (later q a b), rel q (by omega) b]
      -- it can only go along its exit direction
      have de : d = e p := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨c, q, pq, qn, a, b⟩ := C.held p 0 d (by omega) (by omega) (by omega)
          (C.some p (by omega) (by omega)) ud ne (fun _ => rfl)
        have := ok p q c ((hr p).2 ⟨by omega, by omega⟩) ((hr q).2 ⟨by omega, by omega⟩) a (by
          rw [relp, relq q pq qn]
          have : c + d - 0 = c + times 0 (e p) + d := by ext <;> simp
          rw [this]; exact b)
        omega
      -- the part before it stands in the way
      have key : ∃ r, 0 ≤ r ∧ r ≤ T (p-1) ∧ s.at_ (p-1) - s.at_ n = times r (e (p-1)) := by
        by_cases j : p - 1 = i
        · refine ⟨t, t0, j ▸ tT (by omega), ?_⟩
          rw [j, out (by omega)]; ext <;> simp <;> omega
        · refine ⟨0, by omega, C.some _ (by omega) (by omega), ?_⟩
          rw [rel (p-1) (by omega) (by omega)]; ext <;> simp
      obtain ⟨r, r0, rT, relj⟩ := key
      have hj : s.here (p-1) := (hr _).2 ⟨by omega, by omega⟩
      have e1 : p - 1 + 1 = p := by omega
      by_cases mj : M (p-1)
      · obtain ⟨c, q, pq, qn, a, b⟩ := C.stopped (p-1) r (by omega) (by omega) r0 rT
        rw [e1] at pq b
        have := ok (p-1) q c hj ((hr q).2 ⟨by omega, by omega⟩) a (by
          rw [(mv _).1 mj, relj, relq q pq qn, de]
          have : c + (times r (e (p-1)) + e p) - 0 = c + times r (e (p-1)) + e p := by
            ext <;> simp <;> omega
          rw [this]; exact b)
        omega
      · obtain ⟨c, a, b⟩ := C.stops (p-1) r (by omega) (by omega) r0 rT
        rw [e1] at a b
        have := ok p (p-1) c ((hr p).2 ⟨by omega, by omega⟩) hj a (by
          rw [(mv _).2 mj, relj, relp, de]; exact b)
        omega
  have rest' : ∀ p, i < p → p ≤ n → s'.at_ p - s'.at_ n = 0 := by
    intro p a b
    have z := Int.toNat_of_nonneg (show 0 ≤ n - p by omega)
    rw [(mv p).2 (rest (n-p).toNat p (by omega) a), rel p a b]
  have rest'' : ∀ p, i < p → p ≤ n → s'.at_ p = s'.at_ n := by
    intro p a b
    have h := rest' p a b
    have h1 := congrArg V.u h; have h2 := congrArg V.y h; have h3 := congrArg V.w h
    simp at h1 h2 h3
    ext <;> omega
  by_cases iN' : i = n
  · subst iN'
    refine ⟨i, t, i1, iN, t0, fun a => by omega, ?_, rest'', fun a => by omega⟩
    intro p
    rw [gone, hr]
    constructor
    · exact fun a => a.1
    · intro a
      refine ⟨a, ?_⟩
      have pi : p = i := by omega
      subst pi
      intro o
      obtain ⟨c, hc, rc⟩ := C.last
      refine o c hc ?_
      have : c + s'.at_ p - s'.at_ p = c := by ext <;> simp <;> omega
      rw [this]; exact rc
  have iln : i < n := by omega
  have relI : s.at_ i - s.at_ n = times t (e i) := by
    rw [out iln]; ext <;> simp <;> omega
  -- where part `i` is afterwards
  have next : ∃ t', 0 ≤ t' ∧ t' ≤ T i + 1 ∧ s'.at_ i = s'.at_ n + times t' (e i) := by
    have back : ∀ x : V, s'.at_ i - s'.at_ n = x → s'.at_ i = s'.at_ n + x := by
      intro x h
      have h1 := congrArg V.u h; have h2 := congrArg V.y h; have h3 := congrArg V.w h
      simp at h1 h2 h3
      ext <;> simp <;> omega
    by_cases m : M i
    · have r := (mv i).1 m
      rw [relI] at r
      by_cases de : d = e i
      · refine ⟨t+1, by omega, by have := tT iln; omega, back _ ?_⟩
        rw [r, de]; ext <;> simp [Int.add_mul]
      · by_cases dn : d = -e i ∧ t ≠ 0
        · refine ⟨t-1, by omega, by have := tT iln; omega, back _ ?_⟩
          rw [r, dn.1]; ext <;> simp [Int.sub_mul] <;> omega
        · exfalso
          obtain ⟨c, q, iq, qn, a, b⟩ := C.held i t d i1 iln t0 (tT iln) ud de (fun k => by
            apply Classical.byContradiction; exact fun z => dn ⟨k, z⟩)
          have := ok i q c ((hr i).2 ⟨by omega, by omega⟩) ((hr q).2 ⟨by omega, by omega⟩) a (by
            rw [r, rest' q iq qn]
            have : c + (times t (e i) + d) - 0 = c + times t (e i) + d := by
              ext <;> simp <;> omega
            rw [this]; exact b)
          omega
    · have r := (mv i).2 m
      rw [relI] at r
      exact ⟨t, t0, by have := tT iln; omega, back _ r⟩
  obtain ⟨t', t0', tT', pos⟩ := next
  have both := settle C i1 iln hr rest'' pos t0' gone
  by_cases off : t' = T i + 1
  · exact ⟨i+1, 0, by omega, by omega, by omega, fun a => C.some _ (by omega) a, both.1 off⟩
  · exact ⟨i, t', i1, iN, t0', fun _ => by omega, both.2 (by omega)⟩

/-- The chain law, first half. Every state that can be reached lies on the line. -/
theorem on_line {solid : Int → V → Prop} {room : V → Prop} {e : Int → V} {T : Int → Int} {n : Int}
    (C : Chain solid room e T n) (n1 : 1 ≤ n) {s : State} (r : Reach solid room n s) :
    ∃ i t, 1 ≤ i ∧ i ≤ n ∧ 0 ≤ t ∧ (i < n → t ≤ T i) ∧ Line e n i t s := by
  induction r with
  | home =>
    refine ⟨1, 0, by omega, n1, by omega, fun a => C.some 1 (by omega) a, fun p => Iff.rfl,
      fun _ _ _ => rfl, fun _ => ?_⟩
    simp only [home]; ext <;> simp
  | step _ st ih =>
    obtain ⟨i, t, i1, iN, t0, tT, L⟩ := ih
    exact stay C i1 iN t0 tT L st

/-- One more pull at part `i`. -/
theorem pull {solid : Int → V → Prop} {room : V → Prop} {e : Int → V} {T : Int → Int} {n : Int}
    (C : Chain solid room e T n) {i t : Int} (i1 : 1 ≤ i) (iln : i < n) (t0 : 0 ≤ t) (tT : t ≤ T i)
    {s : State} (L : Line e n i t s) : ∃ s', Step solid room n s s' ∧
      (t + 1 = T i + 1 → Line e n (i+1) 0 s') ∧ (t + 1 ≤ T i → Line e n i (t+1) s') := by
  obtain ⟨hr, same, out⟩ := L
  let at' : Int → V := fun p => if p = i then s.at_ p + e i else s.at_ p
  let s' : State := ⟨fun p => s.here p ∧ ¬ Outside solid room n ⟨s.here, at'⟩ p, at'⟩
  have ai : at' i = s.at_ i + e i := if_pos rfl
  have ao : ∀ p, p ≠ i → at' p = s.at_ p := fun p h => if_neg h
  have pos : at' i = at' n + times (t+1) (e i) := by
    rw [ai, ao n (by omega), out iln]; ext <;> simp [Int.add_mul] <;> omega
  have rest : ∀ p, i < p → p ≤ n → at' p = at' n := by
    intro p a b; rw [ao p (by omega), ao n (by omega), same p a b]
  refine ⟨s', ⟨fun p => p = i, e i, C.unit i i1 iln, ?_, ?_, fun p => Iff.rfl⟩, ?_⟩
  · intro p
    exact ⟨fun h => by subst h; exact ai, fun h => ao p h⟩
  · intro p q x hp hq a b
    show p = q
    have hp := (hr p).1 hp
    have hq := (hr q).1 hq
    have a : solid p (x - at' p) := a
    have b : solid q (x - at' q) := b
    by_cases pi : p = i
    · by_cases qi : q = i
      · rw [pi, qi]
      · exfalso
        subst pi
        apply C.free p q (t+1) (x - at' p) i1 (by omega) hq.2 (by omega) (by omega) a
        have : x - at' p + times (t+1) (e p) = x - at' q := by
          rw [pos, rest q (by omega) hq.2]; ext <;> simp <;> omega
        rw [this]; exact b
    · by_cases qi : q = i
      · exfalso
        subst qi
        apply C.free q p (t+1) (x - at' q) i1 (by omega) hp.2 (by omega) (by omega) b
        have : x - at' q + times (t+1) (e q) = x - at' p := by
          rw [pos, rest p (by omega) hp.2]; ext <;> simp <;> omega
        rw [this]; exact a
      · rw [rest p (by omega) hp.2] at a
        rw [rest q (by omega) hq.2] at b
        exact C.apart p q _ (by omega) hp.2 (by omega) hq.2 a b
  · exact settle (s := s) (s' := s') C i1 iln hr rest pos (by omega) (fun p => Iff.rfl)

/-- The chain law, second half. Every place on the line is reached. -/
theorem reached {solid : Int → V → Prop} {room : V → Prop} {e : Int → V} {T : Int → Int} {n : Int}
    (C : Chain solid room e T n) {i t : Int} (i1 : 1 ≤ i) (iN : i ≤ n) (t0 : 0 ≤ t)
    (tT : i < n → t ≤ T i) (tn : i = n → t = 0) :
    ∃ s, Reach solid room n s ∧ Line e n i t s := by
  have deep : ∀ m : Nat, ∀ i : Int, 1 ≤ i → i < n → (∃ s, Reach solid room n s ∧ Line e n i 0 s) →
      (m : Int) ≤ T i → ∃ s, Reach solid room n s ∧ Line e n i m s := by
    intro m i i1 iln h
    induction m with
    | zero => exact fun _ => h
    | succ m ih =>
      intro le
      obtain ⟨s, r, L⟩ := ih (by omega)
      obtain ⟨s', st, _, b⟩ := pull C i1 iln (by omega) (by omega) L
      exact ⟨s', r.step st, b (by omega)⟩
  have start : ∀ k : Nat, ∀ i : Int, i = 1 + k → i ≤ n → ∃ s, Reach solid room n s ∧ Line e n i 0 s := by
    intro k
    induction k with
    | zero =>
      intro i h _
      have h : i = 1 := by omega
      subst h
      refine ⟨home n, .home, fun p => Iff.rfl, fun _ _ _ => rfl, fun _ => ?_⟩
      simp only [home]; ext <;> simp
    | succ k ih =>
      intro i h iN
      have j := C.some (i-1) (by omega) (by omega)
      have z := Int.toNat_of_nonneg j
      obtain ⟨s, r, L⟩ := deep (T (i-1)).toNat (i-1) (by omega) (by omega)
        (ih (i-1) (by omega) (by omega)) (by omega)
      obtain ⟨s', st, a, _⟩ := pull C (by omega) (by omega) (by omega) (by omega) L
      have a := a (by omega)
      have e1 : i - 1 + 1 = i := by omega
      rw [e1] at a
      exact ⟨s', r.step st, a⟩
  have z := Int.toNat_of_nonneg (show 0 ≤ i - 1 by omega)
  have b := start (i-1).toNat i (by omega) iN
  by_cases h : i = n
  · rw [tn h]; exact b
  · have z := Int.toNat_of_nonneg t0
    have := deep t.toNat i i1 (by omega) b (by have := tT (by omega); omega)
    rw [z] at this; exact this

/-! ## The filled cube -/

/-- The cubes of a filled cube of side `N`. `u` is the depth behind one side face, `w` the depth
below the top face, and `y` runs along the edge where these two faces meet. -/
def Cube (N : Int) (c : V) : Prop :=
  0 ≤ c.u ∧ c.u < N ∧ 0 ≤ c.y ∧ c.y < N ∧ 0 ≤ c.w ∧ c.w < N

instance (N : Int) (c : V) : Decidable (Cube N c) := by unfold Cube; infer_instance

/-- The plan of the layer `y`. Two small parts show in it and all the rest is part `n`. -/
def plan (n y a b : Int) : Int :=
  if y ≤ 0 then n
  else if a = 0 ∧ b ≤ 1 then (if y = 1 then 1 else if y ≤ n then y - 1 else n)
  else if a = 3 ∧ b ≤ 1 then (if y = 1 then n else if y ≤ n then y - 1 else n)
  else if (a = 0 ∧ b ≤ 3) ∨ (a = 1 ∧ b ≤ 2) then (if y ≤ n then y else n)
  else n

/-- The part that owns a cube, and 0 outside the big cube. From layer to layer the plan is turned
over, so that the two exit directions change places. -/
def owner (n N : Int) (c : V) : Int :=
  if Cube N c then (if c.y % 2 = 0 then plan n c.y c.w c.u else plan n c.y c.u c.w) else 0

/-- The solid part `p`. -/
def solid (n N p : Int) (c : V) : Prop := owner n N c = p ∧ Cube N c

/-- Even parts leave through the top and odd parts through the side. -/
def exit (i : Int) : V := if i % 2 = 0 then ⟨0, 0, -1⟩ else ⟨-1, 0, 0⟩

/-- A walk through neighbouring cubes inside `S`. -/
inductive Path (S : V → Prop) (b : V) : V → Prop
  | stop : S b → Path S b b
  | go {a d : V} : S a → Unit d → Path S b (a + d) → Path S b a

/-- A solid in one piece. -/
def Connected (S : V → Prop) : Prop := (∃ c, S c) ∧ ∀ a b, S a → S b → Path S b a

theorem plan_small {n y a b p : Int} (pn : p < n) (h : plan n y a b = p) :
    (y = p ∧ ((a = 0 ∧ b ≤ 3) ∨ (a = 1 ∧ b ≤ 2)) ∧ (p ≠ 1 → a = 0 → 2 ≤ b)) ∨
    (y = p + 1 ∧ (a = 0 ∨ a = 3) ∧ b ≤ 1) := by
  unfold plan at h
  repeat' split at h
  all_goals omega

/-- The cubes of a small part are at most two layers below its exit face. -/
theorem exits {n N i : Int} {c : V} (pn : i < n) (h : owner n N c = i) (i1 : 1 ≤ i) :
    if i % 2 = 0 then c.w ≤ 1 else c.u ≤ 1 := by
  unfold owner at h
  repeat' split at h
  · have := plan_small pn h
    split <;> omega
  · have := plan_small pn h
    split <;> omega
  · omega

/-- The way out of a small part meets no later part. -/
theorem clear {n N i q t : Int} {c : V} (pn : i < n) (i1 : 1 ≤ i) (h : owner n N c = i)
    (t0 : 0 ≤ t) (iq : i < q) (o : owner n N (c + times t (exit i)) = q)
    (r : Cube N (c + times t (exit i))) : False := by
  have out := exits pn h i1
  unfold owner at h o
  rw [if_pos r] at o
  have rc : Cube N c := by
    apply Classical.byContradiction; intro k; rw [if_neg k] at h; omega
  rw [if_pos rc] at h
  unfold exit at o r
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with k | k <;>
  rcases (show c.y % 2 = 0 ∨ c.y % 2 = 1 by omega) with l | l <;>
  simp [k, l, Cube] at h o r out rc <;>
  have s := plan_small pn h <;>
  unfold plan at o <;>
  repeat' split at o
  all_goals omega

/-- Check who owns a cube that is given by numbers. -/
local macro "own" : tactic => `(tactic|
  (constructor <;> simp [owner, Cube, plan, exit, *] <;> omega))

/-- A cube of the part that rests against part `n`. -/
local macro "wit " u:term ", " y:term ", " w:term : tactic => `(tactic|
  exact ⟨⟨$u, $y, $w⟩, _, by assumption, Int.le_refl _, by own, by own⟩)

theorem chain {n N : Int} (n2 : 2 ≤ n) (nN : n < N) (N4 : 4 ≤ N) :
    Chain (solid n N) (Cube N) exit (fun _ => 1) n where
  unit i _ _ := by unfold exit; split <;> simp [Unit]
  apart p q c _ _ _ _ a b := a.1.symm.trans b.1
  some _ _ _ := by decide
  last := ⟨⟨2, 0, 2⟩, ⟨by simp [owner, Cube, plan]; omega, by simp [Cube]; omega⟩, by
    simp [Cube]; omega⟩
  inside i t i1 iN t0 tT := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
    · refine ⟨⟨2, i, 1⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [owner, Cube, plan, exit, h] <;> omega
    · refine ⟨⟨1, i, 2⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [owner, Cube, plan, exit, h] <;> omega
    · refine ⟨⟨2, i, 1⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [owner, Cube, plan, exit, h] <;> omega
    · refine ⟨⟨1, i, 2⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        simp [owner, Cube, plan, exit, h] <;> omega
  leaves i c i1 iN h := by
    obtain ⟨h, -⟩ := h
    have := exits (by omega) h i1
    intro r
    unfold exit at r
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with k | k <;> simp [Cube, k] at r this <;> omega
  free i q t c i1 iq qn t0 tT h := by
    intro ⟨o, r⟩
    obtain ⟨h, -⟩ := h
    exact clear (by omega) i1 h t0 iq o r
  held i t d i1 iN t0 _ ud ne back := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
    rcases (show (i % 2 = 0 ∧ (i+1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i+1) % 2 = 0) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases ud with rfl | rfl | rfl | rfl | rfl | rfl
      · wit 2, i, 1
      · wit 3, i+1, 1
      · wit 2, i, 0
      · wit 2, i, 0
      · wit 0, i, 1
      · simp [exit, h] at ne
    · rcases ud with rfl | rfl | rfl | rfl | rfl | rfl
      · wit 1, i, 0
      · simp [exit, h] at ne
      · wit 0, i, 2
      · wit 0, i, 2
      · exact ⟨⟨0, i+1, 0⟩, i+1, by omega, by omega, by own, by own⟩
      · wit 1, i+1, 3
    · rcases ud with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, i+1, 1⟩, i+1, by omega, by omega, by own, by own⟩
      · wit 3, i+1, 1
      · wit 2, i, 1
      · wit 2, i, 1
      · simp [exit, h] at back
      · simp [exit, h] at ne
    · rcases ud with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [exit, h] at back
      · simp [exit, h] at ne
      · wit 1, i, 2
      · wit 1, i, 2
      · exact ⟨⟨1, i+1, 0⟩, i+1, by omega, by omega, by own, by own⟩
      · wit 1, i+1, 3
  stops i t i1 iN t0 tT := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
    rcases (show (i % 2 = 0 ∧ (i+1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i+1) % 2 = 0) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨⟨1, i+1, 0⟩, by own, by own⟩
    · exact ⟨⟨0, i+1, 1⟩, by own, by own⟩
    · exact ⟨⟨1, i+1, 0⟩, by own, by own⟩
    · exact ⟨⟨0, i+1, 1⟩, by own, by own⟩
  stopped i t i1 iN t0 tT := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
    rcases (show (i % 2 = 0 ∧ (i+1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i+1) % 2 = 0) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩
    · wit 3, i+1, 1
    · wit 1, i+1, 3
    · wit 3, i+1, 1
    · wit 1, i+1, 3

/-! ## Every part is in one piece -/

theorem Path.near {S : V → Prop} {a b c : V} (ha : S a) (u : Unit (b - a)) (p : Path S c b) :
    Path S c a := by
  have : b = a + (b - a) := by ext <;> simp <;> omega
  rw [this] at p
  exact .go ha u p

theorem Path.trans {S : V → Prop} {a b c : V} (p : Path S b a) (q : Path S c b) : Path S c a := by
  induction p with
  | stop _ => exact q
  | go h u _ ih => exact .go h u ih

theorem Path.back {S : V → Prop} {a b : V} (p : Path S b a) : Path S a b := by
  induction p with
  | stop h => exact .stop h
  | @go a d h u p ih =>
    have s : S (a + d) := by cases p <;> assumption
    refine ih.trans (.near s ?_ (.stop h))
    have : a - (a + d) = -d := by ext <;> simp <;> omega
    rw [this]; exact u.neg

theorem connected_hub {S : V → Prop} (h : V) (sh : S h) (all : ∀ a, S a → Path S h a) :
    Connected S := ⟨⟨h, sh⟩, fun a b ha hb => (all a ha).trans (all b hb).back⟩

theorem evens {n N i : Int} {c : V} (i1 : 1 ≤ i) (iN : i < n) (h : i % 2 = 0)
    (hc : solid n N i c) :
    (c.u = 2 ∧ c.y = i ∧ c.w = 0) ∨ (c.u = 3 ∧ c.y = i ∧ c.w = 0) ∨ (c.u = 0 ∧ c.y = i ∧ c.w = 1) ∨
    (c.u = 1 ∧ c.y = i ∧ c.w = 1) ∨ (c.u = 2 ∧ c.y = i ∧ c.w = 1) ∨ (c.u = 0 ∧ c.y = i+1 ∧ c.w = 0) ∨
    (c.u = 0 ∧ c.y = i+1 ∧ c.w = 1) ∨ (c.u = 3 ∧ c.y = i+1 ∧ c.w = 0) ∨ (c.u = 3 ∧ c.y = i+1 ∧ c.w = 1) ∨
    (c.u = 0 ∧ c.y = i ∧ c.w = 0 ∧ i = 1) ∨
    (c.u = 1 ∧ c.y = i ∧ c.w = 0 ∧ i = 1) := by
  obtain ⟨o, r⟩ := hc
  obtain ⟨u, y, w⟩ := c
  unfold owner at o
  rw [if_pos r] at o
  obtain ⟨u0, -, y0, -, w0, -⟩ := r
  simp only [] at u0 y0 w0 o ⊢
  split at o <;> have s := plan_small iN o <;> clear o
  · rcases s with ⟨hy, s, k⟩ | ⟨hy, _, _⟩
    · skip
      have ha : w = 0 ∨ w = 1 := by omega
      have hb : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp [hy] at k s ⊢ <;> omega
    · omega
  · rcases s with ⟨hy, s, k⟩ | ⟨hy, _, _⟩
    · omega
    · skip
      have ha : w = 0 ∨ w = 3 := by omega
      have hb : u = 0 ∨ u = 1 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hy]

theorem odds {n N i : Int} {c : V} (i1 : 1 ≤ i) (iN : i < n) (h : i % 2 = 1)
    (hc : solid n N i c) :
    (c.u = 0 ∧ c.y = i ∧ c.w = 2) ∨ (c.u = 0 ∧ c.y = i ∧ c.w = 3) ∨ (c.u = 1 ∧ c.y = i ∧ c.w = 0) ∨
    (c.u = 1 ∧ c.y = i ∧ c.w = 1) ∨ (c.u = 1 ∧ c.y = i ∧ c.w = 2) ∨ (c.u = 0 ∧ c.y = i+1 ∧ c.w = 0) ∨
    (c.u = 1 ∧ c.y = i+1 ∧ c.w = 0) ∨ (c.u = 0 ∧ c.y = i+1 ∧ c.w = 3) ∨ (c.u = 1 ∧ c.y = i+1 ∧ c.w = 3) ∨
    (c.u = 0 ∧ c.y = i ∧ c.w = 0 ∧ i = 1) ∨
    (c.u = 0 ∧ c.y = i ∧ c.w = 1 ∧ i = 1) := by
  obtain ⟨o, r⟩ := hc
  obtain ⟨u, y, w⟩ := c
  unfold owner at o
  rw [if_pos r] at o
  obtain ⟨u0, -, y0, -, w0, -⟩ := r
  simp only [] at u0 y0 w0 o ⊢
  split at o <;> have s := plan_small iN o <;> clear o
  · rcases s with ⟨hy, s, k⟩ | ⟨hy, _, _⟩
    · omega
    · skip
      have ha : u = 0 ∨ u = 3 := by omega
      have hb : w = 0 ∨ w = 1 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hy]
  · rcases s with ⟨hy, s, k⟩ | ⟨hy, _, _⟩
    · skip
      have ha : u = 0 ∨ u = 1 := by omega
      have hb : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp [hy] at k s ⊢ <;> omega
    · omega

theorem small_connected {n N i : Int} (i1 : 1 ≤ i) (iN : i < n) (nN : n < N) (N4 : 4 ≤ N) :
    Connected (solid n N i) := by
  rcases (show (i % 2 = 0 ∧ (i+1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i+1) % 2 = 0) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩
  · have p110 := Path.stop (S := solid n N i) (b := ⟨1, i, 1⟩) (by own)
    have p100 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i, 1⟩ := .near (by own) (by simp [Unit]; try omega) p110
    have p120 : Path (solid n N i) ⟨1, i, 1⟩ ⟨2, i, 1⟩ := .near (by own) (by simp [Unit]; try omega) p110
    have p020 : Path (solid n N i) ⟨1, i, 1⟩ ⟨2, i, 0⟩ := .near (by own) (by simp [Unit]; try omega) p120
    have p030 : Path (solid n N i) ⟨1, i, 1⟩ ⟨3, i, 0⟩ := .near (by own) (by simp [Unit]; try omega) p020
    have p101 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i+1, 1⟩ := .near (by own) (by simp [Unit]; try omega) p100
    have p001 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i+1, 0⟩ := .near (by own) (by simp [Unit]; try omega) p101
    have p031 : Path (solid n N i) ⟨1, i, 1⟩ ⟨3, i+1, 0⟩ := .near (by own) (by simp [Unit]; try omega) p030
    have p131 : Path (solid n N i) ⟨1, i, 1⟩ ⟨3, i+1, 1⟩ := .near (by own) (by simp [Unit]; try omega) p031
    refine connected_hub _ (by own) ?_
    intro c hc
    obtain ⟨u, y, w⟩ := c
    have s := evens i1 iN h hc
    simp only [] at s
    rcases s with s | s | s | s | s | s | s | s | s | s | s
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p020
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p030
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p100
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p110
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p120
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p001
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p101
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p031
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p131
    · obtain ⟨rfl, rfl, rfl, k⟩ := s; exact .near hc (by simp [Unit]) p100
    · obtain ⟨rfl, rfl, rfl, k⟩ := s; exact .near hc (by simp [Unit]) p110
  · have p110 := Path.stop (S := solid n N i) (b := ⟨1, i, 1⟩) (by own)
    have p100 : Path (solid n N i) ⟨1, i, 1⟩ ⟨1, i, 0⟩ := .near (by own) (by simp [Unit]; try omega) p110
    have p120 : Path (solid n N i) ⟨1, i, 1⟩ ⟨1, i, 2⟩ := .near (by own) (by simp [Unit]; try omega) p110
    have p020 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i, 2⟩ := .near (by own) (by simp [Unit]; try omega) p120
    have p030 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i, 3⟩ := .near (by own) (by simp [Unit]; try omega) p020
    have p101 : Path (solid n N i) ⟨1, i, 1⟩ ⟨1, i+1, 0⟩ := .near (by own) (by simp [Unit]; try omega) p100
    have p001 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i+1, 0⟩ := .near (by own) (by simp [Unit]; try omega) p101
    have p031 : Path (solid n N i) ⟨1, i, 1⟩ ⟨0, i+1, 3⟩ := .near (by own) (by simp [Unit]; try omega) p030
    have p131 : Path (solid n N i) ⟨1, i, 1⟩ ⟨1, i+1, 3⟩ := .near (by own) (by simp [Unit]; try omega) p031
    refine connected_hub _ (by own) ?_
    intro c hc
    obtain ⟨u, y, w⟩ := c
    have s := odds i1 iN h hc
    simp only [] at s
    rcases s with s | s | s | s | s | s | s | s | s | s | s
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p020
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p030
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p100
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p110
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p120
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p001
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p101
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p031
    · obtain ⟨rfl, rfl, rfl⟩ := s; exact p131
    · obtain ⟨rfl, rfl, rfl, k⟩ := s; exact .near hc (by simp [Unit]) p100
    · obtain ⟨rfl, rfl, rfl, k⟩ := s; exact .near hc (by simp [Unit]) p110

/-- From every cube of part `n` one can walk inside its layer to the cube two deep both ways. -/
theorem plan_next {n y a b : Int} (n2 : 2 ≤ n) (h : plan n y a b = n) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    (a < 2 → plan n y (a+1) b = n) ∧ (a = 3 → plan n y (a-1) b = n) ∧
    (4 ≤ a → b < 2 → plan n y a (b+1) = n) ∧ (4 ≤ a → 2 ≤ b → plan n y (a-1) b = n) ∧
    (a = 2 → ∀ b', plan n y a b' = n) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k l => ?_, fun k l => ?_, fun k b' => ?_⟩
  all_goals
    unfold plan at h ⊢
    repeat' split at h
    all_goals (repeat' split) <;> omega

theorem body_connected {n N : Int} (n2 : 2 ≤ n) (nN : n < N) (N4 : 4 ≤ N) :
    Connected (solid n N n) := by
  have own' : ∀ u y w, Cube N ⟨u, y, w⟩ →
      ((if y % 2 = 0 then plan n y w u else plan n y u w) = n) → solid n N n ⟨u, y, w⟩ := by
    intro u y w r h
    exact ⟨by unfold owner; rw [if_pos r]; exact h, r⟩
  refine connected_hub ⟨2, 0, 2⟩ (own' _ _ _ (by simp [Cube]; omega) (by simp [plan])) ?_
  have all : ∀ m : Nat, ∀ u y w, solid n N n ⟨u, y, w⟩ → (u-2) + (w-2) + y ≤ m → (2-u) + (w-2) + y ≤ m →
      (u-2) + (2-w) + y ≤ m → (2-u) + (2-w) + y ≤ m → Path (solid n N n) ⟨2, 0, 2⟩ ⟨u, y, w⟩ := by
    intro m
    induction m with
    | zero =>
      intro u y w s h1 h2 h3 h4
      have r := s.2
      simp only [Cube] at r
      have a : u = 2 := by omega
      have b : w = 2 := by omega
      have c : y = 0 := by omega
      subst a b c
      exact .stop s
    | succ m ih =>
      intro u y w s h1 h2 h3 h4
      have r := s.2
      have o := s.1
      unfold owner at o
      rw [if_pos r] at o
      simp only [Cube] at r
      have go : ∀ u' y' w', Unit (⟨u', y', w'⟩ - ⟨u, y, w⟩) → Cube N ⟨u', y', w'⟩ →
          ((if y' % 2 = 0 then plan n y' w' u' else plan n y' u' w') = n) →
          (u'-2) + (w'-2) + y' ≤ m → (2-u') + (w'-2) + y' ≤ m →
          (u'-2) + (2-w') + y' ≤ m → (2-u') + (2-w') + y' ≤ m →
          Path (solid n N n) ⟨2, 0, 2⟩ ⟨u, y, w⟩ := fun u' y' w' d r' o' a b c e =>
        .near s d (ih u' y' w' (own' u' y' w' r' o') a b c e)
      by_cases hub : u = 2 ∧ w = 2
      · obtain ⟨rfl, rfl⟩ := hub
        by_cases y0 : y = 0
        · subst y0; exact .stop s
        · refine go 2 (y-1) 2 (by simp [Unit]; omega) (by simp only [Cube]; omega) ?_
            (by omega) (by omega) (by omega) (by omega)
          simp [plan]
      · by_cases par : y % 2 = 0
        · rw [if_pos par] at o
          obtain ⟨n1, n3, n4, n5, n6⟩ := plan_next n2 o (by omega) (by omega)
          have k : ∀ u' w', plan n y w' u' = n →
            (if y % 2 = 0 then plan n y w' u' else plan n y u' w') = n := by
            intro u' w' h; rw [if_pos par]; exact h
          by_cases c1 : w < 2
          · exact go u y (w+1) (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n1 c1))
              (by omega) (by omega) (by omega) (by omega)
          by_cases c2 : w = 3
          · exact go u y (w-1) (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n3 c2))
              (by omega) (by omega) (by omega) (by omega)
          by_cases c3 : w = 2
          · by_cases c4 : u < 2
            · exact go (u+1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n6 c3 _))
                (by omega) (by omega) (by omega) (by omega)
            · exact go (u-1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n6 c3 _))
                (by omega) (by omega) (by omega) (by omega)
          by_cases c4 : u < 2
          · exact go (u+1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega)
              (k _ _ (n4 (by omega) c4)) (by omega) (by omega) (by omega) (by omega)
          · exact go u y (w-1) (by simp [Unit]; omega) (by simp only [Cube]; omega)
              (k _ _ (n5 (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
        · rw [if_neg par] at o
          obtain ⟨n1, n3, n4, n5, n6⟩ := plan_next n2 o (by omega) (by omega)
          have k : ∀ u' w', plan n y u' w' = n →
            (if y % 2 = 0 then plan n y w' u' else plan n y u' w') = n := by
            intro u' w' h; rw [if_neg par]; exact h
          by_cases c1 : u < 2
          · exact go (u+1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n1 c1))
              (by omega) (by omega) (by omega) (by omega)
          by_cases c2 : u = 3
          · exact go (u-1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n3 c2))
              (by omega) (by omega) (by omega) (by omega)
          by_cases c3 : u = 2
          · by_cases c4 : w < 2
            · exact go u y (w+1) (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n6 c3 _))
                (by omega) (by omega) (by omega) (by omega)
            · exact go u y (w-1) (by simp [Unit]; omega) (by simp only [Cube]; omega) (k _ _ (n6 c3 _))
                (by omega) (by omega) (by omega) (by omega)
          by_cases c4 : w < 2
          · exact go u y (w+1) (by simp [Unit]; omega) (by simp only [Cube]; omega)
              (k _ _ (n4 (by omega) c4)) (by omega) (by omega) (by omega) (by omega)
          · exact go (u-1) y w (by simp [Unit]; omega) (by simp only [Cube]; omega)
              (k _ _ (n5 (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
  intro c hc
  obtain ⟨u, y, w⟩ := c
  have r := hc.2
  simp only [Cube] at r
  refine all (3*N).toNat u y w hc ?_ ?_ ?_ ?_ <;>
    have z := Int.toNat_of_nonneg (show 0 ≤ 3 * N by omega) <;> omega

/-! ## The theorem -/

/-- For every `n ≥ 2` and every side `N ≥ 4` with `N > n`, the filled cube of side `N` is cut into
`n` connected solids that can be taken apart in one way only. The states that can be reached are
exactly the places on one line: the parts `1, ..., i-1` are gone, part `i` is pulled straight out by
0 or 1 steps, and the parts after it have not moved against each other. The next pull takes part
`i` off. -/
theorem filled_cube {n N : Int} (n2 : 2 ≤ n) (nN : n < N) (N4 : 4 ≤ N) :
    (∀ c, Cube N c ↔ ∃ p, 1 ≤ p ∧ p ≤ n ∧ solid n N p c) ∧
    (∀ p q c, solid n N p c → solid n N q c → p = q) ∧
    (∀ p, 1 ≤ p → p ≤ n → Connected (solid n N p)) ∧
    (∀ s, Reach (solid n N) (Cube N) n s →
      ∃ i t, 1 ≤ i ∧ i ≤ n ∧ 0 ≤ t ∧ t ≤ 1 ∧ (i = n → t = 0) ∧ Line exit n i t s) ∧
    (∀ i t, 1 ≤ i → i ≤ n → 0 ≤ t → t ≤ 1 → (i = n → t = 0) →
      ∃ s, Reach (solid n N) (Cube N) n s ∧ Line exit n i t s) := by
  have C := chain n2 nN N4
  refine ⟨?_, fun p q c a b => a.1.symm.trans b.1, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro r
      refine ⟨owner n N c, ?_, ?_, rfl, r⟩
      all_goals
        unfold owner; rw [if_pos r]; unfold plan
        repeat' split
        all_goals omega
    · intro ⟨p, _, _, h⟩; exact h.2
  · intro p p1 pn
    by_cases h : p = n
    · subst h; exact body_connected n2 nN N4
    · exact small_connected p1 (by omega) nN N4
  · intro s r
    obtain ⟨i, t, i1, iN, t0, tT, L⟩ := on_line C (by omega) r
    by_cases h : i = n
    · exact ⟨i, 0, i1, iN, by omega, by omega, fun _ => rfl, L.1, L.2.1, fun k => by omega⟩
    · exact ⟨i, t, i1, iN, t0, tT (by omega), fun k => absurd k h, L⟩
  · intro i t i1 iN t0 t1 tn
    exact reached C i1 iN t0 (fun _ => t1) tn

/-- The same in other words. As long as part `i` is there, no later part is gone, and the later
parts have not moved against each other. -/
theorem forced_order {n N : Int} (n2 : 2 ≤ n) (nN : n < N) (N4 : 4 ≤ N) {s : State}
    (r : Reach (solid n N) (Cube N) n s) {i : Int} (h : s.here i) :
    ∀ p q, i < p → p ≤ n → i < q → q ≤ n → s.here p ∧ s.here q ∧ s.at_ p = s.at_ q := by
  obtain ⟨j, t, _, _, _, _, _, L⟩ := (filled_cube n2 nN N4).2.2.2.1 s r
  have hi := (L.1 i).1 h
  intro p q ip pn iq qn
  exact ⟨(L.1 p).2 ⟨by omega, pn⟩, (L.1 q).2 ⟨by omega, qn⟩,
    (L.2.1 p (by omega) pn).trans (L.2.1 q (by omega) qn).symm⟩

/-- All parts between the first and the last have nine cubes. -/
theorem nine_cubes {n N i : Int} (i2 : 2 ≤ i) (iN : i < n) (nN : n < N) (N4 : 4 ≤ N) :
    ∃ l : List V, l.length = 9 ∧ l.Nodup ∧ ∀ c, solid n N i c ↔ c ∈ l := by
  rcases (show (i % 2 = 0 ∧ (i+1) % 2 = 1) ∨ (i % 2 = 1 ∧ (i+1) % 2 = 0) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩
  · refine ⟨[⟨2, i, 0⟩, ⟨3, i, 0⟩, ⟨0, i, 1⟩, ⟨1, i, 1⟩, ⟨2, i, 1⟩, ⟨0, i+1, 0⟩, ⟨0, i+1, 1⟩, ⟨3, i+1, 0⟩, ⟨3, i+1, 1⟩], rfl, by simp; omega, ?_⟩
    intro c
    constructor
    · intro hc
      have s := evens (by omega) iN h hc
      obtain ⟨u, y, w⟩ := c
      simp at s ⊢
      omega
    · intro m
      simp at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> own
  · refine ⟨[⟨0, i, 2⟩, ⟨0, i, 3⟩, ⟨1, i, 0⟩, ⟨1, i, 1⟩, ⟨1, i, 2⟩, ⟨0, i+1, 0⟩, ⟨1, i+1, 0⟩, ⟨0, i+1, 3⟩, ⟨1, i+1, 3⟩], rfl, by simp; omega, ?_⟩
    intro c
    constructor
    · intro hc
      have s := odds (by omega) iN h hc
      obtain ⟨u, y, w⟩ := c
      simp at s ⊢
      omega
    · intro m
      simp at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> own
end Interlock
