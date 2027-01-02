-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B
namespace OneLever
open Motion
variable {P V I J E : Type}

/-! ### The parts -/

/-- The parts of the box for a puzzle with the positions `P`, the plates `V` and the moves `E`. -/
inductive Part (V P E : Type)
  /-- The plates that the player sees. -/
  | plate (v : V)
  /-- A bar for every position and every move. Pushed in, it holds the plates that rest. -/
  | bar (k : P ⊕ E)
  /-- A grip for every move. Pushed in, it ties the plates that go up to one end of the lever. -/
  | up (e : E)
  /-- A grip for every move. It ties the plates that go down to the other end of the lever. -/
  | down (e : E)
  /-- The two ends of the lever. -/
  | lift
  | drop
  | latch
  | button
  /-- Two sliders. Each has a pocket for every bar that it can enter only if the bar is in. -/
  | first
  | second
  /-- It lets one slider at a time out of its pocket. -/
  | bolt

/-- What the box needs to know about the puzzle. A plate is high or low in each position. -/
structure Sketch (V P E : Type) where
  high : P → V → Bool
  src : E → P
  dst : E → P
  /-- The moves that can't be reversed. -/
  one : E → Prop
  idx : P ⊕ E → Nat
  top : Nat
  idx_lt : ∀ k, idx k < top
  idx_inj : ∀ k k', idx k = idx k' → k = k'

def val (b : Bool) : Int := if b then 1 else 0

theorem val_cases (b : Bool) : b = false ∧ val b = 0 ∨ b = true ∧ val b = 1 := by
  cases b <;> simp [val]

theorem val_inj {a b : Bool} (h : val a = val b) : a = b := by
  revert h; cases a <;> cases b <;> simp [val]

namespace Sketch
variable (G : Sketch V P E)

/-- The bar `k` holds the plate `v`. -/
def Rests : P ⊕ E → V → Prop
  | .inl _, _ => True
  | .inr e, v => G.high (G.src e) v = G.high (G.dst e) v

/-- The height at which the bar `k` holds the plates. -/
def base : P ⊕ E → V → Bool
  | .inl p, v => G.high p v
  | .inr e, v => G.high (G.src e) v

def Rises (e : E) (v : V) : Prop := G.high (G.src e) v = false ∧ G.high (G.dst e) v = true

def Sinks (e : E) (v : V) : Prop := G.high (G.src e) v = true ∧ G.high (G.dst e) v = false

/-- The places that the walls leave to a part. -/
def Home : Part V P E → Int → Int → Prop
  | .bar _, x, z => (x = 0 ∨ x = 1) ∧ z = 0
  | .up _, x, z => (x = 0 ∨ x = 1) ∧ (z = 0 ∨ z = 1)
  | .down _, x, z => (x = 0 ∨ x = 1) ∧ (z = 0 ∨ z = 1)
  | .first, x, z => 0 ≤ x ∧ x ≤ 2 * G.top ∧ (z = 0 ∨ z = 1 ∧ ∃ k, x = 2 * G.idx k)
  | .second, x, z => 0 ≤ x ∧ x ≤ 2 * G.top ∧ (z = 1 ∨ z = 0 ∧ ∃ k, x = 2 * G.idx k)
  | _, x, z => x = 0 ∧ (z = 0 ∨ z = 1)

/-- All contacts. The numbers say how far the first part stands from the second one. -/
inductive Bad : Option (Part V P E) → Option (Part V P E) → Int → Int → Prop
  | home {i x z} : ¬ G.Home i x z → Bad (some i) none x z
  | rest {k v x z} : x = 1 → G.Rests k v → z = - val (!G.base k v) →
      Bad (some (.bar k)) (some (.plate v)) x z
  | rise {e v x z} : x = 1 → G.Rises e v → z ≠ 0 → Bad (some (.up e)) (some (.plate v)) x z
  | sink {e v x z} : x = 1 → G.Sinks e v → z ≠ 0 → Bad (some (.down e)) (some (.plate v)) x z
  | lift {e x z} : x = 1 → z ≠ 0 → Bad (some (.up e)) (some .lift) x z
  | drop {e x z} : x = 1 → z ≠ 0 → Bad (some (.down e)) (some .drop) x z
  | latch {e x z} : x = 1 → G.one e → z ≠ 0 → Bad (some (.up e)) (some .latch) x z
  | button {e x z} : x = 1 → G.one e → z = -1 → Bad (some (.bar (.inr e))) (some .button) x z
  | pairUp {e x z} : x ≠ 0 → Bad (some (.up e)) (some (.bar (.inr e))) x z
  | pairDown {e x z} : x ≠ 0 → Bad (some (.down e)) (some (.bar (.inr e))) x z
  | pocket {k} {x z : Int} : x = 2 * G.idx k → z = 1 → Bad (some .first) (some (.bar k)) x z
  | pocket' {k} {x z : Int} : x = 2 * G.idx k → z = 0 → Bad (some .second) (some (.bar k)) x z
  | bolt {x z} : z = 1 → Bad (some .bolt) (some .first) x z
  | bolt' {x z} : z = -1 → Bad (some .bolt) (some .second) x z

/-! ### Arrangements -/

/-- The arrangement in numbers. -/
structure St (V P E : Type) where
  plate : V → Bool
  on : P ⊕ E → Bool
  up : E → Bool
  down : E → Bool
  lift : Bool
  drop : Bool
  latch : Bool
  button : Bool
  bolt : Bool
  x1 : Int
  z1 : Bool
  x2 : Int
  z2 : Bool

/-- Where every part stands. -/
def St.pos (s : St V P E) : Part V P E → Cell
  | .plate v => ⟨0, 0, val (s.plate v)⟩
  | .bar k => ⟨val (s.on k), 0, 0⟩
  | .up e => ⟨val (s.on (.inr e)), 0, val (s.up e)⟩
  | .down e => ⟨val (s.on (.inr e)), 0, val (s.down e)⟩
  | .lift => ⟨0, 0, val s.lift⟩
  | .drop => ⟨0, 0, val s.drop⟩
  | .latch => ⟨0, 0, val s.latch⟩
  | .button => ⟨0, 0, val s.button⟩
  | .first => ⟨s.x1, 0, val s.z1⟩
  | .second => ⟨s.x2, 0, val s.z2⟩
  | .bolt => ⟨0, 0, val s.bolt⟩

/-- The arrangements in which nothing collides. -/
structure Good (s : St V P E) : Prop where
  r1 : 0 ≤ s.x1 ∧ s.x1 ≤ 2 * G.top
  r2 : 0 ≤ s.x2 ∧ s.x2 ≤ 2 * G.top
  s1 : s.z1 = true → ∃ k, s.x1 = 2 * G.idx k ∧ s.on k = true
  s2 : s.z2 = false → ∃ k, s.x2 = 2 * G.idx k ∧ s.on k = true
  b1 : s.bolt = true → s.z1 = true
  b2 : s.bolt = false → s.z2 = false
  rest : ∀ k v, s.on k = true → G.Rests k v → s.plate v = G.base k v
  rise : ∀ e v, s.on (.inr e) = true → G.Rises e v → s.plate v = s.up e
  sink : ∀ e v, s.on (.inr e) = true → G.Sinks e v → s.plate v = s.down e
  lift : ∀ e, s.on (.inr e) = true → s.up e = s.lift
  drop : ∀ e, s.on (.inr e) = true → s.down e = s.drop
  latch : ∀ e, s.on (.inr e) = true → G.one e → s.up e = s.latch
  button : ∀ e, s.on (.inr e) = true → G.one e → s.button = false

/-- Nothing collides, said with the table. -/
def Legal (a : Part V P E → Cell) : Prop :=
  (∀ i, G.Home i (a i).x (a i).z) ∧
    ∀ i j, ¬ G.Bad (some i) (some j) ((a i).x - (a j).x) ((a i).z - (a j).z)

variable {G}

theorem Good.legal {s : St V P E} (g : G.Good s) : G.Legal s.pos := by
  constructor
  · intro i
    have bit : ∀ b : Bool, val b = 0 ∨ val b = 1 := fun b => by cases b <;> simp [val]
    cases i <;> simp only [Home, St.pos, bit, and_self, true_and, true_or, and_true]
    · refine ⟨g.r1.1, g.r1.2, ?_⟩
      rcases val_cases s.z1 with ⟨e, f⟩ | ⟨e, f⟩
      · exact .inl f
      · obtain ⟨k, hk, _⟩ := g.s1 e
        exact .inr ⟨f, k, hk⟩
    · refine ⟨g.r2.1, g.r2.2, ?_⟩
      rcases val_cases s.z2 with ⟨e, f⟩ | ⟨e, f⟩
      · obtain ⟨k, hk, _⟩ := g.s2 e
        exact .inr ⟨f, k, hk⟩
      · exact .inl f
  · intro i j h
    have one : ∀ b : Bool, val b - 0 = 1 → b = true := by intro b; cases b <;> simp [val]
    generalize ex : (s.pos i).x - (s.pos j).x = x at h
    generalize ez : (s.pos i).z - (s.pos j).z = z at h
    cases h with
    | rest hx r hz =>
      subst hx; subst hz
      simp only [St.pos] at ex ez
      rw [g.rest _ _ (one _ ex) r] at ez
      revert ez
      cases G.base _ _ <;> simp [val]
    | rise hx r hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.rise _ _ (one _ ex) r]; omega)
    | sink hx r hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.sink _ _ (one _ ex) r]; omega)
    | lift hx hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.lift _ (one _ ex)]; omega)
    | drop hx hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.drop _ (one _ ex)]; omega)
    | latch hx o hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.latch _ (one _ ex) o]; omega)
    | button hx o hz =>
      subst hx; subst hz
      simp only [St.pos] at ex ez
      rw [g.button _ (one _ ex) o] at ez
      simp [val] at ez
    | pairUp hx => subst ex; exact hx (by simp only [St.pos]; omega)
    | pairDown hx => subst ex; exact hx (by simp only [St.pos]; omega)
    | @pocket k _ _ hx hz =>
      simp only [St.pos] at ex ez
      have z : s.z1 = true := by
        rcases val_cases s.z1 with ⟨_, b⟩ | ⟨a, _⟩
        · omega
        · exact a
      obtain ⟨k', e, o⟩ := g.s1 z
      rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
      · have := G.idx_inj k k' (by omega)
        subst this; rw [a] at o; cases o
      · omega
    | @pocket' k _ _ hx hz =>
      simp only [St.pos] at ex ez
      have z : s.z2 = false := by
        rcases val_cases s.z2 with ⟨a, _⟩ | ⟨_, b⟩
        · exact a
        · omega
      obtain ⟨k', e, o⟩ := g.s2 z
      rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
      · have := G.idx_inj k k' (by omega)
        subst this; rw [a] at o; cases o
      · omega
    | bolt hz =>
      simp only [St.pos] at ez
      rcases val_cases s.bolt with ⟨a, b⟩ | ⟨a, b⟩
      · rcases val_cases s.z1 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
      · rw [g.b1 a, a] at ez; simp only [val] at ez; omega
    | bolt' hz =>
      simp only [St.pos] at ez
      rcases val_cases s.bolt with ⟨a, b⟩ | ⟨a, b⟩
      · rw [g.b2 a, a] at ez; simp only [val] at ez; omega
      · rcases val_cases s.z2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

theorem bit_of {n : Int} (h : n = 0 ∨ n = 1) : n = val (decide (n = 1)) := by
  rcases h with rfl | rfl <;> simp [val]

theorem exists_state {a : Part V P E → Cell} (flat : ∀ i, (a i).y = 0) (h : G.Legal a) :
    ∃ s : St V P E, a = s.pos ∧ G.Good s := by
  obtain ⟨home, free⟩ := h
  have hb : ∀ e, (a (.up e)).x = (a (.bar (.inr e))).x := fun e =>
    Classical.byContradiction fun n => free _ _ (.pairUp (e := e) (by omega))
  have hd : ∀ e, (a (.down e)).x = (a (.bar (.inr e))).x := fun e =>
    Classical.byContradiction fun n => free _ _ (.pairDown (e := e) (by omega))
  obtain ⟨s, same⟩ : ∃ s : St V P E, a = s.pos := by
    refine ⟨
      { plate := fun v => decide ((a (.plate v)).z = 1)
        on := fun k => decide ((a (.bar k)).x = 1)
        up := fun e => decide ((a (.up e)).z = 1)
        down := fun e => decide ((a (.down e)).z = 1)
        lift := decide ((a .lift).z = 1)
        drop := decide ((a .drop).z = 1)
        latch := decide ((a .latch).z = 1)
        button := decide ((a .button).z = 1)
        bolt := decide ((a .bolt).z = 1)
        x1 := (a .first).x
        z1 := decide ((a .first).z = 1)
        x2 := (a .second).x
        z2 := decide ((a .second).z = 1) }, ?_⟩
    funext i
    have f := flat i
    have h := home i
    have mk : ∀ c d : Cell, c.x = d.x → c.y = d.y → c.z = d.z → c = d := fun c d => by
      intro x y z; ext <;> assumption
    cases i <;> simp only [Home] at h <;> refine mk _ _ ?_ f ?_ <;> simp only [St.pos]
    all_goals
      first
      | exact h.1
      | exact h.2
      | exact bit_of h.1
      | exact bit_of h.2
      | (rw [← hb]; exact bit_of h.1)
      | (rw [← hd]; exact bit_of h.1)
      | rfl
      | (obtain ⟨_, _, h⟩ := h
         exact bit_of (by rcases h with h | h
                          · first | exact .inl h | exact .inr h
                          · first | exact .inr h.1 | exact .inl h.1))
  refine ⟨s, same, ?_⟩
  rw [same] at home free
  have nx : ∀ b : Bool, b = true → val b - 0 = 1 := by intro b h; rw [h]; rfl
  have tie : ∀ b c : Bool, ¬ (val b - val c ≠ 0) → c = b := fun b c h => by
    revert h; cases b <;> cases c <;> simp [val]
  have pocket : ∀ k (x : Int), x = 2 * G.idx k → ¬ (x - val (s.on k) = 2 * G.idx k) →
      s.on k = true := by
    intro k x e n
    rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exact a
  constructor
  · have h := home .first; exact ⟨h.1, h.2.1⟩
  · have h := home .second; exact ⟨h.1, h.2.1⟩
  · intro z
    obtain ⟨_, _, h | ⟨_, k, e⟩⟩ := home .first
    · simp only [St.pos, z] at h; simp [val] at h
    · refine ⟨k, e, pocket k _ e fun n => free .first (.bar k) (.pocket n ?_)⟩
      simp only [St.pos, z]; rfl
  · intro z
    obtain ⟨_, _, h | ⟨_, k, e⟩⟩ := home .second
    · simp only [St.pos, z] at h; simp [val] at h
    · refine ⟨k, e, pocket k _ e fun n => free .second (.bar k) (.pocket' n ?_)⟩
      simp only [St.pos, z]; rfl
  · intro b
    refine Classical.byContradiction fun n => free .bolt .first (.bolt ?_)
    simp only [St.pos, b, eq_false_of_ne_true n]; rfl
  · intro b
    refine Classical.byContradiction fun n => free .bolt .second (.bolt' ?_)
    have n : s.z2 = true := by revert n; cases s.z2 <;> simp
    simp only [St.pos, b, n]; rfl
  · intro k v o r
    refine Classical.byContradiction fun n => free (.bar k) (.plate v) (.rest (nx _ o) r ?_)
    have n : s.plate v = !G.base k v := by
      revert n; cases s.plate v <;> cases G.base k v <;> simp
    simp only [St.pos, n]; omega
  · exact fun e v o r => tie _ _ fun n => free _ _ (.rise (nx _ o) r n)
  · exact fun e v o r => tie _ _ fun n => free _ _ (.sink (nx _ o) r n)
  · exact fun e o => (tie _ _ fun n => free _ _ (.lift (e := e) (nx _ o) n)).symm
  · exact fun e o => (tie _ _ fun n => free _ _ (.drop (e := e) (nx _ o) n)).symm
  · exact fun e o r => (tie _ _ fun n => free _ _ (.latch (e := e) (nx _ o) r n)).symm
  · intro e o r
    refine Classical.byContradiction fun n =>
      free (.bar (.inr e)) .button (.button (nx _ o) r ?_)
    have n : s.button = true := by revert n; cases s.button <;> simp
    simp only [St.pos, n]; rfl

end Sketch
end OneLever
