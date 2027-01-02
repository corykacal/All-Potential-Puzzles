import PlatesOnRods

/-!
# Hidden parts that move when the box is tilted

WORK IN PROGRESS. Proved so far: two limits for every box of solids. Not proved yet: a box for
every puzzle in which two fixed tilts between the pushes move all hidden rods.

In `PlatesOnRods.lean` hidden rods move freely between the visible moves. In the hand something
has to move them. This file asks whether tilts of the whole box can do it.

* `both_out`: take two plates that never share a cube. If each of them can be pushed out while
  everything else stands still, then both can be out at the same time. So no tilts can leave two
  plates free when the puzzle forbids to change both. The player has to say which plate is wanted.
* `constant_weight`: let hidden parts only fall, so that some height drops with every fall. If two
  plates can be pushed out and back in turn more often than this height, then both can be out at
  the same time. Weight alone wears out.
-/

namespace TiltRods

open PlatesOnRods

variable {V P : Type}

/-! ### Tilts and pushes, for any box -/

/-- Any number of steps. -/
inductive Reach {A : Type} (step : A → A → Prop) (a : A) : A → Prop
  | stay : Reach step a a
  | go {b c} : Reach step a b → step b c → Reach step a c

theorem Reach.trans {A : Type} {step : A → A → Prop} {a b c : A} (p : Reach step a b)
    (q : Reach step b c) : Reach step a c := by
  induction q with
  | stay => exact p
  | go _ s ih => exact .go ih s

/-- If every step lowers a number, then the steps come to an end. -/
theorem reach_end {A : Type} {step : A → A → Prop} (Good : A → Prop)
    (keep : ∀ a b, Good a → step a b → Good b) (high : A → Nat)
    (down : ∀ a b, Good a → step a b → high b < high a) :
    ∀ (k : Nat) (a : A), high a ≤ k → Good a → ∃ b, Reach step a b ∧ ∀ c, ¬ step b c
  | 0, a, h, ok => ⟨a, .stay, fun c s => by have := down a c ok s; omega⟩
  | k + 1, a, h, ok => by
    by_cases more : ∃ c, step a c
    · obtain ⟨c, s⟩ := more
      obtain ⟨b, r, stop⟩ := reach_end Good keep high down k c
        (by have := down a c ok s; omega) (keep a c ok s)
      exact ⟨b, (Reach.go .stay s).trans r, stop⟩
    · exact ⟨a, .stay, fun c s => more ⟨c, s⟩⟩

/-- One cube along one axis. -/
def OneCube (d : Place) : Prop := Near (0, 0, 0) d

/-- Part `p` is shifted by `d` and nothing else moves. -/
def Moved (d : Place) (p : P) (a b : P → Place) : Prop :=
  b p = ((a p).1 + d.1, (a p).2.1 + d.2.1, (a p).2.2 + d.2.2) ∧ ∀ q, q ≠ p → b q = a q

/-- The part is not one of the shown parts. Nobody can touch it. -/
def Hidden (B : Box V) (p : B.Part) : Prop := ∀ v, B.shown v ≠ p

/-- One step of a tilt. A hidden part slides by one cube along one of the directions in `D`. -/
def Falls (B : Box V) (D : List Place) (a b : B.Part → Place) : Prop :=
  ∃ p d, Hidden B p ∧ d ∈ D ∧ Moved d p a b ∧ B.Fits b

/-- A tilt. Hidden parts slide along the directions in `D`, in any order, until none can slide
any further. -/
def Tilted (B : Box V) (D : List Place) (a b : B.Part → Place) : Prop :=
  Reach (Falls B D) a b ∧ ∀ c, ¬ Falls B D b c

/-- One step of a steep tilt. A hidden part slides along `d`. It slides along `e` only where it
cannot slide along `d`. -/
def Slips (B : Box V) (d e : Place) (a b : B.Part → Place) : Prop :=
  ∃ p, Hidden B p ∧ B.Fits b ∧
    (Moved d p a b ∨ (∀ c, Moved d p a c → ¬ B.Fits c) ∧ Moved e p a b)

/-- A steep tilt, until no hidden part can slide any further. -/
def Leaned (B : Box V) (d e : Place) (a b : B.Part → Place) : Prop :=
  Reach (Slips B d e) a b ∧ ∀ c, ¬ Slips B d e b c

/-- The hand pushes plate `v` by `k` cubes along `d`. Nothing else moves. -/
def Pushed (B : Box V) (v : V) (d : Place) : Nat → (B.Part → Place) → (B.Part → Place) → Prop
  | 0, a, b => b = a
  | k + 1, a, b => ∃ c, Moved d (B.shown v) a c ∧ B.Fits c ∧ Pushed B v d k c b

theorem moved_slide {d : Place} (one : OneCube d) {p : P} {a b : P → Place} (h : Moved d p a b) :
    Slide p a b := by
  refine ⟨?_, h.2⟩
  rw [h.1]
  rcases one with ⟨h, h2, h3⟩ | ⟨h1, h, h3⟩ | ⟨h1, h2, h⟩ <;> simp only at h
  · exact .inl ⟨by simp only; omega, by simp only at h2 ⊢; omega, by simp only at h3 ⊢; omega⟩
  · exact .inr (.inl ⟨by simp only at h1 ⊢; omega, by simp only; omega, by simp only at h3 ⊢; omega⟩)
  · exact .inr (.inr ⟨by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega, by simp only; omega⟩)

theorem falls_play {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {a₀ a b : B.Part → Place} {k : Nat} (p : B.Play a₀ k a) (r : Reach (Falls B D) a b) :
    B.Play a₀ k b := by
  induction r with
  | stay => exact p
  | go _ s ih =>
    obtain ⟨q, d, hid, hd, move, ok⟩ := s
    exact .hidden ih hid (moved_slide (ones d hd) move) ok

theorem slips_play {B : Box V} {d e : Place} (one : OneCube d) (one' : OneCube e)
    {a₀ a b : B.Part → Place} {k : Nat} (p : B.Play a₀ k a) (r : Reach (Slips B d e) a b) :
    B.Play a₀ k b := by
  induction r with
  | stay => exact p
  | go _ s ih =>
    obtain ⟨q, hid, ok, move⟩ := s
    exact .hidden ih hid (move.elim (moved_slide one) fun m => moved_slide one' m.2) ok

theorem pushed_play {B : Box V} {v : V} {d : Place} (one : OneCube d) {a₀ : B.Part → Place} :
    ∀ {m k : Nat} {a b : B.Part → Place}, B.Play a₀ k a → Pushed B v d m a b →
      B.Play a₀ (k + m) b
  | 0, _, _, _, p, h => by cases h; exact p
  | m + 1, k, _, _, p, ⟨c, move, ok, h⟩ => by
    have := pushed_play one (.visible p (moved_slide one move) ok) h
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact this

theorem pushed_rest {B : Box V} {v : V} {d : Place} :
    ∀ {m : Nat} {a b : B.Part → Place}, Pushed B v d m a b → ∀ q, q ≠ B.shown v → b q = a q
  | 0, _, _, h, q, _ => by cases h; rfl
  | m + 1, _, _, ⟨c, move, _, h⟩, q, ne => (pushed_rest h q ne).trans (move.2 q ne)

theorem pushed_fits {B : Box V} {v : V} {d : Place} :
    ∀ {m : Nat} {a b : B.Part → Place}, B.Fits a → Pushed B v d m a b → B.Fits b
  | 0, _, _, ok, h => by cases h; exact ok
  | m + 1, _, _, _, ⟨c, _, ok, h⟩ => pushed_fits ok h

theorem pushed_place {B : Box V} {v : V} {d : Place} :
    ∀ {m : Nat} {a b : B.Part → Place}, Pushed B v d m a b →
      (b (B.shown v)).1 = (a (B.shown v)).1 + m * d.1 ∧
      (b (B.shown v)).2.1 = (a (B.shown v)).2.1 + m * d.2.1 ∧
      (b (B.shown v)).2.2 = (a (B.shown v)).2.2 + m * d.2.2
  | 0, _, _, h => by cases h; simp
  | m + 1, _, _, ⟨c, move, _, h⟩ => by
    obtain ⟨h1, h2, h3⟩ := pushed_place h
    rw [move.1] at h1 h2 h3
    simp only at h1 h2 h3
    have e : ∀ x : Int, ((m + 1 : Nat) : Int) * x = m * x + x := fun x => by
      rw [Int.ofNat_succ, Int.add_mul, Int.one_mul]
    rw [e, e, e]
    omega

/-! ### Two plates that are free can both be out -/

open Classical in
/-- Part `p` stands as in `a` and all other parts stand as in `b`. -/
noncomputable def mix (a b : P → Place) (p : P) : P → Place := fun r => if r = p then a p else b r

theorem mix_same (a b : P → Place) (p : P) : mix a b p p = a p := if_pos rfl

theorem mix_other (a b : P → Place) {p r : P} (ne : r ≠ p) : mix a b p r = b r := if_neg ne

/-- Solids only meet in pairs. Let `a` be `c` with part `p` moved and let `b` be `c` with part `q`
moved. If both arrangements fit and the two moved parts do not meet, both moves fit together. -/
theorem fits_mix {B : Box V} {a b c : B.Part → Place} {p q : B.Part} (fa : B.Fits a)
    (fb : B.Fits b) (ap : ∀ r, r ≠ p → a r = c r) (bq : ∀ r, r ≠ q → b r = c r)
    (free : ∀ x y z, Covers (B.shape p) (a p) x y z → Covers (B.shape q) (b q) x y z → False) :
    B.Fits (mix a b p) := by
  have here : ∀ s, s ≠ p → ∀ x y z, Covers (B.shape p) (a p) x y z →
      Covers (B.shape s) (b s) x y z → False := by
    intro s ne x y z h h'
    by_cases sq : s = q
    · subst sq
      exact free x y z h h'
    · rw [bq s sq, ← ap s ne] at h'
      exact fa.apart p s (fun e => ne e.symm) x y z h h'
  constructor
  · intro r x y z h
    by_cases e : r = p
    · subst e
      rw [mix_same] at h
      exact fa.inside _ x y z h
    · rw [mix_other a b e] at h
      exact fb.inside _ x y z h
  · intro r s ne x y z h h'
    by_cases e : r = p
    · subst e
      rw [mix_same] at h
      rw [mix_other a b fun e => ne e.symm] at h'
      exact here s (fun e => ne e.symm) x y z h h'
    · rw [mix_other a b e] at h
      by_cases e' : s = p
      · subst e'
        rw [mix_same] at h'
        exact here r e x y z h' h
      · rw [mix_other a b e'] at h'
        exact fb.apart r s ne x y z h h'

/-- The plates `i` and `j` have rooms of their own. In no two plays from `a₀` do they cover the
same cube. -/
def Rooms (B : Box V) (a₀ : B.Part → Place) (i j : V) : Prop :=
  ∀ k a m b, B.Play a₀ k a → B.Play a₀ m b → ∀ x y z,
    Covers (B.shape (B.shown i)) (a (B.shown i)) x y z →
    Covers (B.shape (B.shown j)) (b (B.shown j)) x y z → False

theorem push_beside {B : Box V} {a₀ : B.Part → Place} {i j : V} (ne : B.shown j ≠ B.shown i)
    (rooms : Rooms B a₀ i j) {c a : B.Part → Place} {k : Nat} (pa : B.Play a₀ k a)
    (rest : ∀ r, r ≠ B.shown i → a r = c r) {e : Place} (one : OneCube e) :
    ∀ {m l : Nat} {b b' : B.Part → Place}, B.Play a₀ l b → (∀ r, r ≠ B.shown j → b r = c r) →
      Pushed B j e m b b' →
      Pushed B j e m (mix a b (B.shown i)) (mix a b' (B.shown i))
  | 0, _, _, _, _, _, h => by cases h; rfl
  | m + 1, l, b, b', pb, same, ⟨d, move, ok, h⟩ => by
    have pd : B.Play a₀ (l + 1) d := .visible pb (moved_slide one move) ok
    have same' : ∀ r, r ≠ B.shown j → d r = c r := fun r n => (move.2 r n).trans (same r n)
    refine ⟨mix a d (B.shown i), ⟨?_, fun q n => ?_⟩, ?_, push_beside ne rooms pa rest one pd same' h⟩
    · rw [mix_other _ _ ne, mix_other _ _ ne]
      exact move.1
    · by_cases e' : q = B.shown i
      · subst e'
        rw [mix_same, mix_same]
      · rw [mix_other _ _ e', mix_other _ _ e']
        exact move.2 q n
    · exact fits_mix pa.finish ok rest same' (rooms _ _ _ _ pa pd)

/-- **Two free plates can both be out.** Tilt the box as you like until it stands as in `c`. If
plate `i` can now be pushed out while everything else stands still, and plate `j` can as well,
then after plate `i` is out plate `j` can still be pushed out. -/
theorem both_out {B : Box V} {a₀ c a b : B.Part → Place} {i j : V} (ne : B.shown j ≠ B.shown i)
    (rooms : Rooms B a₀ i j) {d e : Place} (one : OneCube d) (one' : OneCube e) {k m l : Nat}
    (p : B.Play a₀ k c) (out : Pushed B i d m c a) (out' : Pushed B j e l c b) :
    ∃ f, Pushed B j e l a f ∧ B.Play a₀ (k + m + l) f ∧
      f (B.shown i) = a (B.shown i) ∧ f (B.shown j) = b (B.shown j) := by
  have pa := pushed_play one p out
  have h := push_beside ne rooms pa (pushed_rest out) one' p (fun _ _ => rfl) out'
  have start : mix a c (B.shown i) = a := by
    funext r
    by_cases e : r = B.shown i
    · subst e
      exact mix_same _ _ _
    · rw [mix_other _ _ e, pushed_rest out r e]
  rw [start] at h
  exact ⟨_, h, pushed_play one' pa h, mix_same _ _ _, mix_other _ _ ne⟩

/-! ### Weight alone wears out -/

/-- The hand pushes the listed plates in turn, each by one cube. Before, between and after the
pushes hidden parts fall along the directions in `D`, any number of times. -/
def Under (B : Box V) (D : List Place) :
    List (V × Place) → (B.Part → Place) → (B.Part → Place) → Prop
  | [], a, b => Reach (Falls B D) a b
  | (v, d) :: l, a, b => ∃ c e, Reach (Falls B D) a c ∧ Moved d (B.shown v) c e ∧ B.Fits e ∧
      Under B D l e b

/-- The same without any fall. -/
def Still (B : Box V) : List (V × Place) → (B.Part → Place) → (B.Part → Place) → Prop
  | [], a, b => b = a
  | (v, d) :: l, a, b => ∃ c, Moved d (B.shown v) a c ∧ B.Fits c ∧ Still B l c b

/-- A number that drops with every fall and does not change with a push, such as the sum of the
heights of all hidden parts. -/
structure Height (B : Box V) (D : List Place) (high : (B.Part → Place) → Nat) : Prop where
  falls : ∀ a b, Falls B D a b → high b < high a
  pushes : ∀ a b v d, Moved d (B.shown v) a b → high b = high a

/-- The list `l`, `N` times in a row. -/
def rounds : Nat → List (V × Place) → List (V × Place)
  | 0, _ => []
  | N + 1, l => l ++ rounds N l

/-- Plate `v` goes out by `m` cubes along `d` and comes back. -/
def outBack (v : V) (d : Place) (m : Nat) : List (V × Place) :=
  List.replicate m (v, d) ++ List.replicate m (v, (-d.1, -d.2.1, -d.2.2))

theorem under_append {B : Box V} {D : List Place} : ∀ {l l' : List (V × Place)}
    {a b : B.Part → Place}, Under B D (l ++ l') a b → ∃ c, Under B D l a c ∧ Under B D l' c b
  | [], _, a, _, h => ⟨a, .stay, h⟩
  | (_, _) :: _, _, _, _, ⟨c, e, r, move, ok, h⟩ => by
    obtain ⟨f, h1, h2⟩ := under_append h
    exact ⟨f, ⟨c, e, r, move, ok, h1⟩, h2⟩

theorem still_append {B : Box V} : ∀ {l l' : List (V × Place)} {a b : B.Part → Place},
    Still B (l ++ l') a b → ∃ c, Still B l a c ∧ Still B l' c b
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | (_, _) :: _, _, _, _, ⟨c, move, ok, h⟩ => by
    obtain ⟨f, h1, h2⟩ := still_append h
    exact ⟨f, ⟨c, move, ok, h1⟩, h2⟩

theorem still_pushed {B : Box V} {v : V} {d : Place} : ∀ {m : Nat} {a b : B.Part → Place},
    Still B (List.replicate m (v, d)) a b → Pushed B v d m a b
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨c, move, ok, h⟩ => ⟨c, move, ok, still_pushed h⟩

theorem reach_high {B : Box V} {D : List Place} {high : (B.Part → Place) → Nat}
    (H : Height B D high) {a b : B.Part → Place} (r : Reach (Falls B D) a b) :
    b = a ∨ high b < high a := by
  induction r with
  | stay => exact .inl rfl
  | go _ s ih =>
    have := H.falls _ _ s
    rcases ih with e | h
    · subst e
      exact .inr this
    · exact .inr (by omega)

theorem under_high {B : Box V} {D : List Place} {high : (B.Part → Place) → Nat}
    (H : Height B D high) : ∀ {l : List (V × Place)} {a b : B.Part → Place},
    Under B D l a b → Still B l a b ∨ high b < high a
  | [], _, _, h => reach_high H h
  | (_, _) :: _, a, b, ⟨_, e, r, move, ok, h⟩ => by
    have same := H.pushes _ _ _ _ move
    rcases reach_high H r with e' | low
    · subst e'
      rcases under_high H h with still | low
      · exact .inl ⟨e, move, ok, still⟩
      · exact .inr (by omega)
    · have : high b ≤ high e := by
        rcases under_high H h with still | low
        · have : ∀ {l : List (V × Place)} {a b : B.Part → Place}, Still B l a b →
              high b = high a := by
            intro l
            induction l with
            | nil => intro a b h; cases h; rfl
            | cons x l ih =>
              intro a b h
              obtain ⟨c, move, _, h⟩ := h
              rw [ih h, H.pushes _ _ _ _ move]
          exact Nat.le_of_eq (this still)
        · omega
      exact .inr (by omega)

/-- Falls do not move the shown plates. -/
theorem reach_plates {B : Box V} {D : List Place} {a b : B.Part → Place}
    (r : Reach (Falls B D) a b) (v : V) : b (B.shown v) = a (B.shown v) := by
  induction r with
  | stay => rfl
  | go _ s ih =>
    obtain ⟨p, d, hid, _, move, _⟩ := s
    exact (move.2 _ (hid v)).trans ih

theorem under_plates {B : Box V} {D : List Place} {v : V} {d : Place} :
    ∀ {m : Nat} {a b : B.Part → Place}, Under B D (List.replicate m (v, d)) a b →
      ((b (B.shown v)).1 = (a (B.shown v)).1 + m * d.1 ∧
        (b (B.shown v)).2.1 = (a (B.shown v)).2.1 + m * d.2.1 ∧
        (b (B.shown v)).2.2 = (a (B.shown v)).2.2 + m * d.2.2) ∧
      ∀ u, B.shown u ≠ B.shown v → b (B.shown u) = a (B.shown u)
  | 0, _, _, h => by
    refine ⟨?_, fun u _ => reach_plates h u⟩
    rw [reach_plates h v]
    simp
  | m + 1, _, _, ⟨_, _, r, move, _, h⟩ => by
    obtain ⟨⟨h1, h2, h3⟩, rest⟩ := under_plates h
    refine ⟨?_, fun u ne => (rest u ne).trans ((move.2 _ ne).trans (reach_plates r u))⟩
    rw [move.1, reach_plates r v] at h1 h2 h3
    simp only at h1 h2 h3
    have e : ∀ x : Int, ((m + 1 : Nat) : Int) * x = m * x + x := fun x => by
      rw [Int.ofNat_succ, Int.add_mul, Int.one_mul]
    rw [e, e, e]
    omega

/-- Out and back leaves all plates where they were. -/
theorem outBack_plates {B : Box V} {D : List Place} {v : V} {d : Place} {m : Nat}
    {a b : B.Part → Place} (h : Under B D (outBack v d m) a b) (u : V) :
    b (B.shown u) = a (B.shown u) := by
  obtain ⟨c, h1, h2⟩ := under_append h
  obtain ⟨⟨p1, p2, p3⟩, rest⟩ := under_plates h1
  obtain ⟨⟨q1, q2, q3⟩, rest'⟩ := under_plates h2
  by_cases e : B.shown u = B.shown v
  · rw [e]
    simp only [Int.mul_neg] at q1 q2 q3
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · exact (rest' u e).trans (rest u e)

theorem under_play {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {a₀ : B.Part → Place} : ∀ {l : List (V × Place)}, (∀ x, x ∈ l → OneCube x.2) →
    ∀ {k : Nat} {a b : B.Part → Place}, B.Play a₀ k a → Under B D l a b → ∃ m, B.Play a₀ m b
  | [], _, k, _, _, p, h => ⟨k, falls_play ones p h⟩
  | x :: _, one, _, _, _, p, ⟨_, _, r, move, ok, h⟩ =>
    under_play ones (fun y hy => one y (List.mem_cons_of_mem _ hy))
      (.visible (falls_play ones p r) (moved_slide (one x (List.mem_cons_self _ _)) move) ok) h

/-- If a round leaves the plates where they were and is played more often than the height, then
one round goes without any fall. -/
theorem quiet_round {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {high : (B.Part → Place) → Nat} (H : Height B D high) {a₀ : B.Part → Place}
    {l : List (V × Place)} (one : ∀ x, x ∈ l → OneCube x.2)
    (back : ∀ a b, Under B D l a b → ∀ u, b (B.shown u) = a (B.shown u)) :
    ∀ (N : Nat) {k : Nat} {a b : B.Part → Place}, B.Play a₀ k a → high a < N →
      Under B D (rounds N l) a b →
      ∃ m c d, B.Play a₀ m c ∧ (∀ u, c (B.shown u) = a (B.shown u)) ∧ Still B l c d
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, k, a, b, p, h, u => by
    obtain ⟨c, h1, h2⟩ := under_append u
    rcases under_high H h1 with still | low
    · exact ⟨k, a, c, p, fun _ => rfl, still⟩
    · obtain ⟨m, pc⟩ := under_play ones one p h1
      obtain ⟨m', c', d, p', same, still⟩ := quiet_round ones H one back N pc (by omega) h2
      exact ⟨m', c', d, p', fun u => (same u).trans (back _ _ h1 u), still⟩

theorem oneCube_neg {d : Place} (h : OneCube d) : OneCube (-d.1, -d.2.1, -d.2.2) := by
  rcases h with ⟨h, h2, h3⟩ | ⟨h1, h, h3⟩ | ⟨h1, h2, h⟩ <;> simp only at h
  · exact .inl ⟨by simp only; omega, by simp only at h2 ⊢; omega, by simp only at h3 ⊢; omega⟩
  · exact .inr (.inl ⟨by simp only at h1 ⊢; omega, by simp only; omega, by simp only at h3 ⊢; omega⟩)
  · exact .inr (.inr ⟨by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega, by simp only; omega⟩)

theorem outBack_one {v : V} {d : Place} (one : OneCube d) {m : Nat} :
    ∀ x, x ∈ outBack v d m → OneCube x.2 := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]
    exact one
  · rw [List.eq_of_mem_replicate h]
    exact oneCube_neg one

/-- **Weight alone wears out.** Hidden parts only fall, and every fall lowers the number `high`.
The player pushes plate `i` out and back and then plate `j` out and back, again and again. If that
works more often than `high` says, then from the same position of the plates both of them can be
out at the same time. -/
theorem constant_weight {B : Box V} {D : List Place} (ones : ∀ d, d ∈ D → OneCube d)
    {high : (B.Part → Place) → Nat} (H : Height B D high) {a₀ a b : B.Part → Place} {k : Nat}
    (p : B.Play a₀ k a) {i j : V} (ne : B.shown j ≠ B.shown i) (rooms : Rooms B a₀ i j)
    {d e : Place} (one : OneCube d) (one' : OneCube e) {m l N : Nat} (often : high a < N)
    (u : Under B D (rounds N (outBack i d m ++ outBack j e l)) a b) :
    ∃ n c f g, B.Play a₀ n c ∧ (∀ v, c (B.shown v) = a (B.shown v)) ∧ Pushed B i d m c f ∧
      Pushed B j e l f g := by
  obtain ⟨n, c, z, pc, same, still⟩ := quiet_round ones H (a₀ := a₀)
    (l := outBack i d m ++ outBack j e l)
    (fun x h => (List.mem_append.mp h).elim (outBack_one one x) (outBack_one one' x))
    (fun a b h u => by
      obtain ⟨c, h1, h2⟩ := under_append h
      exact (outBack_plates h2 u).trans (outBack_plates h1 u)) N p often u
  obtain ⟨c', s1, s2⟩ := still_append still
  obtain ⟨f, t1, t2⟩ := still_append s1
  obtain ⟨g, t3, -⟩ := still_append s2
  have p1 := still_pushed t1
  have p2 := still_pushed t2
  have p3 := still_pushed t3
  have home : c' = c := by
    funext q
    by_cases e : q = B.shown i
    · subst e
      obtain ⟨h1, h2, h3⟩ := pushed_place p1
      obtain ⟨k1, k2, k3⟩ := pushed_place p2
      simp only [Int.mul_neg] at k1 k2 k3
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · exact (pushed_rest p2 q e).trans (pushed_rest p1 q e)
  rw [home] at p3
  obtain ⟨g', h, -⟩ := both_out ne rooms one one' pc p1 p3
  exact ⟨n, c, f, g', pc, same, p1, h⟩

end TiltRods

#print axioms TiltRods.both_out
#print axioms TiltRods.constant_weight
