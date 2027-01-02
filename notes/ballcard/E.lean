-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import BallCard
namespace BallCard
open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece)
open FallingLatch (place_eq px py pz push_back)
--BEGIN
/-! ### The falling box plays exactly its table -/

/-- The ball lies still in the lanes, the lift is in its room and the card is in its slot. -/
def Ready (N : Int) (T : Int → Int → Prop) (a : Part → Place) : Prop :=
  ∃ p h, a = stand p h ∧ 0 ≤ h ∧ h ≤ 2 ∧ Spot N T h p ∧ Rest N T a

/-- Position `i` of the puzzle: the ball lies on the raised lift in upper lane `i`. -/
def start (i : Int) : Part → Place := stand ⟨3 * i, 2 * i, 2⟩ 2

theorem lane_start (i : Int) : lane (start i) = i := by
  show (if (2 : Int) ≤ 0 then 2 * i / 2 else 3 * i / 3) = i
  rw [if_neg (by decide)]
  omega

/-- **Every turn keeps the lane number, or the ball falls through the hole of one move of the table.** -/
theorem turn_sound {N : Int} {T : Int → Int → Prop} {a c : Part → Place} (ha : Ready N T a)
    (t : Turn N T a c) : Ready N T c ∧
      ((Through a c ∧ T (lane a) (lane c)) ∨ (¬ Through a c ∧ lane c = lane a)) := by
  obtain ⟨p, h, rfl, h0, h2, s, r⟩ := ha
  obtain ⟨p', h', z, rfl, a, b, st, _, l, all, r'⟩ := turn_data h0 h2 s t
  have s' := all z (Int.le_refl _) l
  refine ⟨⟨_, h', rfl, a, b, s', (rest_iff a b s').2 r'⟩, ?_⟩
  rcases turn_reads s ((rest_iff h0 h2 s).1 r) st l all r' with ⟨c, m⟩ | ⟨c, e⟩
  · refine .inl ⟨c, ?_⟩
    have e1 : lane (stand p h) = p.x / 3 := if_neg (show ¬ p.z ≤ 0 by have := c.1; omega)
    have e2 : lane (stand ⟨p'.x, p'.y, z⟩ h') = p'.y / 2 :=
      if_pos (show z ≤ 0 by have := c.2.1; omega)
    rw [e1, e2]
    exact m
  · exact .inr ⟨c, e⟩

/-- Turns without a fall through a table hole lead from `a` to `b` and back. -/
def Joined (N : Int) (T : Int → Int → Prop) (a b : Part → Place) : Prop :=
  Falls N T a 0 b ∧ Falls N T b 0 a

theorem Joined.refl {N : Int} {T : Int → Int → Prop} (a : Part → Place) : Joined N T a a :=
  ⟨.start, .start⟩

theorem Joined.trans {N : Int} {T : Int → Int → Prop} {a b c : Part → Place} (f : Joined N T a b)
    (g : Joined N T b c) : Joined N T a c := ⟨f.1.after g.1, g.2.after f.2⟩

/-- Arrangements at rest in a row, each one push from the next, are joined. -/
theorem joined_along {N : Int} {T : Int → Int → Prop} (g : Int → Place) (e : Int → Int) {lo hi : Int}
    (ok : ∀ m, lo ≤ m → m ≤ hi → (0 ≤ e m ∧ e m ≤ 2) ∧ Spot N T (e m) (g m) ∧
      ¬ Spot N T (e m) ⟨(g m).x, (g m).y, (g m).z - 1⟩)
    (st : ∀ m n, (n = m + 1 ∨ n = m - 1) → Step (g m) (e m) (g n) (e n) ∧
      ((g n).z ≠ (g m).z → e n ≠ e m))
    (no : ∀ m n, (n = m + 1 ∨ n = m - 1) → ¬ (1 ≤ (g m).z ∧ (g n).z = 0 ∧ (g n).x % 3 = 1))
    {m n : Int} (hm : lo ≤ m) (hm' : m ≤ hi) (hn : lo ≤ n) (hn' : n ≤ hi) :
    Joined N T (stand (g m) (e m)) (stand (g n) (e n)) := by
  have step : ∀ m n, lo ≤ m → m ≤ hi → lo ≤ n → n ≤ hi → (n = m + 1 ∨ n = m - 1) →
      Turn N T (stand (g m) (e m)) (stand (g n) (e n)) ∧
        ¬ Through (stand (g m) (e m)) (stand (g n) (e n)) := fun m n a b c d f =>
    ⟨turn_still (ok m a b).1.1 (ok m a b).1.2 (ok m a b).2.1 (ok n c d).1.1 (ok n c d).1.2
      (ok n c d).2.1 (st m n f).1 (st m n f).2 (ok n c d).2.2, no m n f⟩
  exact ⟨along (fun m => stand (g m) (e m)) step hm hm' hn hn',
    along (fun m => stand (g m) (e m)) step hn hn' hm hm'⟩

/-- The lift goes up and down alone while the ball is not above or beside a post. -/
theorem lift_alone {N : Int} {T : Int → Int → Prop} {p : Place} {h h' : Int} (n : 2 * p.x ≠ 3 * p.y)
    (s : Spot N T h p) (r : ¬ Spot N T h ⟨p.x, p.y, p.z - 1⟩) (h0 : 0 ≤ h) (h2 : h ≤ 2)
    (h0' : 0 ≤ h') (h2' : h' ≤ 2) : Joined N T (stand p h) (stand p h') :=
  joined_along (fun _ => p) (fun m => m) (lo := 0) (hi := 2)
    (fun m a b => ⟨⟨a, b⟩, ⟨s.1, s.2.1, fun e => absurd e n⟩,
      fun t => r ⟨t.1, t.2.1, fun e => absurd e n⟩⟩)
    (fun m n c => ⟨⟨0, 0, n - m, by omega, .inl rfl, .inr ⟨rfl, rfl, by omega⟩⟩,
      fun e => absurd rfl e⟩)
    (fun m n _ c => by have := c.1; have := c.2.1; omega) h0 h2 h0' h2'

/-- The ball runs along a lower lane while the lift is down. -/
theorem run_low {N : Int} {T : Int → Int → Prop} {j x x' : Int} (hj : 0 ≤ j) (hj' : j < N)
    (hx : 0 ≤ x) (hx' : x ≤ 3 * N - 2) (hy : 0 ≤ x') (hy' : x' ≤ 3 * N - 2) :
    Joined N T (stand ⟨x, 2 * j, 0⟩ 0) (stand ⟨x', 2 * j, 0⟩ 0) :=
  joined_along (fun m => ⟨m, 2 * j, 0⟩) (fun _ => 0) (lo := 0) (hi := 3 * N - 2)
    (fun m a b => ⟨by decide, spot_zero.2 ⟨by omega, by omega, fun _ => Int.le_refl _⟩, spot_low⟩)
    (fun m n c => ⟨⟨n - m, 0, 0, by omega,
      .inr (place_eq (by show n = m + (n - m); omega) (by show 2 * j = 2 * j + 0; omega) rfl),
      .inl rfl⟩, fun e => absurd rfl e⟩)
    (fun m n _ c => absurd c.1 (by decide)) hx hx' hy hy'

/-- The ball runs along an upper lane while the lift is up. -/
theorem run_high {N : Int} {T : Int → Int → Prop} {i y y' : Int} (hi : 0 ≤ i) (hi' : i < N)
    (hx : 0 ≤ y) (hx' : y ≤ 2 * N - 2) (hy : 0 ≤ y') (hy' : y' ≤ 2 * N - 2) :
    Joined N T (stand ⟨3 * i, y, 2⟩ 2) (stand ⟨3 * i, y', 2⟩ 2) :=
  joined_along (fun m => ⟨3 * i, m, 2⟩) (fun _ => 2) (lo := 0) (hi := 2 * N - 2)
    (fun m a b => ⟨by decide, spot_two.2 ⟨by omega, by omega, fun _ => Int.le_refl _⟩, fun t => by
      rcases (spot_one.1 t).2 with c | c
      · have := c.1; omega
      · exact absurd c.2 (by decide)⟩)
    (fun m n c => ⟨⟨0, n - m, 0, by omega,
      .inr (place_eq (by show 3 * i = 3 * i + 0; omega) (by show n = m + (n - m); omega) rfl),
      .inl rfl⟩, fun e => absurd rfl e⟩)
    (fun m n _ c => absurd c.2.1 (by decide)) hx hx' hy hy'

/-- The lift carries the ball up its shaft and down again. -/
theorem run_shaft {N : Int} {T : Int → Int → Prop} {i h h' : Int} (hi : 0 ≤ i) (hi' : i < N)
    (h0 : 0 ≤ h) (h2 : h ≤ 2) (h0' : 0 ≤ h') (h2' : h' ≤ 2) :
    Joined N T (stand ⟨3 * i, 2 * i, h⟩ h) (stand ⟨3 * i, 2 * i, h'⟩ h') :=
  joined_along (fun m => ⟨3 * i, 2 * i, m⟩) (fun m => m) (lo := 0) (hi := 2)
    (fun m a b => by
      have below : ¬ Spot N T m ⟨3 * i, 2 * i, m - 1⟩ := fun t => by
        have t : m ≤ m - 1 := t.2.2 (by show 2 * (3 * i) = 3 * (2 * i); omega)
        omega
      refine ⟨⟨a, b⟩, ?_, below⟩
      have c : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases c with rfl | rfl | rfl
      · exact spot_zero.2 ⟨by omega, by omega, fun _ => Int.le_refl _⟩
      · exact spot_one.2 ⟨by omega, .inr ⟨by omega, Int.le_refl _⟩⟩
      · exact spot_two.2 ⟨by omega, by omega, fun _ => Int.le_refl _⟩)
    (fun m n c => ⟨⟨0, 0, n - m, by omega,
      .inr (place_eq (by show 3 * i = 3 * i + 0; omega) (by show 2 * i = 2 * i + 0; omega)
        (by show n = m + (n - m); omega)), .inr ⟨rfl, rfl, by omega⟩⟩, fun e => e⟩)
    (fun m n _ c => by have c : 3 * i % 3 = 1 := c.2.2; omega) h0 h2 h0' h2'
--END
end BallCard
