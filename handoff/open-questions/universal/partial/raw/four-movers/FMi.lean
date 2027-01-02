-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMh
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ### Plays, walks and the price -/

section Price
variable {K : Complex} {d : Design R}

/-- A play is a list of poses after the first one. Each leads straight to the next. -/
def Play (K : Complex) (d : Design R) : Pose R → List (Pose R) → Prop
  | p, [] => Passes K d p
  | p, q :: ps => Straight K d p q ∧ Play K d q ps

/-- The last entry of a list with a first entry in front. -/
def final {A : Type} : A → List A → A
  | a, [] => a
  | _, b :: l => final b l

/-- The travel of a play, measured on its reading. -/
noncomputable def travel (K : Complex) (d : Design R) : Pose R → List (Pose R) → R
  | _, [] => 0
  | p, q :: ps => away (reading K d p) (reading K d q) + travel K d q ps

/-- The face `f` is a corner of the smallest simplex that contains the point `q`. -/
def At (q : Pt R) (f : Face) : Prop :=
  (0 < q.m.x ∧ f = q.a) ∨ (0 < q.m.y ∧ f = q.b) ∨ (0 < q.m.z ∧ f = q.c)

/-- A list of faces follows a play if at every pose its entry is a corner of the smallest simplex
that contains the reading. -/
def Follow (K : Complex) (d : Design R) : Pose R → List (Pose R) → Face → List Face → Prop
  | p, [], f, [] => At (reading K d p) f
  | p, q :: ps, f, g :: fs => At (reading K d p) f ∧ Follow K d q ps g fs
  | _, _, _, _ => False

/-- Two faces are equal or joined by an edge of the subdivision. -/
def Near (f g : Face) : Prop := f ⊆ g ∨ g ⊆ f

theorem Near.symm {f g : Face} (h : Near f g) : Near g f := Or.symm h
theorem Near.refl (f : Face) : Near f f := .inl (List.Subset.refl f)

/-- A walk along edges. It may stand still. -/
def Walk (K : Complex) : Face → List Face → Prop
  | f, [] => f ∈ K.faces
  | f, g :: fs => f ∈ K.faces ∧ Near f g ∧ Walk K g fs

open Classical in
/-- The number of edges that a walk uses. -/
noncomputable def edges : Face → List Face → Nat
  | _, [] => 0
  | f, g :: fs => (if f = g then 0 else 1) + edges g fs

/-- Two walks are in one class if one is changed into the other by these steps and their
reverses: leave out a repeated entry, or replace two sides of a triangle by the third. The
triangle may be flat, so going back at once over an edge can be left out as well. -/
inductive Alike : List Face → List Face → Prop
  | refl (l) : Alike l l
  | symm {l m} : Alike l m → Alike m l
  | trans {l m n} : Alike l m → Alike m n → Alike l n
  | idle (l f r) : Alike (l ++ f :: f :: r) (l ++ f :: r)
  | cut (l f g h r) : Near f g → Near g h → Near f h → Alike (l ++ f :: g :: h :: r) (l ++ f :: h :: r)

theorem Alike.cons {l m : List Face} (x : Face) (h : Alike l m) : Alike (x :: l) (x :: m) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | idle l f r => exact .idle (x :: l) f r
  | cut l f g h r a b c => exact .cut (x :: l) f g h r a b c

theorem Alike.append {l m : List Face} (r : List Face) (h : Alike l m) : Alike (l ++ r) (m ++ r) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | idle l f s =>
    have := Alike.idle l f (s ++ r)
    rwa [show l ++ f :: f :: (s ++ r) = l ++ f :: f :: s ++ r by simp,
      show l ++ f :: (s ++ r) = l ++ f :: s ++ r by simp] at this
  | cut l f g h s a b c =>
    have := Alike.cut l f g h (s ++ r) a b c
    rwa [show l ++ f :: g :: h :: (s ++ r) = l ++ f :: g :: h :: s ++ r by simp,
      show l ++ f :: h :: (s ++ r) = l ++ f :: h :: s ++ r by simp] at this

/-- All corners of two points in one simplex are pairwise near. -/
theorem close_near {q q' : Pt R} {a b c : Face} (h : Close K q q' a b c) {f g : Face}
    (hf : At q f ∨ At q' f) (hg : At q g ∨ At q' g) : Near f g := by
  obtain ⟨a1, a2, b1, b2, c1, c2, n1, n2, n3⟩ := h
  have norm : ∀ {f}, At q f ∨ At q' f → ((0 < q.m.x ∨ 0 < q'.m.x) ∧ f = a) ∨
      ((0 < q.m.y ∨ 0 < q'.m.y) ∧ f = b) ∨ ((0 < q.m.z ∨ 0 < q'.m.z) ∧ f = c) := by
    rintro f ((⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩) | (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩))
    · exact .inl ⟨.inl h, e.trans (a1 h)⟩
    · exact .inr (.inl ⟨.inl h, e.trans (b1 h)⟩)
    · exact .inr (.inr ⟨.inl h, e.trans (c1 h)⟩)
    · exact .inl ⟨.inr h, e.trans (a2 h)⟩
    · exact .inr (.inl ⟨.inr h, e.trans (b2 h)⟩)
    · exact .inr (.inr ⟨.inr h, e.trans (c2 h)⟩)
  rcases norm hf with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases norm hg with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact .refl _
  · exact .inl (n1 x y)
  · exact .inl (n2 x y)
  · exact .inr (n1 y x)
  · exact .refl _
  · exact .inl (n3 x y)
  · exact .inr (n2 y x)
  · exact .inr (n3 y x)
  · exact .refl _

theorem at_face {q : Pt R} (h : InComplex K q) {f : Face} (a : At q f) : f ∈ K.faces := by
  rcases a with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (h.2.1.1 x).1
  · exact (h.2.1.2.1 x).1
  · exact (h.2.1.2.2 x).1

theorem play_first (h : ∀ p q, Straight K d p q → Passes K d p) {p : Pose R} {ps : List (Pose R)}
    (g : Play K d p ps) : Passes K d p := by
  cases ps with
  | nil => exact g
  | cons q ps => exact h p q g.1

theorem straight_first {p q : Pose R} (h : Straight K d p q) : Passes K d p :=
  line_zero p q ▸ h 0 (le_refl _) (le_of_lt one_pos)

theorem follow_head {p : Pose R} {ps f fs} (h : Follow K d p ps f fs) : At (reading K d p) f := by
  cases ps <;> cases fs
  · exact h
  · exact h.elim
  · exact h.elim
  · exact h.1

/-- Whatever follows a play is a walk. -/
theorem follow_walk (F : Fits K d) : ∀ (ps : List (Pose R)) {p f fs}, Play K d p ps →
    Follow K d p ps f fs → Walk K f fs
  | [], p, f, [], h, g => at_face (reading_spec F h).1 g
  | [], _, _, _ :: _, _, g => g.elim
  | _ :: _, _, _, [], _, g => g.elim
  | q :: ps, p, f, g :: fs, ⟨h, hs⟩, ⟨a, b⟩ => by
    have hp := reading_spec F (straight_first h)
    have hq := reading_spec F (play_first (fun _ _ => straight_first) hs)
    obtain ⟨_, _, _, c⟩ := step_close F h hp hq
    exact ⟨at_face hp.1 a, close_near c (.inl a) (.inr (follow_head b)), follow_walk F ps hs b⟩

/-- **All walks that follow one play are in one class.** The class of a play is the class of any
walk that follows it. -/
theorem follow_alike (F : Fits K d) : ∀ (ps : List (Pose R)) {p f fs g gs}, Play K d p ps →
    Follow K d p ps f fs → Follow K d p ps g gs → Alike (g :: f :: fs) (g :: gs ++ [final f fs])
  | [], p, f, [], g, [], _, _, _ => .refl _
  | [], _, _, _ :: _, _, _, _, h, _ => h.elim
  | [], _, _, [], _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, _, h, _ => h.elim
  | _ :: _, _, _, _ :: _, _, [], _, _, h => h.elim
  | q :: ps, p, f, f' :: fs, g, g' :: gs, ⟨h, hs⟩, ⟨a, a'⟩, ⟨b, b'⟩ => by
    obtain ⟨_, _, _, c⟩ := step_close F h (reading_spec F (straight_first h))
      (reading_spec F (play_first (fun _ _ => straight_first) hs))
    have ha := follow_head a'
    have hb := follow_head b'
    have n {u v} := close_near c (f := u) (g := v)
    have e1 : Alike (g :: f :: f' :: fs) (g :: f' :: fs) :=
      .cut [] g f f' fs (n (.inl b) (.inl a)) (n (.inl a) (.inr ha)) (n (.inl b) (.inr ha))
    have e2 : Alike (g :: g' :: f' :: fs) (g :: f' :: fs) :=
      .cut [] g g' f' fs (n (.inl b) (.inr hb)) (n (.inr hb) (.inr ha)) (n (.inl b) (.inr ha))
    exact e1.trans (e2.symm.trans ((follow_alike F ps hs a' b').cons g))

theorem final_mem {A : Type} (a : A) : ∀ l : List A, ∃ l', a :: l = l' ++ [final a l]
  | [] => ⟨[], rfl⟩
  | b :: l => by
    obtain ⟨l', e⟩ := final_mem b l
    exact ⟨a :: l', congrArg (a :: ·) e⟩

/-- Two walks that follow the same play and have the same ends are in one class. -/
theorem follow_class (F : Fits K d) {ps : List (Pose R)} {p f fs gs} (hp : Play K d p ps)
    (h : Follow K d p ps f fs) (g : Follow K d p ps f gs) (e : final f fs = final f gs) :
    Alike (f :: fs) (f :: gs) := by
  have a := follow_alike F ps hp h g
  have b : Alike (f :: f :: fs) (f :: fs) := .idle [] f fs
  obtain ⟨l, hl⟩ := final_mem f gs
  rw [e] at a
  have c : Alike (f :: gs ++ [final f gs]) (f :: gs) := by
    have := Alike.idle l (final f gs) []
    rw [← hl] at this
    rwa [show f :: gs ++ [final f gs] = l ++ final f gs :: final f gs :: [] by rw [hl]; simp]
  exact b.symm.trans (a.trans c)

theorem dist_spec (s t : R) : s - t ≤ dist s t ∧ t - s ≤ dist s t := ⟨(max2_spec _ _).1, (max2_spec _ _).2.1⟩

theorem change_ge {f g : Face} {s t : R} (h0 : 0 ≤ s) (h1 : 0 ≤ t) :
    s - t ≤ change f g s t ∧ t - s ≤ change f g s t := by
  unfold change
  split
  · exact dist_spec s t
  · exact ⟨by lin, by lin⟩

/-- The cost inequality for one step. `x, y, z` are the masses before and `x', y', z'` the masses
after the step. -/
theorem step_cost {x y z x' y' z' u v w a b c a' b' c' m : R}
    (s : x + y + z = 1) (s' : x' + y' + z' = 1)
    (hx : x - x' ≤ u ∧ x' - x ≤ u) (hy : y - y' ≤ v ∧ y' - y ≤ v) (hz : z - z' ≤ w ∧ z' - z ≤ w)
    (ha : a = m ∨ a = m + 1) (hb : b = m ∨ b = m + 1) (hc : c = m ∨ c = m + 1)
    (ga : a * x' ≤ a' * x') (gb : b * y' ≤ b' * y') (gc : c * z' ≤ c' * z') :
    a * x + b * y + c * z ≤ half * (u + v + w) + (a' * x' + b' * y' + c' * z') := by
  have he := half_eq (R := R)
  have h0 : (0 : R) < half := rec_pos two_pos
  refine le_trans ?_ (add_le (le_refl _) (add_le (add_le ga gb) gc))
  have goal : 2 * (a * x + b * y + c * z) ≤ 2 * (half * (u + v + w) + (a * x' + b * y' + c * z')) := by
    have e : 2 * (half * (u + v + w) + (a * x' + b * y' + c * z')) =
        u + v + w + 2 * (a * x' + b * y' + c * z') := by lin [mulEQ he (u + v + w)]
    rw [e]
    have sm := mulEQ s m
    have sm' := mulEQ s' m
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> lin
  exact le_of_mul two_pos goal

/-- **Reading off a short walk.** From every corner of the point that a play shows at its start
there is a walk that follows the play to its end, and the average of their lengths, weighted
by the masses, is at most the travel. -/
theorem read_costs (F : Fits K d) {g : Face} : ∀ (ps : List (Pose R)) {p}, Play K d p ps →
    Same (reading K d (final p ps)) (corner g) → ∃ na nb nc : Nat,
      (0 < (reading K d p).m.x → ∃ fs, Follow K d p ps (reading K d p).a fs ∧
        final (reading K d p).a fs = g ∧ edges (reading K d p).a fs ≤ na) ∧
      (0 < (reading K d p).m.y → ∃ fs, Follow K d p ps (reading K d p).b fs ∧
        final (reading K d p).b fs = g ∧ edges (reading K d p).b fs ≤ nb) ∧
      (0 < (reading K d p).m.z → ∃ fs, Follow K d p ps (reading K d p).c fs ∧
        final (reading K d p).c fs = g ∧ edges (reading K d p).c fs ≤ nc) ∧
      nat na * (reading K d p).m.x + nat nb * (reading K d p).m.y + nat nc * (reading K d p).m.z ≤
        travel K d p ps
  | [], p, _, e => by
    refine ⟨0, 0, 0, fun h => ⟨[], .inl ⟨h, rfl⟩, e.2.1 h, Nat.le_refl _⟩,
      fun h => ⟨[], .inr (.inl ⟨h, rfl⟩), e.2.2.1 h, Nat.le_refl _⟩,
      fun h => ⟨[], .inr (.inr ⟨h, rfl⟩), e.2.2.2 h, Nat.le_refl _⟩, ?_⟩
    show (0 : R) * _ + 0 * _ + 0 * _ ≤ 0
    lin
  | q :: ps, p, ⟨h, hs⟩, e => by
    have hp := reading_spec F (straight_first h)
    have hq := reading_spec F (play_first (fun _ _ => straight_first) hs)
    obtain ⟨A, B, C, c⟩ := step_close F h hp hq
    obtain ⟨na, nb, nc, fa, fb, fc, cost⟩ := read_costs F ps hs e
    obtain ⟨⟨px, py, pz, ps1⟩, _, _⟩ := hp.1
    obtain ⟨⟨qx, qy, qz, qs1⟩, _, _⟩ := hq.1
    have tr : travel K d p (q :: ps) =
      away (reading K d p) (reading K d q) + travel K d q ps := rfl
    have fol : ∀ {f fs}, Follow K d p (q :: ps) f fs = (match fs with
      | [] => False
      | g :: fs => At (reading K d p) f ∧ Follow K d q ps g fs) := by
      intro f fs
      cases fs <;> rfl
    rw [tr]
    unfold away
    generalize reading K d p = P at *
    generalize reading K d q = Q at *
    have ca := change_ge (f := P.a) (g := Q.a) px qx
    have cb := change_ge (f := P.b) (g := Q.b) py qy
    have cc := change_ge (f := P.c) (g := Q.c) pz qz
    -- the cheapest corner after the step
    have best : ∃ (m : Nat) (f : Face) (fs : List Face), At Q f ∧ Follow K d q ps f fs ∧
        final f fs = g ∧ edges f fs ≤ m ∧ (0 < Q.m.x → m ≤ na) ∧ (0 < Q.m.y → m ≤ nb) ∧
        (0 < Q.m.z → m ≤ nc) := by
      have opt : ∀ (L : List (Nat × Face)), (∀ r ∈ L, At Q r.2 ∧ ∃ fs, Follow K d q ps r.2 fs ∧
          final r.2 fs = g ∧ edges r.2 fs ≤ r.1) → L ≠ [] → ∃ r ∈ L, ∀ r' ∈ L, r.1 ≤ r'.1 := by
        intro L
        induction L with
        | nil => exact fun _ h => absurd rfl h
        | cons r L ih =>
          intro hL _
          rcases Classical.em (L = []) with z | z
          · subst z
            exact ⟨r, List.mem_cons_self _ _, fun r' h => by
              rcases List.mem_cons.mp h with k | k
              · rw [k]; exact Nat.le_refl _
              · exact absurd k (List.not_mem_nil _)⟩
          · obtain ⟨r0, h0, h1⟩ := ih (fun r h => hL r (List.mem_cons_of_mem _ h)) z
            rcases Nat.le_total r.1 r0.1 with k | k
            · exact ⟨r, List.mem_cons_self _ _, fun r' h => by
                rcases List.mem_cons.mp h with l | l
                · rw [l]; exact Nat.le_refl _
                · exact Nat.le_trans k (h1 r' l)⟩
            · exact ⟨r0, List.mem_cons_of_mem _ h0, fun r' h => by
                rcases List.mem_cons.mp h with l | l
                · rw [l]; exact k
                · exact h1 r' l⟩
      obtain ⟨L, hL⟩ := sublist (fun r : Nat × Face => (0 < Q.m.x ∧ r = (na, Q.a)) ∨
        (0 < Q.m.y ∧ r = (nb, Q.b)) ∨ (0 < Q.m.z ∧ r = (nc, Q.c))) [(na, Q.a), (nb, Q.b), (nc, Q.c)] (by
        rintro r (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp)
      have all : ∀ r ∈ L, At Q r.2 ∧ ∃ fs, Follow K d q ps r.2 fs ∧ final r.2 fs = g ∧
          edges r.2 fs ≤ r.1 := by
        intro r hr
        rcases (hL r).mp hr with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨.inl ⟨h, rfl⟩, fa h⟩
        · exact ⟨.inr (.inl ⟨h, rfl⟩), fb h⟩
        · exact ⟨.inr (.inr ⟨h, rfl⟩), fc h⟩
      have some : L ≠ [] := by
        intro z
        have no : ∀ r, ¬ r ∈ L := by rw [z]; exact fun _ => List.not_mem_nil _
        have x0 := (eq_or_pos qx).resolve_right fun h => no _ ((hL (na, Q.a)).mpr (.inl ⟨h, rfl⟩))
        have y0 := (eq_or_pos qy).resolve_right fun h => no _ ((hL (nb, Q.b)).mpr (.inr (.inl ⟨h, rfl⟩)))
        have z0 := (eq_or_pos qz).resolve_right fun h => no _ ((hL (nc, Q.c)).mpr (.inr (.inr ⟨h, rfl⟩)))
        rw [x0, y0, z0] at qs1
        lin [one_pos (R := R)]
      obtain ⟨r, hr, low⟩ := opt L all some
      obtain ⟨a, fs, f1, f2, f3⟩ := all r hr
      exact ⟨r.1, r.2, fs, a, f1, f2, f3, fun h => low (na, Q.a) ((hL _).mpr (.inl ⟨h, rfl⟩)),
        fun h => low (nb, Q.b) ((hL _).mpr (.inr (.inl ⟨h, rfl⟩))),
        fun h => low (nc, Q.c) ((hL _).mpr (.inr (.inr ⟨h, rfl⟩)))⟩
    obtain ⟨m, f, fs, af, ff, fg, fm, ma, mb, mc⟩ := best
    -- every corner before the step: stay on the same face if that is cheapest, else go to `f`
    have pick : ∀ (s t : R) (k k' : Face) (n : Nat), 0 ≤ t → (0 < s → At P k) → (0 < t → At Q k') →
        (0 < s → 0 < t → k = k') → (0 < t → m ≤ n) →
        (0 < t → ∃ gs, Follow K d q ps k' gs ∧ final k' gs = g ∧ edges k' gs ≤ n) →
        ∃ n' : Nat, (n' = m ∨ n' = m + 1) ∧ (nat n' : R) * t ≤ nat n * t ∧
          (0 < s → ∃ gs, Follow K d p (q :: ps) k gs ∧ final k gs = g ∧ edges k gs ≤ n') := by
      intro s t k k' n t0 ak _ same low fol'
      rcases Classical.em (0 < t ∧ n = m) with ⟨t1, nm⟩ | no
      · refine ⟨m, .inl rfl, by rw [nm]; exact le_refl _, fun s0 => ?_⟩
        obtain ⟨gs, g1, g2, g3⟩ := fol' t1
        rw [← same s0 t1] at g1 g2 g3
        refine ⟨k :: gs, by rw [fol]; exact ⟨ak s0, g1⟩, g2, ?_⟩
        show (if k = k then 0 else 1) + edges k gs ≤ m
        rw [if_pos rfl]
        omega
      · refine ⟨m + 1, .inr rfl, ?_, fun s0 => ?_⟩
        · rcases eq_or_pos t0 with z | z
          · rw [z, mul_zero, mul_zero]; exact le_refl _
          · have l := low z
            have l' : n ≠ m := fun e => no ⟨z, e⟩
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (show m < n by omega)
            have e : (nat (m + j + 1) : R) = nat (m + 1) + nat j := by
              rw [show m + j + 1 = (m + 1) + j by omega, nat_add]
            rw [e, add_mul]
            have := mul_nonneg (nat_nonneg (R := R) j) t0
            lin
        · refine ⟨f :: fs, by rw [fol]; exact ⟨ak s0, ff⟩, fg, ?_⟩
          show (if k = f then 0 else 1) + edges f fs ≤ m + 1
          split <;> omega
    obtain ⟨n1, o1, g1, w1⟩ := pick P.m.x Q.m.x P.a Q.a na qx (fun h => .inl ⟨h, rfl⟩)
      (fun h => .inl ⟨h, rfl⟩) (fun h h' => (c.1 h).trans (c.2.1 h').symm) ma fa
    obtain ⟨n2, o2, g2, w2⟩ := pick P.m.y Q.m.y P.b Q.b nb qy (fun h => .inr (.inl ⟨h, rfl⟩))
      (fun h => .inr (.inl ⟨h, rfl⟩)) (fun h h' => (c.2.2.1 h).trans (c.2.2.2.1 h').symm) mb fb
    obtain ⟨n3, o3, g3, w3⟩ := pick P.m.z Q.m.z P.c Q.c nc qz (fun h => .inr (.inr ⟨h, rfl⟩))
      (fun h => .inr (.inr ⟨h, rfl⟩)) (fun h h' => (c.2.2.2.2.1 h).trans (c.2.2.2.2.2.1 h').symm) mc fc
    have up : ∀ {n : Nat}, n = m ∨ n = m + 1 → (nat n : R) = nat m ∨ (nat n : R) = nat m + 1 := by
      rintro n (rfl | rfl)
      · exact .inl rfl
      · refine .inr ?_
        rw [one_eq]; rfl
    exact ⟨n1, n2, n3, w1, w2, w3, le_trans (step_cost ps1 qs1 ca cb cc (up o1) (up o2) (up o3) g1 g2 g3)
      (add_le (le_refl _) cost)⟩

/-- A pose that shows the corner of a face. -/
def Shows (K : Complex) (d : Design R) (p : Pose R) (f : Face) : Prop :=
  Same (reading K d p) (corner f)

/-- **A play reads off as an edge walk that is at most as long as the travel.** The walk follows the
play, so it is in the class of the play. -/
theorem read_off (F : Fits K d) {p : Pose R} {ps : List (Pose R)} {f g : Face} (hf : f ∈ K.faces)
    (h : Play K d p ps) (hp : Shows K d p f) (hq : Shows K d (final p ps) g) :
    ∃ fs, Follow K d p ps f fs ∧ Walk K f fs ∧ final f fs = g ∧ nat (edges f fs) ≤ travel K d p ps := by
  obtain ⟨na, nb, nc, fa, fb, fc, cost⟩ := read_costs F ps h hq
  have o := one_pos (R := R)
  have mono : ∀ {m n : Nat}, m ≤ n → (nat m : R) ≤ nat n := by
    intro m n h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [nat_add]
    lin [nat_nonneg (R := R) k]
  obtain ⟨em, ea, eb, ec⟩ := hp
  rcases corner_cases (R := R) hf with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at em <;>
    rw [em] at fa fb fc cost ea eb ec
  · obtain ⟨fs, f1, f2, f3⟩ := fa o
    have ea : (reading K d p).a = f := ea o
    rw [ea] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat na = nat na * 1 + nat nb * 0 + nat nc * (0 : R)
    ring
  · obtain ⟨fs, f1, f2, f3⟩ := fb o
    have eb : (reading K d p).b = f := eb o
    rw [eb] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat nb = nat na * 0 + nat nb * 1 + nat nc * (0 : R)
    ring
  · obtain ⟨fs, f1, f2, f3⟩ := fc o
    have ec : (reading K d p).c = f := ec o
    rw [ec] at f1 f2 f3
    refine ⟨fs, f1, follow_walk F ps h f1, f2, le_trans (mono f3) (le_trans (le_of_eq ?_) cost)⟩
    show nat nc = nat na * 0 + nat nb * 0 + nat nc * (1 : R)
    ring

end Price
end FourMovers
