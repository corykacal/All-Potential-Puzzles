-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import StepGraphs

namespace HiddenSlider
open StepGraphs

/-! ## Part 1. What it means that one machine plays another -/

section Play
variable {X Y Z : Type}

open Classical in
/-- The places that a watcher sees, one entry for each visible step. The first argument is the
    visible place at the start. Steps that change nothing visible leave no entry. -/
noncomputable def watch (read : X → Y) : Y → List X → List Y
  | _, [] => []
  | y, c :: α => if read c = y then watch read y α else read c :: watch read (read c) α

/-- The machine with poses `X` plays the machine with poses `Y` exactly. `LX` and `LY` are the legal
    poses and `read` forgets the hidden bars. -/
structure Plays (sX : X → X → Prop) (LX : X → Prop) (sY : Y → Y → Prop) (LY : Y → Prop)
    (read : X → Y) : Prop where
  /-- nothing illegal is ever seen -/
  sound : ∀ {c}, LX c → LY (read c)
  /-- every legal place can be shown -/
  every : ∀ {y}, LY y → ∃ c, LX c ∧ read c = y
  /-- one step of the machine is hidden or is one visible step -/
  step : ∀ {c d}, LX c → LX d → sX c d → read c = read d ∨ sY (read c) (read d)
  /-- every visible step is possible from every setting after hidden moves -/
  lift : ∀ {c y}, LX c → LY y → sY (read c) y → ∃ c' d,
    Path sX (fun x => LX x ∧ read x = read c) c c' ∧ sX c' d ∧ LX d ∧ read d = y
  /-- two settings over one place are joined by hidden moves -/
  settings : ∀ {c d}, LX c → LX d → read c = read d →
    Path sX (fun x => LX x ∧ read x = read c) c d
  /-- hidden moves cannot be exchanged for visible ones: a visible step determines its setting -/
  rigid : ∀ {c c' d}, sX c d → sX c' d → read c = read c' → read c ≠ read d → c = c'
  /-- In every part `S` of the board two plays with the same ends deform into each other exactly
      when the visible plays do. -/
  loops : ∀ (S : Y → Prop) {c d α β}, Play sX (fun x => LX x ∧ S (read x)) c α d →
    Play sX (fun x => LX x ∧ S (read x)) c β d →
    (Homotopic sX (fun x => LX x ∧ S (read x)) c α β ↔
      Homotopic sY (fun y => LY y ∧ S y) (read c) (watch read (read c) α) (watch read (read c) β))

end Play

/-! ## Part 2. One more bar with a range of positions -/

/-- Neighbouring positions of a bar. -/
def Next (v w : Nat) : Prop := w = v + 1 ∨ v = w + 1

/-- A set in which the poses are numbered without gaps, and steps join consecutive numbers, is a
    tree. -/
theorem line_tree {X : Type} {adj : X → X → Prop} (sym : ∀ {a b}, adj a b → adj b a)
    (put : Nat → X) (rank : X → Nat) (S : X → Prop) (lo hi : Nat) (le : lo ≤ hi)
    (mem : ∀ k, lo ≤ k → k ≤ hi → S (put k)) (is : ∀ {c}, S c → c = put (rank c) ∧ lo ≤ rank c ∧
      rank c ≤ hi) (rk : ∀ k, rank (put k) = k)
    (go : ∀ {c d}, S c → S d → (adj c d ↔ Next (rank c) (rank d))) : Tree adj S := by
  refine Tree.of_rank sym rank (put lo) (mem lo (Nat.le_refl _) le) ?_ ?_ ?_
  · intro c hc ne
    obtain ⟨e, l, h⟩ := is hc
    have : rank c ≠ lo := fun k => ne (by rw [e, k])
    have m := mem (rank c - 1) (by omega) (by omega)
    refine ⟨_, m, (go hc m).mpr ?_, ?_⟩
    · rw [rk]; unfold Next; omega
    · rw [rk]; omega
  · intro c d e hc hd he cd ce l l'
    have a := (go hc hd).mp cd
    have b := (go hc he).mp ce
    rw [(is hd).1, (is he).1]
    unfold Next at a b
    congr 1
    omega
  · intro c d hc hd cd
    have a := (go hc hd).mp cd
    unfold Next at a
    omega

/-- A pose is a visible pose together with the position of one more bar, the dial. -/
structure Dial (X Y : Type) where
  read : X → Y
  dial : X → Nat
  put : Y → Nat → X
  read_put : ∀ y w, read (put y w) = y
  dial_put : ∀ y w, dial (put y w) = w
  put_read : ∀ c, put (read c) (dial c) = c

namespace Dial
variable {X Y : Type} (D : Dial X Y)

theorem ext {c d : X} (a : D.read c = D.read d) (b : D.dial c = D.dial d) : c = d := by
  rw [← D.put_read c, ← D.put_read d, a, b]

/-- One step moves the visible machine or moves the dial by one. -/
def step (sY : Y → Y → Prop) (c d : X) : Prop :=
  (sY (D.read c) (D.read d) ∧ D.dial c = D.dial d) ∨ (D.read c = D.read d ∧ Next (D.dial c) (D.dial d))

/-- Over the place `y` the dial may take the positions from `lo y` to `hi y`. -/
def legal (M : Y → Prop) (lo hi : Y → Nat) (c : X) : Prop :=
  M (D.read c) ∧ lo (D.read c) ≤ D.dial c ∧ D.dial c ≤ hi (D.read c)

/-- The places with at least one position of the dial. -/
def shown (M : Y → Prop) (lo hi : Y → Nat) (y : Y) : Prop := M y ∧ lo y ≤ hi y

end Dial

section One
variable {X Y : Type} {D : Dial X Y} {sY : Y → Y → Prop} {M : Y → Prop} {lo hi : Y → Nat}

/-- What is needed: visible steps are symmetric and change the place, and the ranges over the
    corners of a legal step or square meet pairwise. On a line they then have a common position. -/
structure Fits (sY : Y → Y → Prop) (M : Y → Prop) (lo hi : Y → Nat) : Prop where
  sym : ∀ {y z}, sY y z → sY z y
  irr : ∀ y, ¬ sY y y
  edge : ∀ {y z}, Dial.shown M lo hi y → Dial.shown M lo hi z → sY y z → lo y ≤ hi z
  square : ∀ {c d e f}, Dial.shown M lo hi c → Dial.shown M lo hi d → Dial.shown M lo hi e →
    Dial.shown M lo hi f → sY c d → sY d e → sY c f → sY f e → lo c ≤ hi e

theorem Fits.part (F : Fits sY M lo hi) (S : Y → Prop) : Fits sY (fun y => M y ∧ S y) lo hi :=
  ⟨F.sym, F.irr, fun a b => F.edge ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩,
    fun a b c d => F.square ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩ ⟨c.1.1, c.2⟩ ⟨d.1.1, d.2⟩⟩

theorem step_symm (F : Fits sY M lo hi) {c d : X} (h : D.step sY c d) : D.step sY d c := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨F.sym a, b.symm⟩
  · exact Or.inr ⟨a.symm, by unfold Next at b ⊢; omega⟩

theorem put_legal {y w} (h : M y) (a : lo y ≤ w) (b : w ≤ hi y) : D.legal M lo hi (D.put y w) := by
  unfold Dial.legal
  rw [D.read_put, D.dial_put]
  exact ⟨h, a, b⟩

theorem legal_shown {c : X} (h : D.legal M lo hi c) : Dial.shown M lo hi (D.read c) :=
  ⟨h.1, Nat.le_trans h.2.1 h.2.2⟩

/-- The settings over one place form a tree, here a line. -/
theorem fibre_tree (F : Fits sY M lo hi) {y : Y} (h : Dial.shown M lo hi y) :
    Tree (D.step sY) (fun c => D.legal M lo hi c ∧ D.read c = y) := by
  refine line_tree (step_symm F) (D.put y) D.dial _ (lo y) (hi y) h.2 ?_ ?_ (D.dial_put y) ?_
  · intro k a b
    exact ⟨put_legal h.1 a b, D.read_put y k⟩
  · rintro c ⟨⟨_, a, b⟩, rfl⟩
    exact ⟨(D.put_read c).symm, a, b⟩
  · rintro c d ⟨_, a⟩ ⟨_, b⟩
    constructor
    · rintro (⟨k, _⟩ | ⟨_, k⟩)
      · rw [a, b] at k; exact absurd k (F.irr y)
      · exact k
    · intro k; exact Or.inr ⟨a.trans b.symm, k⟩

/-! ### What the watcher sees -/

theorem watch_same {y : Y} {c : X} (α) (h : D.read c = y) :
    watch D.read y (c :: α) = watch D.read y α := by simp only [watch, if_pos h]

theorem watch_new {y : Y} {c : X} (α) (h : D.read c ≠ y) :
    watch D.read y (c :: α) = D.read c :: watch D.read (D.read c) α := by
  simp only [watch, if_neg h]

theorem watch_append {P : X → Prop} {c d α} (β) (h : Play (D.step sY) P c α d) :
    watch D.read (D.read c) (α ++ β) =
      watch D.read (D.read c) α ++ watch D.read (D.read d) β := by
  induction h with
  | stop _ => rfl
  | @move c x e α _ _ _ ih =>
    by_cases k : D.read x = D.read c
    · rw [List.cons_append, watch_same _ k, watch_same _ k, ← k]; exact ih
    · rw [List.cons_append, watch_new _ k, watch_new _ k, ih]; rfl

/-- Hidden moves leave no trace. -/
theorem watch_hidden {P : X → Prop} {y c d α} (h : Play (D.step sY) (fun x => P x ∧ D.read x = y) c α d) :
    watch D.read y α = [] := by
  induction h with
  | stop _ => rfl
  | @move c x e α _ _ k ih => rw [watch_same _ k.first.2, ih]

/-- A play that shows nothing stays over one place. -/
theorem hidden_play {P : X → Prop} {c d α} (h : Play (D.step sY) P c α d) :
    watch D.read (D.read c) α = [] →
      Play (D.step sY) (fun x => P x ∧ D.read x = D.read c) c α d ∧ D.read d = D.read c := by
  induction h with
  | stop h => intro _; exact ⟨.stop ⟨h, rfl⟩, rfl⟩
  | @move c x e α p a _ ih =>
    intro t
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k] at t
      obtain ⟨r, e⟩ := ih t
      rw [k] at r e
      exact ⟨.move ⟨p, rfl⟩ a r, e⟩
    · rw [watch_new _ k] at t; exact absurd t (List.cons_ne_nil _ _)

theorem steps_read {c d : X} (h : D.step sY c d) (ne : D.read d ≠ D.read c) :
    sY (D.read c) (D.read d) ∧ D.dial c = D.dial d := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · exact absurd h.symm ne

/-- The visible places of a play form a play. -/
theorem project {c d α} (h : Play (D.step sY) (D.legal M lo hi) c α d) :
    Play sY (Dial.shown M lo hi) (D.read c) (watch D.read (D.read c) α) (D.read d) := by
  induction h with
  | stop h => exact .stop (legal_shown h)
  | @move c x e α p a _ ih =>
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k]; exact ih
    · rw [watch_new _ k]; exact .move (legal_shown p) (steps_read a k).1 ih

/-- Cut a play at its first visible step. -/
theorem cut {P : X → Prop} {c d α} (h : Play (D.step sY) P c α d) : ∀ {y μ},
    watch D.read (D.read c) α = y :: μ → ∃ β x γ, α = β ++ D.put y (D.dial x) :: γ ∧
      Play (D.step sY) (fun z => P z ∧ D.read z = D.read c) c β x ∧ sY (D.read c) y ∧
      Play (D.step sY) P (D.put y (D.dial x)) γ d ∧ watch D.read y γ = μ := by
  induction h with
  | stop _ => intro y μ t; exact absurd t (List.cons_ne_nil _ _).symm
  | @move c x e α p a q ih =>
    intro y μ t
    by_cases k : D.read x = D.read c
    · rw [watch_same _ k, ← k] at t
      obtain ⟨β, z, γ, rfl, h1, h2, h3, h4⟩ := ih t
      rw [k] at h1 h2
      exact ⟨x :: β, z, γ, rfl, .move ⟨p, rfl⟩ a h1, h2, h3, h4⟩
    · rw [watch_new _ k] at t
      injection t with e1 e2
      obtain ⟨s, e⟩ := steps_read a k
      have : D.put y (D.dial c) = x := by rw [← e1, e, D.put_read]
      refine ⟨[], c, α, by rw [this]; rfl, .stop ⟨p, rfl⟩, e1 ▸ s, by rw [this]; exact q, ?_⟩
      rw [← e1]; exact e2

/-! ### Hidden moves slide past visible steps -/

/-- The dial can be turned before a visible step or after it, with the same result. -/
theorem swap (F : Fits sY M lo hi) {y z : Y} (my : M y) (mz : M z) (s : sY y z) (w' : Nat)
    (b1 : lo y ≤ w') (b2 : w' ≤ hi y) (b3 : lo z ≤ w') (b4 : w' ≤ hi z) : ∀ n w, (w ≤ w' ∧ w' = w + n ∨
      w = w' + n) → lo y ≤ w → w ≤ hi y → lo z ≤ w → w ≤ hi z → ∃ γ γ',
      Play (D.step sY) (fun x => D.legal M lo hi x ∧ D.read x = y) (D.put y w) γ (D.put y w') ∧
      Play (D.step sY) (fun x => D.legal M lo hi x ∧ D.read x = z) (D.put z w) γ' (D.put z w') ∧
      Homotopic (D.step sY) (D.legal M lo hi) (D.put y w) (γ ++ [D.put z w']) (D.put z w :: γ') := by
  intro n
  have across : ∀ w, D.step sY (D.put y w) (D.put z w) := fun w =>
    Or.inl (by rw [D.read_put, D.read_put, D.dial_put, D.dial_put]; exact ⟨s, rfl⟩)
  have turn : ∀ y {w w1}, Next w w1 → D.step sY (D.put y w) (D.put y w1) := fun y w w1 n =>
    Or.inr (by rw [D.read_put, D.read_put, D.dial_put, D.dial_put]; exact ⟨rfl, n⟩)
  induction n with
  | zero =>
    intro w e a1 a2 a3 a4
    have : w = w' := by omega
    subst this
    exact ⟨[], [], .stop ⟨put_legal my a1 a2, D.read_put _ _⟩,
      .stop ⟨put_legal mz a3 a4, D.read_put _ _⟩, .refl _ _⟩
  | succ n ih =>
    intro w e a1 a2 a3 a4
    have go : ∀ w1, Next w w1 → (w1 ≤ w' ∧ w' = w1 + n ∨ w1 = w' + n) → lo y ≤ w1 → w1 ≤ hi y →
        lo z ≤ w1 → w1 ≤ hi z → ∃ γ γ',
        Play (D.step sY) (fun x => D.legal M lo hi x ∧ D.read x = y) (D.put y w) γ (D.put y w') ∧
        Play (D.step sY) (fun x => D.legal M lo hi x ∧ D.read x = z) (D.put z w) γ' (D.put z w') ∧
        Homotopic (D.step sY) (D.legal M lo hi) (D.put y w) (γ ++ [D.put z w'])
          (D.put z w :: γ') := by
      intro w1 nx e1 c1 c2 c3 c4
      obtain ⟨γ, γ', h1, h2, h3⟩ := ih w1 e1 c1 c2 c3 c4
      refine ⟨D.put y w1 :: γ, D.put z w1 :: γ',
        .move ⟨put_legal my a1 a2, D.read_put _ _⟩ (turn y nx) h1,
        .move ⟨put_legal mz a3 a4, D.read_put _ _⟩ (turn z nx) h2, ?_⟩
      exact (Homotopic.cons (put_legal my c1 c2) (turn y nx) h3).trans
        (.square _ (put_legal my c1 c2) (put_legal mz c3 c4) (put_legal mz a3 a4) (turn y nx)
          (across w1) (across w) (turn z nx))
    rcases e with ⟨_, e⟩ | e
    · exact go (w + 1) (Or.inl rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact go (w' + n) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Plays with the same first visible step can be compared after that step. -/
theorem head (F : Fits sY M lo hi) {c e : X} {α β y μ ν}
    (hα : Play (D.step sY) (D.legal M lo hi) c α e) (hβ : Play (D.step sY) (D.legal M lo hi) c β e)
    (tα : watch D.read (D.read c) α = y :: μ) (tβ : watch D.read (D.read c) β = y :: ν)
    (next : ∀ {u α' β'}, Play (D.step sY) (D.legal M lo hi) (D.put y u) α' e →
      Play (D.step sY) (D.legal M lo hi) (D.put y u) β' e → watch D.read y α' = μ →
      watch D.read y β' = ν → Homotopic (D.step sY) (D.legal M lo hi) (D.put y u) α' β') :
    Homotopic (D.step sY) (D.legal M lo hi) c α β := by
  obtain ⟨α1, a, α2, rfl, a1, s, a2, a3⟩ := cut hα tα
  obtain ⟨β1, b, β2, rfl, b1, _, b2, b3⟩ := cut hβ tβ
  have keep : ∀ {z : Y} c d, D.legal M lo hi c ∧ D.read c = z → D.legal M lo hi d ∧ D.read d = z →
    D.step sY c d → D.step sY c d := fun _ _ _ _ h => h
  have drop : ∀ {z : Y} c, D.legal M lo hi c ∧ D.read c = z → D.legal M lo hi c := fun _ h => h.1
  have la := a1.last
  have lb := b1.last
  have pa := a2.first
  have pb := b2.first
  unfold Dial.legal at pa pb
  rw [D.read_put, D.dial_put] at pa pb
  have ea : D.put (D.read c) (D.dial a) = a := by rw [← la.2, D.put_read]
  have eb : D.put (D.read c) (D.dial b) = b := by rw [← lb.2, D.put_read]
  have ra := la.1.2
  have rb := lb.1.2
  rw [la.2] at ra
  rw [lb.2] at rb
  have mc : M (D.read c) := la.2 ▸ la.1.1
  have near : (D.dial a ≤ D.dial b ∧ D.dial b = D.dial a + ((D.dial b - D.dial a) + (D.dial a - D.dial b)) ∨
      D.dial a = D.dial b + ((D.dial b - D.dial a) + (D.dial a - D.dial b))) := by omega
  obtain ⟨γ, γ', g1, g2, g3⟩ := swap F mc pa.1 s (D.dial b) rb.1 rb.2 pb.2.1 pb.2.2 _ (D.dial a) near
    ra.1 ra.2 pa.2.1 pa.2.2
  rw [ea, eb] at g1
  rw [ea] at g3
  obtain ⟨δ, d1, d2, _⟩ := g2.reverse (step_symm F)
  have across : D.step sY b (D.put y (D.dial b)) :=
    Or.inl (by rw [D.read_put, D.dial_put, lb.2]; exact ⟨s, rfl⟩)
  have across' : D.step sY a (D.put y (D.dial a)) :=
    Or.inl (by rw [D.read_put, D.dial_put, la.2]; exact ⟨s, rfl⟩)
  have d2' := (d2.mono drop keep g2.first).right α2
  rw [List.nil_append] at d2'
  have h1 : Homotopic (D.step sY) (D.legal M lo hi) a (D.put y (D.dial a) :: α2)
      (γ ++ D.put y (D.dial b) :: (δ ++ α2)) := by
    have := g3.right (δ ++ α2)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    have k := (Homotopic.cons a2.first across' d2').symm
    rw [List.append_assoc] at k
    exact k.trans this.symm
  have h2 : Homotopic (D.step sY) (D.legal M lo hi) c (α1 ++ γ) β1 :=
    (((fibre_tree F (legal_shown hα.first)).simple (step_symm F)).same (a1.append g1) b1).mono
      drop keep a1.first
  have h3 : Homotopic (D.step sY) (D.legal M lo hi) (D.put y (D.dial b)) (δ ++ α2) β2 := by
    refine next ((d1.mono drop keep).append a2) b2 ?_ b3
    have := watch_append α2 d1
    rw [D.read_put, D.read_put, watch_hidden d1, a3, List.nil_append] at this
    exact this
  have k1 := Homotopic.left (a1.mono drop keep) h1
  rw [← List.append_assoc] at k1
  exact (k1.trans (h2.right _)).trans
    (Homotopic.left (b1.mono drop keep) (.cons b2.first across h3))

/-- Plays with the same ends that show the same are homotopic. -/
theorem same_seen (F : Fits sY M lo hi) : ∀ μ {c e : X} {α β},
    Play (D.step sY) (D.legal M lo hi) c α e → Play (D.step sY) (D.legal M lo hi) c β e →
    watch D.read (D.read c) α = μ → watch D.read (D.read c) β = μ →
    Homotopic (D.step sY) (D.legal M lo hi) c α β := by
  intro μ
  induction μ with
  | nil =>
    intro c e α β h k t t'
    exact (((fibre_tree F (legal_shown h.first)).simple (step_symm F)).same (hidden_play h t).1
      (hidden_play k t').1).mono (fun _ h => h.1) (fun _ _ _ _ h => h) ⟨h.first, rfl⟩
  | cons y μ ih =>
    intro c e α β h k t t'
    exact head F h k t t' fun p q a b => ih p q (by rw [D.read_put]; exact a)
      (by rw [D.read_put]; exact b)

/-- Every visible play can be played from any setting at its start to any setting at its end. -/
theorem lift_play (F : Fits sY M lo hi) {y z μ} (h : Play sY (Dial.shown M lo hi) y μ z) :
    ∀ {c d : X}, D.legal M lo hi c → D.legal M lo hi d → D.read c = y → D.read d = z →
      ∃ α, Play (D.step sY) (D.legal M lo hi) c α d ∧ watch D.read (D.read c) α = μ := by
  induction h with
  | stop p =>
    intro c d hc hd e e'
    obtain ⟨α, k⟩ := (fibre_tree F p).joined ⟨hc, e⟩ ⟨hd, e'⟩
    exact ⟨α, k.mono (fun _ h => h.1) fun _ _ _ _ h => h, by rw [e]; exact watch_hidden k⟩
  | @move y y1 z μ p s q ih =>
    intro c d hc hd e e'
    have p1 := q.first
    have b1 := F.edge p p1 s
    have b2 := F.edge p1 p (F.sym s)
    have m := p.2
    have m1 := p1.2
    have l : D.legal M lo hi (D.put y (max (lo y) (lo y1))) := put_legal p.1 (by omega) (by omega)
    have l1 : D.legal M lo hi (D.put y1 (max (lo y) (lo y1))) := put_legal p1.1 (by omega) (by omega)
    obtain ⟨α, k⟩ := (fibre_tree F p).joined ⟨hc, e⟩ ⟨l, D.read_put _ _⟩
    obtain ⟨β, j, t⟩ := ih l1 hd (D.read_put _ _) e'
    rw [D.read_put] at t
    have ne : y1 ≠ y := fun e => F.irr y (by rw [e] at s; exact s)
    refine ⟨α ++ D.put y1 (max (lo y) (lo y1)) :: β,
      (k.mono (fun _ h => h.1) fun _ _ _ _ h => h).append (.move l (Or.inl ?_) j), ?_⟩
    · rw [D.read_put, D.read_put, D.dial_put, D.dial_put]; exact ⟨s, rfl⟩
    · rw [watch_append _ k, e, watch_hidden k, D.read_put,
        watch_new _ (by rw [D.read_put]; exact ne), D.read_put, t]
      rfl

theorem homotopic_play {A : Type} {adj : A → A → Prop} {P : A → Prop}
    (sym : ∀ {a b}, adj a b → adj b a) {c α β} (h : Homotopic adj P c α β) :
    P c → ∀ {d}, Play adj P c α d ↔ Play adj P c β d := by
  induction h with
  | refl _ _ => intro _ d; exact Iff.rfl
  | symm _ ih => intro p d; exact (ih p).symm
  | trans _ _ ih1 ih2 => intro p d; exact (ih1 p).trans (ih2 p)
  | cons pd a _ ih =>
    intro p d
    constructor
    · intro h; cases h with | move _ _ h => exact .move p a ((ih pd).mp h)
    · intro h; cases h with | move _ _ h => exact .move p a ((ih pd).mpr h)
  | back α pd a =>
    intro p d
    constructor
    · intro h; cases h with | move _ _ h => cases h with | move _ _ h => exact h
    · intro h; exact .move p a (.move pd (sym a) h)
  | square α pd pe pf a b a' b' =>
    intro p d
    constructor
    · intro h; cases h with | move _ _ h => cases h with | move _ _ h => exact .move p a' (.move pf b' h)
    · intro h; cases h with | move _ _ h => cases h with | move _ _ h => exact .move p a (.move pd b h)

/-- Plays are homotopic when their visible plays are. -/
theorem up (F : Fits sY M lo hi) {y μ ν} (H : Homotopic sY (Dial.shown M lo hi) y μ ν) :
    ∀ {c e : X} {α β}, D.read c = y → Play (D.step sY) (D.legal M lo hi) c α e →
      Play (D.step sY) (D.legal M lo hi) c β e → watch D.read (D.read c) α = μ →
      watch D.read (D.read c) β = ν → Homotopic (D.step sY) (D.legal M lo hi) c α β := by
  have drop : ∀ {z : Y} c, D.legal M lo hi c ∧ D.read c = z → D.legal M lo hi c := fun _ h => h.1
  have keep : ∀ {P : X → Prop} c d, P c → P d → D.step sY c d → D.step sY c d :=
    fun _ _ _ _ h => h
  have across : ∀ {y z} w, sY y z → D.step sY (D.put y w) (D.put z w) := fun w s =>
    Or.inl (by rw [D.read_put, D.read_put, D.dial_put, D.dial_put]; exact ⟨s, rfl⟩)
  have new : ∀ {y z} w α, sY y z → watch D.read y (D.put z w :: α) = z :: watch D.read z α := by
    intro y z w α s
    have : z ≠ y := fun e => F.irr y (by rw [e] at s; exact s)
    rw [watch_new _ (by rw [D.read_put]; exact this), D.read_put]
  induction H with
  | refl y μ => intro c e α β _ h k t t'; exact same_seen F μ h k t t'
  | symm _ ih => intro c e α β r h k t t'; exact (ih r k h t' t).symm
  | @trans y μ ν' ν H1 _ ih1 ih2 =>
    intro c e α β r h k t t'
    have p := project h
    rw [t, r] at p
    obtain ⟨γ, g, t2⟩ := lift_play F ((homotopic_play F.sym H1 p.first).mp p) h.first h.last r rfl
    exact (ih1 r h g t t2).trans (ih2 r g k t2 t')
  | cons _ _ _ ih =>
    intro c e α β _ h k t t'
    exact head F h k t t' fun p q a b => ih (D.read_put _ _) p q (by rw [D.read_put]; exact a)
      (by rw [D.read_put]; exact b)
  | @back y z μ pz s =>
    intro c e α β r h k t t'
    subst r
    have py := legal_shown h.first
    have b1 := F.edge py pz s
    have b2 := F.edge pz py (F.sym s)
    have m := py.2
    have m1 := pz.2
    -- turn to a common setting, go and come back, turn back
    have l : D.legal M lo hi (D.put (D.read c) (max (lo (D.read c)) (lo z))) :=
      put_legal py.1 (by omega) (by omega)
    have l1 : D.legal M lo hi (D.put z (max (lo (D.read c)) (lo z))) :=
      put_legal pz.1 (by omega) (by omega)
    generalize max (lo (D.read c)) (lo z) = u at l l1
    obtain ⟨γ, g⟩ := (fibre_tree F py).joined ⟨h.first, rfl⟩ ⟨l, D.read_put _ _⟩
    obtain ⟨δ, d1, d2, _⟩ := g.reverse (step_symm F)
    have p1 : Play (D.step sY) (D.legal M lo hi) (D.put (D.read c) u)
        (D.put z u :: D.put (D.read c) u :: (δ ++ β)) e :=
      .move l (across u s) (.move l1 (across u (F.sym s)) ((d1.mono drop keep).append k))
    have seen : watch D.read (D.read c)
        (γ ++ D.put z u :: D.put (D.read c) u :: (δ ++ β)) = z :: D.read c :: μ := by
      have := watch_append β d1
      rw [D.read_put, watch_hidden d1, t', List.nil_append] at this
      rw [watch_append _ g, watch_hidden g, D.read_put, new u _ s, new u _ (F.sym s), this]
      rfl
    have e1 := same_seen F _ h ((g.mono drop keep).append p1) t seen
    have e2 : Homotopic (D.step sY) (D.legal M lo hi) c
        (γ ++ D.put z u :: D.put (D.read c) u :: (δ ++ β)) (γ ++ (δ ++ β)) :=
      Homotopic.left (g.mono drop keep) (.back _ l1 (across u s))
    have e3 := (d2.mono drop keep ⟨h.first, rfl⟩).right β
    rw [List.append_assoc] at e3
    exact e1.trans (e2.trans e3)
  | @square y a z b μ pa pz pb s1 s2 s3 s4 =>
    intro c e α β r h k t t'
    subst r
    have py := legal_shown h.first
    have q := project h
    rw [t] at q
    cases q with
    | move _ _ q => cases q with
      | move _ _ q =>
        have c1 := F.edge py pa s1
        have c2 := F.edge pa py (F.sym s1)
        have c3 := F.edge pa pz s2
        have c4 := F.edge pz pa (F.sym s2)
        have c5 := F.edge py pb s3
        have c6 := F.edge pb py (F.sym s3)
        have c7 := F.edge pb pz s4
        have c8 := F.edge pz pb (F.sym s4)
        have c9 := F.square py pa pz pb s1 s2 s3 s4
        have d1 := F.square pz pa py pb (F.sym s2) (F.sym s1) (F.sym s4) (F.sym s3)
        have d2 := F.square pa py pb pz (F.sym s1) s3 s2 (F.sym s4)
        have d3 := F.square pb py pa pz (F.sym s3) s1 s4 (F.sym s2)
        have e1 := py.2
        have e2 := pa.2
        have e3 := pz.2
        have e4 := pb.2
        obtain ⟨u, ⟨v1, v2⟩, ⟨v3, v4⟩, ⟨v5, v6⟩, v7, v8⟩ : ∃ u, (lo (D.read c) ≤ u ∧
            u ≤ hi (D.read c)) ∧ (lo a ≤ u ∧ u ≤ hi a) ∧ (lo z ≤ u ∧ u ≤ hi z) ∧
            lo b ≤ u ∧ u ≤ hi b :=
          ⟨max (max (lo (D.read c)) (lo a)) (max (lo z) (lo b)), by omega, by omega, by omega,
            by omega⟩
        have ly := put_legal (D := D) py.1 v1 v2
        have la := put_legal (D := D) pa.1 v3 v4
        have lz := put_legal (D := D) pz.1 v5 v6
        have lb := put_legal (D := D) pb.1 v7 v8
        obtain ⟨γ, g⟩ := (fibre_tree F py).joined ⟨h.first, rfl⟩ ⟨ly, D.read_put _ _⟩
        obtain ⟨δ, d, seen⟩ := lift_play F q lz h.last (D.read_put _ _) rfl
        rw [D.read_put] at seen
        have g' := g.mono drop keep
        have s5 := same_seen F _ h
          (g'.append (.move ly (across u s1) (.move la (across u s2) d))) t (by
            rw [watch_append _ g, watch_hidden g, D.read_put, new u _ s1, new u _ s2, seen]; rfl)
        have s6 := same_seen F _ k
          (g'.append (.move ly (across u s3) (.move lb (across u s4) d))) t' (by
            rw [watch_append _ g, watch_hidden g, D.read_put, new u _ s3, new u _ s4, seen]; rfl)
        exact (s5.trans (Homotopic.left g' (.square _ la lz lb (across u s1) (across u s2)
          (across u s3) (across u s4)))).trans s6.symm

/-- Visible plays are homotopic when the plays are. -/
theorem down (F : Fits sY M lo hi) {c : X} {α β}
    (H : Homotopic (D.step sY) (D.legal M lo hi) c α β) : D.legal M lo hi c →
    Homotopic sY (Dial.shown M lo hi) (D.read c) (watch D.read (D.read c) α)
      (watch D.read (D.read c) β) := by
  have back : ∀ {c d : X} (α), D.legal M lo hi d → D.step sY c d → D.read d ≠ D.read c →
      Homotopic sY (Dial.shown M lo hi) (D.read c)
        (D.read d :: D.read c :: watch D.read (D.read c) α) (watch D.read (D.read c) α) :=
    fun α ld s k => .back _ (legal_shown ld) (steps_read s k).1
  induction H with
  | refl _ _ => intro _; exact .refl _ _
  | symm _ ih => intro l; exact (ih l).symm
  | trans _ _ ih1 ih2 => intro l; exact (ih1 l).trans (ih2 l)
  | @cons c d α β ld s _ ih =>
    intro l
    by_cases k : D.read d = D.read c
    · rw [watch_same _ k, watch_same _ k, ← k]; exact ih ld
    · rw [watch_new _ k, watch_new _ k]; exact .cons (legal_shown ld) (steps_read s k).1 (ih ld)
  | @back c d α ld s =>
    intro l
    by_cases k : D.read d = D.read c
    · rw [watch_same _ k, watch_same _ rfl]; exact .refl _ _
    · rw [watch_new _ k, watch_new _ (Ne.symm k)]; exact back α ld s k
  | @square c d e f α ld le lf s1 s2 s3 s4 =>
    intro l
    by_cases k1 : D.read d = D.read c
    · by_cases k3 : D.read f = D.read c
      · rw [watch_same _ k1, watch_same _ k3]; exact .refl _ _
      · rw [watch_same _ k1, watch_new _ k3]
        by_cases k4 : D.read e = D.read f
        · rw [watch_same _ k4, watch_new _ (by rw [k4]; exact k3), k4]; exact .refl _ _
        · obtain ⟨_, x3⟩ := steps_read s3 k3
          obtain ⟨_, x4⟩ := steps_read s4 k4
          by_cases k2 : D.read e = D.read c
          · rw [watch_same _ k2, watch_new _ k4, k2]; exact (back α lf s3 k3).symm
          · have t := steps_read s2 (by rw [k1]; exact k2)
            rcases s1 with ⟨x, _⟩ | ⟨_, x⟩
            · rw [k1] at x; exact absurd x (F.irr _)
            · unfold Next at x; omega
    · rw [watch_new _ k1]
      obtain ⟨x1, y1⟩ := steps_read s1 k1
      by_cases k2 : D.read e = D.read d
      · rw [watch_same _ k2]
        by_cases k3 : D.read f = D.read c
        · rw [watch_same _ k3, watch_new _ (by rw [k2]; exact k1), k2]; exact .refl _ _
        · rw [watch_new _ k3]
          obtain ⟨_, y3⟩ := steps_read s3 k3
          by_cases k4 : D.read e = D.read f
          · rw [watch_same _ k4, ← k2, k4]; exact .refl _ _
          · obtain ⟨_, y4⟩ := steps_read s4 k4
            rcases s2 with ⟨x, _⟩ | ⟨_, x⟩
            · rw [k2] at x; exact absurd x (F.irr _)
            · unfold Next at x; omega
      · rw [watch_new _ k2]
        obtain ⟨x2, y2⟩ := steps_read s2 k2
        by_cases k3 : D.read f = D.read c
        · rw [watch_same _ k3]
          by_cases k4 : D.read e = D.read f
          · rw [watch_same _ (k4.trans k3), k4, k3]; exact back α ld s1 k1
          · obtain ⟨_, y4⟩ := steps_read s4 k4
            rcases s3 with ⟨x, _⟩ | ⟨_, x⟩
            · rw [k3] at x; exact absurd x (F.irr _)
            · unfold Next at x; omega
        · rw [watch_new _ k3]
          obtain ⟨x3, y3⟩ := steps_read s3 k3
          by_cases k4 : D.read e = D.read f
          · rcases s4 with ⟨x, _⟩ | ⟨_, x⟩
            · rw [k4] at x; exact absurd x (F.irr _)
            · unfold Next at x; omega
          · rw [watch_new _ k4]
            exact .square _ (legal_shown ld) (legal_shown le) (legal_shown lf) x1 x2 x3
              (steps_read s4 k4).1

/-- **The dial theorem.** One more bar whose ranges fit plays the board of all places with a
    nonempty range exactly. -/
theorem dial_plays (F : Fits sY M lo hi) :
    Plays (D.step sY) (D.legal M lo hi) sY (Dial.shown M lo hi) D.read := by
  have keep : ∀ {P : X → Prop} c d, P c → P d → D.step sY c d → D.step sY c d :=
    fun _ _ _ _ h => h
  refine ⟨legal_shown, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h
    exact ⟨D.put y (lo y), put_legal h.1 (Nat.le_refl _) h.2, D.read_put _ _⟩
  · rintro c d _ _ (⟨s, _⟩ | ⟨s, _⟩)
    · exact Or.inr s
    · exact Or.inl s
  · intro c y hc hy s
    have pc := legal_shown hc
    have b1 := F.edge pc hy s
    have b2 := F.edge hy pc (F.sym s)
    have m := pc.2
    have m1 := hy.2
    have l : D.legal M lo hi (D.put (D.read c) (max (lo (D.read c)) (lo y))) :=
      put_legal pc.1 (by omega) (by omega)
    have l1 : D.legal M lo hi (D.put y (max (lo (D.read c)) (lo y))) :=
      put_legal hy.1 (by omega) (by omega)
    refine ⟨_, _, (fibre_tree F pc).joined ⟨hc, rfl⟩ ⟨l, D.read_put _ _⟩, Or.inl ?_, l1,
      D.read_put _ _⟩
    rw [D.read_put, D.read_put, D.dial_put, D.dial_put]
    exact ⟨s, rfl⟩
  · intro c d hc hd e
    exact (fibre_tree F (legal_shown hc)).joined ⟨hc, rfl⟩ ⟨hd, e.symm⟩
  · intro c c' d s s' e ne
    have a := steps_read s (Ne.symm ne)
    have b := steps_read s' (by rw [← e]; exact Ne.symm ne)
    exact D.ext e (a.2.trans b.2.symm)
  · intro S c d α β h k
    have i1 : ∀ c, D.legal M lo hi c ∧ S (D.read c) → D.legal (fun y => M y ∧ S y) lo hi c :=
      fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have i2 : ∀ c, D.legal (fun y => M y ∧ S y) lo hi c → D.legal M lo hi c ∧ S (D.read c) :=
      fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have j1 : ∀ y, Dial.shown M lo hi y ∧ S y → Dial.shown (fun y => M y ∧ S y) lo hi y :=
      fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have j2 : ∀ y, Dial.shown (fun y => M y ∧ S y) lo hi y → Dial.shown M lo hi y ∧ S y :=
      fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have same : ∀ {y z : Y} {P : Y → Prop}, P y → P z → sY y z → sY y z := fun _ _ h => h
    constructor
    · intro H
      exact (down (F.part S) (H.mono i1 keep h.first) (i1 _ h.first)).mono j2
        (fun _ _ _ _ h => h) (j1 _ ⟨legal_shown h.first.1, h.first.2⟩)
    · intro H
      exact (up (F.part S) (H.mono j1 (fun _ _ _ _ h => h) ⟨legal_shown h.first.1, h.first.2⟩)
        rfl (h.mono i1 keep) (k.mono i1 keep) rfl rfl).mono i2 keep (i1 _ h.first)

end One
end HiddenSlider
