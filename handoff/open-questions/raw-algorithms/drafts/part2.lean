-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! #### The ring of two-faced discs attains the price -/

/-- `n` two-faced discs in a row, the newest first. -/
def Discs : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Discs n

def Discs.init : {n : Nat} → Discs (n + 1) → Discs n
  | 0, _ => ()
  | _ + 1, (c, r) => (c, init r)

def Discs.last : {n : Nat} → Discs (n + 1) → Bool
  | 0, (c, _) => c
  | _ + 1, (_, r) => last r

def Discs.snoc : {n : Nat} → Discs n → Bool → Discs (n + 1)
  | 0, _, a => (a, ())
  | _ + 1, (c, r), a => (c, snoc r a)

theorem Discs.init_snoc : ∀ {n : Nat} (r : Discs n) (a : Bool), (r.snoc a).init = r
  | 0, _, _ => rfl
  | _ + 1, (c, r), a => congrArg (Prod.mk c) (init_snoc r a)

theorem Discs.last_snoc : ∀ {n : Nat} (r : Discs n) (a : Bool), (r.snoc a).last = a
  | 0, _, _ => rfl
  | _ + 1, (_, r), a => last_snoc r a

theorem Discs.snoc_last : ∀ {n : Nat} (x : Discs (n + 1)), x.init.snoc x.last = x
  | 0, (_, ()) => rfl
  | _ + 1, (c, r) => congrArg (Prod.mk c) (snoc_last r)

/-- The number of white discs in a row at the gate. -/
def Discs.run : {n : Nat} → Discs n → Nat
  | 0, _ => 0
  | _ + 1, (c, r) => if c then run r + 1 else 0

theorem Discs.run_le : ∀ {n : Nat} (x : Discs n), x.run ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, (c, r) => by
    have := run_le r
    cases c <;> simp [run]
    exact this

theorem Discs.run_init : ∀ {n : Nat} (x : Discs (n + 1)), x.init.run = min n x.run
  | 0, x => by simp [run]
  | n + 1, (c, r) => by
    have := run_init r
    cases c
    · simp [run, init]
    · simp only [run, init, if_pos, this]
      omega

def Discs.fill (b : Bool) : (n : Nat) → Discs n
  | 0 => ()
  | n + 1 => (b, fill b n)

theorem Discs.run_black : ∀ n, (fill false n).run = 0
  | 0 => rfl
  | _ + 1 => rfl

def Discs.all : (n : Nat) → List (Discs n)
  | 0 => [()]
  | n + 1 => (all n).map (Prod.mk true) ++ (all n).map (Prod.mk false)

theorem Discs.all_length : ∀ n, (all n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [all, List.length_append, List.length_map, all_length n]; omega

theorem Discs.all_mem : ∀ {n : Nat} (x : Discs n), x ∈ all n
  | 0, () => List.mem_cons_self _ _
  | n + 1, (c, r) => by
    cases c
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r, all_mem r, rfl⟩))
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨r, all_mem r, rfl⟩))

theorem Discs.all_nodup : ∀ n, (all n).Nodup
  | 0 => List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩
  | n + 1 => by
    refine nodup_join (nodup_map (fun x y e => (Prod.mk.inj e).2) (all_nodup n))
      (nodup_map (fun x y e => (Prod.mk.inj e).2) (all_nodup n)) ?_
    intro a h1 h2
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, _, e⟩ := List.mem_map.1 h2
    exact absurd (Prod.mk.inj e).1 (by decide)

def discs (n : Nat) : Listing (Discs n) := ⟨Discs.all n, Discs.all_nodup n, Discs.all_mem⟩

/-- Two buttons. Both turn the ring by one place, so the last disc passes the gate and becomes the
first. Button 1 also flips it at the gate. -/
def ring (n : Nat) : Twisty (Discs (n + 1)) 2 where
  press b x := (xor x.last (b.val == 1), x.init)
  undo b x := x.2.snoc (xor x.1 (b.val == 1))
  undo_press b x := by
    show x.init.snoc (xor (xor x.last _) _) = x
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Discs.snoc_last]
  press_undo b x := by
    show (xor (x.2.snoc _).last _, (x.2.snoc _).init) = x
    rw [Discs.last_snoc, Discs.init_snoc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rfl

theorem ring_run (n : Nat) (b : Fin 2) (x : Discs (n + 1)) :
    ((ring n).press b x).run =
      if xor x.last (b.val == 1) then min (x.run + 1) (n + 1) else 0 := by
  show (if _ then x.init.run + 1 else 0) = _
  rw [Discs.run_init]
  split
  · exact (by omega : ∀ a : Nat, min n a + 1 = min (a + 1) (n + 1)) _
  · rfl

/-- **The ring is fairly the ladder.** -/
theorem ring_ladder (n : Nat) :
    Fair ((ring n).puzzle (Discs.fill false _) fun x => x.run = n + 1) (ladder (n + 1))
      (fun x i => x.run = i.val) where
  start := Discs.run_black _
  goal x p h := by show x.run = n + 1 ↔ p.val = n + 1; rw [h]
  forth := by
    rintro x p _ h ⟨b, rfl⟩
    have e := ring_run n b x
    refine ⟨⟨((ring n).press b x).run, Nat.lt_succ_of_le (Discs.run_le _)⟩, ?_, rfl⟩
    show ((ring n).press b x).run = 0 ∨ ((ring n).press b x).run = min (p.val + 1) (n + 1)
    simp only [e, ← h]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  back := by
    intro x p p' h m
    have pick : ∀ c : Bool, ∃ b : Fin 2, xor x.last (b.val == 1) = c := by
      intro c
      cases x.last <;> cases c
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    rcases m with m | m
    · obtain ⟨b, hb⟩ := pick false
      exact ⟨_, ⟨b, rfl⟩, by rw [ring_run, hb, m]; rfl⟩
    · obtain ⟨b, hb⟩ := pick true
      exact ⟨_, ⟨b, rfl⟩, by rw [ring_run, hb, m, h]; rfl⟩

/-- **Exactly `2 ^ n`.** A box of two always possible and undoable buttons, every press a move, that
is fairly the ladder with `n` rungs, exists with `m` positions only if `m` is at least `2 ^ n`, and
it exists with `2 ^ n` positions. Without the demand that a press can be undone `n + 1` positions
are enough, since climb and drop are two such buttons on the ladder itself. -/
theorem reset_exact (n : Nat) :
    (∀ (X : Type) (L : Listing X) (B : Twisty X 2) (s : X) (g : X → Prop)
      (R : X → Fin (n + 1) → Prop), Fair (B.puzzle s g) (ladder n) R → 2 ^ n ≤ L.all.length) ∧
    ∃ (X : Type) (L : Listing X) (B : Twisty X 2) (s : X) (g : X → Prop)
      (R : X → Fin (n + 1) → Prop), L.all.length = 2 ^ n ∧ Fair (B.puzzle s g) (ladder n) R := by
  refine ⟨fun X L B s g R F => by simpa using reset_price B L s g R F, ?_⟩
  match n with
  | 0 =>
    refine ⟨Unit, ⟨[()], List.nodup_cons.2 ⟨List.not_mem_nil _, List.Pairwise.nil⟩,
      fun _ => List.mem_cons_self _ _⟩, ⟨fun _ x => x, fun _ x => x, fun _ _ => rfl, fun _ _ => rfl⟩,
      (), fun _ => True, fun _ _ => True, rfl, trivial, ?_, ?_, ?_⟩
    · intro _ p _
      have : p.val = 0 := by omega
      exact ⟨fun _ => this, fun _ => trivial⟩
    · intro _ _ _ _ _; exact ⟨0, Or.inl rfl, trivial⟩
    · intro _ _ _ _ _; exact ⟨(), ⟨0, rfl⟩, trivial⟩
  | n + 1 => exact ⟨_, discs (n + 1), ring n, _, _, _, Discs.all_length _, ring_ladder n⟩
