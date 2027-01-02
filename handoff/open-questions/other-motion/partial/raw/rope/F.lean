-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import E

namespace ThickRope
open Motion

variable {P V K : Type}

/-! #### A row of posts -/

/-- One half of the doors in the row of posts. The places 0, 3, 6 and so on are in the row. Post
number `i` stands between place `3 i` and place `3 i + 3`. Place `3 i + 1` is on its left side and
place `3 i + 2` on its right side. -/
def Half (a b : Nat) : Prop :=
  (a % 3 = 0 ∧ (b = a + 1 ∨ b = a + 2)) ∨ (a % 3 = 1 ∧ b = a + 2) ∨ (a % 3 = 2 ∧ b = a + 1)

/-- The room with `n` posts in a row. It has `3 n + 1` places and each one shows its own sign. -/
def posts (n : Nat) : Room (Fin (3 * n + 1)) (Fin (3 * n + 1)) where
  door v w := Half v.1 w.1 ∨ Half w.1 v.1
  both _ _ h := h.symm
  hole := ⟨0, by omega⟩
  sign := id

/-- At most four doors lead away from a place. -/
def nearby (n : Nat) (v : Fin (3 * n + 1)) : List (Fin (3 * n + 1)) :=
  [v.1 + 1, v.1 + 2, v.1 - 1, v.1 - 2].filterMap fun w =>
    if h : w < 3 * n + 1 then some ⟨w, h⟩ else none

/-- The ropes that run past the first `k` posts, each of them on the left or on the right. -/
def lanes (n : Nat) : (k : Nat) → k ≤ n → List (List (Fin (3 * n + 1)))
  | 0, _ => [[⟨0, by omega⟩]]
  | k + 1, h => (lanes n k (by omega)).bind fun l =>
      [⟨3 * k + 3, by omega⟩ :: ⟨3 * k + 1, by omega⟩ :: l,
       ⟨3 * k + 3, by omega⟩ :: ⟨3 * k + 2, by omega⟩ :: l]

theorem bind_two {α : Type} (a b c : α) (ne : b ≠ c) : ∀ ls : List (List α),
    (ls.bind fun l => [a :: b :: l, a :: c :: l]).length = 2 * ls.length ∧
    (ls.Nodup → (ls.bind fun l => [a :: b :: l, a :: c :: l]).Nodup)
  | [] => by simp
  | l :: ls => by
    obtain ⟨len, nd⟩ := bind_two a b c ne ls
    have out : ∀ d, l ∉ ls → a :: d :: l ∉ ls.bind fun l => [a :: b :: l, a :: c :: l] := by
      intro d n h
      obtain ⟨l', hl, h⟩ := List.mem_bind.1 h
      rcases List.mem_cons.1 h with h | h
      · exact n (by rw [(List.cons.inj (List.cons.inj h).2).2]; exact hl)
      · rw [(List.cons.inj (List.cons.inj (List.mem_singleton.1 h)).2).2] at n
        exact n hl
    constructor
    · simp only [List.bind_cons, List.length_append, len, List.length_cons, List.length_nil]
      omega
    · intro h
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 h
      show (_ :: _ :: _).Nodup
      refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨out c n1, nd n2⟩⟩
      rcases List.mem_cons.1 h with h | h
      · exact ne (List.cons.inj (List.cons.inj h).2).1
      · exact out b n1 h

theorem lanes_count (n : Nat) : ∀ k h, (lanes n k h).length = 2 ^ k ∧ (lanes n k h).Nodup
  | 0, _ => by simp [lanes]
  | k + 1, h => by
    obtain ⟨len, nd⟩ := lanes_count n k (by omega)
    obtain ⟨len', nd'⟩ := bind_two (⟨3 * k + 3, by omega⟩ : Fin (3 * n + 1)) ⟨3 * k + 1, by omega⟩
      ⟨3 * k + 2, by omega⟩ (by simp) (lanes n k (by omega))
    exact ⟨by rw [lanes, len', len, Nat.pow_succ, Nat.mul_comm], nd' nd⟩

theorem lanes_laid (n : Nat) : ∀ k h, ∀ l ∈ lanes n k h,
    Laid (posts n).door Thick (posts n).hole l ∧ l.length = 2 * k + 1 ∧
      (∃ m, l = ⟨3 * k, by omega⟩ :: m) ∧ ∀ x ∈ l, x.1 ≤ 3 * k
  | 0, _, l, hl => by
    rw [List.mem_singleton.1 hl]
    refine ⟨.start, rfl, ⟨[], rfl⟩, fun x hx => ?_⟩
    rw [List.mem_singleton.1 hx]
    exact Nat.le_refl _
  | k + 1, h, l, hl => by
    obtain ⟨l', hl', e⟩ := List.mem_bind.1 hl
    obtain ⟨laid, len, ⟨m, top⟩, low⟩ := lanes_laid n k (by omega) l' hl'
    have go : ∀ (d : Nat) (hd : d = 3 * k + 1 ∨ d = 3 * k + 2),
        l = ⟨3 * k + 3, by omega⟩ :: ⟨d, by omega⟩ :: l' →
        Laid (posts n).door Thick (posts n).hole l ∧ l.length = 2 * (k + 1) + 1 ∧
          (∃ m, l = ⟨3 * (k + 1), by omega⟩ :: m) ∧ ∀ x ∈ l, x.1 ≤ 3 * (k + 1) := by
      intro d hd e
      refine ⟨?_, ?_, ⟨_, e⟩, ?_⟩
      · rw [e]
        refine .pay ?_ ?_ ?_
        · rw [top] at laid ⊢
          refine .pay laid (.inl ?_) ?_
          · show Half (3 * k) d
            exact .inl ⟨by omega, by omega⟩
          · rw [← top]
            intro h
            have := low _ h
            simp only at this
            omega
        · refine .inl ?_
          show Half d (3 * k + 3)
          unfold Half
          omega
        · intro h
          rcases List.mem_cons.1 h with h | h
          · have := congrArg Fin.val h
            simp only at this
            omega
          · have := low _ h
            simp only at this
            omega
      · rw [e]
        simp only [List.length_cons, len]
        omega
      · intro x hx
        rw [e] at hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact Nat.le_refl _
        · rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; simp only; omega
          · have := low _ hx
            omega
    rcases List.mem_cons.1 e with e | e
    · exact go _ (.inl rfl) e
    · exact go _ (.inr rfl) (List.mem_singleton.1 e)

/-- **One rope remembers one bit for each post.** Take the room with `n` posts in a row, `3 n + 1`
places and at most four doors at each place, and a ring on a thick rope that runs through `2 n`
doors. Whatever plays like this ring has at least `2 ^ n` states. Some finite mechanism with at most
`5 ^ (2 n)` states does it. -/
theorem rope_memory (n : Nat) :
    (∀ (F : Mech (Fin (3 * n + 1))) (fin : Listed F.State),
      Alike (tether (posts n) Thick (2 * n)) F → 2 ^ n ≤ fin.all.length) ∧
    (∃ (F : Mech (Fin (3 * n + 1))) (fin : Listed F.State),
      Alike (tether (posts n) Thick (2 * n)) F ∧ fin.all.length ≤ 5 ^ (2 * n)) := by
  constructor
  · intro F fin like
    obtain ⟨len, nd⟩ := lanes_count n n (Nat.le_refl _)
    rw [← len]
    refine every_rope_counts rfl F fin like _ nd fun l hl => ?_
    obtain ⟨a, b, _⟩ := lanes_laid n n (Nat.le_refl _) l hl
    exact ⟨a, by omega⟩
  · obtain ⟨fin, le⟩ := ropes_at_most (posts n) Thick (2 * n) 4 (nearby n) (by
      intro v w h
      have h : Half v.1 w.1 ∨ Half w.1 v.1 := h
      unfold Half at h
      refine List.mem_filterMap.2 ⟨w.1, ?_, by rw [dif_pos w.2]⟩
      simp only [List.mem_cons, List.mem_singleton]
      omega) (fun v => List.length_filterMap_le _ _)
    exact ⟨_, fin, Alike.refl _, le⟩

/-- The same with the ring at the far end of the row all the time. There are `2 ^ n` states that
look alike, and no two of them are twins. -/
theorem same_place (n : Nat) : ∃ ropes : List (tether (posts n) Thick (2 * n)).State,
    ropes.length = 2 ^ n ∧ ropes.Nodup ∧
      (∀ s ∈ ropes, (tether (posts n) Thick (2 * n)).look s = ⟨3 * n, by omega⟩) ∧
      ∀ s ∈ ropes, ∀ t ∈ ropes, s ≠ t → ¬ Twins (tether (posts n) Thick (2 * n)) s t := by
  obtain ⟨len, nd⟩ := lanes_count n n (Nat.le_refl _)
  have laid := lanes_laid n n (Nat.le_refl _)
  have go : ∀ ls : List (List (Fin (3 * n + 1))), ls.Nodup → (∀ l ∈ ls, l ∈ lanes n n
      (Nat.le_refl _)) → ∃ ropes : List (tether (posts n) Thick (2 * n)).State,
      ropes.map Subtype.val = ls := by
    intro ls
    induction ls with
    | nil => intro _ _; exact ⟨[], rfl⟩
    | cons l ls ih =>
      intro nd h
      obtain ⟨r, e⟩ := ih (List.nodup_cons.1 nd).2 fun l hl => h l (List.mem_cons_of_mem _ hl)
      have hl := laid l (h l (List.mem_cons_self _ _))
      exact ⟨⟨l, hl.1, by omega⟩ :: r, by simp [e]⟩
  obtain ⟨ropes, e⟩ := go _ nd fun _ h => h
  have mem : ∀ s ∈ ropes, s.1 ∈ lanes n n (Nat.le_refl _) := fun s hs => by
    rw [← e]; exact List.mem_map_of_mem _ hs
  refine ⟨ropes, by rw [← len, ← e, List.length_map], ?_, ?_, ?_⟩
  · rw [← e] at nd
    clear len laid go e mem
    induction ropes with
    | nil => exact List.Pairwise.nil
    | cons s r ih =>
      obtain ⟨a, b⟩ := List.nodup_cons.1 nd
      exact List.nodup_cons.2 ⟨fun h => a (List.mem_map_of_mem _ h), ih b⟩
  · intro s hs
    obtain ⟨_, _, ⟨m, top⟩, _⟩ := laid _ (mem s hs)
    simp only [tether]
    rw [top]
    rfl
  · intro s _ t _ ne tw
    exact ne (twins_eq rfl _ s t rfl tw)

end ThickRope
#print axioms ThickRope.rope_memory
#print axioms ThickRope.same_place
