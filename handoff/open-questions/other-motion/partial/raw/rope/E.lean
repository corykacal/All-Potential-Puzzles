-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import D

namespace ThickRope
open Motion

variable {P V K : Type}

/-! #### How many ropes there are -/

/-- All ways in which the rope can lie, from lists of the next places. -/
def ways (next : V → List V) (b : V) : Nat → List (List V)
  | 0 => [[b]]
  | n + 1 => (ways next b n).bind fun l => l :: (next (l.headD b)).map (· :: l)

theorem ways_length (next : V → List V) (b : V) (d : Nat) (few : ∀ v, (next v).length ≤ d) :
    ∀ n, (ways next b n).length ≤ (d + 1) ^ n
  | 0 => by simp [ways]
  | n + 1 => by
    have go : ∀ (ls : List (List V)),
        (ls.bind fun l => l :: (next (l.headD b)).map (· :: l)).length ≤ ls.length * (d + 1) := by
      intro ls
      induction ls with
      | nil => simp
      | cons l ls ih =>
        have := few (l.headD b)
        simp only [List.bind_cons, List.length_append, List.length_cons, List.length_map,
          Nat.succ_mul] at ih ⊢
        omega
    exact Nat.le_trans (go _) (by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (ways_length next b d few n))

theorem ways_complete {door : V → V → Prop} {law : Law V} {next : V → List V} {b : V}
    (all : ∀ v w, door v w → w ∈ next v) : ∀ n l, Laid door law b l → l.length ≤ n + 1 →
      l ∈ ways next b n
  | 0, _, h, le => by
    cases h with
    | start => exact List.mem_singleton.2 rfl
    | pay => simp at le
  | n + 1, _, h, le => by
    simp only [ways, List.mem_bind]
    cases h with
    | start =>
      exact ⟨[b], ways_complete (law := law) all n _ .start (by simp), List.mem_cons_self _ _⟩
    | @pay v w l h d _ =>
      refine ⟨v :: l, ways_complete all n _ h (by simpa using le), List.mem_cons_of_mem _ ?_⟩
      exact List.mem_map.2 ⟨w, all _ _ d, rfl⟩

/-- **A rope of length `L` has at most `(d + 1) ^ L` states** in a room with at most `d` doors at
each place. The room may have any number of places. -/
theorem ropes_at_most (R : Room V P) (law : Law V) (L d : Nat) (next : V → List V)
    (all : ∀ v w, R.door v w → w ∈ next v) (few : ∀ v, (next v).length ≤ d) :
    ∃ l : Listed (tether R law L).State, l.all.length ≤ (d + 1) ^ L := by
  letI := Classical.propDecidable
  refine ⟨⟨(ways next R.hole L).filterMap fun l =>
    if h : Laid R.door law R.hole l ∧ l.length ≤ L + 1 then some ⟨l, h⟩ else none, ?_⟩, ?_⟩
  · intro ⟨l, h⟩
    exact List.mem_filterMap.2 ⟨l, ways_complete all L l h.1 h.2, by simp only [dif_pos h]⟩
  · exact Nat.le_trans (List.length_filterMap_le _ _) (ways_length next _ d few L)

/-- A ring on a rope in a room with finitely many places has finitely many states. -/
theorem tether_listed [Listed V] (R : Room V P) (law : Law V) (L : Nat) :
    Nonempty (Listed (tether R law L).State) :=
  let ⟨l, _⟩ := ropes_at_most R law L (size V) (fun _ => Listed.all)
    (fun _ w _ => Listed.complete w) fun _ => Nat.le_refl _
  ⟨l⟩

/-! #### The exact theorem -/

theorem pull_in {R : Room V P} {law : Law V} {L : Nat} : ∀ (l : List V)
    (h : Laid R.door law R.hole l ∧ l.length ≤ L + 1),
    ∃ k, (tether R law L).Play ⟨l, h⟩ k ⟨[R.hole], .start, by simp⟩
  | [], h => absurd rfl h.1.ne_nil
  | [v], h => by
    obtain ⟨m, e⟩ := h.1.last
    have e : v = R.hole := by
      cases m with
      | nil => exact (List.cons.inj e).1
      | cons x m => simp at e
    subst e
    exact ⟨0, .stay⟩
  | v :: u :: l, h => by
    have h' : Laid R.door law R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
      ⟨Laid.suffix (m := [v]) h.1, Nat.le_trans (Nat.le_succ _) h.2⟩
    obtain ⟨k, p⟩ := pull_in (u :: l) h'
    obtain ⟨j, q, _⟩ := Mech.Play.one (M := tether R law L) (a := ⟨v :: u :: l, h⟩)
      (b := ⟨u :: l, h'⟩) (.inr ⟨v, rfl⟩)
    exact ⟨_, q.trans p⟩

/-- What a puzzle needs to be a ring on a rope. It has finitely many positions and at least one, its
moves can be reversed, all positions are joined, and there is no round tour. -/
structure Loopless (Z : Puzzle P) : Prop where
  finite : Nonempty (Listed P)
  some : Nonempty P
  reversible : Reversible Z
  connected : Connected Z
  free : ¬ Loop Z

/-- **Exactly the puzzles without a loop.** A puzzle is a ring on a rope in a room with finitely
many places if and only if it is finite, connected, reversible and without a round tour. This holds
for every law that says where the rope fits. A thick rope, that fits once into each place, is
already enough for all of them. -/
theorem ring_on_rope (Z : Puzzle P) :
    ((∃ (V : Type) (_ : Listed V) (R : Room V P) (law : Law V) (L : Nat),
      (tether R law L).Is Z) ↔ Loopless Z) ∧
    (Loopless Z → ∃ (V : Type) (_ : Listed V) (R : Room V P) (L : Nat),
      (tether R Thick L).Is Z) := by
  have thick : Loopless Z → ∃ (V : Type) (_ : Listed V) (R : Room V P) (L : Nat),
      (tether R Thick L).Is Z := by
    intro ⟨⟨fin⟩, ⟨b⟩, rev, con, free⟩
    exact ⟨P, fin, Room.of Z rev b, size P, one_rope rev con free b⟩
  refine ⟨⟨?_, fun h => ?_⟩, thick⟩
  · intro ⟨V, fin, R, law, L, is⟩
    have rev : Reversible Z := by
      intro p q m
      obtain ⟨s, e⟩ := is.shows p
      obtain ⟨t, play, e'⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
      have r := (is.same t 1 p).1 ⟨s, play.back (tether_fair R law L), e⟩
      rw [e'] at r
      cases r with | move r m => cases r with | stay => exact m
    obtain ⟨l⟩ := tether_listed R law L
    refine ⟨⟨⟨l.all.map (tether R law L).look, fun p => ?_⟩⟩, ⟨R.sign R.hole⟩, rev, ?_,
      no_loop is rev⟩
    · obtain ⟨s, e⟩ := is.shows p
      exact List.mem_map.2 ⟨s, l.complete s, e⟩
    · intro p q
      obtain ⟨⟨s, hs⟩, e⟩ := is.shows p
      obtain ⟨⟨t, ht⟩, e'⟩ := is.shows q
      obtain ⟨j, a⟩ := pull_in s hs
      obtain ⟨k, b⟩ := pull_in t ht
      refine ⟨_, e ▸ (is.same _ _ _).1 ⟨_, a.trans (b.back (tether_fair R law L)), e'⟩⟩
  · obtain ⟨V, fin, R, L, is⟩ := thick h
    exact ⟨V, fin, R, Thick, L, is⟩

/-! #### How much a rope remembers -/

section clear
variable {R : Room V V} {L : Nat}

theorem always_turns (clear : R.sign = id) {s t : (tether R Thick L).State}
    (h : (tether R Thick L).step s t) :
    (tether R Thick L).look t ≠ (tether R Thick L).look s := by
  have up : ∀ (a b : List V) w, Laid R.door Thick R.hole a → Laid R.door Thick R.hole b →
      b = w :: a → b.headD R.hole ≠ a.headD R.hole := by
    intro a b w ha hb e
    rw [e] at hb ⊢
    obtain ⟨u, l, ea⟩ := List.exists_cons_of_ne_nil ha.ne_nil
    subst ea
    cases hb with
    | pay _ _ n => exact fun x => n (by rw [show w = u from x]; exact List.mem_cons_self _ _)
  simp only [tether, clear, id]
  rcases h with ⟨w, h⟩ | ⟨w, h⟩
  · exact up _ _ w s.2.1 t.2.1 h
  · exact (up _ _ w t.2.1 s.2.1 h).symm

theorem play_length (clear : R.sign = id) {s t : (tether R Thick L).State} {k : Nat}
    (p : (tether R Thick L).Play s k t) :
    s.1.length ≤ t.1.length + k ∧ (k = 0 → s = t) ∧ (k = 1 → (tether R Thick L).step s t) := by
  induction p with
  | stay => exact ⟨Nat.le_refl _, fun _ => rfl, fun h => absurd h (by decide)⟩
  | still _ h e _ => exact absurd e (always_turns clear h)
  | @turn k b c _ h _ ih =>
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), fun one => ?_⟩
    · have := ih.1
      rcases h with ⟨w, h⟩ | ⟨w, h⟩
      · rw [h, List.length_cons]; omega
      · rw [h, List.length_cons] at this; omega
    · rw [ih.2.1 (by omega)]; exact h

/-- Only the rope that is pulled in ends at the hole. -/
theorem home_length (clear : R.sign = id) {s : (tether R Thick L).State}
    (h : (tether R Thick L).look s = R.hole) : s.1.length = 1 := by
  obtain ⟨⟨s, hs, _⟩, e⟩ : {x // x = s} := ⟨s, rfl⟩
  subst e
  simp only [tether, clear, id] at h
  obtain ⟨m, e⟩ := hs.last
  cases m with
  | nil => show s.length = 1; rw [e]; rfl
  | cons x m =>
    exfalso
    have nd := hs.nodup
    rw [e] at nd h
    have h : x = R.hole := h
    exact (List.nodup_cons.1 nd).1 (by rw [h]; simp)

theorem pull_exact (clear : R.sign = id) : ∀ (l : List V)
    (h : Laid R.door Thick R.hole l ∧ l.length ≤ L + 1),
    (tether R Thick L).Play ⟨l, h⟩ (l.length - 1) ⟨[R.hole], .start, by simp⟩
  | [], h => absurd rfl h.1.ne_nil
  | [v], h => by
    obtain ⟨m, e⟩ := h.1.last
    have e : v = R.hole := by
      cases m with
      | nil => exact (List.cons.inj e).1
      | cons x m => simp at e
    subst e
    exact .stay
  | v :: u :: l, h => by
    have h' : Laid R.door Thick R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
      ⟨Laid.suffix (m := [v]) h.1, Nat.le_trans (Nat.le_succ _) h.2⟩
    have st : (tether R Thick L).step ⟨v :: u :: l, h⟩ ⟨u :: l, h'⟩ := .inr ⟨v, rfl⟩
    have q := (Mech.Play.turn (M := tether R Thick L) .stay st (always_turns clear st)).trans
      (pull_exact clear (u :: l) h')
    have e : 0 + 1 + ((u :: l).length - 1) = (v :: u :: l).length - 1 := by
      simp only [List.length_cons]; omega
    rwa [e] at q

/-- With a thick rope in a room where all signs differ, the way the rope lies can be found out. Two
different ropes are never twins. -/
theorem twins_eq (clear : R.sign = id) : ∀ (n : Nat) (s t : (tether R Thick L).State),
    s.1.length = n → Twins (tether R Thick L) s t → s = t := by
  have le : ∀ (M : Mech V) (_ : M = tether R Thick L) (s t : (tether R Thick L).State),
      Twins (tether R Thick L) s t → t.1.length ≤ s.1.length := by
    intro _ _ s t ⟨rel, m, r⟩
    obtain ⟨t', q, r'⟩ := m.forth r (pull_exact clear s.1 s.2)
    have one := home_length clear ((m.look r').trans (by simp only [tether, clear, id]; rfl))
    have := (play_length clear q).1
    have pos := List.length_pos.2 s.2.1.ne_nil
    omega
  have same : ∀ (s t : (tether R Thick L).State), Twins (tether R Thick L) s t →
      t.1.length = s.1.length := fun s t h =>
    Nat.le_antisymm (le _ rfl s t h) (le _ rfl t s (let ⟨_, m, r⟩ := h; ⟨_, m.symm, r⟩))
  intro n
  induction n with
  | zero => intro s _ h; exact absurd (List.length_eq_zero.1 h) s.2.1.ne_nil
  | succ n ih =>
    intro s t h tw
    have len := same s t tw
    obtain ⟨rel, m, r⟩ := tw
    have look := m.look r
    obtain ⟨⟨s, hs⟩, es⟩ : {x // x = s} := ⟨s, rfl⟩
    obtain ⟨⟨t, ht⟩, et⟩ : {x // x = t} := ⟨t, rfl⟩
    subst es
    subst et
    simp only [tether, clear, id] at look
    match s, hs, t, ht, h, len, look, r with
    | [], hs, _, _, _, _, _, _ => exact absurd rfl hs.1.ne_nil
    | _, _, [], ht, _, _, _, _ => exact absurd rfl ht.1.ne_nil
    | [v], _, [w], _, _, _, look, _ =>
      have look : w = v := look
      subst look; rfl
    | [_], _, _ :: _ :: _, _, _, len, _, _ => simp at len
    | _ :: _ :: _, _, [_], _, _, len, _, _ => simp at len
    | v :: u :: l, hs, w :: x :: k, ht, h, len, look, r =>
      have look : w = v := look
      have h' : Laid R.door Thick R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
        ⟨Laid.suffix (m := [v]) hs.1, Nat.le_trans (Nat.le_succ _) hs.2⟩
      have st : (tether R Thick L).step ⟨v :: u :: l, hs⟩ ⟨u :: l, h'⟩ := .inr ⟨v, rfl⟩
      obtain ⟨t', q, r'⟩ := m.forth r (.turn .stay st (always_turns clear st))
      have same' := same _ _ ⟨rel, m, r'⟩
      have e := ih _ t' (by simpa using h) ⟨rel, m, r'⟩
      have st' := (play_length clear q).2.2 rfl
      simp only [List.length_cons] at len same'
      rcases st' with ⟨y, st'⟩ | ⟨y, st'⟩
      · have := congrArg List.length st'
        simp only [List.length_cons] at this
        omega
      · rw [← e] at st'
        apply Subtype.ext
        show v :: u :: l = w :: x :: k
        have := (List.cons.inj st').2
        rw [look, this]

/-- **A rope can't be replaced by fewer states than it has.** Whatever plays like a ring on a thick
rope in a room where every place shows its own sign has at least as many states as there are ways
for the rope to lie. -/
theorem every_rope_counts (clear : R.sign = id) (F : Mech V) (fin : Listed F.State)
    (like : Alike (tether R Thick L) F) (ropes : List (List V)) (diff : ropes.Nodup)
    (laid : ∀ l ∈ ropes, Laid R.door Thick R.hole l ∧ l.length ≤ L + 1) :
    ropes.length ≤ fin.all.length := by
  obtain ⟨rel, m, tot, _⟩ := like
  have go : ∀ (ropes : List (List V)) (all : List F.State), ropes.Nodup →
      (∀ l ∈ ropes, ∃ (h : Laid R.door Thick R.hole l ∧ l.length ≤ L + 1) (f : F.State),
        f ∈ all ∧ rel ⟨l, h⟩ f) → ropes.length ≤ all.length := by
    intro ropes
    induction ropes with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons l ropes ih =>
      intro all nd h
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨hl, f, hf, rf⟩ := h l (List.mem_cons_self _ _)
      obtain ⟨a, b, e⟩ := List.append_of_mem hf
      have := ih (a ++ b) n2 (by
        intro l' hl'
        obtain ⟨hk, g, hg, rg⟩ := h l' (List.mem_cons_of_mem _ hl')
        refine ⟨hk, g, ?_, rg⟩
        rw [e] at hg
        rcases List.mem_append.1 hg with hg | hg
        · exact List.mem_append_left _ hg
        · rcases List.mem_cons.1 hg with hg | hg
          · exfalso
            subst hg
            have := twins_eq clear _ _ _ rfl ⟨_, m.trans m.symm, g, rf, rg⟩
            exact n1 (by rw [show l = l' from congrArg Subtype.val this]; exact hl')
          · exact List.mem_append_right _ hg)
      rw [e]
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
  exact go ropes fin.all diff fun l h =>
    ⟨laid l h, (tot ⟨l, laid l h⟩).choose, fin.complete _, (tot ⟨l, laid l h⟩).choose_spec⟩

end clear

end ThickRope
#print axioms ThickRope.ring_on_rope
#print axioms ThickRope.ropes_at_most
#print axioms ThickRope.every_rope_counts
