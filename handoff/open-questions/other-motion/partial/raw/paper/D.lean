-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace PaperLayers

/-! ### Two layers that change places alone -/

/-- At this border the face is neither joined to another one nor does it go on. -/
def Sheets.Free (S : Sheets) (e : S.Border) (a : S.Face) : Prop :=
  ¬ S.through e a ∧ ∀ b, ¬ S.fold e a b

/-- The pair of `a` and `b` is the only piece that differs. -/
def Sheets.State.Alone {S : Sheets} (s t : S.State) (a b : S.Face) : Prop :=
  (t.Below a b ↔ ¬ s.Below a b) ∧ ∀ u v, S.Overlap u v → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) →
    (t.Below u v ↔ s.Below u v)

/-- Two folds at neighboring layers cross either before or after the neighbors change places. -/
theorem neighbors_cross {a b c d : Int} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a)
    (db : d ≠ b) (cd : c ≠ d) (c1 : ¬ (a < c ∧ c < b)) (c2 : ¬ (b < c ∧ c < a))
    (d1 : ¬ (a < d ∧ d < b)) (d2 : ¬ (b < d ∧ d < a)) :
    ¬ (a < b ∧ b < c ∧ c < d) → ¬ (a < d ∧ d < c ∧ c < b) →
    ¬ (c < b ∧ b < a ∧ a < d) → ¬ (c < d ∧ d < a ∧ a < b) →
    ¬ (b < a ∧ a < d ∧ d < c) → ¬ (b < c ∧ c < d ∧ d < a) →
    ¬ (d < a ∧ a < b ∧ b < c) → ¬ (d < c ∧ c < b ∧ b < a) →
    ¬ (¬ a < b ∧ b < c ∧ c < d) → ¬ (a < d ∧ d < c ∧ c < b) →
    ¬ (c < b ∧ ¬ b < a ∧ a < d) → ¬ (c < d ∧ d < a ∧ ¬ a < b) →
    ¬ (¬ b < a ∧ a < d ∧ d < c) → ¬ (b < c ∧ c < d ∧ d < a) →
    ¬ (d < a ∧ ¬ a < b ∧ b < c) → ¬ (d < c ∧ c < b ∧ ¬ b < a) → False := by
  have o1 : (a < b ∧ ¬ b < a) ∨ (b < a ∧ ¬ a < b) := by omega
  have o2 : (c < a ∧ c < b) ∨ (a < c ∧ b < c) := by omega
  have o3 : (d < a ∧ d < b) ∨ (a < d ∧ b < d) := by omega
  have o4 : c < d ∨ d < c := by omega
  clear ab ca cb da db cd c1 c2 d1 d2
  intro s1 s2 s3 s4 s5 s6 s7 s8 t1 t2 t3 t4 t5 t6 t7 t8
  have use : ∀ {p q r : Prop}, ¬ (p ∧ q ∧ r) → p → q → r → False := fun h i j k => h ⟨i, j, k⟩
  rcases o1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases o2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases o3 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases o4 with _ | _ <;>
    first
      | (refine use s1 ?_ ?_ ?_ <;> assumption)
      | (refine use s2 ?_ ?_ ?_ <;> assumption)
      | (refine use s3 ?_ ?_ ?_ <;> assumption)
      | (refine use s4 ?_ ?_ ?_ <;> assumption)
      | (refine use s5 ?_ ?_ ?_ <;> assumption)
      | (refine use s6 ?_ ?_ ?_ <;> assumption)
      | (refine use s7 ?_ ?_ ?_ <;> assumption)
      | (refine use s8 ?_ ?_ ?_ <;> assumption)
      | (refine use t1 ?_ ?_ ?_ <;> assumption)
      | (refine use t2 ?_ ?_ ?_ <;> assumption)
      | (refine use t3 ?_ ?_ ?_ <;> assumption)
      | (refine use t4 ?_ ?_ ?_ <;> assumption)
      | (refine use t5 ?_ ?_ ?_ <;> assumption)
      | (refine use t6 ?_ ?_ ?_ <;> assumption)
      | (refine use t7 ?_ ?_ ?_ <;> assumption)
      | (refine use t8 ?_ ?_ ?_ <;> assumption)

/-- **When one piece can change alone.** Two faces can change places while all other pairs keep
their order exactly if no face lies between them, and at every border where both of them lie they
are joined to each other, or both go on, or one of them is free. -/
theorem alone_iff {S : Sheets} (s : S.State) {a b : S.Face} (o : S.Overlap a b) :
    (∃ t, s.Alone t a b) ↔
      (∀ p c, a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p →
        ¬ (s.Below a c ∧ s.Below c b) ∧ ¬ (s.Below b c ∧ s.Below c a)) ∧
      ∀ e, a ∈ S.faces (S.side e) → b ∈ S.faces (S.side e) →
        S.fold e a b ∨ (S.through e a ∧ S.through e b) ∨ S.Free e a ∨ S.Free e b := by
  have ab := o.1
  constructor
  · intro ⟨t, turn, rest⟩
    have turn' : t.Below b a ↔ ¬ s.Below b a := by
      rw [t.below_turn o, s.below_turn o, turn]
    have near : ∀ p c, a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p →
        ¬ (s.Below a c ∧ s.Below c b) ∧ ¬ (s.Below b c ∧ s.Below c a) := by
      intro p c ha hb hc
      by_cases ac : a = c
      · subst ac
        rw [s.below_iff ha ha, s.below_iff ha hb, s.below_iff hb ha]
        omega
      by_cases bc : b = c
      · subst bc
        rw [s.below_iff hb hb, s.below_iff ha hb, s.below_iff hb ha]
        omega
      have h1 := rest a c ⟨ac, p, ha, hc⟩ (fun h => bc h.2.symm) (fun h => ab h.1)
      have h2 := rest c b ⟨Ne.symm bc, p, hc, hb⟩ (fun h => ac h.1.symm) (fun h => ab h.2.symm)
      have h3 := rest b c ⟨bc, p, hb, hc⟩ (fun h => ab h.1.symm) (fun h => ac h.2.symm)
      have h4 := rest c a ⟨Ne.symm ac, p, hc, ha⟩ (fun h => ab h.2) (fun h => bc h.1.symm)
      rw [s.below_iff ha hb, t.below_iff ha hb] at turn
      rw [s.below_iff hb ha, t.below_iff hb ha] at turn'
      rw [s.below_iff ha hc, t.below_iff ha hc] at h1
      rw [s.below_iff hc hb, t.below_iff hc hb] at h2
      rw [s.below_iff hb hc, t.below_iff hb hc] at h3
      rw [s.below_iff hc ha, t.below_iff hc ha] at h4
      rw [s.below_iff ha hc, s.below_iff hc hb, s.below_iff hb hc, s.below_iff hc ha]
      omega
    refine ⟨near, fun e ha hb => ?_⟩
    -- the heights of two faces and of one joined partner before and after the change
    have facts : ∀ c, c ∈ S.faces (S.side e) → c ≠ a → c ≠ b → ∀ {h g : S.Face → Int},
        h = s.height (S.side e) → g = t.height (S.side e) →
        (g a < g b ↔ ¬ h a < h b) ∧ (g b < g a ↔ ¬ h b < h a) ∧ (g a < g c ↔ h a < h c) ∧
        (g c < g b ↔ h c < h b) ∧ (g b < g c ↔ h b < h c) ∧ (g c < g a ↔ h c < h a) ∧
        ¬ (h a < h c ∧ h c < h b) ∧ ¬ (h b < h c ∧ h c < h a) ∧ h c ≠ h a ∧ h c ≠ h b := by
      intro c hc ca cb h g eh eg
      subst eh eg
      have h1 := rest a c ⟨Ne.symm ca, _, ha, hc⟩ (fun h => cb h.2) (fun h => ab h.1)
      have h2 := rest c b ⟨cb, _, hc, hb⟩ (fun h => ca h.1) (fun h => ab h.2.symm)
      have h3 := rest b c ⟨Ne.symm cb, _, hb, hc⟩ (fun h => ab h.1.symm) (fun h => ca h.2)
      have h4 := rest c a ⟨ca, _, hc, ha⟩ (fun h => ab h.2) (fun h => cb h.1)
      have h5 := near _ c ha hb hc
      rw [s.below_iff ha hc, s.below_iff hc hb, s.below_iff hb hc, s.below_iff hc ha] at h5
      rw [s.below_iff ha hb, t.below_iff ha hb] at turn
      rw [s.below_iff hb ha, t.below_iff hb ha] at turn'
      rw [s.below_iff ha hc, t.below_iff ha hc] at h1
      rw [s.below_iff hc hb, t.below_iff hc hb] at h2
      rw [s.below_iff hb hc, t.below_iff hb hc] at h3
      rw [s.below_iff hc ha, t.below_iff hc ha] at h4
      exact ⟨turn, turn', h1, h2, h3, h4, h5.1, h5.2, s.apart _ _ _ hc ha ca,
        s.apart _ _ _ hc hb cb⟩
    have ne := s.apart _ _ _ ha hb ab
    refine Classical.byContradiction fun no => ?_
    simp only [not_or, not_and, Sheets.Free, Classical.not_forall, Classical.not_not,
      Classical.not_imp] at no
    obtain ⟨nf, both, fa, fb⟩ := no
    -- a fold at one of them and the other one that goes on
    have case1 : ∀ x y, (x = a ∧ y = b) ∨ (x = b ∧ y = a) → ∀ c, S.fold e x c → S.through e y →
        False := by
      intro x y xy c fc ty
      have hc := S.fold_here e c x (S.fold_back _ _ _ fc)
      have cx : c ≠ x := fun h => S.fold_two e x (by rw [h] at fc; exact fc)
      have cy : c ≠ y := fun h => S.through_free e y x ty
        (S.fold_back _ _ _ (by rw [h] at fc; exact fc))
      have s1 := s.pass e x c y fc ty
      have s2 := s.pass e c x y (S.fold_back _ _ _ fc) ty
      have t1 := t.pass e x c y fc ty
      have t2 := t.pass e c x y (S.fold_back _ _ _ fc) ty
      rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := facts c hc cx cy rfl rfl
        omega
      · have := facts c hc cy cx rfl rfl
        omega
    by_cases ta : S.through e a
    · obtain ⟨c, fc⟩ := fb (both ta)
      exact case1 b a (.inr ⟨rfl, rfl⟩) c fc ta
    · obtain ⟨c, fc⟩ := fa ta
      by_cases tb : S.through e b
      · exact case1 a b (.inl ⟨rfl, rfl⟩) c fc tb
      · obtain ⟨d, fd⟩ := fb tb
        have hc := S.fold_here e c a (S.fold_back _ _ _ fc)
        have hd := S.fold_here e d b (S.fold_back _ _ _ fd)
        have ca : c ≠ a := fun h => S.fold_two e a (by rw [h] at fc; exact fc)
        have db : d ≠ b := fun h => S.fold_two e b (by rw [h] at fd; exact fd)
        have cb : c ≠ b := fun h => nf (h ▸ fc)
        have da : d ≠ a := fun h => nf (S.fold_back _ _ _ (h ▸ fd))
        have c1 := facts c hc ca cb rfl rfl
        have d1 := facts d hd da db rfl rfl
        have cd : c ≠ d := fun h => ab (S.fold_one e c a b (S.fold_back _ _ _ fc)
          (h ▸ S.fold_back _ _ _ fd))
        have e1 := rest c d ⟨cd, _, hc, hd⟩ (fun h => ca h.1) (fun h => da h.2)
        have e2 := rest d c ⟨Ne.symm cd, _, hd, hc⟩ (fun h => da h.1) (fun h => ca h.2)
        rw [s.below_iff hc hd, t.below_iff hc hd] at e1
        rw [s.below_iff hd hc, t.below_iff hd hc] at e2
        have e3 := s.apart _ _ _ hc hd cd
        have fc' := S.fold_back _ _ _ fc
        have fd' := S.fold_back _ _ _ fd
        have s1 := s.nest e a c b d fc fd
        have s2 := s.nest e a c d b fc fd'
        have s3 := s.nest e c a b d fc' fd
        have s4 := s.nest e c a d b fc' fd'
        have s5 := s.nest e b d a c fd fc
        have s6 := s.nest e b d c a fd fc'
        have s7 := s.nest e d b a c fd' fc
        have s8 := s.nest e d b c a fd' fc'
        have t1 := t.nest e a c b d fc fd
        have t2 := t.nest e a c d b fc fd'
        have t3 := t.nest e c a b d fc' fd
        have t4 := t.nest e c a d b fc' fd'
        have t5 := t.nest e b d a c fd fc
        have t6 := t.nest e b d c a fd fc'
        have t7 := t.nest e d b a c fd' fc
        have t8 := t.nest e d b c a fd' fc'
        have turn := c1.1
        have turn' := c1.2.1
        obtain ⟨_, _, c3, c4, c5, c6, c7, c8, c9, c10⟩ := c1
        obtain ⟨_, _, d3, d4, d5, d6, d7, d8, d9, d10⟩ := d1
        simp only [turn, turn', c3, c4, c5, c6, d3, d4, d5, d6, e1, e2] at t1 t2 t3 t4 t5 t6 t7 t8
        exact neighbors_cross ne c9 c10 d9 d10 e3 c7 c8 d7 d8 s1 s2 s3 s4 s5 s6 s7 s8
          t1 t2 t3 t4 t5 t6 t7 t8
  · intro ⟨near, edge⟩
    let x : S.Face × S.Face → Bool := fun q => @decide (s.Below q.1 q.2) (Classical.propDecidable _)
    have hx : ∀ {u v}, x (u, v) = true ↔ s.Below u v := fun {u v} =>
      @decide_eq_true_iff _ (Classical.propDecidable _)
    let y : S.Face × S.Face → Bool := fun q =>
      if @decide ((q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a)) (Classical.propDecidable _) then !x q
      else x q
    have y1 : ∀ {u v}, (u = a ∧ v = b) ∨ (u = b ∧ v = a) → y (u, v) = !x (u, v) := fun h => by
      simp [y, h]
    have y2 : ∀ {u v}, ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → y (u, v) = x (u, v) := fun h => by
      simp only [y]
      rw [if_neg]
      simpa using h
    have xn : S.Named x := by
      intro u v q
      have := s.below_turn q
      rw [← hx, ← hx] at this
      cases e : x (u, v) <;> cases e' : x (v, u) <;> simp_all
    have yn : S.Named y := by
      intro u v q
      by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rw [y1 h, y1 (h.symm.imp And.symm And.symm), xn u v q]
      · rw [y2 h, y2 (fun h' => h (h'.symm.imp And.symm And.symm)), xn u v q]
    have old := (folded_iff S x xn).1 ⟨s, fun u v _ => hx⟩
    have far : ∀ {e u v}, u ∈ S.faces (S.side e) → v ∈ S.faces (S.side e) → ¬ S.fold e u v →
        ¬ (S.through e u ∧ S.through e v) → ¬ S.Free e u → ¬ S.Free e v →
        y (u, v) = x (u, v) := by
      intro e u v hu hv h1 h2 h3 h4
      refine y2 fun h => ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases edge e hu hv with h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
      · rcases edge e hv hu with h | h | h | h
        · exact h1 (S.fold_back _ _ _ h)
        · exact h2 h.symm
        · exact h4 h
        · exact h3 h
    have busy : ∀ {e u v}, S.fold e u v → ¬ S.Free e u := fun f h => h.2 _ f
    obtain ⟨t, ht⟩ := (folded_iff S y yn).2 fun c law => by
      cases law with
      | circle p u v w hu hv hw uv vw wu =>
        have h := old _ (.circle p u v w hu hv hw uv vw wu)
        rw [holds_three] at h ⊢
        -- if one of the three pairs is turned then the third face lies between
        have key : ∀ {u v w}, u ∈ S.faces p → v ∈ S.faces p → w ∈ S.faces p →
            (u = a ∧ v = b) ∨ (u = b ∧ v = a) → w ≠ u → v ≠ w →
            ¬ (y (u, v) = true ∧ y (v, w) = true ∧ y (w, u) = true) := by
          intro u v w hu hv hw q wu vw ⟨i, j, k⟩
          rw [y1 q] at i
          have j' : y (v, w) = x (v, w) := y2 (by
            rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
              first
                | exact vw h.symm
                | exact wu h)
          have k' : y (w, u) = x (w, u) := y2 (by
            rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
              first
                | exact vw h.symm
                | exact wu h)
          rw [j', hx] at j
          rw [k', hx] at k
          rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (near p w hu hv hw).2 ⟨j, k⟩
          · exact (near p w hv hu hw).1 ⟨j, k⟩
        by_cases q1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · exact key hu hv hw q1 wu vw
        by_cases q2 : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
        · exact fun ⟨i, j, k⟩ => key hv hw hu q2 uv wu ⟨j, k, i⟩
        by_cases q3 : (w = a ∧ u = b) ∨ (w = b ∧ u = a)
        · exact fun ⟨i, j, k⟩ => key hw hu hv q3 vw uv ⟨k, i, j⟩
        rw [y2 q1, y2 q2, y2 q3]
        exact h
      | pass e u v w f t =>
        have h := old _ (.pass e u v w f t)
        rw [holds_two] at h ⊢
        have hu := S.fold_here e u v f
        have hv := S.fold_here e v u (S.fold_back _ _ _ f)
        have hw := S.through_here e w t
        rw [far hu hw (fun g => S.through_free e w u t (S.fold_back _ _ _ g))
            (fun g => S.through_free e u v g.1 f) (busy f) (fun g => g.1 t),
          far hw hv (fun g => S.through_free e w v t g)
            (fun g => S.through_free e v u g.2 (S.fold_back _ _ _ f)) (fun g => g.1 t)
            (busy (S.fold_back _ _ _ f))]
        exact h
      | nest e u v w z f g uw wv =>
        have h := old _ (.nest e u v w z f g uw wv)
        rw [holds_three] at h ⊢
        have f' := S.fold_back _ _ _ f
        have g' := S.fold_back _ _ _ g
        have hu := S.fold_here e u v f
        have hv := S.fold_here e v u f'
        have hw := S.fold_here e w z g
        have hz := S.fold_here e z w g'
        rw [far hu hw (fun k => wv (S.fold_one e u w v k f)) (fun k => S.through_free e u v k.1 f)
            (busy f) (busy g),
          far hw hv (fun k => uw (S.fold_one e v u w f' (S.fold_back _ _ _ k)))
            (fun k => S.through_free e v u k.2 f') (busy g) (busy f'),
          far hv hz (fun k => uw (S.fold_one e v u w f' (by
            have := S.fold_one e z v w (S.fold_back _ _ _ k) g'
            exact absurd this (Ne.symm wv))))
            (fun k => S.through_free e v u k.1 f') (busy f') (busy g')]
        exact h
    refine ⟨t, ?_, fun u v q h1 h2 => ?_⟩
    · rw [← ht a b o, y1 (.inl ⟨rfl, rfl⟩), ← hx]
      cases x (a, b) <;> simp
    · rw [← ht u v q, y2 (fun h => h.elim h1 h2), hx]

end PaperLayers
#print axioms PaperLayers.alone_iff
