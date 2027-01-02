-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C
namespace Six
open Plan

theorem guess_eq (g : Six) (mem : Memory) (s : Int × Bool) (h : g.Fits mem s)
    (u : ∀ s', g.Fits mem s' → s' = s) : g.guess mem = done s.1 s.2 := by
  have e : ∃ s, g.Fits mem s := ⟨s, h⟩
  unfold guess
  rw [dif_pos e, u _ e.choose_spec]

/-- Two long gaps next to each other, then a unit gap, twice round. -/
def twoUnits (a b c d : Int) : Six := ⟨1, a, b, 1, c, d⟩

/-- Which mark it is and which way the wheel faces, from the two gaps next to the mark. -/
theorem place_units {a b c d : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (x : Int) (fwd : Bool) (q : Int) (hx0 : 0 ≤ x) (hx1 : x < (twoUnits a b c d).size)
    (h : (twoUnits a b c d).read x fwd q = true) :
    ∃ (v : Six) (o L R : Int), v.Pos ∧ x = start (twoUnits a b c d) fwd o q ∧
      (∀ j, (twoUnits a b c d).read x fwd j = v.mark (j - q)) ∧
      v.f = (if fwd then L else R) ∧ v.a = (if fwd then R else L) ∧
      ((o = 0 ∧ L = d ∧ R = 1) ∨ (o = 1 ∧ L = 1 ∧ R = a) ∨ (o = 1 + a ∧ L = a ∧ R = b) ∨
       (o = 1 + a + b ∧ L = b ∧ R = 1) ∨ (o = 1 + a + b + 1 ∧ L = 1 ∧ R = c) ∨
       (o = 1 + a + b + 1 + c ∧ L = c ∧ R = d)) := by
  have hg : (twoUnits a b c d).Pos := by simp only [twoUnits, Pos]; omega
  obtain ⟨v, o, hv, hx, hh⟩ := place _ hg x fwd q hx0 hx1 h
  have hr : ∀ j, (twoUnits a b c d).read x fwd j = v.mark (j - q) := by
    intro j
    have := (hv.shows hg q).2.2 j
    rw [← hx] at this
    exact this.symm
  rcases hh with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact ⟨v, o, d, 1, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inl ⟨e, rfl, rfl⟩⟩
  · exact ⟨v, o, 1, a, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inr (Or.inl ⟨e, rfl, rfl⟩)⟩
  · exact ⟨v, o, a, b, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩))⟩
  · exact ⟨v, o, b, 1, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩)))⟩
  · exact ⟨v, o, 1, c, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩))))⟩
  · exact ⟨v, o, c, d, hv.pos hg, hx, hr, by rw [e']; cases fwd <;> rfl,
      by rw [e']; cases fwd <;> rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl, rfl⟩))))⟩

/-- Readings on one of the two windows around a mark leave a single setting. -/
theorem units_unique {a b c d h : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ha' : a ≤ h) (hb' : b ≤ h) (hc' : c ≤ h) (hd' : d ≤ h)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (q lo hi x x' : Int) (fwd fwd' : Bool)
    (hx0 : 0 ≤ x) (hx1 : x < (twoUnits a b c d).size)
    (hx0' : 0 ≤ x') (hx1' : x' < (twoUnits a b c d).size)
    (same : ∀ j, lo ≤ j → j ≤ hi →
      (twoUnits a b c d).read x' fwd' j = (twoUnits a b c d).read x fwd j)
    (hq : (twoUnits a b c d).read x fwd q = true)
    (w : (lo = q - (h-1) ∧ hi = q + 1 ∧
            ((twoUnits a b c d).read x fwd (q+1) = true ∨
             (twoUnits a b c d).read x fwd (q-1) = false)) ∨
         (lo = q - 1 ∧ hi = q + (h-1) ∧ (twoUnits a b c d).read x fwd (q+1) = false)) :
    (x', fwd') = (x, fwd) := by
  have hq' : (twoUnits a b c d).read x' fwd' q = true := by
    rw [same q (by omega) (by omega)]; exact hq
  obtain ⟨v, o, L, R, hv, hx, hr, hL, hR, T⟩ := place_units ha hb hc hd x fwd q hx0 hx1 hq
  obtain ⟨v', o', L', R', hv', hx', hr', hL', hR', T'⟩ :=
    place_units ha hb hc hd x' fwd' q hx0' hx1' hq'
  have rt := gap_right v v' hv hv' (hi - q) (fun j h1 h2 => by
    have := same (j+q) (by omega) (by omega)
    rw [hr, hr', show j + q - q = j by omega] at this; exact this.symm)
  have lf := gap_left v v' hv hv' (q - lo) (fun j h1 h2 => by
    have := same (j+q) (by omega) (by omega)
    rw [hr, hr', show j + q - q = j by omega] at this; exact this.symm)
  have near : ∀ y, -v.f < y → y < v.a + v.b → (v.mark y = true ↔ y = 0 ∨ y = v.a) :=
    fun y h1 h2 => v.mark_near hv y h1 h2
  have p := hv
  simp only [Pos] at p
  have w' : (lo = q - (h-1) ∧ hi = q + 1 ∧ (v.a = 1 ∨ v.f ≠ 1)) ∨
      (lo = q - 1 ∧ hi = q + (h-1) ∧ v.a ≠ 1) := by
    rcases w with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
    · left
      refine ⟨w1, w2, ?_⟩
      rcases w3 with w3 | w3
      · left
        rw [hr, show q + 1 - q = 1 by omega] at w3
        have := (near 1 (by omega) (by omega)).1 w3
        omega
      · right
        intro e
        rw [hr, show q - 1 - q = -v.f by omega] at w3
        have := (v.mark_left hv (-v.f) (by omega) (by omega)).2 (by omega)
        rw [w3] at this; exact Bool.noConfusion this
    · right
      refine ⟨w1, w2, ?_⟩
      intro e
      rw [hr, show q + 1 - q = v.a by omega] at w3
      have := (near v.a (by omega) (by omega)).2 (by omega)
      rw [w3] at this; exact Bool.noConfusion this
  clear near p hr hr' same hq hq' w hv hv'
  cases fwd <;> cases fwd' <;> simp only [if_true, if_false, Bool.false_eq_true] at hL hR hL' hR'
  · have : o' = o := by omega
    rw [hx', hx, this]
  · exfalso; omega
  · exfalso; omega
  · have : o' = o := by omega
    rw [hx', hx, this]

/-- From every setting a mark comes within `h - 1` clicks to the right. -/
theorem mark_ahead {a b c d h : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ha' : a ≤ h) (hb' : b ≤ h) (hc' : c ≤ h) (hd' : d ≤ h)
    (x : Int) (fwd : Bool) (hx0 : 0 ≤ x) (hx1 : x < (twoUnits a b c d).size) :
    ∃ q, 0 ≤ q ∧ q ≤ h - 1 ∧ (twoUnits a b c d).read x fwd q = true := by
  have hg : (twoUnits a b c d).Pos := by simp only [twoUnits, Pos]; omega
  have hs : (twoUnits a b c d).size = 1 + a + b + 1 + c + d := rfl
  have m : ∀ y, 0 ≤ y → y < (twoUnits a b c d).size →
      (y = 0 ∨ y = 1 ∨ y = 1 + a ∨ y = 1 + a + b ∨ y = 1 + a + b + 1 ∨ y = 1 + a + b + 1 + c) →
      (twoUnits a b c d).mark y = true := by
    intro y h1 h2 h3
    exact (mark_iff _ hg y (by omega) h2).2 (Or.inl ⟨h1, h3⟩)
  have top : (twoUnits a b c d).mark (twoUnits a b c d).size = true := by
    have := mark_add_size (twoUnits a b c d) 0
    rw [Int.zero_add] at this
    rw [this]; exact m 0 (by omega) (by omega) (Or.inl rfl)
  rw [hs] at hx1 m top
  cases fwd
  · have e : ∀ q, (twoUnits a b c d).read x false q = (twoUnits a b c d).mark (x - q) := fun _ => rfl
    by_cases c1 : x < 1
    · exact ⟨0, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c2 : x < 1 + a
    · exact ⟨x - 1, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c3 : x < 1 + a + b
    · exact ⟨x - (1 + a), by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c4 : x < 1 + a + b + 1
    · exact ⟨0, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c5 : x < 1 + a + b + 1 + c
    · exact ⟨x - (1 + a + b + 1), by omega, by omega,
        by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    · exact ⟨x - (1 + a + b + 1 + c), by omega, by omega,
        by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
  · have e : ∀ q, (twoUnits a b c d).read x true q = (twoUnits a b c d).mark (x + q) := fun _ => rfl
    by_cases c1 : x < 1
    · exact ⟨0, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c2 : x ≤ 1 + a
    · exact ⟨1 + a - x, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c3 : x ≤ 1 + a + b
    · exact ⟨1 + a + b - x, by omega, by omega,
        by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c4 : x ≤ 1 + a + b + 1
    · exact ⟨0, by omega, by omega, by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    by_cases c5 : x ≤ 1 + a + b + 1 + c
    · exact ⟨1 + a + b + 1 + c - x, by omega, by omega,
        by rw [e]; exact m _ (by omega) (by omega) (by omega)⟩
    · exact ⟨1 + a + b + 1 + c + d - x, by omega, by omega, by
        rw [e, show x + (1 + a + b + 1 + c + d - x) = 1 + a + b + 1 + c + d by omega]; exact top⟩

/-- **The sweep.** With two unit gaps between two pairs of long gaps, all four long gaps
different and at most `h`, every setting is found and restored within `2h` clicks. -/
theorem sweep_solves {a b c d : Int} {h : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ha' : a ≤ h) (hb' : b ≤ h) (hc' : c ≤ h) (hd' : d ≤ h)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Solves (twoUnits a b c d) (sweep (twoUnits a b c d) h) (2*h) := by
  intro x fwd hx0 hx1
  -- finish: a memory that covers the right window names the right setting
  have fin : ∀ (mem : Memory) (q lo hi : Int),
      Knows ((twoUnits a b c d).read x fwd) mem lo hi →
      (twoUnits a b c d).read x fwd q = true →
      ((lo = q - (h-1) ∧ hi = q + 1 ∧
            ((twoUnits a b c d).read x fwd (q+1) = true ∨
             (twoUnits a b c d).read x fwd (q-1) = false)) ∨
         (lo = q - 1 ∧ hi = q + (h-1) ∧ (twoUnits a b c d).read x fwd (q+1) = false)) →
      (twoUnits a b c d).guess mem = done x fwd := by
    intro mem q lo hi k hq w
    refine guess_eq _ mem (x, fwd) ⟨hx0, hx1, k.1⟩ (fun s' hs' => ?_)
    refine units_unique (h := (h:Int)) ha hb hc hd ha' hb' hc' hd' hab hac had hbc hbd hcd q lo hi
      x s'.1 fwd s'.2 hx0 hx1 hs'.1 hs'.2.1 (fun j h1 h2 => ?_) hq w
    obtain ⟨β, hβ⟩ := k.2 j h1 h2
    rw [hs'.2.2 _ hβ, ← k.1 _ hβ]
  obtain ⟨q0, hq0, hq1, hq2⟩ := mark_ahead ha hb hc hd ha' hb' hc' hd' x fwd hx0 hx1
  generalize hf : (twoUnits a b c d).read x fwd = f at *
  have h2 : 2 ≤ h := by omega
  have close : ∀ (p : Plan) (t : Int) (m : Nat), Leads f p t m (done x fwd) 0 → m ≤ 2*h →
      cost f p t ≤ 2*h ∧ final f p t % (twoUnits a b c d).size = 0 ∧ answer f p t = (x, fwd) := by
    intro p t m hl hm
    refine ⟨by rw [hl.1]; simpa [cost] using hm, by rw [hl.2.1]; simp [final], by rw [hl.2.2]; rfl⟩
  cases c0 : f 0 with
  | true =>
    have s := Leads.go f true
      (record true (h-2)
        (fun mem => record false h (fun mem => back 1 ((twoUnits a b c d).guess mem)) mem (h-1))
        [(1, false), (0, true)] 1)
      (record false h (fun mem => back (h-1) ((twoUnits a b c d).guess mem)) [(1, true), (0, true)] 1) 0
    have n1 : next true 0 = 1 := rfl
    rw [n1] at s
    cases c1 : f 1 with
    | true =>
      rw [c1] at s
      obtain ⟨mem, k, l⟩ := leads_left f (fun mem => back (h-1) ((twoUnits a b c d).guess mem)) 1 h
        [(1, true), (0, true)] 1 ⟨by
          intro p hp; rcases List.mem_cons.1 hp with e | e
          · rw [e]; exact c1
          · rw [List.mem_singleton.1 e]; exact c0,
          fun j h1 h2 => ⟨true, by rw [show j = 1 by omega]; exact List.mem_cons_self _ _⟩⟩
      have g := fin mem 0 (1-h) 1 k c0 (Or.inl ⟨by omega, by omega, Or.inl c1⟩)
      have l2 := leads_back f ((twoUnits a b c d).guess mem) (h-1) (1-h)
      rw [g, show (1:Int) - h + ((h-1 : Nat) : Int) = 0 by omega] at l2
      dsimp only at l
      rw [g] at l
      exact close _ _ _ ((s.trans l).trans l2) (by omega)
    | false =>
      rw [c1] at s
      obtain ⟨mem, k, l⟩ := leads_right f
        (fun mem => record false h (fun mem => back 1 ((twoUnits a b c d).guess mem)) mem (h-1)) 0 (h-2)
        [(1, false), (0, true)] 1 ⟨by
          intro p hp; rcases List.mem_cons.1 hp with e | e
          · rw [e]; exact c1
          · rw [List.mem_singleton.1 e]; exact c0,
          fun j h1 h2 => by
            by_cases e : j = 1
            · exact ⟨false, by rw [e]; exact List.mem_cons_self _ _⟩
            · exact ⟨true, by rw [show j = 0 by omega]; simp⟩⟩
      have e1 : (1:Int) + ((h-2 : Nat) : Int) = (h:Int) - 1 := by omega
      rw [e1] at k l
      obtain ⟨mem', k', l'⟩ := leads_left f (fun mem => back 1 ((twoUnits a b c d).guess mem)) ((h:Int)-1) h
        mem ((h:Int)-1) ⟨k.1, fun j h1 h2 => k.2 j (by omega) h2⟩
      have k'' : Knows f mem' (0-1) (0+((h:Int)-1)) := by
        rw [show (0:Int) - 1 = (h:Int) - 1 - h by omega, show 0+((h:Int)-1) = (h:Int)-1 by omega]
        exact k'
      have g := fin mem' 0 (0-1) (0+((h:Int)-1)) k'' c0 (Or.inr ⟨rfl, rfl, c1⟩)
      have l2 := leads_back f ((twoUnits a b c d).guess mem') 1 ((h:Int)-1-h)
      rw [g, show (h:Int) - 1 - h + ((1 : Nat) : Int) = 0 by omega] at l2
      dsimp only at l l'
      rw [g] at l'
      exact close _ _ _ (((s.trans l).trans l').trans l2) (by omega)
  | false =>
    obtain ⟨i, mem, i1, i2, i3, i4, k, l⟩ := leads_seek f
      (fun mem t => record true 1
        (fun mem => record false h
          (fun mem => back (h-1-t.toNat) ((twoUnits a b c d).guess mem)) mem (t+1)) mem t) 0
      (h-1) [(0, false)] 0 ⟨by
          intro p hp; rw [List.mem_singleton.1 hp]; exact c0,
          fun j h1 h2 => ⟨false, by rw [show j = 0 by omega]; simp⟩⟩
      ⟨q0, by
        have : q0 ≠ 0 := fun e => by rw [e, c0] at hq2; exact Bool.noConfusion hq2
        omega, by omega, hq2⟩
    rw [Int.zero_add] at i3 k l i4
    obtain ⟨mem1, k1, l1⟩ := leads_right f (fun mem => record false h
          (fun mem => back (h-1-(i:Int).toNat) ((twoUnits a b c d).guess mem)) mem ((i:Int)+1)) 0 1
          mem i k
    obtain ⟨mem2, k2, l2⟩ := leads_left f
          (fun mem => back (h-1-(i:Int).toNat) ((twoUnits a b c d).guess mem)) ((i:Int)+1) h mem1 ((i:Int)+1)
          ⟨k1.1, fun j h1 h2 => k1.2 j (by omega) h2⟩
    have before : f ((i:Int)-1) = false := by
      by_cases e : i = 1
      · rw [e]; exact c0
      · exact i4 _ (by omega) (by omega)
    have g := fin mem2 i ((i:Int)+1-h) ((i:Int)+1) k2 i3 (Or.inl ⟨by omega, rfl, Or.inr before⟩)
    have l3 := leads_back f ((twoUnits a b c d).guess mem2) (h-1-(i:Int).toNat) ((i:Int)+1-h)
    rw [g, show (i:Int)+1-h + ((h-1-(i:Int).toNat : Nat) : Int) = 0 by
      rw [Int.toNat_ofNat]; omega] at l3
    dsimp only at l l1 l2
    rw [g] at l2
    exact close _ _ _ (((l.trans l1).trans l2).trans l3) (by rw [Int.toNat_ofNat]; omega)

/-- **Upper bound.** For at least sixteen sites some layout of six marks is read and restored
within twice the ceiling of a quarter of the sites, plus two. -/
theorem six_marks_upper (n : Nat) (hn : 16 ≤ n) :
    ∃ g : Six, g.Pos ∧ g.size = n ∧ ∃ R, Solves g R (2*((n+3)/4) + 2) := by
  have hb : 2*((n+3)/4) + 2 = 2*((n+3)/4 + 1) := by omega
  rw [hb]
  generalize hh : (n+3)/4 + 1 = h
  have mk : ∀ a b c d : Int, 2 ≤ a → a < b → b < c → c < d → d ≤ h → 1+a+b+1+c+d = n →
      ∃ g : Six, g.Pos ∧ g.size = n ∧ ∃ R, Solves g R (2*h) := by
    intro a b c d h1 h2 h3 h4 h5 h6
    refine ⟨twoUnits a b c d, by simp only [twoUnits, Pos]; omega, h6, _,
      sweep_solves (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  by_cases c1 : 2 ≤ (n:Int) - 3*h + 1
  · exact mk ((n:Int) - 3*h + 1) (h-2) (h-1) h (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  by_cases c2 : n = 17
  · exact mk 2 3 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact mk 2 ((n:Int) - 2*h - 3) (h-1) h (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)

end Six
