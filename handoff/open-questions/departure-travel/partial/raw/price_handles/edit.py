s=open('TwoSliders.lean').read()
i=s.index("theorem dear_apart"); j=s.index("def Lap")
s=s[:i]+'''/-- Corners of a box around each opening: left, right, bottom, top. -/
def dearBox : L → Int × Int × Int × Int
  | A => (80, 120, -1, 0) | B => (200, 201, 80, 120) | C => (80, 120, 200, 201)
  | D => (-1, 0, 80, 120) | F => (30, 70, 250, 251) | G => (-51, -50, 130, 170)

def cheapBox : L → Int × Int × Int × Int
  | A => (1, 12, -12, -2) | B => (1, 12, 102, 112) | C => (91, 98, 102, 106)
  | D => (91, 98, -12, -4) | F => (192, 197, 106, 112) | G => (192, 197, -4, -2)

def InBox (N : Int) (b : Int × Int × Int × Int) (p : Pt) : Prop :=
  b.1 * N ≤ p.1 ∧ p.1 ≤ b.2.1 * N ∧ b.2.2.1 * N ≤ p.2 ∧ p.2 ≤ b.2.2.2 * N

theorem dear_box {N : Int} {X : L} {p : Pt} (h : Dear N X p) : InBox N (dearBox X) p := by
  cases X <;> (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
               simp only at h1 h2; simp only [InBox, dearBox]; omega)

theorem cheap_box {N : Int} {X : L} {p : Pt} (h : Cheap N X p) : InBox N (cheapBox X) p := by
  cases X <;> (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
               simp only at h1 h2; simp only [InBox, cheapBox]; omega)

/-- Different openings of one device are disjoint. -/
theorem dear_apart {N : Int} (hN : 0 < N) {X Y : L} {p : Pt}
    (h : Dear N X p) (k : Dear N Y p) : X = Y := by
  have h := dear_box h
  have k := dear_box k
  cases X <;> cases Y <;> first
    | rfl
    | (exfalso; simp only [InBox, dearBox] at h k; omega)

theorem cheap_apart {N : Int} (hN : 0 < N) {X Y : L} {p : Pt}
    (h : Cheap N X p) (k : Cheap N Y p) : X = Y := by
  have h := cheap_box h
  have k := cheap_box k
  cases X <;> cases Y <;> first
    | rfl
    | (exfalso; simp only [InBox, cheapBox] at h k; omega)

'''+s[j:]
s=s.replace('''/-! ## Sums -/''','''theorem ab_ge (x : Int) : x ≤ ab x ∧ -x ≤ ab x := by simp only [ab]; omega
theorem ab_or (x : Int) : ab x = x ∨ ab x = -x := by simp only [ab]; omega

/-! ## Sums -/''')
s=s.replace("(99","(99")
a=s.index("theorem cheap_step"); b=s.index("theorem dist_comm")
s=s[:a]+'''theorem cheap_step {N : Int} {X Y : L} {p q : Pt} (e : ty X Y = 1)
    (h : Cheap N X p) (k : Cheap N Y q) :
    N * (wt X Y - 100) + pot Y (rd N Y q) - pot X (rd N X p)
      + err X Y (rd N X p) (rd N Y q) ≤ dist p q := by
  have d1 := ab_ge (q.1 - p.1)
  have d2 := ab_ge (q.2 - p.2)
  simp only [dist]
  generalize ab (q.1 - p.1) = u at d1 ⊢
  generalize ab (q.2 - p.2) = v at d2 ⊢
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
       obtain ⟨a', b', c', _, _, _, _, k1, k2⟩ := k
       simp only at h1 h2 k1 k2
       simp only [pot, rd, wt, err]
       generalize hx : (_ / _ : Int) = x
       generalize hy : (_ / _ : Int) = y
       first
       | (rcases ab_or (y - x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (x - y) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (y - 2 * x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (x - 2 * y) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (3 * y - x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (3 * x - y) with z | z <;> rw [z] <;> omega))

theorem cheap_other {N : Int} {X Y : L} {p q : Pt} (e : ty X Y = 0)
    (h : Cheap N X p) (k : Cheap N Y q) : N * (wt X Y - 48) ≤ dist p q := by
  have h := cheap_box h
  have k := cheap_box k
  have d1 := ab_ge (q.1 - p.1)
  have d2 := ab_ge (q.2 - p.2)
  simp only [dist]
  generalize ab (q.1 - p.1) = u at d1 ⊢
  generalize ab (q.2 - p.2) = v at d2 ⊢
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [InBox, cheapBox] at h k; simp only [wt]; omega)

'''+s[b:]
a=s.index("theorem dear_step"); 
s=s[:a]+'''/-- Twice the pose, as a pose with denominator two. -/
def dbl (p : Pt) : Pt := (2 * p.1, 2 * p.2)

theorem dist_dbl (p q : Pt) : dist (dbl p) (dbl q) = 2 * dist p q := by
  have h : ∀ x y : Int, ab (2 * x - 2 * y) = 2 * ab (x - y) := by
    intro x y; simp only [ab]; omega
  simp only [dist, dbl, h]; omega

theorem dear_step {X Y : L} (s t : Int) (e : ty X Y = 1)
    (hs : -20 ≤ s ∧ s ≤ 20) (ht : -20 ≤ t ∧ t ≤ 20) :
    dist (place X s) (place Y t) = wt X Y + t - s := by
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [place, dist, ab, wt]; omega)

theorem dear_other (X Y : L) (e : ty X Y = 0) :
    dist (place X 0) (place Y 0) = wt X Y := by
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | decide

theorem dear_place (X : L) (t : Int) (h : t = -20 ∨ t = 0 ∨ t = 20) :
    Dear 2 X (dbl (place X t)) := by
  rcases h with rfl | rfl | rfl <;> cases X <;>
    first
    | exact ⟨2, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩

end TwoSliders
'''
open('TwoSliders.lean','w').write(s)
