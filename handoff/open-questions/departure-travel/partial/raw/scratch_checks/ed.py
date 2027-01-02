s=open('InnerDiamond.lean').read()
s=s.replace("| cons b l ih => simp only [List.cons_append, walk, last, ih]; omega","| cons b l ih =>\n    have h := ih b\n    show d a b + walk d b (l ++ m) = d a b + walk d b l + walk d (last b l) m\n    omega")
s=s.replace("  have p := gap_nonneg cs a.z b.z\n  have q := mag_nonneg (level a - level b)","  have q := mag_nonneg (level a - level b)")
s=s.replace("""theorem end_gain' {H : Int} (a : Frame cs R) (l : List (Frame cs R))
    (hR : R ≤ H) (ha""","""theorem end_gain' {H : Int} (a : Frame cs R) (l : List (Frame cs R))
    (ha""").replace("end_gain' (last (last a l) m) n hR e2","end_gain' (last (last a l) m) n e2")
i=s.index("/-- Three traverses with both turns"); j=s.index("/-- At any larger apex price")
s=s[:i]+'''/-- Three traverses with both turns within k of a pole ray, on a diamond
of radius R inside outer level H. The angular bill M is then at least
(P + d) (6 R - 4 k). If k / R is at most half of (2 P + 3 d - c) / (P + d),
shrinking the same angular path to radius S, with angular bill N, never
raises the whole bill. -/
theorem lower_radius {P d c M N H R S k : Int} (hR : 0 < R) (hS : S ≤ R)
    (arcs : (P + d) * (6 * R - 4 * k) ≤ M)
    (near : 2 * ((P + d) * k) ≤ (2 * P + 3 * d - c) * R)
    (shrunk : R * N = S * M) :
    N + 2 * (P + c) * (H - S) ≤ M + 2 * (P + c) * (H - R) := by
  have e : (P + d) * (6 * R - 4 * k) = 6 * (P * R) + 6 * (d * R) - 4 * ((P + d) * k) := by
    rw [Int.mul_sub, Int.mul_left_comm, Int.mul_left_comm (P + d) 4 k, Int.add_mul P d R]; omega
  have f : (2 * P + 3 * d - c) * R = 2 * (P * R) + 3 * (d * R) - c * R := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have g : 2 * (P + c) * R = 2 * (P * R) + 2 * (c * R) := by
    rw [Int.mul_assoc, Int.add_mul]; omega
  have low : 2 * (P + c) * R ≤ M := by omega
  have k1 := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ R - S by omega)
  have k2 : R * (2 * (P + c) * (R - S)) ≤ R * (M - N) := by
    have a : R * (2 * (P + c) * (R - S)) = (R - S) * (2 * (P + c) * R) := by
      rw [Int.mul_comm R, Int.mul_comm (2 * (P + c)) (R - S), Int.mul_assoc]
    rw [a, Int.mul_sub R M N, shrunk]
    rw [Int.sub_mul R S M] at k1
    exact k1
  have k3 := Int.le_of_mul_le_mul_left k2 hR
  rw [Int.mul_sub] at k3 ⊢
  rw [Int.mul_sub]
  omega

'''+s[j:]
open('InnerDiamond.lean','w').write(s)
