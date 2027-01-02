# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import io
p = "proofs/PartsBag.lean"
s = io.open(p, encoding="utf-8", newline="").read()
def sub(old, new, n=1):
    global s
    assert s.count(old) == n, (s.count(old), old)
    s = s.replace(old, new)
sub("    refine ⟨_, List.mem_map.mpr ⟨(u / 5).toNat, List.mem_range.mpr (by omega), rfl⟩, ?_⟩\n",
"""    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u / 5 by omega)
    refine ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
""")
sub("    refine ⟨_, List.mem_map.mpr ⟨((v + 1) / 3).toNat, List.mem_range.mpr (by omega), rfl⟩, ?_⟩\n",
"""    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (v + 1) / 3 by omega)
    refine ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
""")
sub("""    obtain ⟨c, hc, hw⟩ := (row_iff L (3 * ((v / 3).toNat : Int)) u v w).mpr ⟨by omega, rest⟩
""", """    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v / 3 by omega)
    obtain ⟨c, hc, hw⟩ := (row_iff L (3 * (q : Int)) u v w).mpr ⟨by omega, rest⟩
""")
io.open(p, "w", encoding="utf-8", newline="").write(s)
