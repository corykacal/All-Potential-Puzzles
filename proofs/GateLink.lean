import GateThreshold
import GateBoundary

/-!
The order census uses numbered switches 0,...,2d-1 while the chain
calculation uses Fin d paired with Bool. Connect the two descriptions
on every list of d distinct in-range labels and prove the separation.
-/

namespace GateLink

open GateThreshold
variable {d p : Nat} {s : List Nat}

def decode (d : Nat) (s : List Nat) : GateBoundary.Face d :=
  fun i b => 2*i.val + b.toNat ∈ s

def bits (d : Nat) (s : List Nat) : GateBoundary.Word d :=
  fun i => decide (2*i.val+1 ∈ s)

theorem decode_full (h : GateParity.Full d s) :
    decode d s = GateBoundary.trans (bits d s) := by
  funext i b
  apply propext
  cases b
  · simp [decode, GateBoundary.trans, bits, h.2 i.val i.isLt]
  · simp [decode, GateBoundary.trans, bits]

theorem full_decode (len : s.length = d) {w : GateBoundary.Word d}
    (eq : decode d s = GateBoundary.trans w) :
    GateParity.Full d s ∧ bits d s = w := by
  have matchAt (i : Fin d) (b : Bool) := congrFun (congrFun eq i) b
  refine ⟨⟨len,?_⟩,?_⟩
  · intro i hi
    have a := matchAt ⟨i,hi⟩ false
    have b := matchAt ⟨i,hi⟩ true
    change (2*i + 0 ∈ s) = (w ⟨i,hi⟩ = false) at a
    change (2*i + 1 ∈ s) = (w ⟨i,hi⟩ = true) at b
    rw [Nat.add_zero] at a
    rw [a,b]
    cases w ⟨i,hi⟩ <;> simp
  · funext i
    have b := matchAt i true
    change (2*i.val + 1 ∈ s) = (w i = true) at b
    unfold bits
    by_cases h : 2*i.val+1 ∈ s
    · have atI : w i = true := b ▸ h
      simp only [decide_eq_true h]
      exact atI.symm
    · have atI : w i ≠ true := by intro same; exact h (b.symm ▸ same)
      simp [h, Bool.eq_false_iff.mpr atI]

theorem count (s : List Nat) (d : Nat) :
    GateParity.seconds d s % 2 = GateBoundary.parity (bits d s) := by
  have same (r : Nat) (small : r ≤ d) :
      GateParity.seconds r s = GateBoundary.ones (bits d s) r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr : r < d := by omega
      rw [GateParity.seconds, GateBoundary.ones, ih (by omega)]
      by_cases m : 2*r+1 ∈ s <;> simp [GateBoundary.sample,hr,bits,m]
  rw [same d (Nat.le_refl d)]
  rfl

def rootA (h : 3 ≤ d) : Fin d := ⟨0,by omega⟩
def rootB (h : 3 ≤ d) : Fin d := ⟨1,by omega⟩

theorem fan_decode (h : 3 ≤ d) (len : s.length = d) :
    fans d s → ∃ i j, (i = rootA h ∨ i = rootB h) ∧
      i ≠ j ∧ decode d s = GateBoundary.fan i j := by
  rintro (lt|⟨_, i,j,small,hi,hj,diff,mem⟩)
  · omega
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_,fun e => diff (congrArg Fin.val e),?_⟩
  · simp only [Fin.ext_iff, rootA,rootB]; omega
  · funext k b
    apply propext
    cases b
    · change (2*k.val+0 ∈ s) ↔ k ≠ ⟨j,hj⟩
      rw [Nat.add_zero,mem,Ne,Fin.ext_iff]
      change _ ↔ k.val ≠ j
      constructor
      · rintro (e|⟨r,_,ne,eq⟩) <;> omega
      · intro ne
        exact Or.inr ⟨k.val,k.isLt,ne,rfl⟩
    · change (2*k.val+1 ∈ s) ↔ k = ⟨i,hi⟩
      rw [mem,Fin.ext_iff]
      change _ ↔ k.val = i
      constructor
      · rintro (e|⟨r,_,_,eq⟩) <;> omega
      · intro same; left; omega

theorem from_fan (len : s.length = d) (room : ∀ z ∈ s, z < 2*d)
    {i j : Fin d} (small : i.val < 2) (ne : i ≠ j)
    (eq : decode d s = GateBoundary.fan i j) :
    ¬ GateParity.Full d s ∧ fans d s := by
  have first (k : Fin d) : 2*k.val ∈ s ↔ k ≠ j := by
    have e := congrFun (congrFun eq k) false
    change (2*k.val+0 ∈ s) = (k ≠ j) at e
    exact Iff.of_eq e
  have second (k : Fin d) : 2*k.val+1 ∈ s ↔ k = i :=
    Iff.of_eq (congrFun (congrFun eq k) true)
  refine ⟨fun full => (full.2 i.val i.isLt).mp ((first i).mpr ne)
      ((second i).mpr rfl),Or.inr ⟨len,i.val,j.val,small,i.isLt,j.isLt,
      fun e => ne (Fin.ext e),?_⟩⟩
  intro z
  constructor
  · intro hz
    have bound := room z hz
    let k : Fin d := ⟨z/2, by omega⟩
    have h : k.val = z/2 := rfl
    by_cases a : z = 2*k.val
    · have neq := (first k).mp (a ▸ hz)
      exact Or.inr ⟨k.val,k.isLt,fun e => neq (Fin.ext e),a⟩
    · have b : z = 2*k.val+1 := by omega
      have id := (second k).mp (b ▸ hz)
      exact Or.inl (id ▸ b)
  · rintro (e|⟨r,hr,diff,e⟩)
    · exact e.symm ▸ (second i).mpr rfl
    · exact e.symm ▸ (first ⟨r,hr⟩).mpr (fun h => diff (congrArg Fin.val h))

/-- Membership in the gate family on a d-element set agrees with the
chain model, including the common asymmetric facets. -/
theorem top (h : 3 ≤ d) (len : s.length = d) (nd : s.Nodup)
    (room : ∀ z ∈ s, z < 2*d) :
    family d p (fans d) (GateTiming.members s) ↔
    GateBoundary.Top (rootA h) (rootB h) p (decode d s) := by
  rw [read (fansInvariant d) nd]
  constructor
  · rintro (⟨full,parity⟩|⟨_,fan⟩)
    · exact Or.inl ⟨bits d s,(count s d).symm.trans parity,decode_full full⟩
    · exact Or.inr (fan_decode h len fan)
  · rintro (⟨w,parity,eq⟩|⟨i,j,small,ne,eq⟩)
    · obtain ⟨full,e⟩ := full_decode len eq
      exact Or.inl ⟨full,by rw [count,e,parity]⟩
    · have hi : i.val < 2 := by rcases small with rfl|rfl <;> simp [rootA,rootB]
      exact Or.inr (from_fan len room hi ne eq)

def Sized (d : Nat) (s : List Nat) :=
  s.length = d ∧ s.Nodup ∧ ∀ z ∈ s, z < 2*d

theorem lists {F : GateBoundary.Face d} {x y : Fin d}
    (topFace : GateBoundary.Top x y p F) :
    ∃ s, Sized d s ∧ decode d s = F := by
  rcases topFace with ⟨w,_,rfl⟩ | ⟨i,j,_,_,rfl⟩
  · let key := fun r => 2*r + (GateBoundary.sample w r).toNat
    refine ⟨(List.range d).map key,⟨by simp,?_,?_⟩,?_⟩
    · apply List.Pairwise.map key _ (List.nodup_range d)
      intro a b ne
      dsimp only [key]
      cases GateBoundary.sample w a <;> cases GateBoundary.sample w b <;>
        simp <;> omega
    · intro z mem
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp m
      dsimp only [key]
      cases GateBoundary.sample w r <;> simp <;> omega
    · funext k b
      apply propext
      constructor
      · intro mem
        obtain ⟨r,m,e⟩ := List.mem_map.mp mem
        have eq : r = k.val := by
          dsimp only [key] at e
          cases a : GateBoundary.sample w r <;> cases b <;> simp [a] at e <;> omega
        subst r
        have eqBit : (w k).toNat = b.toNat := by
          simpa [key, GateBoundary.sample,k.isLt] using e
        change w k = b
        cases a : w k <;> cases b <;> simp_all
      · intro hit
        refine List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,?_⟩
        change w k = b at hit
        simp [key,GateBoundary.sample,k.isLt,hit]
  · let key := fun r : Nat => if r = j.val then 2*i.val+1 else 2*r
    refine ⟨(List.range d).map key,⟨by simp,?_,?_⟩,?_⟩
    · apply List.Pairwise.map key _ (List.nodup_range d)
      intro a b ne
      dsimp only [key]
      split <;> split <;> omega
    · intro z mem
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp m
      dsimp only [key]
      split <;> omega
    · funext k b
      apply propext
      cases b
      · change (2*k.val+0 ∈ _) ↔ k ≠ j
        constructor
        · intro mem
          obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
          dsimp only [key] at eq
          rw [Ne,Fin.ext_iff]
          split at eq <;> omega
        · intro ne
          have h : k.val ≠ j.val := fun e => ne (Fin.ext e)
          exact List.mem_map.mpr ⟨k.val,List.mem_range.mpr k.isLt,by simp [key,h]⟩
      · change (2*k.val+1 ∈ _) ↔ k = i
        constructor
        · intro mem
          obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
          dsimp only [key] at eq
          apply Fin.ext
          split at eq <;> omega
        · rintro rfl
          exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simp [key]⟩

theorem exact_faces (h : 3 ≤ d) (p : Nat) (F : GateBoundary.Face d) :
    GateBoundary.Top (rootA h) (rootB h) p F ↔
    ∃ s, Sized d s ∧ family d p (fans d) (GateTiming.members s) ∧ decode d s = F := by
  constructor
  · intro H
    obtain ⟨s,size,eq⟩ := lists H
    exact ⟨s,size,(top h size.1 size.2.1 size.2.2).mpr (eq.symm ▸ H),eq⟩
  · rintro ⟨s,size,member,rfl⟩
    exact (top h size.1 size.2.1 size.2.2).mp member

theorem size_bound {d p : Nat} {s : List Nat} (nd : s.Nodup)
    (ok : family d p (fans d) (GateTiming.members s)) : s.length ≤ d := by
  rcases (read (fansInvariant d) nd).mp ok with ⟨full,_⟩ | ⟨_,lo|hi⟩
  · exact Nat.le_of_eq full.1
  · exact Nat.le_of_lt lo
  · exact Nat.le_of_eq hi.1

/-- One family simultaneously witnesses the timing threshold and
the two different kernels on its actual top faces, for every k ≥ 2.
All masks in the census come from full, duplicate-free permutations. -/
theorem separation (k : Nat) (hk : 2 ≤ k) :
    let d := k+1
    let h : 3 ≤ d := Nat.succ_le_succ hk
    let V := List.range (2*k+2)
    let L := fun p => family d p (fans d)
    let play := fun p => GateTiming.census V (L p)
    let C := GateBoundary.Cycle (rootA h) (rootB h)
    (∀ p S T, (∀ a, S a → T a) → L p T → L p S) ∧
    GateTiming.Agree V k (play 0) (play 1) ∧
    ¬ GateTiming.Agree V d (play 0) (play 1) ∧
    (∀ p (s : List Nat), s.Nodup → L p (GateTiming.members s) → s.length ≤ d) ∧
    (∀ p F, GateBoundary.Top (rootA h) (rootB h) p F ↔
      ∃ s, Sized d s ∧ L p (GateTiming.members s) ∧ decode d s = F) ∧
    (∀ c, C 0 c ↔ c = GateBoundary.zero d) ∧
    (∀ c, C 1 c ↔ c = GateBoundary.zero d ∨
                     c = GateBoundary.doubleFan (rootA h) (rootB h)) ∧
    GateBoundary.doubleFan (rootA h) (rootB h) ≠ GateBoundary.zero d := by
  have h := Nat.succ_le_succ hk
  have ne : rootA h ≠ rootB h := by simp [rootA,rootB,Fin.ext_iff]
  obtain ⟨closed,agree,differ⟩ := GateThreshold.threshold k
  refine ⟨closed,agree,differ, fun _ _ => size_bound, exact_faces h,
          fun _ => GateBoundary.even_kernel h ne,
          fun _ => GateBoundary.odd_kernel h ne, ?_⟩
  intro eq
  obtain ⟨c,hc,yes,_⟩ := GateBoundary.one_bit h ne true
  rcases (GateBoundary.odd_kernel h ne).mp hc with rfl|rfl
  · contradiction
  · rw [eq] at yes
    contradiction

end GateLink
