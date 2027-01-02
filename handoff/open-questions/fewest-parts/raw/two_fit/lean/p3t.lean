-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace EveryRuleBars

/-! ## Two and three switches -/

section

/-- One window set of 32 cells for each of the 256 rules on three switches. A bit says that
two positions collide. Bar 0 has two positions, bars 1 and 2 have four. -/
def windows : Nat :=
  0x2001010040080100000003020001080000030020040906000003030400080840010a0600000c000800040b0000000c0001020e0008040e0000000f00201010002011110064181000201013023001180030031003b804180330001b042018180433080800201c1000300c110030001c0730081910300e140022100f00408010006281100044880000e0011102408118004483000244890800408b1104408818c0e2011400408c1000448c030040801c0040831c0044880c0040801f000000300030003100400831000000330200013800000330010c023a0300003b0c000038c010023500000c300800043b0000003c40000b340908063a0000003f020010800220118102401881030000830300008802001380034008890300008b0600188847100a8102001c8002001c832200100c46001b8003000c8803000f800000300000203101004438000000300302003108000033000304380a000033030400380840013a0600003c000800340b0000300c0000330c01102e980000300f100860601124a12130448840010c20a3138860081104a3200104aaaa0288578014886848835086951004ac601104ac23010860ac1104a32c0104a8ae010c23ae300000701130203100cc300000003033020011b80040b31020887504030000bb450028b00845b60a0044bc000c00303b0000303c40003b3402e0109d4044bb040400808004208181044088810400808346008108440083001c88068406e08189cc0000000c20018904008c800c00008b740088040c0003880d0c028a0400808f080160a004308091c0601851880160230a0341a84001a36009425aa94401a3230401a8a88823452080034c604401ae220e0301a844038b200c102c9c0401a0af0000c0000020c1010044c8000000c0030200c1080000c3003004c806088847804400c8004003c8060000cc000400c80b0888408c0002c10e0000cc0c0000cf000002d020406691400042d8210c0000b32200c1300000c3300af449980ab0419b440088300c0102ba0020dc100405aaaa080040bc0002d12e0110ee180022d00f000000c0002001c1004008c10600908307008088000003c0010806ca00c003c1ec0010400c1102c800000cc0040008cb000000cc001102cc27008d80000000cf000210e0002211c0004438c0000030c3223001d0003003d009c0728900142bd20e0210a8040308ea00030ce090116e40000030cc4000bb44000438ce00bb04cc2000d040002681e060449840000840e30300c0880100e3800144ea881108e7021500e808042689e85004ac606200d807000840ec1102e10e000488ee1100e00f0000f000002201f00040f8010000f003020001f80111e2881544ba800044fb000d50a09804010afa70008c700c00f00b000000fc000102fe1100fe0020000df7

/-- No two of three bars collide. -/
def clear (w a b c : Nat) : Bool :=
  !w.testBit (4*a+b) && !w.testBit (8+(4*a+c)) && !w.testBit (16+(4*b+c))

def below (k : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun i r => f i && r) k

theorem below_spec {k : Nat} {f : Nat → Bool} (h : below k f = true) : ∀ i, i < k → f i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have h' : (f k && below k f) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases e : i = k
    · rw [e]; exact h'.1
    · exact ih h'.2 i (by omega)

/-- The window set `w` passes all tests for the rule `r`. -/
def fine (w r : Nat) : Bool :=
  below 2 fun x => below 2 fun y => below 2 fun z =>
    (below 2 fun e => below 2 fun f => !clear w x (2*y+e) (2*z+f) || r.testBit (4*x+(2*y+z))) &&
    (!r.testBit (4*x+(2*y+z)) ||
      (clear w x (2*y) (2*z) || clear w x (2*y) (2*z+1) ||
       clear w x (2*y+1) (2*z) || clear w x (2*y+1) (2*z+1))) &&
    (!(clear w x (2*y) (2*z) && clear w x (2*y+1) (2*z+1)) ||
      (clear w x (2*y) (2*z+1) || clear w x (2*y+1) (2*z))) &&
    (!(clear w x (2*y) (2*z+1) && clear w x (2*y+1) (2*z)) ||
      (clear w x (2*y) (2*z) || clear w x (2*y+1) (2*z+1))) &&
    (!(r.testBit (2*y+z) && r.testBit (4+(2*y+z))) ||
      ((clear w 0 (2*y) (2*z) && clear w 1 (2*y) (2*z)) ||
       (clear w 0 (2*y) (2*z+1) && clear w 1 (2*y) (2*z+1)) ||
       (clear w 0 (2*y+1) (2*z) && clear w 1 (2*y+1) (2*z)) ||
       (clear w 0 (2*y+1) (2*z+1) && clear w 1 (2*y+1) (2*z+1)))) &&
    (!(r.testBit (4*x+z) && r.testBit (4*x+(2+z))) ||
      ((clear w x 1 (2*z) && clear w x 2 (2*z)) ||
       (clear w x 1 (2*z+1) && clear w x 2 (2*z+1)))) &&
    (!(r.testBit (4*x+2*y) && r.testBit (4*x+(2*y+1))) ||
      ((clear w x (2*y) 1 && clear w x (2*y) 2) ||
       (clear w x (2*y+1) 1 && clear w x (2*y+1) 2)))

theorem windows_fine : below 256 (fun r => fine (windows >>> (32*r)) r) = true := by
  decide
#print axioms windows_fine
end
end EveryRuleBars
