module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_top_order_flat_pullback_linearization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Amplitude.SmallExtension
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Matrix
open scoped BigOperators

theorem S_9_7_top_order_flat_pullback_linearization_v1_v1
    (hTop : T_5_ft13_defect_and_constant_v1) : T_9_7_top_order_flat_pullback_linearization_v1 := by
  intro ι _ N M η U U' V V' u v du dv hM hU hV' hDU hDV hPull
  let H := highestGenerator N
  have hHighest (a : JetAlgebra (N + 1)) : H * a = residue (N + 1) a • H :=
    hTop.2.2.2.1 N a
  have hTerm (a b : ι) :
      U' a * (M a b * V' b) - U a * (M a b * V b) =
      (du a * (η a b * v b) + u a * (η a b * dv b)) • H := by
    calc
      _ = (du a • H) * (M a b * V' b) + (dv b • H) * (M a b * U a) := by
        have hu : U' a = U a + du a • H := hDU a
        have hv : V' b = V b + dv b • H := hDV b
        rw [hu, hv]
        ring
      _ = _ := by
        rw [smul_mul_assoc, smul_mul_assoc, hHighest, hHighest, map_mul, map_mul,
          hM, hV', hU, smul_smul, smul_smul, ← add_smul]
        congr 1
        ring
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hPull ⊢
  have hSum : ∑ a : ι, ∑ b : ι, (U' a * (M a b * V' b) - U a * (M a b * V b)) = 0 := by
    simp only [Finset.sum_sub_distrib, hPull, sub_self]
  have hSum' :
      ((∑ a : ι, ∑ b : ι, du a * (η a b * v b)) + ∑ a : ι, ∑ b : ι, u a * (η a b * dv b)) • H = 0 := by
    simpa only [hTerm, ← Finset.sum_smul, Finset.sum_add_distrib] using hSum
  exact smul_left_injective ℂ (highestGenerator_ne_zero N) (hSum'.trans (zero_smul ℂ H).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
