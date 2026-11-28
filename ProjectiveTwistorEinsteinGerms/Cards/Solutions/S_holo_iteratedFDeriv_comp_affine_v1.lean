module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_iteratedFDeriv_comp_affine_v1 : T_holo_iteratedFDeriv_comp_affine := by
  unfold T_holo_iteratedFDeriv_comp_affine
  intro E F _ _ _ _ f U L c x n hU hf hx v
  have hSo : IsOpen ((fun u : F => u + c) ⁻¹' U) :=
    hU.preimage (continuous_id.add continuous_const)
  have hg : ContDiffOn ℂ n (fun u : F => f (u + c)) ((fun u : F => u + c) ⁻¹' U) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hu => hu)
  have hLo : IsOpen (L ⁻¹' ((fun u : F => u + c) ⁻¹' U)) := hSo.preimage L.continuous
  have hxS : x ∈ L ⁻¹' ((fun u : F => u + c) ⁻¹' U) := hx
  have key := L.iteratedFDerivWithin_comp_right hg hSo.uniqueDiffOn hLo.uniqueDiffOn hxS
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hLo hxS,
    iteratedFDerivWithin_of_isOpen n hSo (show L x ∈ (fun u : F => u + c) ⁻¹' U from hx)]
    at key
  calc iteratedFDeriv ℂ n (fun y => f (L y + c)) x v
      = iteratedFDeriv ℂ n ((fun u : F => f (u + c)) ∘ L) x v := rfl
    _ = iteratedFDeriv ℂ n f (L x + c) (fun i => L (v i)) := by
      rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_comp_add_right]

end ProjectiveTwistorEinsteinGerms.Cards
