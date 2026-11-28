module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- In finite dimension, a continuous linear functional is the sum of its values on a basis
times the coordinate functionals. -/
theorem S_holo_contDiffOn_v1.clm_eq_sum (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] ℂ) :
    T = ∑ i, T (Module.finBasis ℂ E i) •
      LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i) := by
  refine ContinuousLinearMap.ext (fun w => ?_)
  rw [_root_.sum_apply]
  calc T w = T (∑ i, (Module.finBasis ℂ E).repr w i • Module.finBasis ℂ E i) := by
        rw [Module.Basis.sum_repr]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem S_holo_contDiffOn_v1 (h₁ : T_holo_partial_differentiable) : T_holo_contDiffOn := by
  unfold T_holo_contDiffOn
  unfold T_holo_partial_differentiable at h₁
  intro E _ _ _ U f hU hf n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffOn_zero.2 hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hsum : ContDiffOn ℂ n (fun y => ∑ i, fderiv ℂ f y (Module.finBasis ℂ E i) •
        LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i)) U :=
      ContDiffOn.sum (fun i _ =>
        (ih _ (h₁ E U f (Module.finBasis ℂ E i) hU hf)).smul contDiffOn_const)
    exact hsum.congr (fun y _ => S_holo_contDiffOn_v1.clm_eq_sum E (fderiv ℂ f y))

end ProjectiveTwistorEinsteinGerms.Cards
