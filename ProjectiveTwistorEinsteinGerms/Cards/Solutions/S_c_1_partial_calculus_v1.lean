module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A linear form on `ℂ^4` is the sum of its values on the basis vectors times the
coordinate projections. -/
theorem S_c_1_partial_calculus_v1.rep (L : C1Pt →L[ℂ] ℂ) :
    L = ∑ i : Fin 4, L (Pi.single i 1) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ i : Fin 4, v i • (Pi.single i 1 : C1Pt) := pi_eq_sum_univ' v
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, mul_comm]

theorem S_c_1_partial_calculus_v1 (h₁ : T_holo_partial_differentiable) :
    T_c_1_partial_calculus := by
  have hp := h₁
  unfold T_holo_partial_differentiable at hp
  unfold T_c_1_partial_calculus
  intro U f hU hf
  have hD : ∀ a : Fin 4, DifferentiableOn ℂ (c1D a f) U :=
    fun a => hp C1Pt U f (Pi.single a 1) hU hf
  refine ⟨hD, ?_⟩
  intro a b x hx
  have hrep : fderiv ℂ f = ∑ i : Fin 4, fun y => c1D i f y •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i := by
    funext y
    rw [Finset.sum_apply]
    exact S_c_1_partial_calculus_v1.rep (fderiv ℂ f y)
  have hdiff : DifferentiableAt ℂ (fderiv ℂ f) x := by
    rw [hrep]
    exact DifferentiableAt.sum fun i _ =>
      ((hD i).differentiableAt (hU.mem_nhds hx)).smul_const _
  have hev : ∀ᶠ y in nhds x, HasFDerivAt f (fderiv ℂ f y) y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      (hf.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hev hdiff.hasFDerivAt
    (Pi.single a 1 : C1Pt) (Pi.single b 1 : C1Pt)
  have key : ∀ p q : Fin 4, c1D p (c1D q f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single p 1 : C1Pt) (Pi.single q 1 : C1Pt) := by
    intro p q
    show fderiv ℂ (fun y => fderiv ℂ f y (Pi.single q 1 : C1Pt)) x (Pi.single p 1 : C1Pt) = _
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [key a b, key b a]
  exact hsym

end ProjectiveTwistorEinsteinGerms.Cards
