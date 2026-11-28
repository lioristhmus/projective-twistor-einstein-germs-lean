module

public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPrimitive
public import ProjectiveTwistorEinsteinGerms.Analysis.ContinuousPathOperator

/-!
# An actual analytic Volterra path from the inverse of a bounded operator

The equation is solved on the original continuous-path space by an actual
Banach-algebra inverse. No existence field is assumed. Its coefficient is
the analytic radial lift of the given joint analytic operator field.
Reparameterization and the complex ODE are subsequent bridges.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticVolterraPath

open AnalyticRadialLift
open scoped Topology
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F]

abbrev Path (F : Type*) [TopologicalSpace F] := C(Segment, F)

def operator (A : C(Segment, F →L[ℂ] F)) (z : ℂ) : Path F →L[ℂ] Path F :=
  z • ((VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F) *
    ContinuousPathOperator.coefficientCLM A)

theorem operator_apply (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (f : Path F) (s : Segment) :
    operator A z f s = z • ∫ t in (0 : ℝ)..(s : ℝ),
      A (Set.projIcc (0 : ℝ) 1 zero_le_one t)
        (f (Set.projIcc (0 : ℝ) 1 zero_le_one t)) := rfl

theorem operator_zero (A : C(Segment, F →L[ℂ] F)) : operator A 0 = 0 := by
  unfold operator
  exact zero_smul ℂ ((VolterraPrimitive.primitiveCLM : C(Segment, F) →L[ℂ] C(Segment, F)) *
    ContinuousPathOperator.coefficientCLM A)

theorem isUnit_one_add_operator (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (h : ‖operator A z‖ < 1) : IsUnit (1 + operator A z) := by
  have hn : ‖-operator A z‖ < 1 := (norm_neg (operator A z)).trans_lt h
  simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-operator A z) hn).isUnit

def solution (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F) : Path F :=
  Ring.inverse (1 + operator A z) (ContinuousMap.const Segment v)

theorem solution_add_operator (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) :
    solution A z v + operator A z (solution A z v) = ContinuousMap.const Segment v := by
  have he := congrArg (fun T : Path F →L[ℂ] Path F => T (ContinuousMap.const Segment v))
    (Ring.mul_inverse_cancel (1 + operator A z) (isUnit_one_add_operator A z h))
  change solution A z v + operator A z (solution A z v) = ContinuousMap.const Segment v at he
  exact he

theorem solution_integral_equation (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) (s : Segment) :
    solution A z v s + z • (∫ t in (0 : ℝ)..(s : ℝ),
      A (Set.projIcc (0 : ℝ) 1 zero_le_one t)
        (solution A z v (Set.projIcc (0 : ℝ) 1 zero_le_one t))) = v := by
  have he := congrArg (fun f : Path F => f s) (solution_add_operator A z v h)
  simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, operator_apply] using he

theorem solution_initial (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) : solution A z v ⟨0, le_rfl, zero_le_one⟩ = v := by
  simpa only [intervalIntegral.integral_same, smul_zero, add_zero] using
    solution_integral_equation A z v h ⟨0, le_rfl, zero_le_one⟩

theorem solution_unique (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) (f : Path F)
    (hf : f + operator A z f = ContinuousMap.const Segment v) : f = solution A z v := by
  have he := congrArg (fun T : Path F →L[ℂ] Path F => T f)
    (Ring.inverse_mul_cancel (1 + operator A z) (isUnit_one_add_operator A z h))
  have hf' : (1 + operator A z) f = ContinuousMap.const Segment v := hf
  change Ring.inverse (1 + operator A z) ((1 + operator A z) f) = f at he
  rw [hf'] at he
  exact he.symm

theorem analyticAt_operator (R : E × ℂ → C(Segment, F →L[ℂ] F)) (q₀ : E)
    (hR : AnalyticAt ℂ R (q₀, 0)) :
    AnalyticAt ℂ (fun y : E × ℂ => operator (R y) y.2) (q₀, 0) := by
  have hcoeff : AnalyticAt ℂ
      (fun B : C(Segment, F →L[ℂ] F) => ContinuousPathOperator.coefficientCLM B)
      (R (q₀, 0)) := by
    simpa only using! ContinuousLinearMap.analyticAt (𝕜 := ℂ)
      (E := C(Segment, F →L[ℂ] F)) (F := Path F →L[ℂ] Path F)
      (ContinuousPathOperator.coefficientCLM (F := F)) (R (q₀, 0))
  have hp : AnalyticAt ℂ
      (fun _ : E × ℂ => (VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F))
      (q₀, 0) := analyticAt_const
  have hprod : AnalyticAt ℂ (fun y : E × ℂ =>
      (VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F) *
        ContinuousPathOperator.coefficientCLM (R y)) (q₀, 0) := by
    simpa only using! AnalyticAt.mul (𝕜 := ℂ) (A := Path F →L[ℂ] Path F)
      (E := E × ℂ) hp (hcoeff.comp (f := R) hR)
  have hz : AnalyticAt ℂ (fun y : E × ℂ => y.2) (q₀, 0) := analyticAt_snd
  have : IsBoundedSMul ℂ (Path F →L[ℂ] Path F) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := Path F →L[ℂ] Path F)
  exact AnalyticAt.smul (𝕜 := ℂ) (A := ℂ) (E := E × ℂ)
    (F := Path F →L[ℂ] Path F) hz hprod

variable [Nontrivial F]

theorem analyticAt_solution (R : E × ℂ → C(Segment, F →L[ℂ] F)) (q₀ : E)
    (hR : AnalyticAt ℂ R (q₀, 0)) (v : F) :
    AnalyticAt ℂ (fun y : E × ℂ => solution (R y) y.2 v) (q₀, 0) := by
  have hK := analyticAt_operator R q₀ hR
  have hinv : AnalyticAt ℂ
      (fun y : E × ℂ => Ring.inverse (1 + operator (R y) y.2)) (q₀, 0) := by
    have hi : AnalyticAt ℂ (fun T : Path F →L[ℂ] Path F => Ring.inverse (1 + T))
        (operator (R (q₀, 0)) (0 : ℂ)) := by
      simpa only [operator_zero] using analyticAt_inverse_one_add ℂ (Path F →L[ℂ] Path F)
    exact hi.comp (f := fun y : E × ℂ => operator (R y) y.2) hK
  have heval : AnalyticAt ℂ (fun T : Path F →L[ℂ] Path F => T (ContinuousMap.const Segment v))
      (Ring.inverse (1 + operator (R (q₀, 0)) 0)) := by
    simpa only using! ContinuousLinearMap.analyticAt (𝕜 := ℂ)
      (E := Path F →L[ℂ] Path F) (F := Path F)
      (ContinuousLinearMap.apply ℂ (Path F) (ContinuousMap.const Segment v))
      (Ring.inverse (1 + operator (R (q₀, 0)) 0))
  exact heval.comp (f := fun y : E × ℂ => Ring.inverse (1 + operator (R y) y.2)) hinv

/-- The constructed analytic path solves the actual radial integral equation
on one common neighborhood, with the prescribed initial value and uniqueness. -/
theorem exists_analytic_radial_solution (A : E × ℂ → F →L[ℂ] F) (q₀ : E)
    (hA : AnalyticAt ℂ A (q₀, 0)) (v : F) :
    ∃ Y : E × ℂ → Path F, AnalyticAt ℂ Y (q₀, 0) ∧
      ∀ᶠ y in 𝓝 (q₀, 0), Y y ⟨0, le_rfl, zero_le_one⟩ = v ∧
        (∀ s : Segment, Y y s + y.2 • (∫ t in (0 : ℝ)..(s : ℝ),
          A (y.1, (((Set.projIcc (0 : ℝ) 1 zero_le_one t : Segment) : ℝ) : ℂ) * y.2)
            (Y y (Set.projIcc (0 : ℝ) 1 zero_le_one t))) = v) := by
  obtain ⟨R, hR, hactual⟩ := exists_radial_lift A q₀ hA
  have hK := analyticAt_operator R q₀ hR
  have hnorm : ∀ᶠ y in 𝓝 (q₀, 0), ‖operator (R y) y.2‖ < 1 := by
    have hz : ‖operator (R (q₀, 0)) (0 : ℂ)‖ = 0 := by
      calc
        _ = ‖(0 : Path F →L[ℂ] Path F)‖ := congrArg norm (operator_zero _)
        _ = 0 := ContinuousLinearMap.opNorm_zero (E := Path F) (F := Path F)
    have hsmall : ‖operator (R (q₀, 0)) (0 : ℂ)‖ < 1 := hz.trans_lt zero_lt_one
    have hn : ContinuousAt (fun y : E × ℂ => ‖operator (R y) y.2‖) (q₀, 0) :=
      by
        simpa only using! ContinuousAt.norm (E := Path F →L[ℂ] Path F)
          (f := fun y : E × ℂ => operator (R y) y.2) hK.continuousAt
    exact hn.eventually
      (show ∀ᶠ t : ℝ in 𝓝 ‖operator (R (q₀, 0)) (0 : ℂ)‖, t < 1 from gt_mem_nhds hsmall)
  refine ⟨fun y => solution (R y) y.2 v, analyticAt_solution R q₀ hR v, ?_⟩
  filter_upwards [hactual, hnorm] with y hy hk
  refine ⟨solution_initial (R y) y.2 v hk, fun s => ?_⟩
  have he := solution_integral_equation (R y) y.2 v hk s
  simpa only [hy] using he

end ProjectiveTwistorEinsteinGerms.AnalyticVolterraPath
