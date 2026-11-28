module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteSeriesNormCalculus
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DirectionalFiniteSeriesNorm

open FiniteSeriesNormCalculus
open scoped BigOperators

variable {𝕜 E F A : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]

theorem hasBound_nonexpansive {f : E → F} {B : ℝ}
    (hf : HasBound (𝕜 := 𝕜) f B) (L : F →L[𝕜] A) (hL : ‖L‖ ≤ 1) :
    HasBound (𝕜 := 𝕜) (fun x => L (f x)) B := by
  apply hasBound_mono (hasBound_postcompose hf L)
  calc
    ‖L‖*B ≤ 1*B := mul_le_mul_of_nonneg_right hL (hasBound_nonneg hf)
    _ = B := one_mul B

variable {I : Type*} [Fintype I]
  {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

def coordinateInjection [DecidableEq I] (i : I) : G i →L[𝕜] (A × (∀ i, G i)) :=
  (ContinuousLinearMap.inr 𝕜 A (∀ i, G i)).comp (ContinuousLinearMap.single 𝕜 G i)

/-- Equality on ALL independent typed arguments,before any diagonal substitution. -/
theorem option_injections_apply [DecidableEq I]
    (D : A →L[𝕜] ContinuousMultilinearMap 𝕜 G F) (a : A) (v : ∀ i, G i) :
    D.continuousMultilinearMapOption
      (Option.rec (ContinuousLinearMap.inl 𝕜 A (∀ i, G i) a)
        (fun i => coordinateInjection (𝕜 := 𝕜) (A := A) (G := G) i (v i))) = D a v := by
  change D a (fun i => (Pi.single i (v i)) i) = D a v
  simp only [Pi.single_eq_same]

theorem coordinateInjection_norm_le_one [DecidableEq I] (i : I) :
    ‖coordinateInjection (𝕜 := 𝕜) (A := A) (G := G) i‖ ≤ 1 := by
  calc
    _ ≤ ‖ContinuousLinearMap.inr 𝕜 A (∀ i, G i)‖ * ‖ContinuousLinearMap.single 𝕜 G i‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*1 := mul_le_mul (ContinuousLinearMap.norm_inr_le_one 𝕜 A (∀ i, G i))
      (ContinuousLinearMap.norm_single_le_one 𝕜 G i) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The standard Option lift retains the original operator norm bound. -/
theorem option_operator_norm_le (D : A →L[𝕜] ContinuousMultilinearMap 𝕜 G F) :
    ‖D.continuousMultilinearMapOption‖ ≤ ‖D‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg D) ?_
  intro v
  change ‖D (v none).1 (fun i => (v (some i)).2 i)‖ ≤ ‖D‖*∏ o, ‖v o‖
  rw [Fintype.prod_option,← mul_assoc]
  apply ((D (v none).1).le_opNorm _).trans
  gcongr with i _
  · exact (D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg D))
  · exact (norm_le_pi_norm _ _).trans (norm_snd_le _)

/-- Separate global finite-series witnesses keep each factor of the sharp product budget. -/
theorem hasBound_directional (D : A →L[𝕜] ContinuousMultilinearMap 𝕜 G F)
    (a : E → A) (g : ∀ i, E → G i) (A0 : ℝ) (B : I → ℝ)
    (ha : HasBound (𝕜 := 𝕜) a A0) (hg : ∀ i, HasBound (𝕜 := 𝕜) (g i) (B i)) :
    HasBound (𝕜 := 𝕜) (fun x => D (a x) (fun i => g i x)) (‖D‖*A0*∏ i, B i) := by
  classical
  let inputs : Option I → E → (A × (∀ i, G i)) :=
    Option.rec (fun x => ContinuousLinearMap.inl 𝕜 A (∀ i, G i) (a x))
      (fun i x => coordinateInjection (𝕜 := 𝕜) (A := A) (G := G) i (g i x))
  let budgets : Option I → ℝ := Option.rec A0 B
  have hi : ∀ o, HasBound (𝕜 := 𝕜) (inputs o) (budgets o) := by
    intro o
    cases o with
    | none =>
      exact hasBound_nonexpansive ha (ContinuousLinearMap.inl 𝕜 A (∀ i, G i))
        (ContinuousLinearMap.norm_inl_le_one 𝕜 A (∀ i, G i))
    | some i =>
      exact hasBound_nonexpansive (hg i) (coordinateInjection (𝕜 := 𝕜) (A := A) (G := G) i)
        (coordinateInjection_norm_le_one (𝕜 := 𝕜) (A := A) (G := G) i)
  have h := hasBound_multilinear_of_norm_le D.continuousMultilinearMapOption inputs budgets
    ‖D‖ (option_operator_norm_le D) hi
  change HasBound (𝕜 := 𝕜) (fun x => D (a x) (fun i => (Pi.single i (g i x)) i))
    (‖D‖*∏ o, budgets o) at h
  simpa only [Pi.single_eq_same,Fintype.prod_option,budgets,mul_assoc] using! h

theorem hasBound_directional_of_norm_le (D : A →L[𝕜] ContinuousMultilinearMap 𝕜 G F)
    (a : E → A) (g : ∀ i, E → G i) (A0 : ℝ) (B : I → ℝ) (K : ℝ) (hD : ‖D‖ ≤ K)
    (ha : HasBound (𝕜 := 𝕜) a A0) (hg : ∀ i, HasBound (𝕜 := 𝕜) (g i) (B i)) :
    HasBound (𝕜 := 𝕜) (fun x => D (a x) (fun i => g i x)) (K*A0*∏ i, B i) := by
  apply hasBound_mono (hasBound_directional D a g A0 B ha hg)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (hasBound_nonneg ha))
    (Finset.prod_nonneg (fun i _ => hasBound_nonneg (hg i)))

end ProjectiveTwistorEinsteinGerms.DirectionalFiniteSeriesNorm
