module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticPolynomialFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRadiusLossBanachFlow

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedSpencerLinear OriginalRecordPointHorizontal
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds ActualGroupedAnalyticRecordSpace
open ActualRecordOriginalField ActualOriginalFormalGenerator ActualOriginalHorizontalField
open ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants
open OriginalTensorRecordSum OriginalTensorTimeDerivative OriginalRecordPolynomialSums
open OriginalTensorUniformBanachMajorant OriginalAnalyticPolynomialFlow
open scoped BigOperators NNReal Topology

/-- Restriction preserves the SAME original family and is complex linear. -/
def restrictionLinear (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t) :
    Record t →ₗ[ℂ] Record u where
  toFun := restrict u t hu ht hut
  map_add' X Y := by
    apply toFamily_injective u hu
    simp only [restrict_toFamily,toFamily_add]
  map_smul' c X := by
    apply toFamily_injective u hu
    simp only [restrict_toFamily,toFamily_smul,RingHom.id_apply]

def restriction (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t) :
    Record t →L[ℂ] Record u :=
  (restrictionLinear u t hu ht hut).mkContinuous 1 (fun X => by
    simpa only [restrictionLinear,one_mul] using! restrict_norm_le u t hu ht hut X)

theorem restriction_toFamily (u t : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u ≤ t) (X : Record t) :
    toFamily u (restriction u t hu ht hut X) = toFamily t X :=
  restrict_toFamily u t hu ht hut X

theorem actual_scalar_derivative_zero (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun v : ℕ × ℕ => normalized v.2 (tensorCoefficients a X0 v.1 v.2)*s^v.1*t^v.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s) (r : ℕ) :
    (toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) r).2 = 0 := by
  have hh := actual_generator_value a X0 s t hs ht h hT z hz (.inl ())
  rw [variableObservation_toFamily] at hh
  change scalarField (toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z)) =
    evaluatedCurve t ht (tensorCoefficients a X0) hT
      (HPoint (ActualOriginalLeadingFamily.tangentPoint a) cosmologicalVariable) z at hh
  rw [HPoint_cosmological_zero] at hh
  have hzero : scalarField (toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z)) = 0 := by
    simpa only [evaluatedCurve,map_zero] using hh
  cases r with
  | zero =>
    funext i
    have hi : i = scalarZero := by
      exact @Subsingleton.elim (Fin 1) (inferInstance : Subsingleton (Fin 1)) i scalarZero
    subst i
    exact hzero
  | succ r =>
    funext i
    exact Fin.elim0 (show Fin 0 from i)

/-- Full original tensors are identified by ALL native count components, including Lambda. -/
theorem actual_full_family_field (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun v : ℕ × ℕ => normalized v.2 (tensorCoefficients a X0 v.1 v.2)*s^v.1*t^v.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s) :
    toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) =
      originalFullField t (recordSolution t ht (tensorCoefficients a X0) hT z) a := by
  funext r
  apply Prod.ext
  · apply Prod.ext
    · apply mixedComponent_ext
      intro i j
      exact actual_positive_component_field a X0 s t hs ht h hT z hz r (i,j)
    · apply mixedComponent_ext
      intro i j
      exact actual_negative_component_field a X0 s t hs ht h hT z hz r (i,j)
  · exact (actual_scalar_derivative_zero a X0 s t hs ht h hT z hz r).trans
      (originalFullField_scalar_zero t (recordSolution t ht (tensorCoefficients a X0) hT z) a r).symm

/-- The derivative lives at a strictly SMALLER radius; the field keeps its original theta domain. -/
theorem actual_radius_loss_hasDerivAt (a : EuclideanSpace ℂ Index) (X0 : Family) (s t u : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hut : u < t)
    (h : Summable (fun v : ℕ × ℕ => normalized v.2 (tensorCoefficients a X0 v.1 v.2)*s^v.1*t^v.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s)
    (hθ : theta groupedB u ‖recordSolution t ht (tensorCoefficients a X0) hT z‖ < 1) :
    HasDerivAt
      (fun w => restriction u t hu ht hut.le (recordSolution t ht (tensorCoefficients a X0) hT w))
      (horizontalRecord u t hu ht hut (recordSolution t ht (tensorCoefficients a X0) hT z) a) z := by
  have hd := (restriction u t hu ht hut.le).hasFDerivAt.comp_hasDerivAt z
    (recordSolution_hasDerivAt (tensorCoefficients a X0) s t hs ht h hT z hz)
  have he : restriction u t hu ht hut.le (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) =
      horizontalRecord u t hu ht hut (recordSolution t ht (tensorCoefficients a X0) hT z) a := by
    apply toFamily_injective u hu
    rw [restriction_toFamily,horizontalRecord_toFamily u t hu ht hut _ _ hθ,
      actual_full_family_field a X0 s t hs ht h hT z hz]
  exact hd.congr_deriv he

theorem double_summability_of_time_bound (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hT : ∀ k, SummableFamily t (T k)) (B : ℕ → ℝ) (hB : Summable B)
    (hb : ∀ k, ‖(s : ℂ)^k • recordCoefficient t ht T hT k‖ ≤ B k) :
    Summable (fun v : ℕ × ℕ => normalized v.2 (T v.1 v.2)*s^v.1*t^v.2) := by
  have hn : ∀ v : ℕ × ℕ, 0 ≤ normalized v.2 (T v.1 v.2)*s^v.1*t^v.2 := fun v =>
    mul_nonneg (mul_nonneg (normalized_nonneg _ _) (pow_nonneg hs.le _)) (pow_nonneg ht.le _)
  have htime : Summable (fun k => ‖recordCoefficient t ht T hT k‖*s^k) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _)) _ hB
    intro k
    simpa only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_comm] using hb k
  apply (summable_prod_of_nonneg hn).mpr
  refine ⟨?_,?_⟩
  · intro k
    have hh := (hT k).mul_right (s^k)
    apply hh.congr
    intro r
    rw [weight_groupedNorm]
    ring
  · exact htime.congr (fun k => recordCoefficient_weighted_norm T s t ht hT k)

/-- A common positive output radius exists for ANY finite bound; no smallness of the input. -/
theorem common_output_radius (t C : ℝ) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ u < t ∧ theta groupedB u C < 1 := by
  have hc : Continuous (fun u : ℝ => theta groupedB u C) := by unfold theta; fun_prop
  have hsmall : ∀ᶠ u : ℝ in 𝓝 0, theta groupedB u C < 1 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp [theta])
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let u := min (t/2) (ε/2)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hut : u < t := (min_le_left _ _).trans_lt (by linarith)
  have hue : u < ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨u,hu,hut,hball ?_⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hu] using hue

/-- Common radii are chosen BEFORE all bounded original inputs and directions. -/
theorem original_uniform_radius_loss_flow (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t u : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hut : u < t), t < R ∧
      ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
        familyNorm R X0 ≤ M → ∃ hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k),
          toFamily u (restriction u t hu ht hut.le
            (recordSolution t ht (tensorCoefficients a X0) hT 0)) = X0 ∧
          ∀ z : ℂ, ‖z‖ < s →
            HasSum (fun k => z^k • recordCoefficient t ht (tensorCoefficients a X0) hT k)
              (recordSolution t ht (tensorCoefficients a X0) hT z) ∧
            theta groupedB u ‖recordSolution t ht (tensorCoefficients a X0) hT z‖ < 1 ∧
            HasDerivAt
              (fun w => restriction u t hu ht hut.le (recordSolution t ht (tensorCoefficients a X0) hT w))
              (horizontalRecord u t hu ht hut (recordSolution t ht (tensorCoefficients a X0) hT z) a) z := by
  obtain ⟨s,t,hs,ht,htR,B,hB,_hB0,hinput⟩ := uniform_original_Banach_time_majorant A M R hA hM hR
  obtain ⟨u,hu,hut,hθ⟩ := common_output_radius t (∑' k, B k) ht
  refine ⟨s,t,u,hs,ht,hu,hut,htR,?_⟩
  intro a X0 ha hX hMX
  obtain ⟨hT,hbound,hsum⟩ := hinput a X0 ha hX hMX
  have hd := double_summability_of_time_bound (tensorCoefficients a X0) s t hs ht hT B hB
    (hbound (s : ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using (le_refl s)))
  refine ⟨hT,?_,?_⟩
  · rw [restriction_toFamily,recordSolution_zero,recordCoefficient_toFamily,tensorCoefficients_zero]
  · intro z hz
    have hactual : theta groupedB u ‖recordSolution t ht (tensorCoefficients a X0) hT z‖ < 1 :=
      (theta_mono_mass u _ _ (hsum z hz.le)).trans_lt hθ
    exact ⟨recordSolution_hasSum (tensorCoefficients a X0) s t hs ht hd hT z hz.le,hactual,
      actual_radius_loss_hasDerivAt a X0 s t u hs ht hu hut hd hT z hz hactual⟩

end ProjectiveTwistorEinsteinGerms.OriginalRadiusLossBanachFlow
