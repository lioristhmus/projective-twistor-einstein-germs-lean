module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_chiral_cotangent_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_ray_spin_swap_and_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_swapped
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_swap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_curved_chiral_cotangent_atlas_v1` (Theorem 8.2 Block CL-C3)

Assembles the full curved Theorem 8.2 on BOTH pure chiral axes (`U⁻ = 0` and `U⁺ = 0`), at EVERY
numerical scalar `Λ : ℂ` (including `Λ = 0`) and arbitrary Weyl/Petrov type:
1. Positive pure-chiral axis (`U⁻ = 0`) for arbitrary admitted `IsRayObjectT Λ S`;
2. Negative pure-chiral axis (`U⁺ = 0`) for arbitrary admitted `IsRayObjectT Λ S` with explicit
   `spinSwapPoint` connection and `ℓ*_x` vs conormal fiber role reversal;
3. Commutation of Proposition 8.1 contact-affine comparisons `(K, d, u)` between ANY two
   independently admitted ray objects `S₁, S₂` with the common `ℙ(T^* Z_±)` comparison on BOTH
   pure chiral axes;
4. Explicit `ε = 1` generated ray object `B.ray p 1` specialization on BOTH pure chiral axes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Elementary helpers (packing helpers, scalar curvature, spin-swap norm, fixed-mark isometry comp, P81 comp/restrict) -/

private lemma clc3_ex11 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ α₁₀ α₁₁ : Type*}
    {P : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → α₉ → α₁₀ → α₁₁ → Prop}
    (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄) (x₅ : α₅) (x₆ : α₆)
    (x₇ : α₇) (x₈ : α₈) (x₉ : α₉) (x₁₀ : α₁₀) (x₁₁ : α₁₁)
    (h : P x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ :=
  ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁, h⟩

private lemma clc3_ex10 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ α₁₀ : Type*}
    {P : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → α₉ → α₁₀ → Prop}
    (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄) (x₅ : α₅)
    (x₆ : α₆) (x₇ : α₇) (x₈ : α₈) (x₉ : α₉) (x₁₀ : α₁₀)
    (h : P x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ :=
  ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, h⟩

private lemma clc3_and10 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ Q : Prop}
    (h₁ : P₁) (h₂ : P₂) (h₃ : P₃) (h₄ : P₄) (h₅ : P₅)
    (h₆ : P₆) (h₇ : P₇) (h₈ : P₈) (h₉ : P₉) (h₁₀ : P₁₀) (hq : Q) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ Q :=
  ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hq⟩

private lemma clc3_and5 {P₁ P₂ P₃ P₄ P₅ Q : Prop}
    (h₁ : P₁) (h₂ : P₂) (h₃ : P₃) (h₄ : P₄) (h₅ : P₅) (hq : Q) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ Q :=
  ⟨h₁, h₂, h₃, h₄, h₅, hq⟩

private lemma clc3_markScalarCurvature_of_einstein (Λ : ℂ) (g : MetricField)
    (hg0 : g 0 = FixedTangent.metric)
    (hRic0 : ∀ b c, WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) 0 b c = Λ * g 0 b c) :
    markScalarCurvature g / 4 = Λ := by
  have hInv0 : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g 0 = FixedTangent.metric := by
    change (g 0)⁻¹ = FixedTangent.metric
    rw [hg0]
    exact Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
  have hVal : markScalarCurvature g = 4 * Λ := by
    unfold markScalarCurvature
    simp_rw [hInv0, hRic0, hg0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]
    norm_num
    ring
  rw [hVal]
  ring

private lemma clc3_spinSwapPoint_inv (x : Point) : spinSwapPoint (spinSwapPoint x) = x := by
  ext i; rcases i with ⟨a, b⟩; rfl

private lemma clc3_spinSwapPoint_zero : spinSwapPoint 0 = 0 := rfl

private lemma clc3_spinSwapPoint_norm (x : Point) : ‖spinSwapPoint x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; exact norm_le_pi_norm x (spinSwapIdx i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h : x i = spinSwapPoint x (spinSwapIdx i) := by rcases i with ⟨a, b⟩; rfl
    rw [h]; exact norm_le_pi_norm (spinSwapPoint x) (spinSwapIdx i)

private lemma clc3_spinSwapPoint_continuous : Continuous spinSwapPoint :=
  continuous_pi fun i => continuous_apply (spinSwapIdx i)

private lemma clc3_spinSwapPoint_tendsto0 : Tendsto spinSwapPoint (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
  simpa only [clc3_spinSwapPoint_zero] using (clc3_spinSwapPoint_continuous.continuousAt (x := (0 : Point))).tendsto

private lemma clc3_spinSwapMetric_inv (g : MetricField) : spinSwapMetric (spinSwapMetric g) = g := by
  funext x
  ext i j
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  simp only [spinSwapMetric, spinSwapMatrix, spinSwapIdx, clc3_spinSwapPoint_inv]

private lemma clc3_fixedMarkIsometry_comp {F₁₂ F₂₃ : Point → Point} {g₁ g₂ g₃ : MetricField}
    (h₁₂ : IsFixedMarkIsometryVia F₁₂ g₁ g₂) (h₂₃ : IsFixedMarkIsometryVia F₂₃ g₂ g₃) :
    IsFixedMarkIsometryVia (fun x => F₂₃ (F₁₂ x)) g₁ g₃ := by
  rcases h₁₂ with ⟨hAna₁, h0₁, hD0₁, hPull₁⟩
  rcases h₂₃ with ⟨hAna₂, h0₂, hD0₂, hPull₂⟩
  have hAna : AnalyticAt ℂ (fun x => F₂₃ (F₁₂ x)) 0 := hAna₂.comp_of_eq hAna₁ h0₁
  have h0 : F₂₃ (F₁₂ 0) = 0 := by rw [h0₁, h0₂]
  have hD0 : HasFDerivAt (fun x => F₂₃ (F₁₂ x)) (ContinuousLinearMap.id ℂ Point) 0 := by
    have h2 : HasFDerivAt F₂₃ (ContinuousLinearMap.id ℂ Point) (F₁₂ 0) := by rw [h0₁]; exact hD0₂
    have h3 : HasFDerivAt (fun x => F₂₃ (F₁₂ x))
        ((ContinuousLinearMap.id ℂ Point).comp (ContinuousLinearMap.id ℂ Point)) 0 :=
      h2.comp (0 : Point) hD0₁
    rw [ContinuousLinearMap.comp_id] at h3
    exact h3
  have hDiff₁ : ∀ᶠ x in 𝓝 (0 : Point), DifferentiableAt ℂ F₁₂ x :=
    hAna₁.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  have hDiff₂ : ∀ᶠ y in 𝓝 (0 : Point), DifferentiableAt ℂ F₂₃ y :=
    hAna₂.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hTend : Tendsto F₁₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [h0₁] using hAna₁.continuousAt.tendsto
  have hPull : ActualNonlinearMetricPullback.pullback (fun x => F₂₃ (F₁₂ x)) g₃ =ᶠ[𝓝 (0 : Point)] g₁ := by
    filter_upwards [hPull₁, hDiff₁, hTend.eventually (hPull₂.and hDiff₂)] with x hxP₁ hxD₁ ⟨hxP₂, hxD₂⟩
    have hJac : ActualNonlinearMetricPullback.jacobian (fun x' => F₂₃ (F₁₂ x')) x =
        ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x) * ActualNonlinearMetricPullback.jacobian F₁₂ x := by
      have hDcomp : fderiv ℂ (fun x' => F₂₃ (F₁₂ x')) x =
          (fderiv ℂ F₂₃ (F₁₂ x)).comp (fderiv ℂ F₁₂ x) :=
        (hxD₂.hasFDerivAt.comp x hxD₁.hasFDerivAt).fderiv
      ext a i
      rw [ActualNonlinearMetricPullback.jacobian_apply, hDcomp, ContinuousLinearMap.comp_apply,
        Matrix.mul_apply]
      have hExp : fderiv ℂ F₁₂ x (Pi.single i (1 : ℂ)) =
          ∑ b : Index, ActualNonlinearMetricPullback.jacobian F₁₂ x b i • Pi.single b (1 : ℂ) := by
        ext b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero, ActualNonlinearMetricPullback.jacobian_apply, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      conv_lhs => rw [hExp]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ActualNonlinearMetricPullback.jacobian_apply,
        ActualNonlinearMetricPullback.jacobian_apply, mul_comm]
    change (ActualNonlinearMetricPullback.jacobian (fun x' => F₂₃ (F₁₂ x')) x).transpose *
      g₃ (F₂₃ (F₁₂ x)) * ActualNonlinearMetricPullback.jacobian (fun x' => F₂₃ (F₁₂ x')) x = g₁ x
    rw [hJac, Matrix.transpose_mul]
    calc (ActualNonlinearMetricPullback.jacobian F₁₂ x).transpose *
          (ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x)).transpose *
          g₃ (F₂₃ (F₁₂ x)) *
          (ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x) * ActualNonlinearMetricPullback.jacobian F₁₂ x)
        = (ActualNonlinearMetricPullback.jacobian F₁₂ x).transpose *
          ((ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x)).transpose *
            g₃ (F₂₃ (F₁₂ x)) * ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x)) *
          ActualNonlinearMetricPullback.jacobian F₁₂ x := by simp only [Matrix.mul_assoc]
      _ = (ActualNonlinearMetricPullback.jacobian F₁₂ x).transpose * g₂ (F₁₂ x) *
          ActualNonlinearMetricPullback.jacobian F₁₂ x := by
          have h2 : (ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x)).transpose *
              g₃ (F₂₃ (F₁₂ x)) * ActualNonlinearMetricPullback.jacobian F₂₃ (F₁₂ x) = g₂ (F₁₂ x) := hxP₂
          rw [h2]
      _ = g₁ x := hxP₁
  exact ⟨hAna, h0, hD0, hPull⟩

private def clc3_p81_restrict (A : P81SourceComparison) (Ω : Set P81RayChart)
    (hΩopen : IsOpen Ω) (hΩsub : Ω ⊆ A.ray.source) : P81SourceComparison where
  ray :=
    { toFun := A.ray
      invFun := A.ray.symm
      source := Ω
      target := A.ray.target ∩ A.ray.symm ⁻¹' Ω
      map_source' := fun y hy => ⟨A.ray.map_source (hΩsub hy), by
        change A.ray.symm (A.ray y) ∈ Ω; rw [A.ray.left_inv (hΩsub hy)]; exact hy⟩
      map_target' := fun _ hw => hw.2
      left_inv' := fun y hy => A.ray.left_inv (hΩsub hy)
      right_inv' := fun w hw => A.ray.right_inv hw.1
      open_source := hΩopen
      open_target := A.ray.symm.continuousOn.isOpen_inter_preimage A.ray.open_target hΩopen
      continuousOn_toFun := A.ray.continuousOn.mono hΩsub
      continuousOn_invFun := A.ray.symm.continuousOn.mono Set.inter_subset_left }
  unit := A.unit
  shift := A.shift

private lemma clc3_p81_comp_isContactAffine {α₁ α₂ α₃ : P81ContactForm}
    {A B : P81SourceComparison}
    (hA : A.IsContactAffine α₁ α₂) (hB : B.IsContactAffine α₂ α₃) :
    (A.comp B).IsContactAffine α₁ α₃ ∧ AnalyticOnNhd ℂ (A.comp B).affine (A.comp B).affineSource := by
  rcases hA with ⟨hAray, hAsymm, hAunit, hAshift, hAunitNZ, hApull⟩
  rcases hB with ⟨hBray, hBsymm, hBunit, hBshift, hBunitNZ, hBpull⟩
  have hRay : AnalyticOnNhd ℂ ((A.comp B).ray : P81RayChart → P81RayChart) (A.comp B).ray.source :=
    fun y hy => (hBray (A.ray y) hy.2).comp_of_eq (hAray y hy.1) rfl
  have hSymm : AnalyticOnNhd ℂ ((A.comp B).ray.symm : P81RayChart → P81RayChart) (A.comp B).ray.target :=
    fun w hw => (hAsymm (B.ray.symm w) hw.2).comp_of_eq (hBsymm w hw.1) rfl
  have hUnit : AnalyticOnNhd ℂ (A.comp B).unit (A.comp B).ray.source :=
    fun y hy => ((hBunit (A.ray y) hy.2).comp_of_eq (hAray y hy.1) rfl).mul (hAunit y hy.1)
  have hUnitNZ : ∀ y ∈ (A.comp B).ray.source, (A.comp B).unit y ≠ 0 :=
    fun y hy => mul_ne_zero (hBunitNZ (A.ray y) hy.2) (hAunitNZ y hy.1)
  have hShift : AnalyticOnNhd ℂ (A.comp B).shift (A.comp B).ray.source := fun y hy =>
    (((hBunit (A.ray y) hy.2).comp_of_eq (hAray y hy.1) rfl).inv (hBunitNZ (A.ray y) hy.2) |>.mul
      (hAshift y hy.1)).add ((hBshift (A.ray y) hy.2).comp_of_eq (hAray y hy.1) rfl)
  have hPull : ∀ y ∈ (A.comp B).ray.source, ∀ v,
      α₃ ((A.comp B).ray y) (fderiv ℂ ((A.comp B).ray : P81RayChart → P81RayChart) y v) =
        (A.comp B).unit y * α₁ y v := by
    intro y hy v
    have hD : fderiv ℂ ((A.comp B).ray : P81RayChart → P81RayChart) y =
        (fderiv ℂ (B.ray : P81RayChart → P81RayChart) (A.ray y)).comp
          (fderiv ℂ (A.ray : P81RayChart → P81RayChart) y) :=
      ((hBray (A.ray y) hy.2).differentiableAt.hasFDerivAt.comp y
        (hAray y hy.1).differentiableAt.hasFDerivAt).fderiv
    change α₃ (B.ray (A.ray y)) (fderiv ℂ ((A.comp B).ray : P81RayChart → P81RayChart) y v) =
      (B.unit (A.ray y) * A.unit y) * α₁ y v
    rw [hD, ContinuousLinearMap.comp_apply, hBpull (A.ray y) hy.2, hApull y hy.1]
    ring
  have hAff : AnalyticOnNhd ℂ (A.comp B).affine (A.comp B).affineSource := fun p hp => by
    have h1 : AnalyticAt ℂ (fun q : P81AffineChart => (A.comp B).ray q.1) p :=
      (hRay p.1 hp.1).comp_of_eq analyticAt_fst rfl
    have h2 : AnalyticAt ℂ (fun q : P81AffineChart => ((A.comp B).unit q.1)⁻¹ * q.2 + (A.comp B).shift q.1) p :=
      (((hUnit p.1 hp.1).comp_of_eq analyticAt_fst rfl |>.inv (hUnitNZ p.1 hp.1)).mul analyticAt_snd).add
        ((hShift p.1 hp.1).comp_of_eq analyticAt_fst rfl)
    exact h1.prod h2
  exact ⟨⟨hRay, hSymm, hUnit, hShift, hUnitNZ, hPull⟩, hAff⟩

private lemma clc3_p81_restrict_isContactAffine {α₁ α₂ : P81ContactForm}
    {A : P81SourceComparison} {Ω : Set P81RayChart} (hΩopen : IsOpen Ω) (hΩsub : Ω ⊆ A.ray.source)
    (hA : A.IsContactAffine α₁ α₂) (hAff : AnalyticOnNhd ℂ A.affine A.affineSource) :
    (clc3_p81_restrict A Ω hΩopen hΩsub).IsContactAffine α₁ α₂ ∧
    AnalyticOnNhd ℂ (clc3_p81_restrict A Ω hΩopen hΩsub).affine
      (clc3_p81_restrict A Ω hΩopen hΩsub).affineSource := by
  rcases hA with ⟨hAray, hAsymm, hAunit, hAshift, hAunitNZ, hApull⟩
  refine ⟨⟨fun y hy => hAray y (hΩsub hy),
      fun w hw => hAsymm w hw.1,
      fun y hy => hAunit y (hΩsub hy),
      fun y hy => hAshift y (hΩsub hy),
      fun y hy => hAunitNZ y (hΩsub hy),
      fun y hy v => hApull y (hΩsub hy) v⟩,
    fun p hp => hAff p ⟨hΩsub hp.1, hp.2⟩⟩

/-! ### Part 1: Atlas saturation of any `IsRayComparisonT` -/

private lemma clc3_atlas_overlap_mem {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ)
    {p : ι × (Fin n → ℂ)} {j₀ j : ι}
    (hj₀ : AtlasInChart O p j₀) (hj : AtlasInChart O p j) :
    atlasCoord φ p j₀ ∈ O j₀ j := by
  have h1 : φ p.1 j₀ p.2 ∈ O j₀ p.1 := hAtlas.2.2.2.2.1 p.1 j₀ hj₀
  have h2 : φ j₀ p.1 (φ p.1 j₀ p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 j₀ p.2 hj₀
  exact (hAtlas.2.2.2.2.2.2.1 j₀ p.1 j (φ p.1 j₀ p.2) h1 (by rwa [h2])).1

private lemma clc3_atlas_chart_coord_holo {ι κ : Type} {n m : ℕ}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {U' : κ → Set (Fin m → ℂ)} {O' : κ → κ → Set (Fin m → ℂ)}
    {φ' : κ → κ → (Fin m → ℂ) → (Fin m → ℂ)}
    {V : ι → Set (Fin n → ℂ)} {f : ι × (Fin n → ℂ) → κ × (Fin m → ℂ)}
    (hAtlas' : IsHoloAtlas m U' O' φ')
    (hMap : IsAtlasMapOn O φ O' φ' V f)
    {i : ι} {y : Fin n → ℂ} {j : κ}
    (hy : y ∈ V i) (hj : AtlasInChart O' (f (i, y)) j) :
    IsAtlasHolAt O' φ' (fun y' => f (i, y')) y j := by
  obtain ⟨j₀, hIn₀, hDiff₀⟩ := hMap.2 (i, y) hy
  have hj₀ : AtlasInChart O' (f (i, y)) j₀ := hIn₀.self_of_nhds
  have hMemO₀ : atlasCoord φ' (f (i, y)) j₀ ∈ O' j₀ j := clc3_atlas_overlap_mem hAtlas' hj₀ hj
  have hOpenO : O' j₀ j ∈ 𝓝 (atlasCoord φ' (f (i, y)) j₀) := (hAtlas'.2.1 j₀ j).1.mem_nhds hMemO₀
  have hMemO : ∀ᶠ y' in 𝓝 y, atlasCoord φ' (f (i, y')) j₀ ∈ O' j₀ j :=
    hDiff₀.continuousAt.eventually hOpenO
  refine ⟨?_, ?_⟩
  · filter_upwards [hIn₀, hMemO] with y' hyIn hyO
    exact (hAtlas'.2.2.2.2.2.2.1 _ j₀ j _ hyIn hyO).1
  · have hEqEv : ∀ᶠ y' in 𝓝 y,
        atlasCoord φ' (f (i, y')) j = φ' j₀ j (atlasCoord φ' (f (i, y')) j₀) := by
      filter_upwards [hIn₀, hMemO] with y' hyIn hyO
      exact (hAtlas'.2.2.2.2.2.2.1 _ j₀ j _ hyIn hyO).2.symm
    exact (((hAtlas'.2.2.2.1 j₀ j).differentiableAt hOpenO).comp y hDiff₀).congr_of_eventuallyEq hEqEv

private lemma clc3_rayComparison_saturate {ι κ : Type}
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hh : IsRayComparisonT S₁ S₂ h) :
    ∃ h_sat : RayHom ι κ,
      RayHom.base h_sat = RayHom.base h ∧
      IsRayComparisonT S₁ S₂ h_sat ∧
      match S₁, S₂, h_sat with
      | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _), (_, O₂, φ₂, _, _, Q₂, _, _, _, _, _),
        (_, V_sat, V'_sat, _, _, _) =>
        (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 a b z) i →
          atlasCoord φ₁ (Q₁ 0 a b z) i ∈ V_sat i) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 a b z) j →
          atlasCoord φ₂ (Q₂ 0 a b z) j ∈ V'_sat j) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  have hA₁ : IsHoloAtlas 5 U₁ O₁ φ₁ := hS₁.1.1.1
  have hC₁ : IsHoloContact U₁ O₁ φ₁ α₁ c₁ := hS₁.1.1.2.1
  have hBun₁ := hS₁.1.2.1
  have hQ₁ := hS₁.1.2.2.1
  have hI₁ := hS₁.1.2.2.2.1
  have hAff₁ := hS₁.1.2.2.2.2.1
  have hA₂ : IsHoloAtlas 5 U₂ O₂ φ₂ := hS₂.1.1.1
  have : Nonempty ι := ⟨(Q₁ 0 false false (0, 0)).1⟩
  have : Nonempty κ := ⟨(Q₂ 0 false false (0, 0)).1⟩
  rcases hh with ⟨hAna, h0, hD0, hNb, hNb', hMap, hMap', hInv1, hInv2, hCont, hSky, hBDiff, hBTrans, hBData⟩
  let V_sat : ι → Set (Fin 5 → ℂ) := fun i => {y | y ∈ U₁ i ∧ AtlasIn O₁ φ₁ V (i, y)}
  let V'_sat : κ → Set (Fin 5 → ℂ) := fun j => {w | w ∈ U₂ j ∧ AtlasIn O₂ φ₂ V' (j, w)}
  let pick₁ : ι × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) :=
    fun p => Classical.epsilon fun q => AtlasSame O₁ φ₁ p q ∧ q.2 ∈ V q.1
  let pick₂ : κ × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) :=
    fun q => Classical.epsilon fun r => AtlasSame O₂ φ₂ q r ∧ r.2 ∈ V' r.1
  let f_sat : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) := fun p => f (pick₁ p)
  let f'_sat : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun q => f' (pick₂ q)
  let B_sat : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ :=
    fun i j y => B (pick₁ (i, y)).1 j (pick₁ (i, y)).2 * G₁ i (pick₁ (i, y)).1 y
  have hPick₁ : ∀ p : ι × (Fin 5 → ℂ), p.2 ∈ V_sat p.1 →
      AtlasSame O₁ φ₁ p (pick₁ p) ∧ (pick₁ p).2 ∈ V (pick₁ p).1 := by
    intro p hp
    have hEx : ∃ q, AtlasSame O₁ φ₁ p q ∧ q.2 ∈ V q.1 := by
      rcases hp.2 with ⟨q, hS, hV⟩; exact ⟨q, hS, hV⟩
    exact Classical.epsilon_spec hEx
  have hPick₂ : ∀ q : κ × (Fin 5 → ℂ), q.2 ∈ V'_sat q.1 →
      AtlasSame O₂ φ₂ q (pick₂ q) ∧ (pick₂ q).2 ∈ V' (pick₂ q).1 := by
    intro q hq
    have hEx : ∃ r, AtlasSame O₂ φ₂ q r ∧ r.2 ∈ V' r.1 := by
      rcases hq.2 with ⟨r, hS, hV'⟩; exact ⟨r, hS, hV'⟩
    exact Classical.epsilon_spec hEx
  have hV_sat_open : ∀ i, IsOpen (V_sat i) ∧ V_sat i ⊆ U₁ i := by
    intro i
    refine ⟨isOpen_iff_mem_nhds.mpr fun y hy => ?_, fun _ hy => hy.1⟩
    rcases hy.2 with ⟨⟨i₀, z₀⟩, hS, hzV⟩
    have hOopen : O₁ i i₀ ∈ 𝓝 y := (hA₁.2.1 i i₀).1.mem_nhds hS.1
    have hφDiff : DifferentiableAt ℂ (φ₁ i i₀) y := (hA₁.2.2.2.1 i i₀).differentiableAt hOopen
    have hVev : ∀ᶠ y' in 𝓝 y, φ₁ i i₀ y' ∈ V i₀ :=
      hφDiff.continuousAt.eventually ((hNb.1 i₀).1.mem_nhds (by rw [hS.2]; exact hzV))
    filter_upwards [(hA₁.1 i).mem_nhds hy.1, hOopen, hVev] with y' hy'U hy'O hy'V
    exact ⟨hy'U, ⟨(i₀, φ₁ i i₀ y'), ⟨hy'O, rfl⟩, hy'V⟩⟩
  have hV'_sat_open : ∀ j, IsOpen (V'_sat j) ∧ V'_sat j ⊆ U₂ j := by
    intro j
    refine ⟨isOpen_iff_mem_nhds.mpr fun w hw => ?_, fun _ hw => hw.1⟩
    rcases hw.2 with ⟨⟨j₀, z₀⟩, hS, hzV⟩
    have hOopen : O₂ j j₀ ∈ 𝓝 w := (hA₂.2.1 j j₀).1.mem_nhds hS.1
    have hφDiff : DifferentiableAt ℂ (φ₂ j j₀) w := (hA₂.2.2.2.1 j j₀).differentiableAt hOopen
    have hVev : ∀ᶠ w' in 𝓝 w, φ₂ j j₀ w' ∈ V' j₀ :=
      hφDiff.continuousAt.eventually ((hNb'.1 j₀).1.mem_nhds (by rw [hS.2]; exact hzV))
    filter_upwards [(hA₂.1 j).mem_nhds hw.1, hOopen, hVev] with w' hw'U hw'O hw'V
    exact ⟨hw'U, ⟨(j₀, φ₂ j j₀ w'), ⟨hw'O, rfl⟩, hw'V⟩⟩
  have hVsub : ∀ i, V i ⊆ V_sat i := fun i y hy =>
    ⟨(hNb.1 i).2 hy, ⟨(i, y), ⟨(hA₁.2.2.1 i).1.symm ▸ (hNb.1 i).2 hy, (hA₁.2.2.1 i).2 y ((hNb.1 i).2 hy)⟩, hy⟩⟩
  have hV'sub : ∀ j, V' j ⊆ V'_sat j := fun j w hw =>
    ⟨(hNb'.1 j).2 hw, ⟨(j, w), ⟨(hA₂.2.2.1 j).1.symm ▸ (hNb'.1 j).2 hw, (hA₂.2.2.1 j).2 w ((hNb'.1 j).2 hw)⟩, hw⟩⟩
  have hSat1 : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 a b z) i →
      atlasCoord φ₁ (Q₁ 0 a b z) i ∈ V_sat i := by
    intro a b z i hi
    have hU : atlasCoord φ₁ (Q₁ 0 a b z) i ∈ U₁ i :=
      (hA₁.2.1 i (Q₁ 0 a b z).1).2 (hA₁.2.2.2.2.1 _ i hi)
    rcases hNb.2 (Q₁ 0 a b z) ⟨a, b, z, rfl⟩ with ⟨q, hSq, hqV⟩
    exact ⟨hU, ⟨q, hTrans hA₁ (hSymm hA₁ ⟨hi, rfl⟩) hSq, hqV⟩⟩
  have hSat2 : ∀ (a b : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 a b z) j →
      atlasCoord φ₂ (Q₂ 0 a b z) j ∈ V'_sat j := by
    intro a b z j hj
    have hU : atlasCoord φ₂ (Q₂ 0 a b z) j ∈ U₂ j :=
      (hA₂.2.1 j (Q₂ 0 a b z).1).2 (hA₂.2.2.2.2.1 _ j hj)
    rcases hNb'.2 (Q₂ 0 a b z) ⟨a, b, z, rfl⟩ with ⟨r, hSr, hrV⟩
    exact ⟨hU, ⟨r, hTrans hA₂ (hSymm hA₂ ⟨hj, rfl⟩) hSr, hrV⟩⟩
  have hNb_sat : IsAtlasNbhd U₁ O₁ φ₁ V_sat {p | ∃ a b z, p = Q₁ 0 a b z} :=
    ⟨hV_sat_open, fun p hp => by rcases hNb.2 p hp with ⟨q, hS, hqV⟩; exact ⟨q, hS, hVsub q.1 hqV⟩⟩
  have hNb'_sat : IsAtlasNbhd U₂ O₂ φ₂ V'_sat {q | ∃ a b z, q = Q₂ 0 a b z} :=
    ⟨hV'_sat_open, fun q hq => by rcases hNb'.2 q hq with ⟨r, hS, hrV⟩; exact ⟨r, hS, hV'sub r.1 hrV⟩⟩
  have hMap_sat : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V_sat f_sat := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hSame
      have hpM := hPick₁ p hp
      have hqM := hPick₁ q hq
      exact hMap.1 _ _ hpM.2 hqM.2 (hTrans hA₁ (hSymm hA₁ hpM.1) (hTrans hA₁ hSame hqM.1))
    · intro p hp
      have hpM := hPick₁ p hp
      let i₀ := (pick₁ p).1
      have hOopen : O₁ p.1 i₀ ∈ 𝓝 p.2 := (hA₁.2.1 p.1 i₀).1.mem_nhds hpM.1.1
      have hφDiff : DifferentiableAt ℂ (φ₁ p.1 i₀) p.2 := (hA₁.2.2.2.1 p.1 i₀).differentiableAt hOopen
      have hCoord : φ₁ p.1 i₀ p.2 = (pick₁ p).2 := hpM.1.2
      obtain ⟨j, hInJ, hDiffJ⟩ := hMap.2 (pick₁ p) hpM.2
      have hVev : ∀ᶠ y' in 𝓝 p.2, φ₁ p.1 i₀ y' ∈ V i₀ :=
        hφDiff.continuousAt.eventually ((hNb.1 i₀).1.mem_nhds (by rw [hCoord]; exact hpM.2))
      have hInJ' : ∀ᶠ u in 𝓝 (φ₁ p.1 i₀ p.2), AtlasInChart O₂ (f (i₀, u)) j := by
        rw [hCoord]; exact hInJ
      have hInEv : ∀ᶠ y' in 𝓝 p.2, AtlasInChart O₂ (f (i₀, φ₁ p.1 i₀ y')) j :=
        hφDiff.continuousAt.eventually hInJ'
      refine ⟨j, ?_, ?_⟩
      · filter_upwards [(hV_sat_open p.1).1.mem_nhds hp, hOopen, hVev, hInEv] with y' hy' hO' hV' hJ'
        have hM := hPick₁ (p.1, y') hy'
        have hS1 : AtlasSame O₁ φ₁ (pick₁ (p.1, y')) (i₀, φ₁ p.1 i₀ y') :=
          hTrans hA₁ (hSymm hA₁ hM.1) ⟨hO', rfl⟩
        have hS2 : AtlasSame O₂ φ₂ (f_sat (p.1, y')) (f (i₀, φ₁ p.1 i₀ y')) :=
          hMap.1 _ _ hM.2 hV' hS1
        exact (hA₂.2.2.2.2.2.2.1 _ _ j _ hS2.1 (by rwa [hS2.2])).1
      · have hEqEv : ∀ᶠ y' in 𝓝 p.2,
            atlasCoord φ₂ (f_sat (p.1, y')) j = atlasCoord φ₂ (f (i₀, φ₁ p.1 i₀ y')) j := by
          filter_upwards [(hV_sat_open p.1).1.mem_nhds hp, hOopen, hVev, hInEv] with y' hy' hO' hV' hJ'
          have hM := hPick₁ (p.1, y') hy'
          have hS1 : AtlasSame O₁ φ₁ (pick₁ (p.1, y')) (i₀, φ₁ p.1 i₀ y') :=
            hTrans hA₁ (hSymm hA₁ hM.1) ⟨hO', rfl⟩
          have hS2 : AtlasSame O₂ φ₂ (f_sat (p.1, y')) (f (i₀, φ₁ p.1 i₀ y')) :=
            hMap.1 _ _ hM.2 hV' hS1
          have hcoc := (hA₂.2.2.2.2.2.2.1 (f_sat (p.1, y')).1 (f (i₀, φ₁ p.1 i₀ y')).1 j
            (f_sat (p.1, y')).2 hS2.1 (by rwa [hS2.2])).2
          rw [hS2.2] at hcoc
          exact hcoc.symm
        have hDiffJ' : DifferentiableAt ℂ (fun u => atlasCoord φ₂ (f (i₀, u)) j) (φ₁ p.1 i₀ p.2) := by
          rw [hCoord]; exact hDiffJ
        exact (hDiffJ'.comp (f := φ₁ p.1 i₀) p.2 hφDiff).congr_of_eventuallyEq hEqEv
  have hMap'_sat : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V'_sat f'_sat := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hSame
      have hpM := hPick₂ p hp
      have hqM := hPick₂ q hq
      exact hMap'.1 _ _ hpM.2 hqM.2 (hTrans hA₂ (hSymm hA₂ hpM.1) (hTrans hA₂ hSame hqM.1))
    · intro q hq
      have hqM := hPick₂ q hq
      let j₀ := (pick₂ q).1
      have hOopen : O₂ q.1 j₀ ∈ 𝓝 q.2 := (hA₂.2.1 q.1 j₀).1.mem_nhds hqM.1.1
      have hφDiff : DifferentiableAt ℂ (φ₂ q.1 j₀) q.2 := (hA₂.2.2.2.1 q.1 j₀).differentiableAt hOopen
      have hCoord : φ₂ q.1 j₀ q.2 = (pick₂ q).2 := hqM.1.2
      obtain ⟨i, hInI, hDiffI⟩ := hMap'.2 (pick₂ q) hqM.2
      have hVev : ∀ᶠ w' in 𝓝 q.2, φ₂ q.1 j₀ w' ∈ V' j₀ :=
        hφDiff.continuousAt.eventually ((hNb'.1 j₀).1.mem_nhds (by rw [hCoord]; exact hqM.2))
      have hInI' : ∀ᶠ u in 𝓝 (φ₂ q.1 j₀ q.2), AtlasInChart O₁ (f' (j₀, u)) i := by
        rw [hCoord]; exact hInI
      have hInEv : ∀ᶠ w' in 𝓝 q.2, AtlasInChart O₁ (f' (j₀, φ₂ q.1 j₀ w')) i :=
        hφDiff.continuousAt.eventually hInI'
      refine ⟨i, ?_, ?_⟩
      · filter_upwards [(hV'_sat_open q.1).1.mem_nhds hq, hOopen, hVev, hInEv] with w' hw' hO' hV' hI'
        have hM := hPick₂ (q.1, w') hw'
        have hS2 : AtlasSame O₂ φ₂ (pick₂ (q.1, w')) (j₀, φ₂ q.1 j₀ w') :=
          hTrans hA₂ (hSymm hA₂ hM.1) ⟨hO', rfl⟩
        have hS1 : AtlasSame O₁ φ₁ (f'_sat (q.1, w')) (f' (j₀, φ₂ q.1 j₀ w')) :=
          hMap'.1 _ _ hM.2 hV' hS2
        exact (hA₁.2.2.2.2.2.2.1 _ _ i _ hS1.1 (by rwa [hS1.2])).1
      · have hEqEv : ∀ᶠ w' in 𝓝 q.2,
            atlasCoord φ₁ (f'_sat (q.1, w')) i = atlasCoord φ₁ (f' (j₀, φ₂ q.1 j₀ w')) i := by
          filter_upwards [(hV'_sat_open q.1).1.mem_nhds hq, hOopen, hVev, hInEv] with w' hw' hO' hV' hI'
          have hM := hPick₂ (q.1, w') hw'
          have hS2 : AtlasSame O₂ φ₂ (pick₂ (q.1, w')) (j₀, φ₂ q.1 j₀ w') :=
            hTrans hA₂ (hSymm hA₂ hM.1) ⟨hO', rfl⟩
          have hS1 : AtlasSame O₁ φ₁ (f'_sat (q.1, w')) (f' (j₀, φ₂ q.1 j₀ w')) :=
            hMap'.1 _ _ hM.2 hV' hS2
          have hcoc := (hA₁.2.2.2.2.2.2.1 (f'_sat (q.1, w')).1 (f' (j₀, φ₂ q.1 j₀ w')).1 i
            (f'_sat (q.1, w')).2 hS1.1 (by rwa [hS1.2])).2
          rw [hS1.2] at hcoc
          exact hcoc.symm
        have hDiffI' : DifferentiableAt ℂ (fun u => atlasCoord φ₁ (f' (j₀, u)) i) (φ₂ q.1 j₀ q.2) := by
          rw [hCoord]; exact hDiffI
        exact (hDiffI'.comp (f := φ₂ q.1 j₀) q.2 hφDiff).congr_of_eventuallyEq hEqEv
  have hInv1_sat : ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V_sat f_sat p q →
      AtlasMapsTo O₂ φ₂ O₁ φ₁ V'_sat f'_sat q p := by
    intro p q ⟨p₀, hp₀S, hp₀V, hfq⟩
    have hp₀M := hPick₁ p₀ hp₀V
    have hM : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q := ⟨pick₁ p₀, hTrans hA₁ hp₀S hp₀M.1, hp₀M.2, hfq⟩
    rcases hInv1 p q hM with ⟨q₀, hq₀S, hq₀V', hfq₀⟩
    have hq₀V'_sat := hV'sub q₀.1 hq₀V'
    have hq₀M := hPick₂ q₀ hq₀V'_sat
    exact ⟨q₀, hq₀S, hq₀V'_sat, hTrans hA₁ (hMap'.1 _ _ hq₀M.2 hq₀V' (hSymm hA₂ hq₀M.1)) hfq₀⟩
  have hInv2_sat : ∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V'_sat f'_sat q p →
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V_sat f_sat p q := by
    intro p q ⟨q₀, hq₀S, hq₀V', hfq⟩
    have hq₀M := hPick₂ q₀ hq₀V'
    have hM : AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p := ⟨pick₂ q₀, hTrans hA₂ hq₀S hq₀M.1, hq₀M.2, hfq⟩
    rcases hInv2 p q hM with ⟨p₀, hp₀S, hp₀V, hfp₀⟩
    have hp₀V_sat := hVsub p₀.1 hp₀V
    have hp₀M := hPick₁ p₀ hp₀V_sat
    exact ⟨p₀, hp₀S, hp₀V_sat, hTrans hA₂ (hMap.1 _ _ hp₀M.2 hp₀V (hSymm hA₁ hp₀M.1)) hfp₀⟩
  have hCont_sat : ∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V_sat i → AtlasInChart O₂ (f_sat (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w, α₂ j (atlasCoord φ₂ (f_sat (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord φ₂ (f_sat (i, y')) j) y w) = μ * α₁ i y w := by
    intro i y j hy hj
    have hM := hPick₁ (i, y) hy
    let i₀ := (pick₁ (i, y)).1
    let y₀ := (pick₁ (i, y)).2
    have hOopen : O₁ i i₀ ∈ 𝓝 y := (hA₁.2.1 i i₀).1.mem_nhds hM.1.1
    have hφDiff : DifferentiableAt ℂ (φ₁ i i₀) y := (hA₁.2.2.2.1 i i₀).differentiableAt hOopen
    have hCoord : φ₁ i i₀ y = y₀ := hM.1.2
    have hHolF := clc3_atlas_chart_coord_holo hA₂ hMap hM.2 hj
    have hEqEv :
        (fun y' => atlasCoord φ₂ (f_sat (i, y')) j) =ᶠ[𝓝 y]
        (fun y' => atlasCoord φ₂ (f (i₀, φ₁ i i₀ y')) j) := by
      have hVev : ∀ᶠ y' in 𝓝 y, φ₁ i i₀ y' ∈ V i₀ :=
        hφDiff.continuousAt.eventually ((hNb.1 i₀).1.mem_nhds (by rw [hCoord]; exact hM.2))
      have hJev : ∀ᶠ y' in 𝓝 y, AtlasInChart O₂ (f (i₀, φ₁ i i₀ y')) j :=
        hφDiff.continuousAt.eventually (by rw [hCoord]; exact hHolF.1)
      filter_upwards [(hV_sat_open i).1.mem_nhds hy, hOopen, hVev, hJev] with y' hy' hO' hV' hJ'
      have hM' := hPick₁ (i, y') hy'
      have hS1 : AtlasSame O₁ φ₁ (pick₁ (i, y')) (i₀, φ₁ i i₀ y') :=
        hTrans hA₁ (hSymm hA₁ hM'.1) ⟨hO', rfl⟩
      have hS2 : AtlasSame O₂ φ₂ (f_sat (i, y')) (f (i₀, φ₁ i i₀ y')) :=
        hMap.1 _ _ hM'.2 hV' hS1
      have hcoc := (hA₂.2.2.2.2.2.2.1 (f_sat (i, y')).1 (f (i₀, φ₁ i i₀ y')).1 j
        (f_sat (i, y')).2 hS2.1 (by rwa [hS2.2])).2
      rw [hS2.2] at hcoc
      exact hcoc.symm
    have hD_comp : HasFDerivAt (fun y' => atlasCoord φ₂ (f (i₀, φ₁ i i₀ y')) j)
        ((fderiv ℂ (fun u => atlasCoord φ₂ (f (i₀, u)) j) y₀).comp (fderiv ℂ (φ₁ i i₀) y)) y := by
      have h1 : HasFDerivAt (fun u => atlasCoord φ₂ (f (i₀, u)) j)
          (fderiv ℂ (fun u => atlasCoord φ₂ (f (i₀, u)) j) y₀) (φ₁ i i₀ y) := by
        rw [hCoord]; exact hHolF.2.hasFDerivAt
      exact h1.comp (f := φ₁ i i₀) y hφDiff.hasFDerivAt
    have hD : fderiv ℂ (fun y' => atlasCoord φ₂ (f_sat (i, y')) j) y =
        (fderiv ℂ (fun u => atlasCoord φ₂ (f (i₀, u)) j) y₀).comp (fderiv ℂ (φ₁ i i₀) y) :=
      (hD_comp.congr_of_eventuallyEq hEqEv).fderiv
    obtain ⟨μ₀, hμ₀NZ, hμ₀⟩ := hCont i₀ y₀ j hM.2 hj
    have hc₁NZ : c₁ i i₀ y ≠ 0 := by
      have hcoc := hC₁.1.2.2 i i₀ i y hM.1.1 (hA₁.2.2.2.2.1 i i₀ hM.1.1)
      rw [hC₁.1.2.1 i y hy.1] at hcoc
      exact right_ne_zero_of_mul_eq_one hcoc
    refine ⟨μ₀ * c₁ i i₀ y, mul_ne_zero hμ₀NZ hc₁NZ, fun w => ?_⟩
    rw [hD, ContinuousLinearMap.comp_apply]
    change α₂ j (atlasCoord φ₂ (f (i₀, y₀)) j) _ = _
    rw [hμ₀, ← hCoord, hC₁.2.2.2.2 i i₀ y hM.1.1 w]
    ring
  have hSky_sat : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V_sat f_sat (Q₁ x a b z)
        (Q₂ (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) := by
    filter_upwards [hSky] with x ⟨r₁, r₂, hr⟩
    refine ⟨r₁, r₂, fun a b z => ?_⟩
    rcases hr a b z with ⟨p₀, hp₀S, hp₀V, hfp₀⟩
    have hp₀V_sat := hVsub p₀.1 hp₀V
    have hp₀M := hPick₁ p₀ hp₀V_sat
    exact ⟨p₀, hp₀S, hp₀V_sat, hTrans hA₂ (hMap.1 _ _ hp₀M.2 hp₀V (hSymm hA₁ hp₀M.1)) hfp₀⟩
  -- Bundle map B_sat: differentiability, transition compatibility, and tractor data preservation
  have hB_eq_local : ∀ (i i₀ : ι) (j : κ) (y : Fin 5 → ℂ),
      y ∈ V_sat i → y ∈ O₁ i i₀ → φ₁ i i₀ y ∈ V i₀ → AtlasInChart O₂ (f_sat (i, y)) j →
      B_sat i j y = B i₀ j (φ₁ i i₀ y) * G₁ i i₀ y := by
    intro i i₀ j y hy hO hV hj
    have hM := hPick₁ (i, y) hy
    let p₁ := pick₁ (i, y)
    have hSame : AtlasSame O₁ φ₁ p₁ (i₀, φ₁ i i₀ y) := hTrans hA₁ (hSymm hA₁ hM.1) ⟨hO, rfl⟩
    have hSameF : AtlasSame O₂ φ₂ (f p₁) (f (i₀, φ₁ i i₀ y)) := hMap.1 _ _ hM.2 hV hSame
    have hj' : AtlasInChart O₂ (f (i₀, φ₁ i i₀ y)) j :=
      (hA₂.2.2.2.2.2.2.1 _ _ j _ (hSymm hA₂ hSameF).1 (by rwa [(hSymm hA₂ hSameF).2])).1
    have hTr := hBTrans p₁.1 i₀ j j p₁.2 (φ₁ i i₀ y) hM.2 hV hSame hj hj'
    have hG2_id : G₂ j j (atlasCoord φ₂ (f p₁) j) = 1 :=
      hS₂.1.2.1.2.1 j _ ((hA₂.2.1 j (f p₁).1).2 (hA₂.2.2.2.2.1 _ j hj))
    rw [hG2_id, Matrix.one_mul] at hTr
    have hCoc := hBun₁.2.2 i p₁.1 i₀ y hM.1.1 (by rw [hM.1.2]; exact hSame.1)
    dsimp only [B_sat]
    calc B p₁.1 j p₁.2 * G₁ i p₁.1 y
        = (B i₀ j (φ₁ i i₀ y) * G₁ p₁.1 i₀ p₁.2) * G₁ i p₁.1 y := by rw [hTr]
      _ = B i₀ j (φ₁ i i₀ y) * (G₁ p₁.1 i₀ (φ₁ i p₁.1 y) * G₁ i p₁.1 y) := by
          rw [Matrix.mul_assoc, hM.1.2]
      _ = B i₀ j (φ₁ i i₀ y) * G₁ i i₀ y := by rw [hCoc]
  have hBDiff_sat : ∀ (i : ι) (j : κ) a b, DifferentiableOn ℂ (fun y => B_sat i j y a b)
      {y | y ∈ V_sat i ∧ AtlasInChart O₂ (f_sat (i, y)) j} := by
    intro i j a b y hy
    have hM := hPick₁ (i, y) hy.1
    let i₀ := (pick₁ (i, y)).1
    let y₀ := (pick₁ (i, y)).2
    have hOopen : O₁ i i₀ ∈ 𝓝 y := (hA₁.2.1 i i₀).1.mem_nhds hM.1.1
    have hφDiff : DifferentiableAt ℂ (φ₁ i i₀) y := (hA₁.2.2.2.1 i i₀).differentiableAt hOopen
    have hCoord : φ₁ i i₀ y = y₀ := hM.1.2
    have hHolF := clc3_atlas_chart_coord_holo hA₂ hMap hM.2 hy.2
    have hS_open : IsOpen {u : Fin 5 → ℂ | u ∈ V i₀ ∧ AtlasInChart O₂ (f (i₀, u)) j} :=
      isOpen_iff_mem_nhds.mpr fun u hu => by
        have hHu := clc3_atlas_chart_coord_holo hA₂ hMap hu.1 hu.2
        filter_upwards [(hNb.1 i₀).1.mem_nhds hu.1, hHu.1] with u' hu' hJ'
        exact ⟨hu', hJ'⟩
    have hVev : ∀ᶠ y' in 𝓝 y, φ₁ i i₀ y' ∈ V i₀ :=
      hφDiff.continuousAt.eventually ((hNb.1 i₀).1.mem_nhds (by rw [hCoord]; exact hM.2))
    have hSatHol := clc3_atlas_chart_coord_holo hA₂ hMap_sat hy.1 hy.2
    have hEqEv : ∀ᶠ y' in 𝓝 y, B_sat i j y' a b = (B i₀ j (φ₁ i i₀ y') * G₁ i i₀ y') a b := by
      filter_upwards [(hV_sat_open i).1.mem_nhds hy.1, hOopen, hVev, hSatHol.1] with y' hy' hO' hV' hJ'
      exact congrFun (congrFun (hB_eq_local i i₀ j y' hy' hO' hV' hJ') a) b
    have hDiffProd : DifferentiableAt ℂ (fun y' => (B i₀ j (φ₁ i i₀ y') * G₁ i i₀ y') a b) y := by
      change DifferentiableAt ℂ (fun y' => ∑ k : Fin 6, B i₀ j (φ₁ i i₀ y') a k * G₁ i i₀ y' k b) y
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hB1 : DifferentiableAt ℂ (fun u => B i₀ j u a k) (φ₁ i i₀ y) := by
        rw [hCoord]
        exact (hBDiff i₀ j a k).differentiableAt (hS_open.mem_nhds ⟨hM.2, hy.2⟩)
      have hG1 : DifferentiableAt ℂ (fun y' => G₁ i i₀ y' k b) y :=
        (hBun₁.1 i i₀ k b).differentiableAt hOopen
      exact (hB1.comp y hφDiff).mul hG1
    exact (hDiffProd.congr_of_eventuallyEq hEqEv).differentiableWithinAt
  have hBTrans_sat : ∀ (i i₂ : ι) (j j₂ : κ) (y y₂ : Fin 5 → ℂ), y ∈ V_sat i → y₂ ∈ V_sat i₂ →
      AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f_sat (i, y)) j →
      AtlasInChart O₂ (f_sat (i₂, y₂)) j₂ →
      B_sat i₂ j₂ y₂ * G₁ i i₂ y = G₂ j j₂ (atlasCoord φ₂ (f_sat (i, y)) j) * B_sat i j y := by
    intro i i₂ j j₂ y y₂ hy hy₂ hSame hj hj₂
    have hM₁ := hPick₁ (i, y) hy
    have hM₂ := hPick₁ (i₂, y₂) hy₂
    have hSameP : AtlasSame O₁ φ₁ (pick₁ (i, y)) (pick₁ (i₂, y₂)) :=
      hTrans hA₁ (hSymm hA₁ hM₁.1) (hTrans hA₁ hSame hM₂.1)
    have hTr := hBTrans _ _ j j₂ _ _ hM₁.2 hM₂.2 hSameP hj hj₂
    have hCoc1 := hBun₁.2.2 i i₂ (pick₁ (i₂, y₂)).1 y hSame.1 (by rw [hSame.2]; exact hM₂.1.1)
    have hCoc2 := hBun₁.2.2 i (pick₁ (i, y)).1 (pick₁ (i₂, y₂)).1 y hM₁.1.1
      (by rw [hM₁.1.2]; exact hSameP.1)
    have hG_eq : G₁ i₂ (pick₁ (i₂, y₂)).1 y₂ * G₁ i i₂ y =
        G₁ (pick₁ (i, y)).1 (pick₁ (i₂, y₂)).1 (pick₁ (i, y)).2 * G₁ i (pick₁ (i, y)).1 y := by
      have hy₂eq : φ₁ i i₂ y = y₂ := hSame.2
      have hp₁eq : φ₁ i (pick₁ (i, y)).1 y = (pick₁ (i, y)).2 := hM₁.1.2
      rw [hy₂eq] at hCoc1
      rw [hp₁eq] at hCoc2
      exact hCoc1.trans hCoc2.symm
    dsimp only [B_sat]
    rw [Matrix.mul_assoc, hG_eq, ← Matrix.mul_assoc, hTr, Matrix.mul_assoc]
  have hBData_sat : ∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ V_sat i → AtlasInChart O₂ (f_sat (i, y)) j →
      let y' := atlasCoord φ₂ (f_sat (i, y)) j
      (B_sat i j y).transpose * H₂ j y' * B_sat i j y = H₁ i y ∧ (B_sat i j y).det ≠ 0 ∧
      (B_sat i j y).mulVec (I₁ i y) = I₂ j y' ∧
      (∃ e : ℂ, e ≠ 0 ∧ (B_sat i j y).mulVec (T₁ i y) = e • T₂ j y') ∧
      (∃ t : ℂ, (B_sat i j y).mulVec (Y₁ i y) = Y₂ j y' + t • T₂ j y') := by
    intro i j y hy hj
    have hM := hPick₁ (i, y) hy
    let i₀ := (pick₁ (i, y)).1
    let y₀ := (pick₁ (i, y)).2
    have hCoord : φ₁ i i₀ y = y₀ := hM.1.2
    obtain ⟨hBH, hBdet, hBI, ⟨e, heNZ, hBT⟩, ⟨t, hBY⟩⟩ := hBData i₀ j y₀ hM.2 hj
    have hGdet : (G₁ i i₀ y).det ≠ 0 := by
      have hCoc := hBun₁.2.2 i i₀ i y hM.1.1 (hA₁.2.2.2.2.1 i i₀ hM.1.1)
      have hId := hBun₁.2.1 i y hy.1
      rw [hId] at hCoc
      intro h0
      have hd := congrArg Matrix.det hCoc
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
      exact one_ne_zero hd.symm
    have hGH : (G₁ i i₀ y).transpose * H₁ i₀ y₀ * G₁ i i₀ y = H₁ i y := by
      rw [← hCoord]; exact hQ₁.2.2 i i₀ y hM.1.1
    have hGI : (G₁ i i₀ y).mulVec (I₁ i y) = I₁ i₀ y₀ := by
      have hy₀U : φ₁ i i₀ y ∈ U₁ i₀ := by rw [hCoord]; exact (hNb.1 i₀).2 hM.2
      rw [← hCoord]; exact (hI₁.2 i i₀ y hM.1.1 hy.1 hy₀U).symm
    obtain ⟨tG, eG, heGNZ, hGT, hGY⟩ := hAff₁.2.2 i i₀ y hM.1.1
    rw [hCoord] at hGT hGY
    dsimp only [B_sat]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul]
      calc (G₁ i i₀ y).transpose * (B i₀ j y₀).transpose * H₂ j (atlasCoord φ₂ (f (i₀, y₀)) j) *
            (B i₀ j y₀ * G₁ i i₀ y)
          = (G₁ i i₀ y).transpose * ((B i₀ j y₀).transpose * H₂ j (atlasCoord φ₂ (f (i₀, y₀)) j) *
            B i₀ j y₀) * G₁ i i₀ y := by simp only [Matrix.mul_assoc]
        _ = (G₁ i i₀ y).transpose * H₁ i₀ y₀ * G₁ i i₀ y := by rw [hBH]
        _ = H₁ i y := hGH
    · rw [Matrix.det_mul]; exact mul_ne_zero hBdet hGdet
    · rw [← Matrix.mulVec_mulVec, hGI, hBI]
    · refine ⟨eG * e, mul_ne_zero heGNZ heNZ, ?_⟩
      rw [← Matrix.mulVec_mulVec, hGT, Matrix.mulVec_smul, hBT, smul_smul]
    · refine ⟨t + tG * e, ?_⟩
      rw [← Matrix.mulVec_mulVec, hGY, Matrix.mulVec_add, Matrix.mulVec_smul, hBY, hBT, smul_smul,
        add_assoc, ← add_smul]
  exact ⟨(ψ, V_sat, V'_sat, f_sat, f'_sat, B_sat), rfl,
    ⟨hAna, h0, hD0, hNb_sat, hNb'_sat, hMap_sat, hMap'_sat, hInv1_sat, hInv2_sat,
      hCont_sat, hSky_sat, hBDiff_sat, hBTrans_sat, hBData_sat⟩, hSat1, hSat2⟩

/-! ### Part 2: Central-sky point agreement into `S_can` via `T_4_3_ray_comparison_kodaira` + `T_4_2_sky_kodaira` -/

private lemma clc3_sky_point_agree_on_can {ι₁ ι₂ : Type}
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hSkyKod : T_4_2_sky_kodaira) (hCompKod : T_4_3_ray_comparison_kodaira)
    (Λ : ℂ) (h : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T : ℝ)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hTrans5 : IsHitTransition F γ T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)))
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (hScan : IsRayObjectT Λ (canonicalRayTuple Λ h F γ P R T))
    (h₁₂ : RayHom ι₁ ι₂) (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
    (hh₁₂ : IsRayComparisonT S₁ S₂ h₁₂)
    (hh₁ : IsRayComparisonT S₁ (canonicalRayTuple Λ h F γ P R T) h₁)
    (hh₂ : IsRayComparisonT S₂ (canonicalRayTuple Λ h F γ P R T) h₂) :
    match S₁, S₂, h₁₂, h₁, h₂ with
    | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
      (_, O₂, φ₂, _, _, _, _, _, _, _, _),
      (_, V₁₂, _, f₁₂, _, _), (_, V₁, _, f₁, _, _), (_, V₂, _, f₂, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι₁) (i₂ : ι₂),
        AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
        let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
        y₀ ∈ V₁₂ i₁ → y₀ ∈ V₁ i₁ →
        AtlasInChart O₂ (f₁₂ (i₁, y₀)) i₂ →
        atlasCoord φ₂ (f₁₂ (i₁, y₀)) i₂ ∈ V₂ i₂ →
        AtlasSame (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _))
          (f₁ (i₁, y₀)) (f₂ (i₂, atlasCoord φ₂ (f₁₂ (i₁, y₀)) i₂)) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h₁₂ with ⟨ψ₁₂, V₁₂, V'₁₂, f₁₂, f'₁₂, B₁₂⟩
  rcases h₁ with ⟨ψ₁, V₁, V'₁, f₁, f'₁, B₁⟩
  rcases h₂ with ⟨ψ₂, V₂, V'₂, f₂, f'₂, B₂⟩
  intro a b z₀ i₁ i₂ hi₁ y₀ hy₀12 hy₀1 hi₂ hw₀2
  let w₀ := atlasCoord φ₂ (f₁₂ (i₁, y₀)) i₂
  let e := Equiv.refl (Bool × Bool)
  let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
  let φ5 := hitTransition F γ T R e
  let α5 := hilbertForm h F e
  let Q5 := skyFamily F γ T R e
  have hA₂ : IsHoloAtlas 5 U₂ O₂ φ₂ := hS₂.1.1.1
  have hA5 : IsHoloAtlas 5 (fun i => canonChart R (e i)) O5 φ5 := hScan.1.1.1
  -- Extract Kodaira pullback at x = 0 for h₁₂, h₁, h₂
  have hK12 := (hCompKod Λ ι₁ ι₂ _ _ _ hS₁ hS₂ hh₁₂).self_of_nhds a b z₀ i₁ hi₁ hy₀12
  obtain ⟨a', b', z', j', μ₁₂, hSame12, hIn', hμ₁₂NZ, hKod12⟩ := hK12
  rw [hh₁₂.2.1] at hSame12 hIn' hKod12
  rw [hh₁₂.2.2.1.fderiv] at hKod12
  have hK1 := (hCompKod Λ ι₁ (Bool × Bool) _ _ _ hS₁ hScan hh₁).self_of_nhds a b z₀ i₁ hi₁ hy₀1
  obtain ⟨a₁, b₁, z₁, k₁, μ₁, hSame1, hIn1, hμ₁NZ, hKod1⟩ := hK1
  rw [hh₁.2.1] at hSame1 hIn1 hKod1
  rw [hh₁.2.2.1.fderiv] at hKod1
  -- Show Q₂ 0 a' b' z' is in chart i₂ with coordinate w₀
  have hIn_i₂ : AtlasInChart O₂ (Q₂ 0 a' b' z') i₂ :=
    (hA₂.2.2.2.2.2.2.1 _ _ i₂ _ (hSymm hA₂ hSame12).1 (by rwa [(hSymm hA₂ hSame12).2])).1
  have hCoord_i₂ : atlasCoord φ₂ (Q₂ 0 a' b' z') i₂ = w₀ := by
    have hcoc := (hA₂.2.2.2.2.2.2.1 (Q₂ 0 a' b' z').1 (f₁₂ (i₁, y₀)).1 i₂ (Q₂ 0 a' b' z').2
      (hSymm hA₂ hSame12).1 (by rwa [(hSymm hA₂ hSame12).2])).2
    rw [(hSymm hA₂ hSame12).2] at hcoc
    exact hcoc.symm
  have hK2 := (hCompKod Λ ι₂ (Bool × Bool) _ _ _ hS₂ hScan hh₂).self_of_nhds a' b' z' i₂ hIn_i₂
    (by rw [hCoord_i₂]; exact hw₀2)
  obtain ⟨a₂, b₂, z₂, k₂, μ₂, hSame2, hIn2, hμ₂NZ, hKod2⟩ := hK2
  rw [hh₂.2.1] at hSame2 hIn2 hKod2
  rw [hh₂.2.2.1.fderiv] at hKod2
  rw [hCoord_i₂] at hSame2
  -- Relate skyKod Q₂ at chart j' vs chart i₂ via contact cocycle c₂
  have hSame_j'i₂ : AtlasSame O₂ φ₂ (j', atlasCoord φ₂ (Q₂ 0 a' b' z') j')
      (i₂, atlasCoord φ₂ (Q₂ 0 a' b' z') i₂) :=
    hTrans hA₂ (hSymm hA₂ ⟨hIn', rfl⟩) ⟨hIn_i₂, rfl⟩
  have hKod_chart : ∀ v, skyKod φ₂ α₂ Q₂ 0 v a' b' z' i₂ =
      c₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') * skyKod φ₂ α₂ Q₂ 0 v a' b' z' j' := by
    intro v
    rcases hS₂.1.1.2.2.1 with ⟨W₂, hW₂, hHol₂⟩
    obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHol₂ a' b' (0, z') ⟨mem_of_mem_nhds hW₂, Set.mem_univ _⟩
    have hj₀ : AtlasInChart O₂ (Q₂ 0 a' b' z') j₀ := hIn₀.self_of_nhds
    have hDiffAt : ∀ j, AtlasInChart O₂ (Q₂ 0 a' b' z') j →
        DifferentiableAt ℂ (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') j) 0 := by
      intro j hj
      have hMemO : atlasCoord φ₂ (Q₂ 0 a' b' z') j₀ ∈ O₂ j₀ j := clc3_atlas_overlap_mem hA₂ hj₀ hj
      have hOpenO : O₂ j₀ j ∈ 𝓝 (atlasCoord φ₂ (Q₂ 0 a' b' z') j₀) := (hA₂.2.1 j₀ j).1.mem_nhds hMemO
      have hDx0 : DifferentiableAt ℂ (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') j₀) 0 :=
        hDiff₀.comp (f := fun x' : MPt => (x', z')) (0 : MPt)
          (differentiableAt_id.prodMk (differentiableAt_const z'))
      have hEq : (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') j) =ᶠ[𝓝 (0 : MPt)]
          (fun x' => φ₂ j₀ j (atlasCoord φ₂ (Q₂ x' a' b' z') j₀)) := by
        have hInx : ∀ᶠ x' in 𝓝 (0 : MPt), AtlasInChart O₂ (Q₂ x' a' b' z') j₀ :=
          ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : MPt))).tendsto.eventually hIn₀
        filter_upwards [hInx, hDx0.continuousAt.eventually hOpenO] with x' hxIn hxO
        exact (hA₂.2.2.2.2.2.2.1 _ j₀ j _ hxIn hxO).2.symm
      exact (((hA₂.2.2.2.1 j₀ j).differentiableAt hOpenO).comp (0 : MPt) hDx0).congr_of_eventuallyEq hEq
    have hDx1 := hDiffAt j' hIn'
    have hOpenO : O₂ j' i₂ ∈ 𝓝 (atlasCoord φ₂ (Q₂ 0 a' b' z') j') :=
      (hA₂.2.1 j' i₂).1.mem_nhds hSame_j'i₂.1
    have hφDiff : DifferentiableAt ℂ (φ₂ j' i₂) (atlasCoord φ₂ (Q₂ 0 a' b' z') j') :=
      (hA₂.2.2.2.1 j' i₂).differentiableAt hOpenO
    have hEq : (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') i₂) =ᶠ[𝓝 (0 : MPt)]
        (fun x' => φ₂ j' i₂ (atlasCoord φ₂ (Q₂ x' a' b' z') j')) := by
      have hInx : ∀ᶠ x' in 𝓝 (0 : MPt), AtlasInChart O₂ (Q₂ x' a' b' z') j' := by
        have hMemO : atlasCoord φ₂ (Q₂ 0 a' b' z') j₀ ∈ O₂ j₀ j' := clc3_atlas_overlap_mem hA₂ hj₀ hIn'
        have hOpenO0 : O₂ j₀ j' ∈ 𝓝 (atlasCoord φ₂ (Q₂ 0 a' b' z') j₀) := (hA₂.2.1 j₀ j').1.mem_nhds hMemO
        have hDx0 : DifferentiableAt ℂ (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') j₀) 0 :=
          hDiff₀.comp (f := fun x' : MPt => (x', z')) (0 : MPt)
            (differentiableAt_id.prodMk (differentiableAt_const z'))
        have hIn0x : ∀ᶠ x' in 𝓝 (0 : MPt), AtlasInChart O₂ (Q₂ x' a' b' z') j₀ :=
          ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : MPt))).tendsto.eventually hIn₀
        filter_upwards [hIn0x, hDx0.continuousAt.eventually hOpenO0] with x' hxIn hxO
        exact (hA₂.2.2.2.2.2.2.1 _ j₀ j' _ hxIn hxO).1
      filter_upwards [hInx, hDx1.continuousAt.eventually hOpenO] with x' hxIn hxO
      exact (hA₂.2.2.2.2.2.2.1 _ j' i₂ _ hxIn hxO).2.symm
    have hD : fderiv ℂ (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') i₂) 0 =
        (fderiv ℂ (φ₂ j' i₂) (atlasCoord φ₂ (Q₂ 0 a' b' z') j')).comp
          (fderiv ℂ (fun x' => atlasCoord φ₂ (Q₂ x' a' b' z') j') 0) :=
      ((hφDiff.hasFDerivAt.comp (0 : MPt) hDx1.hasFDerivAt).congr_of_eventuallyEq hEq).fderiv
    unfold skyKod
    have hpt : atlasCoord φ₂ (Q₂ 0 a' b' z') i₂ = φ₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') :=
      hSame_j'i₂.2.symm
    rw [hpt, hD, ContinuousLinearMap.comp_apply,
      hS₂.1.1.2.1.2.2.2.2 j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') hSame_j'i₂.1]
  have hc₂NZ : c₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') ≠ 0 := by
    have hU : atlasCoord φ₂ (Q₂ 0 a' b' z') j' ∈ U₂ j' := (hA₂.2.1 j' i₂).2 hSame_j'i₂.1
    have hcoc := hS₂.1.1.2.1.1.2.2 j' i₂ j' _ hSame_j'i₂.1 (hA₂.2.2.2.2.1 j' i₂ hSame_j'i₂.1)
    rw [hS₂.1.1.2.1.1.2.1 j' _ hU] at hcoc
    exact right_ne_zero_of_mul_eq_one hcoc
  -- Nonvanishing of skyKod on Q5 at (a₁, b₁, z₁, k₁) and (a₂, b₂, z₂, k₂) via submersion + Legendrian!
  have hKod5_nz : ∀ (a' b' : Bool) (z' : ℂ × ℂ) (k : Bool × Bool),
      AtlasInChart O5 (Q5 0 a' b' z') k →
      ∃ v : MPt, skyKod φ5 α5 Q5 0 v a' b' z' k ≠ 0 := by
    intro a' b' z' k hk
    have hSky0 := hScan.1.1.2.2.2.self_of_nhds
    have hU : atlasCoord φ5 (Q5 0 a' b' z') k ∈ canonChart R k :=
      (hA5.2.1 k (Q5 0 a' b' z').1).2 (hA5.2.2.2.2.1 _ k hk)
    have hαNZ : α5 k (atlasCoord φ5 (Q5 0 a' b' z') k) ≠ 0 := hScan.1.1.2.1.2.2.1 k _ hU
    obtain ⟨u, hu⟩ : ∃ u : Fin 5 → ℂ, α5 k (atlasCoord φ5 (Q5 0 a' b' z') k) u ≠ 0 := by
      by_contra hall; push Not at hall; exact hαNZ (ContinuousLinearMap.ext hall)
    obtain ⟨⟨v, w⟩, hvw⟩ := hSky0.2.2.2.2.2.2 a' b' z' k hk u
    rcases hScan.1.1.2.2.1 with ⟨W5, hW5, hHol5⟩
    obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHol5 a' b' (0, z') ⟨mem_of_mem_nhds hW5, Set.mem_univ _⟩
    have hj₀ : AtlasInChart O5 (Q5 0 a' b' z') j₀ := hIn₀.self_of_nhds
    have hMemO : atlasCoord φ5 (Q5 0 a' b' z') j₀ ∈ O5 j₀ k := clc3_atlas_overlap_mem hA5 hj₀ hk
    have hOpenO : O5 j₀ k ∈ 𝓝 (atlasCoord φ5 (Q5 0 a' b' z') j₀) := (hA5.2.1 j₀ k).1.mem_nhds hMemO
    have hEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) =ᶠ[𝓝 (0, z')]
        (fun p : MPt × (ℂ × ℂ) => φ5 j₀ k (atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀)) := by
      filter_upwards [hIn₀, hDiff₀.continuousAt.eventually hOpenO] with p hpIn hpO
      exact (hA5.2.2.2.2.2.2.1 _ j₀ k _ hpIn hpO).2.symm
    have hDiffJoint : DifferentiableAt ℂ
        (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z') :=
      (((hA5.2.2.2.1 j₀ k).differentiableAt hOpenO).comp
        (f := fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀) (0, z') hDiff₀).congr_of_eventuallyEq hEqEv
    have hDx : fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a' b' z') k) 0 v =
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z') (v, 0) := by
      have h1 : HasFDerivAt (fun x' => atlasCoord φ5 (Q5 x' a' b' z') k)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z')).comp
            ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] ℂ × ℂ))) 0 :=
        hDiffJoint.hasFDerivAt.comp (f := fun x' : MPt => (x', z')) (0 : MPt)
          ((hasFDerivAt_id (0 : MPt)).prodMk (hasFDerivAt_const z' (0 : MPt)))
      rw [h1.fderiv]; rfl
    have hDz : fderiv ℂ (fun z'' => atlasCoord φ5 (Q5 0 a' b' z'') k) z' w =
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z') (0, w) := by
      have h1 : HasFDerivAt (fun z'' => atlasCoord φ5 (Q5 0 a' b' z'') k)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z')).comp
            ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ)))) z' :=
        hDiffJoint.hasFDerivAt.comp (f := fun z'' : ℂ × ℂ => ((0 : MPt), z'')) z'
          ((hasFDerivAt_const (0 : MPt) z').prodMk (hasFDerivAt_id z'))
      rw [h1.fderiv]; rfl
    have hSplit : (v, w) = ((v, (0 : ℂ × ℂ)) + ((0 : MPt), w)) := by ext <;> simp
    have hLeg0 := hSky0.2.2.1 a' b' z' k hk w
    refine ⟨v, ?_⟩
    unfold skyKod
    rw [hDx]
    have hAdd : α5 k (atlasCoord φ5 (Q5 0 a' b' z') k) u =
        α5 k (atlasCoord φ5 (Q5 0 a' b' z') k)
          (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) k) (0, z') (v, 0)) := by
      rw [← hvw, hSplit, map_add, map_add, ← hDz, hLeg0, add_zero]
    rw [← hAdd]; exact hu
  -- Combine Kodaira formulas via T_4_2_sky_kodaira at x = 0 (where F 0 = 1 and h 0 = metric)
  have hF0 : F 0 = 1 := hHit.2.2.2.2.2.1.1
  have hMetric0 : h 0 = FixedTangent.metric := by
    have hOrth := (hHit.2.2.2.2.2.1.2 0 (mem_ball_self hHit.1)).2.1
    rw [hF0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hOrth
    exact hOrth
  have hT1 := hSkyKod h F γ ρ₀ R K T R T (Bool × Bool) e φ5 hHit hHit.1 le_rfl hHit.2.1 le_rfl
    hTrans5 0 (by rw [norm_zero]; linarith [hHit.1])
  have hSc1NZ : skyTwist F γ T R e φ5 0 a₁ b₁ z₁ k₁ ≠ 0 := by
    obtain ⟨v, hv⟩ := hKod5_nz a₁ b₁ z₁ k₁ hIn1
    rw [hT1 v a₁ b₁ z₁ k₁ hIn1] at hv
    exact left_ne_zero_of_mul hv
  have hSc2NZ : skyTwist F γ T R e φ5 0 a₂ b₂ z₂ k₂ ≠ 0 := by
    obtain ⟨v, hv⟩ := hKod5_nz a₂ b₂ z₂ k₂ hIn2
    rw [hT1 v a₂ b₂ z₂ k₂ hIn2] at hv
    exact left_ne_zero_of_mul hv
  let s_tot : ℂ :=
    (μ₁ / (μ₂ * c₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') * μ₁₂)) *
    (skyTwist F γ T R e φ5 0 a₂ b₂ z₂ k₂ / skyTwist F γ T R e φ5 0 a₁ b₁ z₁ k₁)
  have hsNZ : s_tot ≠ 0 :=
    mul_ne_zero (div_ne_zero hμ₁NZ (mul_ne_zero (mul_ne_zero hμ₂NZ hc₂NZ) hμ₁₂NZ))
      (div_ne_zero hSc2NZ hSc1NZ)
  have hNullEq : nullDir (a₁, b₁) z₁ = s_tot • nullDir (a₂, b₂) z₂ := by
    have hPairEq : ∀ v : MPt,
        metricPair FixedTangent.metric (nullDir (a₁, b₁) z₁) v =
          s_tot * metricPair FixedTangent.metric (nullDir (a₂, b₂) z₂) v := by
      intro v
      have h1 := hKod1 v
      have h2 := hKod2 v
      have h12 := hKod12 v
      have hc := hKod_chart v
      simp only [ContinuousLinearMap.id_apply] at h1 h2 h12
      rw [hT1 v a₁ b₁ z₁ k₁ hIn1, hF0, hMetric0, Matrix.one_mulVec] at h1
      rw [hT1 v a₂ b₂ z₂ k₂ hIn2, hF0, hMetric0, Matrix.one_mulVec] at h2
      rw [hc, h12] at h2
      have hK_rel : skyTwist F γ T R e φ5 0 a₁ b₁ z₁ k₁ *
            metricPair FixedTangent.metric (nullDir (a₁, b₁) z₁) v *
            (μ₂ * c₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') * μ₁₂) =
          μ₁ * (skyTwist F γ T R e φ5 0 a₂ b₂ z₂ k₂ *
            metricPair FixedTangent.metric (nullDir (a₂, b₂) z₂) v) := by
        rw [h1, h2]; ring
      dsimp only [s_tot]
      have hden : μ₂ * c₂ j' i₂ (atlasCoord φ₂ (Q₂ 0 a' b' z') j') * μ₁₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hμ₂NZ hc₂NZ) hμ₁₂NZ
      field_simp [hSc1NZ, hden]
      linear_combination hK_rel
    ext q
    have hTest := hPairEq (FixedTangent.metric.mulVec (Pi.single q 1))
    simp only [metricPair, Matrix.mulVec_mulVec, FixedTangent.metric_mul_self, Matrix.one_mulVec,
      dotProduct_single, mul_one] at hTest
    exact hTest
  -- Deduce P1P1Same (a₁, b₁, z₁) (a₂, b₂, z₂) from nullDir proportionality!
  have hP1P1 : P1P1Same a₁ b₁ z₁ a₂ b₂ z₂ := by
    have hpb2 : p1Spinor b₂ z₂.2 (p1Hat b₂) = 1 := by simp [p1Spinor]
    have hpa2 : p1Spinor a₂ z₂.1 (p1Hat a₂) = 1 := by simp [p1Spinor]
    have hCross1 : p1Spinor a₁ z₁.1 0 * p1Spinor a₂ z₂.1 1 =
        p1Spinor a₁ z₁.1 1 * p1Spinor a₂ z₂.1 0 := by
      have h0 := congrFun hNullEq (0, p1Hat b₂)
      have h1 := congrFun hNullEq (1, p1Hat b₂)
      simp only [nullDir, Pi.smul_apply, smul_eq_mul, hpb2, mul_one] at h0 h1
      have hPiNZ : p1Spinor b₁ z₁.2 (p1Hat b₂) ≠ 0 := by
        intro hz0
        have hA0 := congrFun hNullEq (p1Hat a₂, p1Hat b₂)
        simp only [nullDir, Pi.smul_apply, smul_eq_mul, hpa2, hpb2, mul_one, hz0,
          mul_zero] at hA0
        exact hsNZ hA0.symm
      have hMul : p1Spinor b₁ z₁.2 (p1Hat b₂) *
          (p1Spinor a₁ z₁.1 0 * p1Spinor a₂ z₂.1 1 - p1Spinor a₁ z₁.1 1 * p1Spinor a₂ z₂.1 0) = 0 := by
        linear_combination p1Spinor a₂ z₂.1 1 * h0 - p1Spinor a₂ z₂.1 0 * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hPiNZ)
    have hCross2 : p1Spinor b₁ z₁.2 0 * p1Spinor b₂ z₂.2 1 =
        p1Spinor b₁ z₁.2 1 * p1Spinor b₂ z₂.2 0 := by
      have h0 := congrFun hNullEq (p1Hat a₂, 0)
      have h1 := congrFun hNullEq (p1Hat a₂, 1)
      simp only [nullDir, Pi.smul_apply, smul_eq_mul, hpa2, one_mul] at h0 h1
      have hLamNZ : p1Spinor a₁ z₁.1 (p1Hat a₂) ≠ 0 := by
        intro hz0
        have hA0 := congrFun hNullEq (p1Hat a₂, p1Hat b₂)
        simp only [nullDir, Pi.smul_apply, smul_eq_mul, hpa2, hpb2, mul_one, hz0,
          zero_mul] at hA0
        exact hsNZ hA0.symm
      have hMul : p1Spinor a₁ z₁.1 (p1Hat a₂) *
          (p1Spinor b₁ z₁.2 0 * p1Spinor b₂ z₂.2 1 - p1Spinor b₁ z₁.2 1 * p1Spinor b₂ z₂.2 0) = 0 := by
        linear_combination p1Spinor b₂ z₂.2 1 * h0 - p1Spinor b₂ z₂.2 0 * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hLamNZ)
    refine ⟨?_, ?_⟩
    · cases a₁ <;> cases a₂ <;> simp [p1Spinor, p1Hat] at hCross1
      · exact Or.inl ⟨rfl, hCross1.symm⟩
      · exact Or.inr ⟨Bool.false_ne_true, fun h0 => one_ne_zero (by rw [h0, zero_mul] at hCross1; exact hCross1),
          eq_inv_of_mul_eq_one_right hCross1.symm⟩
      · exact Or.inr ⟨Bool.false_ne_true.symm, fun h0 => zero_ne_one (by rw [h0, zero_mul] at hCross1; exact hCross1),
          eq_inv_of_mul_eq_one_right hCross1⟩
      · exact Or.inl ⟨rfl, hCross1⟩
    · cases b₁ <;> cases b₂ <;> simp [p1Spinor, p1Hat] at hCross2
      · exact Or.inl ⟨rfl, hCross2.symm⟩
      · exact Or.inr ⟨Bool.false_ne_true, fun h0 => one_ne_zero (by rw [h0, zero_mul] at hCross2; exact hCross2),
          eq_inv_of_mul_eq_one_right hCross2.symm⟩
      · exact Or.inr ⟨Bool.false_ne_true.symm, fun h0 => zero_ne_one (by rw [h0, zero_mul] at hCross2; exact hCross2),
          eq_inv_of_mul_eq_one_right hCross2⟩
      · exact Or.inl ⟨rfl, hCross2⟩
  have hQ5Same : AtlasSame O5 φ5 (Q5 0 a₁ b₁ z₁) (Q5 0 a₂ b₂ z₂) :=
    hScan.1.1.2.2.2.self_of_nhds.1 a₁ b₁ z₁ a₂ b₂ z₂ hP1P1
  exact hTrans hA5 hSame1 (hTrans hA5 hQ5Same (hSymm hA5 hSame2))

/-! ### Part 3: Clauses (1) and (2) — single admitted ray object on both pure chiral axes -/

private lemma clc3_positive_single
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hRecog : T_4_3_ray_recognition)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (Λ : ℂ) (ι : Type) (hFin : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (g : MetricField) (hRec : RayRecoversT S g) (hPos : IsPurePositiveChiralRecord Λ g) :
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      IsFixedMarkIsometryVia ψ g h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      IsSelfDualWeylOn Λ h ρ E ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
      markScalarCurvature h / 4 = Λ ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (curvedConormalSky E H3 Γ x a b z)) (ℓ x b z.2) ∧
        IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (curvedConormalSky E H3 Γ x a b z)) ∧
      match S with
      | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
        (∀ i, ∀ y ∈ U i,
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -Λ / 3 ∧
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature h / 4) / 3) ∧
        IsContactSkyComparison
          U O φ α c Q
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          (curvedConormalSky E H3 Γ)
          ψ V V' f f' μ := by
  have hg : IsMarkedEinsteinGerm Λ g := (hP81.2.2.2.2.1 Λ ι hFin S hS g hRec).1
  obtain ⟨hScal_g, h, ρ, E, hhGerm, hhNorm, hhE, hgh, hhg, hSD, _⟩ := hCurved.2.2 Λ g hg hPos
  obtain ⟨F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H3, Γ, ℓ, lam, aK, τ, β, κ,
    _, W, W', f'_can, _, _, _, hRayCan, hRecCan, _, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hScale,
    hScal_h, hCotA, hCotC, _, _, hConormal, _, hSurj0, hCmp_can⟩ :=
    hCurved.2.1 Λ h ρ E hhNorm hhE hSD
  rcases hgh with ⟨ψ₀, hψ₀⟩
  obtain ⟨h_rec, hh_rec, _⟩ :=
    ((hRecog Λ ι hFin S hS).2.2 (Bool × Bool) inferInstance (canonicalRayTuple Λ h F γ P R T)
      hRayCan g h hRec hRecCan).2.1 ψ₀ hψ₀
  have hIso : IsFixedMarkIsometryVia (RayHom.base h_rec) g h :=
    ((hRecog Λ ι hFin S hS).2.2 (Bool × Bool) inferInstance (canonicalRayTuple Λ h F γ P R T)
      hRayCan g h hRec hRecCan).1 h_rec hh_rec
  rcases S with ⟨U, O, φ, α, c, Q, G, H_S, I_S, Y_S, T_S⟩
  rcases h_rec with ⟨ψ, V_r, V'_r, f_r, f'_r, B_r⟩
  have hCmp_r := hSwapComp.2.1 Λ ι (Bool × Bool) _ _ (ψ, V_r, V'_r, f_r, f'_r, B_r) hS hRayCan hh_rec
  obtain ⟨V, V', f, f', μ, _, _, _, hCmp⟩ :=
    hSwapComp.2.2.1 ι (Bool × Bool) (Bool × Fin 3)
      U O φ α c Q
      (fun i => canonChart R i) (fun i j => hitOverlap F γ T R i j)
      (hitTransition F γ T R (Equiv.refl _)) (hilbertForm h F (Equiv.refl _))
      (hitContactScale F γ T (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)))
      (skyFamily F γ T R (Equiv.refl _))
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E H3 Γ)
      ψ id V_r V'_r W W' f_r f'_r
      (annihilatorMap (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H3)) f'_can
      (rayComparisonContactMult α (hitTransition F γ T R (Equiv.refl _)) (hilbertForm h F (Equiv.refl _)) f_r)
      (fun i jl y => (annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3
        (curvedAlphaSubmersion (Equiv.refl _) H3) i y jl.1 jl.2)⁻¹)
      hS.1.1.1 hS.1.1.2.1 hRayCan.1.1.1 hRayCan.1.1.2.1 hCotA hCotC
      hCmp_r hCmp_can (fun a b z => ⟨a, !b, (z.1, -z.2), hSurj0 a b z⟩)
  refine ⟨hScal_g, ?_⟩
  refine clc3_ex11 h ρ R₀ r E U3 O3 φ3 Ψ H3 Γ ?_
  refine clc3_ex11 ℓ lam aK τ β κ ψ V V' f f' ?_
  refine ⟨μ, ?_⟩
  refine clc3_and10 hhGerm hhNorm hhE hIso ⟨ψ₀, hψ₀⟩ hhg hSD hR₀pos hR₀ρ hQuot ?_
  refine clc3_and5 hβ0 hOrd hScale hScal_h hConormal ?_
  refine ⟨?_, hCmp⟩
  intro i y hy
  have hII := hS.1.2.2.2.2.2.1 i y hy
  exact ⟨hII, by rw [hScal_h]; exact hII⟩

private lemma clc3_negative_single
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hRecog : T_4_3_ray_recognition)
    (hOrdSwap : T_7_2_alpha_quotient_ordinary_swapped)
    (hSwapTr : T_7_2_swap_transport)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (Λ : ℂ) (ι : Type) (hFin : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (g : MetricField) (hRec : RayRecoversT S g) (hNeg : IsPureNegativeChiralRecord Λ g) :
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f : ι × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
      (μ : ι → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
      let h_sw := spinSwapMetric h
      let E_sw := spinSwapFrame E
      let ℓstar : Point → Bool → ℂ → Bool × (Fin 3 → ℂ) :=
        fun x => ℓ_swap (spinSwapPoint x)
      let Q'Minus := curvedConormalSkySwapped E_sw H3 Γ
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      IsFixedMarkIsometryVia ψ g h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧
      IsAntiSelfDualWeylOn Λ h ρ E ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h_sw E_sw R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ h_sw ∧
      markScalarCurvature h_sw / 4 = Λ ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (Q'Minus x a b z)) (ℓstar x a z.1) ∧
        IsConormalToCurve φ3 (fun ϱ => ℓstar x a ϱ) z.1 (Q'Minus x a b z)) ∧
      match S with
      | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
        (∀ i, ∀ y ∈ U i,
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -Λ / 3 ∧
          bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature h_sw / 4) / 3) ∧
        IsContactSkyComparison
          U O φ α c Q
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          Q'Minus
          ψ V V' f f' μ := by
  have hg : IsMarkedEinsteinGerm Λ g := (hP81.2.2.2.2.1 Λ ι hFin S hS g hRec).1
  have hScal_g : markScalarCurvature g / 4 = Λ :=
    clc3_markScalarCurvature_of_einstein Λ g hg.2.2.1 (hg.2.2.2.self_of_nhds)
  obtain ⟨h, ρ, _, _, E, _, _, _, _, _, _, _, _, _, _, _, _,
    hhGerm, hhNorm, hhE, hgh, hhg, hASD, _, _, _, _, _, _⟩ := hOrdSwap Λ g hg hNeg
  let h_sw := spinSwapMetric h
  let E_sw := spinSwapFrame E
  have hhNorm_sw : IsMarkedNormalEinsteinOn Λ h_sw ρ := hSwapTr.2.1 Λ h ρ hhNorm
  have hhE_sw : IsRadialFrameOn h_sw ρ E_sw := hSwapTr.2.2.1 h ρ E hhE
  have hSD_sw : IsSelfDualWeylOn Λ h_sw ρ E_sw := by
    intro x hx A B C D
    rw [hSwapTr.2.2.2.2.1 Λ h E x A B C D]
    have hx' : spinSwapPoint x ∈ ball (0 : Point) ρ := by
      rw [mem_ball_zero_iff, clc3_spinSwapPoint_norm]; exact mem_ball_zero_iff.mp hx
    exact hASD (spinSwapPoint x) hx' A B C D
  obtain ⟨F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H3, Γ, ℓ_swap, lam, aK, τ, β, κ,
    _, W, W', f'_can, _, _, _, hRayCan, hRecCan, _, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hScale,
    hScal_sw, hCotA, hCotC, _, _, hConormal_sw, _, hSurj0, hCmp_can⟩ :=
    hCurved.2.1 Λ h_sw ρ E_sw hhNorm_sw hhE_sw hSD_sw
  have hS_sw : IsRayObjectT Λ (spinSwapRayTuple S) := hSwapComp.1.2.2.2.1 Λ ι S hS
  have hRec_sw : RayRecoversT (spinSwapRayTuple S) (spinSwapMetric g) :=
    hSwapComp.1.2.2.2.2.1 ι S g hRec
  rcases hgh with ⟨ψ₀, hψ₀⟩
  have hψ₀_sw : IsFixedMarkIsometryVia (fun x => spinSwapPoint (ψ₀ (spinSwapPoint x)))
      (spinSwapMetric g) h_sw := hSwapComp.1.2.2.1 ψ₀ g h hψ₀
  obtain ⟨h_rec_sw, hh_rec_sw, _⟩ :=
    ((hRecog Λ ι hFin (spinSwapRayTuple S) hS_sw).2.2 (Bool × Bool) inferInstance
      (canonicalRayTuple Λ h_sw F γ P R T) hRayCan (spinSwapMetric g) h_sw hRec_sw hRecCan).2.1 _ hψ₀_sw
  have hIso_sw : IsFixedMarkIsometryVia (RayHom.base h_rec_sw) (spinSwapMetric g) h_sw :=
    ((hRecog Λ ι hFin (spinSwapRayTuple S) hS_sw).2.2 (Bool × Bool) inferInstance
      (canonicalRayTuple Λ h_sw F γ P R T) hRayCan (spinSwapMetric g) h_sw hRec_sw hRecCan).1
      h_rec_sw hh_rec_sw
  rcases S with ⟨U, O, φ, α, c, Q, G, H_S, I_S, Y_S, T_S⟩
  rcases h_rec_sw with ⟨ψ_sw, V_r, V'_r, f_r, f'_r, B_r⟩
  have hCmp_r := hSwapComp.2.1 Λ ι (Bool × Bool) _ _ (ψ_sw, V_r, V'_r, f_r, f'_r, B_r)
    hS_sw hRayCan hh_rec_sw
  obtain ⟨V, V', f, f', μ, _, _, _, hCmp_sw⟩ :=
    hSwapComp.2.2.1 ι (Bool × Bool) (Bool × Fin 3)
      U O φ α c (fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1))
      (fun i => canonChart R i) (fun i j => hitOverlap F γ T R i j)
      (hitTransition F γ T R (Equiv.refl _)) (hilbertForm h_sw F (Equiv.refl _))
      (hitContactScale F γ T (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)))
      (skyFamily F γ T R (Equiv.refl _))
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E_sw H3 Γ)
      ψ_sw id V_r V'_r W W' f_r f'_r
      (annihilatorMap (hilbertForm h_sw F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H3)) f'_can
      (rayComparisonContactMult α (hitTransition F γ T R (Equiv.refl _)) (hilbertForm h_sw F (Equiv.refl _)) f_r)
      (fun i jl y => (annihilatorCovector (hilbertForm h_sw F (Equiv.refl _)) φ3
        (curvedAlphaSubmersion (Equiv.refl _) H3) i y jl.1 jl.2)⁻¹)
      hS_sw.1.1.1 hS_sw.1.1.2.1 hRayCan.1.1.1 hRayCan.1.1.2.1 hCotA hCotC
      hCmp_r hCmp_can (fun a b z => ⟨a, !b, (z.1, -z.2), hSurj0 a b z⟩)
  have hCmp := hSwapComp.2.2.2.1 ι U O φ α c Q U3 O3 φ3 E_sw H3 Γ ψ_sw V V' f f' μ hCmp_sw
  have hIso : IsFixedMarkIsometryVia (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x))) g h := by
    have h1 := hSwapComp.1.2.2.1 ψ_sw (spinSwapMetric g) h_sw hIso_sw
    simpa only [h_sw, clc3_spinSwapMetric_inv] using h1
  have hConormal : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasSame O3 φ3 (projCotProj (curvedConormalSkySwapped E_sw H3 Γ x a b z))
        (ℓ_swap (spinSwapPoint x) a z.1) ∧
      IsConormalToCurve φ3 (fun ϱ => ℓ_swap (spinSwapPoint x) a ϱ) z.1
        (curvedConormalSkySwapped E_sw H3 Γ x a b z) := by
    filter_upwards [clc3_spinSwapPoint_tendsto0.eventually hConormal_sw] with x hx a b z
    exact hx b a (z.2, z.1)
  refine ⟨hScal_g, ?_⟩
  refine clc3_ex11 h ρ R₀ r E U3 O3 φ3 Ψ H3 Γ ?_
  refine clc3_ex11 ℓ_swap lam aK τ β κ (fun x => spinSwapPoint (ψ_sw (spinSwapPoint x))) V V' f f' ?_
  refine ⟨μ, ?_⟩
  refine clc3_and10 hhGerm hhNorm hhE hIso ⟨ψ₀, hψ₀⟩ hhg hASD hR₀pos hR₀ρ hQuot ?_
  refine clc3_and5 hβ0 hOrd hScale hScal_sw hConormal ?_
  refine ⟨?_, hCmp⟩
  intro i y hy
  have hII := hS.1.2.2.2.2.2.1 i y hy
  exact ⟨hII, by rw [hScal_sw]; exact hII⟩

/-! ### Part 4: Clause (3) — shared Prop 8.1 contact-affine commutation core and both chiral axes -/

private structure Clc3PtWitness {ι₁ ι₂ : Type} (Λ : ℂ)
    (O₁ : ι₁ → ι₁ → Set (Fin 5 → ℂ)) (φ₁ : ι₁ → ι₁ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α₁ : ι₁ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q₁ : MPt → Bool → Bool → ℂ × ℂ → ι₁ × (Fin 5 → ℂ))
    (H₁ : ι₁ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (α₂ : ι₂ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (H₂ : ι₂ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (α_can : (Bool × Bool) → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂) (S_can : RayTuple (Bool × Bool))
    (O3 : Bool → Bool → Set (Fin 3 → ℂ)) (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V_can : (Bool × Bool) → Set (Fin 5 → ℂ)) (Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h₁₂ : RayHom ι₁ ι₂) (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
    (W_can : (Bool × Bool) → Set (Fin 5 → ℂ))
    (C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
    (μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
    (V₁_cot : ι₁ → Set (Fin 5 → ℂ))
    (f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
    (μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
    (V₂_cot : ι₂ → Set (Fin 5 → ℂ))
    (f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
    (μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
    (a b : Bool) (z₀ : ℂ × ℂ) where
  i₁ : ι₁
  i₂ : ι₂
  k : Bool × Bool
  jl : Bool × Fin 3
  A₁₂ : P81SourceComparison
  A₁ : P81SourceComparison
  A₂ : P81SourceComparison
  A_can : P81SourceComparison
  A₁_cot : P81SourceComparison
  A₂_cot : P81SourceComparison
  U : Set P81RayChart
  hi₁ : AtlasInChart O₁ (Q₁ 0 a b z₀) i₁
  hUopen : IsOpen U
  hy₀_U : atlasCoord φ₁ (Q₁ 0 a b z₀) i₁ ∈ U
  hU12 : U ⊆ A₁₂.ray.source
  hU1 : U ⊆ A₁.ray.source
  hU12_2 : U ⊆ (A₁₂.comp A₂).ray.source
  hU1_can : U ⊆ (A₁.comp A_can).ray.source
  hU1_cot : U ⊆ A₁_cot.ray.source
  hUcomp : U ⊆ (A₁₂.comp A₂_cot).ray.source
  hP81_12 : IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂
  hP81_1 : IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁
  hP81_2 : IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂
  hLift_can : IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
    W_can C_can μ_can k jl A_can
  hAcan_shift0 : ∀ z ∈ A_can.ray.source, A_can.shift z = 0
  hLift₁ : IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
    V₁_cot f₁ μ₁ i₁ jl A₁_cot
  hLift₂ : IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
    V₂_cot f₂ μ₂ i₂ jl A₂_cot
  hEqRay0 : Set.EqOn (A₁₂.comp A₂).ray A₁.ray U
  hEqUnit0 : Set.EqOn (A₁₂.comp A₂).unit A₁.unit U
  hEqShift0 : Set.EqOn (A₁₂.comp A₂).shift A₁.shift U
  hEqAff0 : Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ)
  hEqFac1R : Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U
  hEqFac1U : Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U
  hEqFac1S : Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U
  hEqFac1A : Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ)
  hSubFac2 : A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source
  hEqFac2R : Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source
  hEqFac2U : Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source
  hEqFac2S : Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source
  hEqFac2A : Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ)
  hEqRay : Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U
  hEqUnit : Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U
  hEqShift : Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U
  hEqAff : Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ)
  hII : ∀ y ∈ U,
    bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
    bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3

private lemma Clc3PtWitness.pack {ι₁ ι₂ : Type} {Λ : ℂ}
    {O₁ φ₁ α₁ Q₁ H₁ I₁ α₂ H₂ I₂ α_can S₁ S₂ S_can O3 φ3
     V₁_cal Tcal₁ V₂_cal Tcal₂ V_can Tcal_can h₁₂ h₁ h₂
     W_can C_can μ_can V₁_cot f₁ μ₁ V₂_cot f₂ μ₂ a b z₀}
    (p : Clc3PtWitness (ι₁ := ι₁) (ι₂ := ι₂) Λ O₁ φ₁ α₁ Q₁ H₁ I₁ α₂ H₂ I₂ α_can
      S₁ S₂ S_can O3 φ3 V₁_cal Tcal₁ V₂_cal Tcal₂ V_can Tcal_can h₁₂ h₁ h₂
      W_can C_can μ_can V₁_cot f₁ μ₁ V₂_cot f₂ μ₂ a b z₀) :
    ∃ (i₁ : ι₁) (i₂ : ι₂) (k : Bool × Bool) (jl : Bool × Fin 3)
      (A₁₂ A₁ A₂ A_can A₁_cot A₂_cot : P81SourceComparison) (U : Set P81RayChart),
      AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ ∧
      let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
      IsOpen U ∧ y₀ ∈ U ∧
      U ⊆ A₁₂.ray.source ∧ U ⊆ A₁.ray.source ∧ U ⊆ (A₁₂.comp A₂).ray.source ∧
      U ⊆ (A₁.comp A_can).ray.source ∧ U ⊆ A₁_cot.ray.source ∧
      U ⊆ (A₁₂.comp A₂_cot).ray.source ∧
      IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂ ∧
      IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁ ∧
      IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂ ∧
      IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
        W_can C_can μ_can k jl A_can ∧
      (∀ z ∈ A_can.ray.source, A_can.shift z = 0) ∧
      IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
        V₁_cot f₁ μ₁ i₁ jl A₁_cot ∧
      IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
        V₂_cot f₂ μ₂ i₂ jl A₂_cot ∧
      Set.EqOn (A₁₂.comp A₂).ray A₁.ray U ∧
      Set.EqOn (A₁₂.comp A₂).unit A₁.unit U ∧
      Set.EqOn (A₁₂.comp A₂).shift A₁.shift U ∧
      Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ) ∧
      Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U ∧
      Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U ∧
      Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U ∧
      Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
      A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source ∧
      Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source ∧
      Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source ∧
      Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source ∧
      Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ) ∧
      Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U ∧
      Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U ∧
      Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U ∧
      Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
      ∀ y ∈ U,
        bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
        bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3 := by
  refine clc3_ex11 p.i₁ p.i₂ p.k p.jl p.A₁₂ p.A₁ p.A₂ p.A_can p.A₁_cot p.A₂_cot p.U ?_
  refine clc3_and10 p.hi₁ p.hUopen p.hy₀_U p.hU12 p.hU1 p.hU12_2 p.hU1_can p.hU1_cot p.hUcomp p.hP81_12 ?_
  refine clc3_and10 p.hP81_1 p.hP81_2 p.hLift_can p.hAcan_shift0 p.hLift₁ p.hLift₂
    p.hEqRay0 p.hEqUnit0 p.hEqShift0 p.hEqAff0 ?_
  refine clc3_and10 p.hEqFac1R p.hEqFac1U p.hEqFac1S p.hEqFac1A p.hSubFac2
    p.hEqFac2R p.hEqFac2U p.hEqFac2S p.hEqFac2A p.hEqRay ?_
  exact ⟨p.hEqUnit, p.hEqShift, p.hEqAff, p.hII⟩

private structure Clc3ZPlusData where
  R₀ : ℝ
  r : ℝ
  U3 : Bool → Set (Fin 3 → ℂ)
  O3 : Bool → Bool → Set (Fin 3 → ℂ)
  φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)
  Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ
  H3 : Bool → Point × ℂ → Fin 3 → ℂ
  Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ
  ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)
  lam : Bool → Bool → (Fin 3 → ℂ) → ℂ
  aK : Bool → (Fin 3 → ℂ) → ℂ
  τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)
  β : Bool → Bool → (Fin 3 → ℂ) → ℂ
  κ : Bool → ℂ → Bool → ℂ

private structure Clc3CanData (ι₁ ι₂ : Type) where
  S_can : RayTuple (Bool × Bool)
  V_can : (Bool × Bool) → Set (Fin 5 → ℂ)
  Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ)
  h₁ : RayHom ι₁ (Bool × Bool)
  h₂ : RayHom ι₂ (Bool × Bool)
  W_can : (Bool × Bool) → Set (Fin 5 → ℂ)
  W'_can : (Bool × Fin 3) → Set (Fin 5 → ℂ)
  C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ)
  f'_can : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ)
  μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ

private structure Clc3CotData (ι₁ ι₂ : Type) where
  ψ₁ : MPt → MPt
  ψ₂ : MPt → MPt
  V₁_cot : ι₁ → Set (Fin 5 → ℂ)
  V₁'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ)
  f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ)
  f₁' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ)
  μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ
  V₂_cot : ι₂ → Set (Fin 5 → ℂ)
  V₂'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ)
  f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ)
  f₂' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₂ × (Fin 5 → ℂ)
  μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ
  h₁₂_sat : RayHom ι₁ ι₂

private structure Clc3CommWitness {ι₁ ι₂ : Type} (Λ : ℂ)
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂) (g₁ g₂ h : MetricField) (E : Point → Matrix Index Index ℂ)
    (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)) where
  z : Clc3ZPlusData
  can : Clc3CanData ι₁ ι₂
  cot : Clc3CotData ι₁ ι₂
  hQuot : IsShortLeafQuotient h E z.R₀ z.r z.U3 z.O3 z.φ3 z.Ψ z.H3 z.Γ z.ℓ
  hβ0 : ∀ i j y, z.β i j y = 0
  hOrd : IsOrdinaryObject Λ z.U3 z.O3 z.φ3 z.ℓ z.lam z.aK z.τ z.β z.κ
  hScale : IsOrdinaryPhysicalScale z.O3 z.φ3 z.ℓ z.lam z.aK z.τ h
  hScal_h : markScalarCurvature h / 4 = Λ
  hRayCan : IsRayObjectT Λ can.S_can
  hRecCan : RayRecoversT can.S_can h
  hCan : IsCanonicalRayOf Λ h can.S_can
  hCal_can : IsContactDualTranslation can.S_can can.V_can can.Tcal_can
  hh₁ : IsRayComparisonT S₁ can.S_can can.h₁
  hh₁_base : can.h₁.1 = cot.ψ₁
  hh₂ : IsRayComparisonT S₂ can.S_can can.h₂
  hh₂_base : can.h₂.1 = cot.ψ₂
  hIso₁ : IsFixedMarkIsometryVia cot.ψ₁ g₁ h
  hIso₂ : IsFixedMarkIsometryVia cot.ψ₂ g₂ h
  hh₁₂ : IsRayComparisonT S₁ S₂ cot.h₁₂_sat
  hIso₁₂ : IsFixedMarkIsometryVia (RayHom.base cot.h₁₂_sat) g₁ g₂
  hBaseComm : (fun x => cot.ψ₂ (RayHom.base cot.h₁₂_sat x)) =ᶠ[𝓝 (0 : MPt)] cot.ψ₁
  hCmp_can : IsContactSkyComparison
    can.S_can.1 can.S_can.2.1 can.S_can.2.2.1 can.S_can.2.2.2.1 can.S_can.2.2.2.2.1 can.S_can.2.2.2.2.2.1
    (projCotU z.U3) (projCotO z.O3 z.φ3) (projCotPhi z.φ3) projCotAlpha (projCotC z.φ3)
    (curvedConormalSky E z.H3 z.Γ) id can.W_can can.W'_can can.C_can can.f'_can can.μ_can
  hCmp₁ : IsContactSkyComparison
    S₁.1 S₁.2.1 S₁.2.2.1 S₁.2.2.2.1 S₁.2.2.2.2.1 S₁.2.2.2.2.2.1
    (projCotU z.U3) (projCotO z.O3 z.φ3) (projCotPhi z.φ3) projCotAlpha (projCotC z.φ3)
    (curvedConormalSky E z.H3 z.Γ) cot.ψ₁ cot.V₁_cot cot.V₁'_cot cot.f₁ cot.f₁' cot.μ₁
  hCmp₂ : IsContactSkyComparison
    S₂.1 S₂.2.1 S₂.2.2.1 S₂.2.2.2.1 S₂.2.2.2.2.1 S₂.2.2.2.2.2.1
    (projCotU z.U3) (projCotO z.O3 z.φ3) (projCotPhi z.φ3) projCotAlpha (projCotC z.φ3)
    (curvedConormalSky E z.H3 z.Γ) cot.ψ₂ cot.V₂_cot cot.V₂'_cot cot.f₂ cot.f₂' cot.μ₂
  pt : ∀ (a b : Bool) (z₀ : ℂ × ℂ),
    Nonempty (Clc3PtWitness Λ S₁.2.1 S₁.2.2.1 S₁.2.2.2.1 S₁.2.2.2.2.2.1 S₁.2.2.2.2.2.2.2.1 S₁.2.2.2.2.2.2.2.2.1
      S₂.2.2.2.1 S₂.2.2.2.2.2.2.2.1 S₂.2.2.2.2.2.2.2.2.1 can.S_can.2.2.2.1
      S₁ S₂ can.S_can z.O3 z.φ3 V₁_cal Tcal₁ V₂_cal Tcal₂ can.V_can can.Tcal_can
      cot.h₁₂_sat can.h₁ can.h₂ can.W_can can.C_can can.μ_can
      cot.V₁_cot cot.f₁ cot.μ₁ cot.V₂_cot cot.f₂ cot.μ₂ a b z₀)

private lemma clc3_commutation_core {ι₁ ι₂ : Type}
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRecog : T_4_3_ray_recognition)
    (hCompKod : T_4_3_ray_comparison_kodaira)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (hFin₁ : Fintype ι₁) (hFin₂ : Fintype ι₂)
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (g₁ g₂ h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hRec₁ : RayRecoversT S₁ g₁) (hRec₂ : RayRecoversT S₂ g₂)
    (hhGerm : IsMarkedEinsteinGerm Λ h) (hhNorm : IsMarkedNormalEinsteinOn Λ h ρ)
    (hhE : IsRadialFrameOn h ρ E) (hSD : IsSelfDualWeylOn Λ h ρ E)
    (hgh₁ : FixedMarkIsometric g₁ h) (hgh₂ : FixedMarkIsometric g₂ h)
    (h₁₂ : RayHom ι₁ ι₂) (hh₁₂ : IsRayComparisonT S₁ S₂ h₁₂)
    (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hCal₁ : IsContactDualTranslation S₁ V₁_cal Tcal₁)
    (hCal₂ : IsContactDualTranslation S₂ V₂_cal Tcal₂)
    (hSatCal₁ : match S₁ with
      | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι₁), AtlasInChart O₁ (Q₁ 0 a b z₀) i →
          atlasCoord φ₁ (Q₁ 0 a b z₀) i ∈ V₁_cal i)
    (hSatCal₂ : match S₂ with
      | (_, O₂, φ₂, _, _, Q₂, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (j : ι₂), AtlasInChart O₂ (Q₂ 0 a b z₀) j →
          atlasCoord φ₂ (Q₂ 0 a b z₀) j ∈ V₂_cal j) :
    Nonempty (Clc3CommWitness Λ S₁ S₂ g₁ g₂ h E V₁_cal Tcal₁ V₂_cal Tcal₂) := by
  have hg₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι₁ hFin₁ S₁ hS₁ g₁ hRec₁).1
  obtain ⟨F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H3, Γ, ℓ, lam, aK, τ, β, κ,
    _, W, W', f'_can, hHit, _, hTrans5, hRayCan, hRecCan, hCan, _, _, hQuot, hβ0, hOrd, hScale,
    hScal_h, hCotA, hCotC, _, _, _, _, hSurj0, hCmp_can⟩ :=
    hCurved.2.1 Λ h ρ E hhNorm hhE hSD
  let S_can := canonicalRayTuple Λ h F γ P R T
  let e := Equiv.refl (Bool × Bool)
  let U5 := fun i => canonChart R (e i)
  let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
  let φ5 := hitTransition F γ T R e
  let α5 := hilbertForm h F e
  let c5 := hitContactScale F γ T e φ5
  let Q5 := skyFamily F γ T R e
  let CPlus := annihilatorMap α5 φ3 (curvedAlphaSubmersion e H3)
  let μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
    fun i jl y => (annihilatorCovector α5 φ3 (curvedAlphaSubmersion e H3) i y jl.1 jl.2)⁻¹
  -- Saturate h₁₂, build saturated h₁ : S₁ → S_can and h₂ : S₂ → S_can, and saturated V_can
  obtain ⟨h₁₂_sat, _, hh₁₂_sat, hSat12_1, hSat12_2⟩ :=
    clc3_rayComparison_saturate hSymm hTrans Λ S₁ S₂ h₁₂ hS₁ hS₂ hh₁₂
  rcases hgh₁ with ⟨ψ₁₀, hψ₁₀⟩
  rcases hgh₂ with ⟨ψ₂₀, hψ₂₀⟩
  obtain ⟨h₁_raw, hh₁_raw, _⟩ :=
    ((hRecog Λ ι₁ hFin₁ S₁ hS₁).2.2 (Bool × Bool) inferInstance S_can hRayCan g₁ h hRec₁ hRecCan).2.1 ψ₁₀ hψ₁₀
  obtain ⟨h₂_raw, hh₂_raw, _⟩ :=
    ((hRecog Λ ι₂ hFin₂ S₂ hS₂).2.2 (Bool × Bool) inferInstance S_can hRayCan g₂ h hRec₂ hRecCan).2.1 ψ₂₀ hψ₂₀
  obtain ⟨h₁_sat, _, hh₁_sat, hSat1_1, hSat1_2⟩ :=
    clc3_rayComparison_saturate hSymm hTrans Λ S₁ S_can h₁_raw hS₁ hRayCan hh₁_raw
  obtain ⟨h₂_sat, _, hh₂_sat, hSat2_1, hSat2_2⟩ :=
    clc3_rayComparison_saturate hSymm hTrans Λ S₂ S_can h₂_raw hS₂ hRayCan hh₂_raw
  have hIso₁ : IsFixedMarkIsometryVia (RayHom.base h₁_sat) g₁ h :=
    ((hRecog Λ ι₁ hFin₁ S₁ hS₁).2.2 (Bool × Bool) inferInstance S_can hRayCan g₁ h hRec₁ hRecCan).1
      h₁_sat hh₁_sat
  have hIso₂ : IsFixedMarkIsometryVia (RayHom.base h₂_sat) g₂ h :=
    ((hRecog Λ ι₂ hFin₂ S₂ hS₂).2.2 (Bool × Bool) inferInstance S_can hRayCan g₂ h hRec₂ hRecCan).1
      h₂_sat hh₂_sat
  have hIso₁₂ : IsFixedMarkIsometryVia (RayHom.base h₁₂_sat) g₁ g₂ :=
    ((hRecog Λ ι₁ hFin₁ S₁ hS₁).2.2 ι₂ hFin₂ S₂ hS₂ g₁ g₂ hRec₁ hRec₂).1 h₁₂_sat hh₁₂_sat
  -- Base germ commutation ψ₂ ∘ h₁₂.base =ᶠ ψ₁ via hP81.1 uniqueness on (S₁, S_can, g₁, h)
  have hBaseComm : (fun x => RayHom.base h₂_sat (RayHom.base h₁₂_sat x)) =ᶠ[𝓝 (0 : MPt)]
      RayHom.base h₁_sat := by
    have hRecEq := hRecInv Λ g₁ h hg₁ hhGerm ⟨ψ₁₀, hψ₁₀⟩
    obtain ⟨χ₁, ψ_a, χ₂, _, _, _, _, _, _, _, _, _, hUniqIso, _⟩ :=
      hP81.1 Λ ι₁ (Bool × Bool) hFin₁ inferInstance S₁ S_can hS₁ hRayCan g₁ h hRec₁ hRecCan
        hRecEq.1 hRecEq.2
    have hCompIso := clc3_fixedMarkIsometry_comp hIso₁₂ hIso₂
    exact (hUniqIso _ hCompIso).trans (hUniqIso _ hIso₁).symm
  -- Saturated contact-dual calibration on S_can
  obtain ⟨⟨V_can, Tcal_can, hCal_can, hSat_can⟩, _⟩ := hCal.2.1 Λ (Bool × Bool) inferInstance S_can hRayCan
  -- Compose h₁_sat and h₂_sat with hCmp_can via Card 2 Clauses (2)+(3)
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h₁_sat with ⟨ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h⟩
  rcases h₂_sat with ⟨ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h⟩
  have hCmp₁_r := hSwapComp.2.1 Λ ι₁ (Bool × Bool) _ S_can (ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h)
    hS₁ hRayCan hh₁_sat
  have hCmp₂_r := hSwapComp.2.1 Λ ι₂ (Bool × Bool) _ S_can (ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h)
    hS₂ hRayCan hh₂_sat
  obtain ⟨V₁_cot, V₁'_cot, f₁, f₁', μ₁, hV₁sub, _, hMult₁, hCmp₁⟩ :=
    hSwapComp.2.2.1 ι₁ (Bool × Bool) (Bool × Fin 3)
      U₁ O₁ φ₁ α₁ c₁ Q₁ U5 O5 φ5 α5 c5 Q5
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E H3 Γ)
      ψ₁ id V₁_h V'₁_h W W' f₁_h f'₁_h CPlus f'_can
      (rayComparisonContactMult α₁ φ5 α5 f₁_h) μ_can
      hS₁.1.1.1 hS₁.1.1.2.1 hRayCan.1.1.1 hRayCan.1.1.2.1 hCotA hCotC
      hCmp₁_r hCmp_can (fun a b z => ⟨a, !b, (z.1, -z.2), hSurj0 a b z⟩)
  obtain ⟨V₂_cot, V₂'_cot, f₂, f₂', μ₂, hV₂sub, _, hMult₂, hCmp₂⟩ :=
    hSwapComp.2.2.1 ι₂ (Bool × Bool) (Bool × Fin 3)
      U₂ O₂ φ₂ α₂ c₂ Q₂ U5 O5 φ5 α5 c5 Q5
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E H3 Γ)
      ψ₂ id V₂_h V'₂_h W W' f₂_h f'₂_h CPlus f'_can
      (rayComparisonContactMult α₂ φ5 α5 f₂_h) μ_can
      hS₂.1.1.1 hS₂.1.1.2.1 hRayCan.1.1.1 hRayCan.1.1.2.1 hCotA hCotC
      hCmp₂_r hCmp_can (fun a b z => ⟨a, !b, (z.1, -z.2), hSurj0 a b z⟩)
  refine ⟨{
    z := { R₀ := R₀, r := r, U3 := U3, O3 := O3, φ3 := φ3, Ψ := Ψ, H3 := H3, Γ := Γ, ℓ := ℓ,
           lam := lam, aK := aK, τ := τ, β := β, κ := κ },
    can := { S_can := S_can, V_can := V_can, Tcal_can := Tcal_can,
             h₁ := (ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h), h₂ := (ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h),
             W_can := W, W'_can := W', C_can := CPlus, f'_can := f'_can, μ_can := μ_can },
    cot := { ψ₁ := ψ₁, ψ₂ := ψ₂,
             V₁_cot := V₁_cot, V₁'_cot := V₁'_cot, f₁ := f₁, f₁' := f₁', μ₁ := μ₁,
             V₂_cot := V₂_cot, V₂'_cot := V₂'_cot, f₂ := f₂, f₂' := f₂', μ₂ := μ₂,
             h₁₂_sat := h₁₂_sat },
    hQuot := hQuot, hβ0 := hβ0, hOrd := hOrd, hScale := hScale, hScal_h := hScal_h,
    hRayCan := hRayCan, hRecCan := hRecCan, hCan := hCan, hCal_can := hCal_can,
    hh₁ := hh₁_sat, hh₁_base := rfl, hh₂ := hh₂_sat, hh₂_base := rfl,
    hIso₁ := hIso₁, hIso₂ := hIso₂, hh₁₂ := hh₁₂_sat, hIso₁₂ := hIso₁₂, hBaseComm := hBaseComm,
    hCmp_can := hCmp_can, hCmp₁ := hCmp₁, hCmp₂ := hCmp₂,
    pt := ?_ }⟩
  -- Pointwise central-sky Prop 8.1 contact-affine commutation into ℙ(T^* Z_+)
  intro a b z₀
  -- 1. Pick chart i₁ from V₁_cot covering Q₁ 0 a b z₀
  obtain ⟨⟨i₁, y₀⟩, hSameQ1, hy₀_V1cot⟩ := hCmp₁.2.2.2.1.2 (Q₁ 0 a b z₀) ⟨a, b, z₀, rfl⟩
  have hi₁ : AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ := hSameQ1.1
  have hy₀_eq : atlasCoord φ₁ (Q₁ 0 a b z₀) i₁ = y₀ := hSameQ1.2
  have hy₀_V12 : y₀ ∈ h₁₂_sat.2.1 i₁ := by rw [← hy₀_eq]; exact hSat12_1 a b z₀ i₁ hi₁
  have hy₀_V1h : y₀ ∈ V₁_h i₁ := hV₁sub i₁ hy₀_V1cot
  have hy₀_cal1 : y₀ ∈ V₁_cal i₁ := by rw [← hy₀_eq]; exact hSatCal₁ a b z₀ i₁ hi₁
  -- 2. Image under h₁₂_sat lies on Q₂ 0; pick chart i₂ from V₂_cot covering it!
  obtain ⟨r₁, r₂, hr12⟩ := hh₁₂_sat.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  rcases hr12 a b z₀ with ⟨p₁₂, hp₁₂S, hp₁₂V, hp₁₂Map⟩
  rw [hh₁₂_sat.2.1] at hp₁₂Map
  let a₂₀ := (r₁ a z₀.1).1
  let b₂₀ := (r₂ b z₀.2).1
  let z₂₀ := ((r₁ a z₀.1).2, (r₂ b z₀.2).2)
  have hMap12_y0 : AtlasSame O₂ φ₂ (h₁₂_sat.2.2.2.1 (i₁, y₀)) (Q₂ 0 a₂₀ b₂₀ z₂₀) :=
    hTrans hS₂.1.1.1 (hh₁₂_sat.2.2.2.2.2.1.1 (i₁, y₀) p₁₂ hy₀_V12 hp₁₂V
      (hTrans hS₁.1.1.1 (hSymm hS₁.1.1.1 hSameQ1) hp₁₂S)) hp₁₂Map
  obtain ⟨⟨i₂, w₀⟩, hSameQ2, hw₀_V2cot⟩ := hCmp₂.2.2.2.1.2 (Q₂ 0 a₂₀ b₂₀ z₂₀) ⟨a₂₀, b₂₀, z₂₀, rfl⟩
  have hSame_f12_i2 : AtlasSame O₂ φ₂ (h₁₂_sat.2.2.2.1 (i₁, y₀)) (i₂, w₀) :=
    hTrans hS₂.1.1.1 hMap12_y0 hSameQ2
  have hi₂ : AtlasInChart O₂ (h₁₂_sat.2.2.2.1 (i₁, y₀)) i₂ := hSame_f12_i2.1
  have hw₀_eq : atlasCoord φ₂ (h₁₂_sat.2.2.2.1 (i₁, y₀)) i₂ = w₀ := hSame_f12_i2.2
  have hi₂_Q2 : AtlasInChart O₂ (Q₂ 0 a₂₀ b₂₀ z₂₀) i₂ := hSameQ2.1
  have hw₀_Q2 : atlasCoord φ₂ (Q₂ 0 a₂₀ b₂₀ z₂₀) i₂ = w₀ := hSameQ2.2
  have hw₀_V'12 : w₀ ∈ h₁₂_sat.2.2.1 i₂ := by rw [← hw₀_Q2]; exact hSat12_2 a₂₀ b₂₀ z₂₀ i₂ hi₂_Q2
  have hw₀_V2h : w₀ ∈ V₂_h i₂ := hV₂sub i₂ hw₀_V2cot
  have hw₀_cal2 : w₀ ∈ V₂_cal i₂ := by rw [← hw₀_Q2]; exact hSatCal₂ a₂₀ b₂₀ z₂₀ i₂ hi₂_Q2
  -- 3. Image in S_can agrees for h₁_sat and h₂_sat (Part 2!); pick chart k from W!
  have hSame_f1_f2 : AtlasSame O5 φ5 (f₁_h (i₁, y₀)) (f₂_h (i₂, w₀)) := by
    have h := clc3_sky_point_agree_on_can hSymm hTrans hSkyKod hCompKod Λ h F γ P ρ₀ R K T
      hHit hTrans5 _ _ hS₁ hS₂ hRayCan h₁₂_sat (ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h)
      (ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h) hh₁₂_sat hh₁_sat hh₂_sat
      a b z₀ i₁ i₂ hi₁ (by rwa [hy₀_eq]) (by rwa [hy₀_eq]) (by rwa [hy₀_eq])
      (by rw [hy₀_eq, hw₀_eq]; exact hw₀_V2h)
    simpa only [O5, φ5, e, Equiv.refl_apply, hy₀_eq, hw₀_eq] using h
  obtain ⟨r₁', r₂', hr1⟩ := hh₁_sat.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  rcases hr1 a b z₀ with ⟨p₁, hp₁S, hp₁V, hp₁Map⟩
  rw [hh₁_sat.2.1] at hp₁Map
  let a₃₀ := (r₁' a z₀.1).1
  let b₃₀ := (r₂' b z₀.2).1
  let z₃₀ := ((r₁' a z₀.1).2, (r₂' b z₀.2).2)
  have hMap1_y0 : AtlasSame O5 φ5 (f₁_h (i₁, y₀)) (Q5 0 a₃₀ b₃₀ z₃₀) :=
    hTrans hRayCan.1.1.1 (hh₁_sat.2.2.2.2.2.1.1 (i₁, y₀) p₁ hy₀_V1h hp₁V
      (hTrans hS₁.1.1.1 (hSymm hS₁.1.1.1 hSameQ1) hp₁S)) hp₁Map
  obtain ⟨⟨k, z_k⟩, hSameQ5, hzk_W⟩ := hCmp_can.2.2.2.1.2 (Q5 0 a₃₀ b₃₀ z₃₀) ⟨a₃₀, b₃₀, z₃₀, rfl⟩
  have hSame_f1_k : AtlasSame O5 φ5 (f₁_h (i₁, y₀)) (k, z_k) := hTrans hRayCan.1.1.1 hMap1_y0 hSameQ5
  have hSame_f2_k : AtlasSame O5 φ5 (f₂_h (i₂, w₀)) (k, z_k) :=
    hTrans hRayCan.1.1.1 (hSymm hRayCan.1.1.1 hSame_f1_f2) hSame_f1_k
  have hk_1 : AtlasInChart O5 (f₁_h (i₁, y₀)) k := hSame_f1_k.1
  have hzk_eq1 : atlasCoord φ5 (f₁_h (i₁, y₀)) k = z_k := hSame_f1_k.2
  have hk_2 : AtlasInChart O5 (f₂_h (i₂, w₀)) k := hSame_f2_k.1
  have hzk_eq2 : atlasCoord φ5 (f₂_h (i₂, w₀)) k = z_k := hSame_f2_k.2
  have hk_Q5 : AtlasInChart O5 (Q5 0 a₃₀ b₃₀ z₃₀) k := hSameQ5.1
  have hzk_Q5 : atlasCoord φ5 (Q5 0 a₃₀ b₃₀ z₃₀) k = z_k := hSameQ5.2
  have hzk_V'1 : z_k ∈ V'₁_h k := by rw [← hzk_Q5]; exact hSat1_2 a₃₀ b₃₀ z₃₀ k hk_Q5
  have hzk_V'2 : z_k ∈ V'₂_h k := by rw [← hzk_Q5]; exact hSat2_2 a₃₀ b₃₀ z₃₀ k hk_Q5
  have hzk_can : z_k ∈ V_can k := by rw [← hzk_Q5]; exact hSat_can a₃₀ b₃₀ z₃₀ k hk_Q5
  -- 4. Pick chart jl of ℙ(T^* Z_+) from W' covering CPlus (k, z_k)
  obtain ⟨r₁'', r₂'', hrC⟩ := hCmp_can.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  rcases hrC a₃₀ b₃₀ z₃₀ with ⟨pC, hpCS, hpCW, hpCMap⟩
  have hMapC_zk : AtlasSame (projCotO O3 φ3) (projCotPhi φ3) (CPlus (k, z_k))
      (curvedConormalSky E H3 Γ 0 (r₁'' a₃₀ z₃₀.1).1 (r₂'' b₃₀ z₃₀.2).1
        ((r₁'' a₃₀ z₃₀.1).2, (r₂'' b₃₀ z₃₀.2).2)) :=
    hTrans hCotA (hCmp_can.2.2.2.2.2.1.1 (k, z_k) pC hzk_W hpCW
      (hTrans hRayCan.1.1.1 (hSymm hRayCan.1.1.1 hSameQ5) hpCS)) hpCMap
  obtain ⟨⟨jl, p_jl⟩, hSameQ', hp_W'⟩ := hCmp_can.2.2.2.2.1.2 _ ⟨_, _, _, rfl⟩
  have hSame_C_jl : AtlasSame (projCotO O3 φ3) (projCotPhi φ3) (CPlus (k, z_k)) (jl, p_jl) :=
    hTrans hCotA hMapC_zk hSameQ'
  have hjl_C : AtlasInChart (projCotO O3 φ3) (CPlus (k, z_k)) jl := hSame_C_jl.1
  have hp_eq : atlasCoord (projCotPhi φ3) (CPlus (k, z_k)) jl = p_jl := hSame_C_jl.2
  -- Show AtlasInChart (projCotO O3 φ3) (f₁ (i₁, y₀)) jl and (f₂ (i₂, w₀)) jl via hMult₁ / hMult₂!
  have hjl_f1 : AtlasInChart (projCotO O3 φ3) (f₁ (i₁, y₀)) jl := by
    obtain ⟨jl₁, hIn₁, _⟩ := hCmp₁.2.2.2.2.2.1.2 (i₁, y₀) hy₀_V1cot
    have hS1 := (hMult₁ i₁ y₀ k jl₁ hy₀_V1cot hk_1 (by rw [hzk_eq1]; exact hzk_W) hIn₁.self_of_nhds).1
    rw [hzk_eq1] at hS1
    exact (hCotA.2.2.2.2.2.2.1 _ _ jl _ hS1.1 (by rwa [hS1.2])).1
  have hjl_f2 : AtlasInChart (projCotO O3 φ3) (f₂ (i₂, w₀)) jl := by
    obtain ⟨jl₂, hIn₂, _⟩ := hCmp₂.2.2.2.2.2.1.2 (i₂, w₀) hw₀_V2cot
    have hS2 := (hMult₂ i₂ w₀ k jl₂ hw₀_V2cot hk_2 (by rw [hzk_eq2]; exact hzk_W) hIn₂.self_of_nhds).1
    rw [hzk_eq2] at hS2
    exact (hCotA.2.2.2.2.2.2.1 _ _ jl _ hS2.1 (by rwa [hS2.2])).1
  -- 5. Build A₁₂, A₁, A₂ via T_8_1_contact_dual_calibration_v1 Clause (4), and A_can via Card 2 Clause (5)
  obtain ⟨A₁₂, hy₀_A12, hP81_A12⟩ :=
    hCal.2.2.2 Λ ι₁ ι₂ hFin₁ hFin₂ _ _ h₁₂_sat hS₁ hS₂ hh₁₂_sat
      V₁_cal Tcal₁ V₂_cal Tcal₂ hCal₁ hCal₂ a b z₀ i₁ i₂ hi₁
      (by rwa [hy₀_eq]) (by rwa [hy₀_eq]) (by rwa [hy₀_eq])
      (by rw [hy₀_eq, hw₀_eq]; exact hw₀_V'12) (by rw [hy₀_eq, hw₀_eq]; exact hw₀_cal2)
  rw [hy₀_eq] at hy₀_A12
  have hA12_y0 : A₁₂.ray y₀ = w₀ := by
    rw [(hP81_A12.2.2.1 y₀ hy₀_A12).2.2.2.1, hw₀_eq]
  obtain ⟨A₂, hw₀_A2, hP81_A2⟩ :=
    hCal.2.2.2 Λ ι₂ (Bool × Bool) hFin₂ inferInstance _ S_can (ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h)
      hS₂ hRayCan hh₂_sat V₂_cal Tcal₂ V_can Tcal_can hCal₂ hCal_can a₂₀ b₂₀ z₂₀ i₂ k hi₂_Q2
      (by rwa [hw₀_Q2]) (by rwa [hw₀_Q2]) (by rwa [hw₀_Q2])
      (by rw [hw₀_Q2, hzk_eq2]; exact hzk_V'2) (by rw [hw₀_Q2, hzk_eq2]; exact hzk_can)
  rw [hw₀_Q2] at hw₀_A2
  have hA2_w0 : A₂.ray w₀ = z_k := by
    rw [(hP81_A2.2.2.1 w₀ hw₀_A2).2.2.2.1, hzk_eq2]
  obtain ⟨A₁, hy₀_A1, hP81_A1⟩ :=
    hCal.2.2.2 Λ ι₁ (Bool × Bool) hFin₁ inferInstance _ S_can (ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h)
      hS₁ hRayCan hh₁_sat V₁_cal Tcal₁ V_can Tcal_can hCal₁ hCal_can a b z₀ i₁ k hi₁
      (by rwa [hy₀_eq]) (by rwa [hy₀_eq]) (by rwa [hy₀_eq])
      (by rw [hy₀_eq, hzk_eq1]; exact hzk_V'1) (by rw [hy₀_eq, hzk_eq1]; exact hzk_can)
  rw [hy₀_eq] at hy₀_A1
  have hA1_y0 : A₁.ray y₀ = z_k := by
    rw [(hP81_A1.2.2.1 y₀ hy₀_A1).2.2.2.1, hzk_eq1]
  obtain ⟨A_can, hzk_Acan, hAcan_shift0, hLift_can⟩ :=
    hSwapComp.2.2.2.2 (Bool × Bool) (Bool × Fin 3)
      U5 O5 φ5 α5 c5 Q5 (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSky E H3 Γ) id W W' CPlus f'_can μ_can
      hRayCan.1.1.1 hRayCan.1.1.2.1 hCotA hCotC hCmp_can k z_k jl hzk_W hjl_C (by rw [hp_eq]; exact hp_W')
  -- 6. Composition coherence A₁₂.comp A₂ = A₁ on U₀ via T_8_1_prop81_contact_affine_comparison_v1 Clause (3)
  obtain ⟨U₀, hU₀open, hy₀_U₀, hU₀_sub12, hU₀_sub1, hEqRay₀, hEqUnit₀, hEqShift₀, hEqAff₀⟩ :=
    hP81.2.2.1.1 Λ ι₁ ι₂ (Bool × Bool) hFin₁ hFin₂ inferInstance _ _ S_can
      h₁₂_sat (ψ₂, V₂_h, V'₂_h, f₂_h, f'₂_h, B₂_h) (ψ₁, V₁_h, V'₁_h, f₁_h, f'₁_h, B₁_h)
      hS₁ hS₂ hRayCan hh₁₂_sat hh₂_sat hh₁_sat hBaseComm
      V₁_cal Tcal₁ V₂_cal Tcal₂ V_can Tcal_can hCal₁ hCal₂ hCal_can
      a b z₀ i₁ i₂ k A₁₂ A₂ A₁ hi₁ (by rwa [hy₀_eq]) (by rw [hy₀_eq, hA12_y0]; exact hw₀_A2)
      (by rwa [hy₀_eq]) hP81_A12 hP81_A2 hP81_A1
  rw [hy₀_eq] at hy₀_U₀
  -- 7. Restrict B₁ = A₁.comp A_can and B₂ = A₂.comp A_can to open subsets Ω₁, Ω₂ for exact IsCotangentChartLift
  let B₁ := A₁.comp A_can
  let B₂ := A₂.comp A_can
  let Ω₁ : Set P81RayChart :=
    B₁.ray.source ∩ {y | y ∈ V₁_cot i₁ ∧ AtlasInChart (projCotO O3 φ3) (f₁ (i₁, y)) jl}
  let Ω₂ : Set P81RayChart :=
    B₂.ray.source ∩ {w | w ∈ V₂_cot i₂ ∧ AtlasInChart (projCotO O3 φ3) (f₂ (i₂, w)) jl}
  have hΩ₁open : IsOpen Ω₁ := B₁.ray.open_source.inter (isOpen_iff_mem_nhds.mpr fun y hy => by
    have hHol := clc3_atlas_chart_coord_holo hCotA hCmp₁.2.2.2.2.2.1 hy.1 hy.2
    filter_upwards [(hCmp₁.2.2.2.1.1 i₁).1.mem_nhds hy.1, hHol.1] with y' hy' hJ'
    exact ⟨hy', hJ'⟩)
  have hΩ₂open : IsOpen Ω₂ := B₂.ray.open_source.inter (isOpen_iff_mem_nhds.mpr fun w hw => by
    have hHol := clc3_atlas_chart_coord_holo hCotA hCmp₂.2.2.2.2.2.1 hw.1 hw.2
    filter_upwards [(hCmp₂.2.2.2.1.1 i₂).1.mem_nhds hw.1, hHol.1] with w' hw' hJ'
    exact ⟨hw', hJ'⟩)
  let A₁_cot := clc3_p81_restrict B₁ Ω₁ hΩ₁open Set.inter_subset_left
  let A₂_cot := clc3_p81_restrict B₂ Ω₂ hΩ₂open Set.inter_subset_left
  have hB₁_CA := clc3_p81_comp_isContactAffine hP81_A1.1 hLift_can.1
  have hB₂_CA := clc3_p81_comp_isContactAffine hP81_A2.1 hLift_can.1
  have hLift₁ : IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
      V₁_cot f₁ μ₁ i₁ jl A₁_cot := by
    have hCA := clc3_p81_restrict_isContactAffine hΩ₁open Set.inter_subset_left hB₁_CA.1 hB₁_CA.2
    refine ⟨hCA.1, hCA.2, fun y hy => ?_⟩
    have hyA1 : y ∈ A₁.ray.source := hy.1.1
    have hyCan : A₁.ray y ∈ A_can.ray.source := hy.1.2
    have hPt1 := hP81_A1.2.2.1 y hyA1
    have hPtC := hLift_can.2.2 (A₁.ray y) hyCan
    have hRay1 : A₁.ray y = atlasCoord φ5 (f₁_h (i₁, y)) k := hPt1.2.2.2.1
    have hM := hMult₁ i₁ y k jl hy.2.1 hPt1.2.2.1 (by rw [← hRay1]; exact hPtC.1) hy.2.2
    have hCoordEq : atlasCoord (projCotPhi φ3) (f₁ (i₁, y)) jl =
        atlasCoord (projCotPhi φ3) (CPlus (k, A₁.ray y)) jl := by
      have hS := hM.1
      rw [← hRay1] at hS
      have hcoc := (hCotA.2.2.2.2.2.2.1 (f₁ (i₁, y)).1 (CPlus (k, A₁.ray y)).1 jl
        (f₁ (i₁, y)).2 hS.1 (by rw [hS.2]; exact hPtC.2.1)).2
      rw [hS.2] at hcoc
      exact hcoc.symm
    have hUnit1 : A₁.unit y = rayComparisonContactMult α₁ φ5 α5 f₁_h i₁ k y := by
      have hαNZ : α₁ i₁ y ≠ 0 := hS₁.1.1.2.1.2.2.1 i₁ y ((hCmp₁.2.2.2.1.1 i₁).2 hy.2.1)
      obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℂ, α₁ i₁ y v ≠ 0 := by
        by_contra hall; push Not at hall; exact hαNZ (ContinuousLinearMap.ext hall)
      have hEqEv : (A₁.ray : P81RayChart → P81RayChart) =ᶠ[𝓝 y]
          fun y' => atlasCoord φ5 (f₁_h (i₁, y')) k := by
        filter_upwards [A₁.ray.open_source.mem_nhds hyA1] with y' hy'
        exact (hP81_A1.2.2.1 y' hy').2.2.2.1
      have hDf : fderiv ℂ (A₁.ray : P81RayChart → P81RayChart) y =
          fderiv ℂ (fun y' => atlasCoord φ5 (f₁_h (i₁, y')) k) y := hEqEv.fderiv_eq
      have hP_A1 := hP81_A1.1.2.2.2.2.2 y hyA1 v
      rw [hRay1, hDf] at hP_A1
      have hP_r := (hCmp₁_r.2.2.2.2.2.2.2.2.2.1 i₁ y k hPt1.1 hPt1.2.2.1).2 v
      exact mul_right_cancel₀ hv (hP_A1.symm.trans hP_r)
    refine ⟨hy.2.1, hy.2.2, ?_, ?_⟩
    · change A_can.ray (A₁.ray y) = atlasCoord (projCotPhi φ3) (f₁ (i₁, y)) jl
      rw [hCoordEq, hPtC.2.2.1]
    · change A_can.unit (A₁.ray y) * A₁.unit y = μ₁ i₁ jl y
      rw [hPtC.2.2.2, hUnit1, hM.2, ← hRay1]
  have hLift₂ : IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
      V₂_cot f₂ μ₂ i₂ jl A₂_cot := by
    have hCA := clc3_p81_restrict_isContactAffine hΩ₂open Set.inter_subset_left hB₂_CA.1 hB₂_CA.2
    refine ⟨hCA.1, hCA.2, fun w hw => ?_⟩
    have hwA2 : w ∈ A₂.ray.source := hw.1.1
    have hwCan : A₂.ray w ∈ A_can.ray.source := hw.1.2
    have hPt2 := hP81_A2.2.2.1 w hwA2
    have hPtC := hLift_can.2.2 (A₂.ray w) hwCan
    have hRay2 : A₂.ray w = atlasCoord φ5 (f₂_h (i₂, w)) k := hPt2.2.2.2.1
    have hM := hMult₂ i₂ w k jl hw.2.1 hPt2.2.2.1 (by rw [← hRay2]; exact hPtC.1) hw.2.2
    have hCoordEq : atlasCoord (projCotPhi φ3) (f₂ (i₂, w)) jl =
        atlasCoord (projCotPhi φ3) (CPlus (k, A₂.ray w)) jl := by
      have hS := hM.1
      rw [← hRay2] at hS
      have hcoc := (hCotA.2.2.2.2.2.2.1 (f₂ (i₂, w)).1 (CPlus (k, A₂.ray w)).1 jl
        (f₂ (i₂, w)).2 hS.1 (by rw [hS.2]; exact hPtC.2.1)).2
      rw [hS.2] at hcoc
      exact hcoc.symm
    have hUnit2 : A₂.unit w = rayComparisonContactMult α₂ φ5 α5 f₂_h i₂ k w := by
      have hαNZ : α₂ i₂ w ≠ 0 := hS₂.1.1.2.1.2.2.1 i₂ w ((hCmp₂.2.2.2.1.1 i₂).2 hw.2.1)
      obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℂ, α₂ i₂ w v ≠ 0 := by
        by_contra hall; push Not at hall; exact hαNZ (ContinuousLinearMap.ext hall)
      have hEqEv : (A₂.ray : P81RayChart → P81RayChart) =ᶠ[𝓝 w]
          fun w' => atlasCoord φ5 (f₂_h (i₂, w')) k := by
        filter_upwards [A₂.ray.open_source.mem_nhds hwA2] with w' hw'
        exact (hP81_A2.2.2.1 w' hw').2.2.2.1
      have hDf : fderiv ℂ (A₂.ray : P81RayChart → P81RayChart) w =
          fderiv ℂ (fun w' => atlasCoord φ5 (f₂_h (i₂, w')) k) w := hEqEv.fderiv_eq
      have hP_A2 := hP81_A2.1.2.2.2.2.2 w hwA2 v
      rw [hRay2, hDf] at hP_A2
      have hP_r := (hCmp₂_r.2.2.2.2.2.2.2.2.2.1 i₂ w k hPt2.1 hPt2.2.2.1).2 v
      exact mul_right_cancel₀ hv (hP_A2.symm.trans hP_r)
    refine ⟨hw.2.1, hw.2.2, ?_, ?_⟩
    · change A_can.ray (A₂.ray w) = atlasCoord (projCotPhi φ3) (f₂ (i₂, w)) jl
      rw [hCoordEq, hPtC.2.2.1]
    · change A_can.unit (A₂.ray w) * A₂.unit w = μ₂ i₂ jl w
      rw [hPtC.2.2.2, hUnit2, hM.2, ← hRay2]
  -- 8. Common open neighborhood U of y₀ and pointwise associativity of P81SourceComparison.comp!
  let U : Set P81RayChart := U₀ ∩ Ω₁ ∩ (A₁₂.comp A₂_cot).ray.source
  have hUopen : IsOpen U := (hU₀open.inter hΩ₁open).inter (A₁₂.comp A₂_cot).ray.open_source
  have hy₀_Ω₁ : y₀ ∈ Ω₁ := ⟨⟨hy₀_A1, by change A₁.ray y₀ ∈ A_can.ray.source; rw [hA1_y0]; exact hzk_Acan⟩, hy₀_V1cot, hjl_f1⟩
  have hw₀_Ω₂ : w₀ ∈ Ω₂ := ⟨⟨hw₀_A2, by change A₂.ray w₀ ∈ A_can.ray.source; rw [hA2_w0]; exact hzk_Acan⟩, hw₀_V2cot, hjl_f2⟩
  have hy₀_U : y₀ ∈ U := ⟨⟨hy₀_U₀, hy₀_Ω₁⟩, hy₀_A12, by change A₁₂.ray y₀ ∈ Ω₂; rw [hA12_y0]; exact hw₀_Ω₂⟩
  have hEqRay : Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U := by
    intro y hy
    change A_can.ray (A₂.ray (A₁₂.ray y)) = A_can.ray (A₁.ray y)
    have h := hEqRay₀ hy.1.1
    change A₂.ray (A₁₂.ray y) = A₁.ray y at h
    rw [h]
  have hEqUnit : Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U := by
    intro y hy
    change (A_can.unit (A₂.ray (A₁₂.ray y)) * A₂.unit (A₁₂.ray y)) * A₁₂.unit y =
      A_can.unit (A₁.ray y) * A₁.unit y
    have hR : A₂.ray (A₁₂.ray y) = A₁.ray y := hEqRay₀ hy.1.1
    have hU' : A₂.unit (A₁₂.ray y) * A₁₂.unit y = A₁.unit y := hEqUnit₀ hy.1.1
    rw [hR, mul_assoc, hU']
  have hEqShift : Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U := by
    intro y hy
    change (A_can.unit (A₂.ray (A₁₂.ray y)) * A₂.unit (A₁₂.ray y))⁻¹ * A₁₂.shift y +
      ((A_can.unit (A₂.ray (A₁₂.ray y)))⁻¹ * A₂.shift (A₁₂.ray y) + A_can.shift (A₂.ray (A₁₂.ray y))) =
      (A_can.unit (A₁.ray y))⁻¹ * A₁.shift y + A_can.shift (A₁.ray y)
    have hR : A₂.ray (A₁₂.ray y) = A₁.ray y := hEqRay₀ hy.1.1
    have hS' : (A₂.unit (A₁₂.ray y))⁻¹ * A₁₂.shift y + A₂.shift (A₁₂.ray y) = A₁.shift y :=
      hEqShift₀ hy.1.1
    rw [hR, mul_inv, ← hS']
    ring
  have hEqAff : Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) := by
    intro p hp
    simp only [P81SourceComparison.affine, hEqRay hp.1, hEqUnit hp.1, hEqShift hp.1]
  exact ⟨{
    i₁ := i₁, i₂ := i₂, k := k, jl := jl,
    A₁₂ := A₁₂, A₁ := A₁, A₂ := A₂, A_can := A_can, A₁_cot := A₁_cot, A₂_cot := A₂_cot, U := U,
    hi₁ := hi₁, hUopen := hUopen, hy₀_U := by rwa [hy₀_eq],
    hU12 := fun y hy => hy.2.1,
    hU1 := fun y hy => hy.1.2.1.1,
    hU12_2 := fun y hy => ⟨hy.2.1, hy.2.2.1.1⟩,
    hU1_can := fun y hy => hy.1.2.1,
    hU1_cot := fun y hy => hy.1.2,
    hUcomp := fun y hy => hy.2,
    hP81_12 := hP81_A12, hP81_1 := hP81_A1, hP81_2 := hP81_A2,
    hLift_can := hLift_can, hAcan_shift0 := hAcan_shift0, hLift₁ := hLift₁, hLift₂ := hLift₂,
    hEqRay0 := fun y hy => hEqRay₀ hy.1.1,
    hEqUnit0 := fun y hy => hEqUnit₀ hy.1.1,
    hEqShift0 := fun y hy => hEqShift₀ hy.1.1,
    hEqAff0 := fun p hp => hEqAff₀ ⟨hp.1.1.1, hp.2⟩,
    hEqFac1R := fun _ _ => rfl, hEqFac1U := fun _ _ => rfl,
    hEqFac1S := fun _ _ => rfl, hEqFac1A := fun _ _ => rfl,
    hSubFac2 := Set.inter_subset_left,
    hEqFac2R := fun _ _ => rfl, hEqFac2U := fun _ _ => rfl,
    hEqFac2S := fun _ _ => rfl, hEqFac2A := fun _ _ => rfl,
    hEqRay := hEqRay, hEqUnit := hEqUnit, hEqShift := hEqShift, hEqAff := hEqAff,
    hII := fun y hy => by
      have hPt12 := hP81_A12.2.2.1 y hy.2.1
      exact ⟨hS₁.1.2.2.2.2.2.1 i₁ y ((hh₁₂_sat.2.2.2.1.1 i₁).2 hPt12.1),
        hS₂.1.2.2.2.2.2.1 i₂ (A₁₂.ray y) ((hh₁₂_sat.2.2.2.2.1.1 i₂).2 hPt12.2.2.2.2.1)⟩ }⟩

private lemma clc3_commutation_positive {ι₁ ι₂ : Type}
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hIsoUniq : T_4_1_marked_isometry_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRecog : T_4_3_ray_recognition)
    (hCompKod : T_4_3_ray_comparison_kodaira)
    (hOrdPos : T_7_2_alpha_quotient_ordinary)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (hFin₁ : Fintype ι₁) (hFin₂ : Fintype ι₂)
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (g₁ g₂ : MetricField) (hRec₁ : RayRecoversT S₁ g₁) (hRec₂ : RayRecoversT S₂ g₂)
    (hPeq : germPlusRecord Λ g₁ = germPlusRecord Λ g₂)
    (hMeq : germMinusRecord Λ g₁ = germMinusRecord Λ g₂)
    (hPos₁ : IsPurePositiveChiralRecord Λ g₁) :
    ∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (S_can : RayTuple (Bool × Bool))
      (V_can : (Bool × Bool) → Set (Fin 5 → ℂ))
      (Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
      (W_can : (Bool × Bool) → Set (Fin 5 → ℂ))
      (W'_can : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f'_can : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ))
      (μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (ψ₁ ψ₂ : MPt → MPt)
      (V₁_cot : ι₁ → Set (Fin 5 → ℂ)) (V₁'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f₁' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ))
      (μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (V₂_cot : ι₂ → Set (Fin 5 → ℂ)) (V₂'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f₂' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₂ × (Fin 5 → ℂ))
      (μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (h₁₂ : RayHom ι₁ ι₂)
      (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
      markScalarCurvature h / 4 = Λ ∧
      IsRayObjectT Λ S_can ∧ RayRecoversT S_can h ∧ IsCanonicalRayOf Λ h S_can ∧
      IsContactDualTranslation S_can V_can Tcal_can ∧
      IsRayComparisonT S₁ S_can h₁ ∧ h₁.1 = ψ₁ ∧
      IsRayComparisonT S₂ S_can h₂ ∧ h₂.1 = ψ₂ ∧
      IsFixedMarkIsometryVia ψ₁ g₁ h ∧ IsFixedMarkIsometryVia ψ₂ g₂ h ∧
      IsRayComparisonT S₁ S₂ h₁₂ ∧
      IsFixedMarkIsometryVia (RayHom.base h₁₂) g₁ g₂ ∧
      (fun x => ψ₂ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] ψ₁ ∧
      IsContactDualTranslation S₁ V₁_cal Tcal₁ ∧
      IsContactDualTranslation S₂ V₂_cal Tcal₂ ∧
      match S₁, S₂, S_can with
      | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, H₁, I₁, _, _),
        (U₂, O₂, φ₂, α₂, c₂, Q₂, _, H₂, I₂, _, _),
        (U_can, O_can, φ_can, α_can, c_can, Q_can, _, _, _, _, _) =>
        IsContactSkyComparison
          U_can O_can φ_can α_can c_can Q_can
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          (curvedConormalSky E H3 Γ) id W_can W'_can C_can f'_can μ_can ∧
        IsContactSkyComparison
          U₁ O₁ φ₁ α₁ c₁ Q₁
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          (curvedConormalSky E H3 Γ) ψ₁ V₁_cot V₁'_cot f₁ f₁' μ₁ ∧
        IsContactSkyComparison
          U₂ O₂ φ₂ α₂ c₂ Q₂
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          (curvedConormalSky E H3 Γ) ψ₂ V₂_cot V₂'_cot f₂ f₂' μ₂ ∧
        ∀ (a b : Bool) (z₀ : ℂ × ℂ),
          ∃ (i₁ : ι₁) (i₂ : ι₂) (k : Bool × Bool) (jl : Bool × Fin 3)
            (A₁₂ A₁ A₂ A_can A₁_cot A₂_cot : P81SourceComparison) (U : Set P81RayChart),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ ∧
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
            IsOpen U ∧ y₀ ∈ U ∧
            U ⊆ A₁₂.ray.source ∧ U ⊆ A₁.ray.source ∧ U ⊆ (A₁₂.comp A₂).ray.source ∧
            U ⊆ (A₁.comp A_can).ray.source ∧ U ⊆ A₁_cot.ray.source ∧
            U ⊆ (A₁₂.comp A₂_cot).ray.source ∧
            IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂ ∧
            IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁ ∧
            IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂ ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
              W_can C_can μ_can k jl A_can ∧
            (∀ z ∈ A_can.ray.source, A_can.shift z = 0) ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
              V₁_cot f₁ μ₁ i₁ jl A₁_cot ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
              V₂_cot f₂ μ₂ i₂ jl A₂_cot ∧
            Set.EqOn (A₁₂.comp A₂).ray A₁.ray U ∧
            Set.EqOn (A₁₂.comp A₂).unit A₁.unit U ∧
            Set.EqOn (A₁₂.comp A₂).shift A₁.shift U ∧
            Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ) ∧
            Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U ∧
            Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U ∧
            Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U ∧
            Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
            A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source ∧
            Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ) ∧
            Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U ∧
            Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U ∧
            Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U ∧
            Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
            ∀ y ∈ U,
              bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
              bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3 := by
  have hg₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι₁ hFin₁ S₁ hS₁ g₁ hRec₁).1
  have hg₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ ι₂ hFin₂ S₂ hS₂ g₂ hRec₂).1
  obtain ⟨h, ρ, _, _, E, _, _, _, _, _, _, _, _, _, _, _, _,
    hhGerm, hhNorm, hhE, hgh₁, _, hSD, _, _, _, _, _, _⟩ := hOrdPos Λ g₁ hg₁ hPos₁
  have hRec_g1h := hRecInv Λ g₁ h hg₁ hhGerm hgh₁
  have hgh₂ : FixedMarkIsometric g₂ h :=
    hIsoUniq Λ g₂ h hg₂ hhGerm (hPeq.symm.trans hRec_g1h.1) (hMeq.symm.trans hRec_g1h.2)
  obtain ⟨_, _, _, _, h₁₂_raw, V₁_cal, Tcal₁, V₂_cal, Tcal₂, _, _, _, _, hh₁₂_raw, _,
    hCal₁, hCal₂, hSatCal₁, hSatCal₂, _⟩ :=
    hP81.1 Λ ι₁ ι₂ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq
  obtain ⟨w⟩ :=
    clc3_commutation_core hCurved hSwapComp hRecInv hSkyKod hRecog hCompKod hCal hP81 hSymm hTrans
      Λ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ h ρ E hRec₁ hRec₂ hhGerm hhNorm hhE hSD hgh₁ hgh₂
      h₁₂_raw hh₁₂_raw V₁_cal Tcal₁ V₂_cal Tcal₂ hCal₁ hCal₂ hSatCal₁ hSatCal₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases w with ⟨⟨R₀, r, U3, O3, φ3, Ψ, H3, Γ, ℓ, lam, aK, τ, β, κ⟩,
    ⟨S_can, V_can, Tcal_can, h₁, h₂, W_can, W'_can, C_can, f'_can, μ_can⟩,
    ⟨ψ₁, ψ₂, V₁_cot, V₁'_cot, f₁, f₁', μ₁, V₂_cot, V₂'_cot, f₂, f₂', μ₂, h₁₂⟩,
    hQuot, hβ0, hOrd, hScale, hScal_h, hRayCan, hRecCan, hCan, hCal_can,
    hh₁, hh₁_base, hh₂, hh₂_base, hIso₁, hIso₂, hh₁₂, hIso₁₂, hBaseComm,
    hCmp_can, hCmp₁, hCmp₂, hPt⟩
  rcases S_can with ⟨U_can, O_can, φ_can, α_can, c_can, Q_can, G_can, H_can, I_can, Y_can, T_can⟩
  refine clc3_ex11 h R₀ r E U3 O3 φ3 Ψ H3 Γ ℓ ?_
  refine clc3_ex11 lam aK τ β κ (U_can, O_can, φ_can, α_can, c_can, Q_can, G_can, H_can, I_can, Y_can, T_can)
    V_can Tcal_can h₁ h₂ W_can ?_
  refine clc3_ex11 W'_can C_can f'_can μ_can ψ₁ ψ₂ V₁_cot V₁'_cot f₁ f₁' μ₁ ?_
  refine clc3_ex10 V₂_cot V₂'_cot f₂ f₂' μ₂ h₁₂ V₁_cal Tcal₁ V₂_cal Tcal₂ ?_
  refine clc3_and10 hQuot hβ0 hOrd hScale hScal_h hRayCan hRecCan hCan hCal_can hh₁ ?_
  refine clc3_and10 hh₁_base hh₂ hh₂_base hIso₁ hIso₂ hh₁₂ hIso₁₂ hBaseComm hCal₁ hCal₂ ?_
  refine ⟨hCmp_can, hCmp₁, hCmp₂, fun a b z₀ => ?_⟩
  obtain ⟨p⟩ := hPt a b z₀
  exact p.pack

private lemma clc3_commutation_negative {ι₁ ι₂ : Type}
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hIsoUniq : T_4_1_marked_isometry_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRecog : T_4_3_ray_recognition)
    (hCompKod : T_4_3_ray_comparison_kodaira)
    (hOrdSwap : T_7_2_alpha_quotient_ordinary_swapped)
    (hSwapTr : T_7_2_swap_transport)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (hFin₁ : Fintype ι₁) (hFin₂ : Fintype ι₂)
    (S₁ : RayTuple ι₁) (S₂ : RayTuple ι₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (g₁ g₂ : MetricField) (hRec₁ : RayRecoversT S₁ g₁) (hRec₂ : RayRecoversT S₂ g₂)
    (hPeq : germPlusRecord Λ g₁ = germPlusRecord Λ g₂)
    (hMeq : germMinusRecord Λ g₁ = germMinusRecord Λ g₂)
    (hNeg₁ : IsPureNegativeChiralRecord Λ g₁) :
    ∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
      (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (S_can_sw : RayTuple (Bool × Bool))
      (V_can : (Bool × Bool) → Set (Fin 5 → ℂ))
      (Tcal_can : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (h₁ : RayHom ι₁ (Bool × Bool)) (h₂ : RayHom ι₂ (Bool × Bool))
      (W_can : (Bool × Bool) → Set (Fin 5 → ℂ))
      (W'_can : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (C_can : (Bool × Bool) × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f'_can : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ))
      (μ_can : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (ψ₁ ψ₂ : MPt → MPt)
      (V₁_cot : ι₁ → Set (Fin 5 → ℂ)) (V₁'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f₁ : ι₁ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f₁' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₁ × (Fin 5 → ℂ))
      (μ₁ : ι₁ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (V₂_cot : ι₂ → Set (Fin 5 → ℂ)) (V₂'_cot : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f₂ : ι₂ × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
      (f₂' : (Bool × Fin 3) × (Fin 5 → ℂ) → ι₂ × (Fin 5 → ℂ))
      (μ₂ : ι₂ → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ)
      (h₁₂ : RayHom ι₁ ι₂)
      (V₁_cal : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (V₂_cal : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      let h_sw := spinSwapMetric h
      let E_sw := spinSwapFrame E
      let Q'Minus := curvedConormalSkySwapped E_sw H3 Γ
      let S_can := spinSwapRayTuple S_can_sw
      IsShortLeafQuotient h_sw E_sw R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ h_sw ∧
      markScalarCurvature h_sw / 4 = Λ ∧
      IsRayObjectT Λ S_can_sw ∧ RayRecoversT S_can_sw h_sw ∧ IsCanonicalRayOf Λ h_sw S_can_sw ∧
      IsRayObjectT Λ S_can ∧ RayRecoversT S_can h ∧
      IsContactDualTranslation S_can V_can Tcal_can ∧
      IsRayComparisonT S₁ S_can h₁ ∧ h₁.1 = ψ₁ ∧
      IsRayComparisonT S₂ S_can h₂ ∧ h₂.1 = ψ₂ ∧
      IsFixedMarkIsometryVia ψ₁ g₁ h ∧ IsFixedMarkIsometryVia ψ₂ g₂ h ∧
      IsRayComparisonT S₁ S₂ h₁₂ ∧
      IsFixedMarkIsometryVia (RayHom.base h₁₂) g₁ g₂ ∧
      (fun x => ψ₂ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] ψ₁ ∧
      IsContactDualTranslation S₁ V₁_cal Tcal₁ ∧
      IsContactDualTranslation S₂ V₂_cal Tcal₂ ∧
      match S₁, S₂, S_can with
      | (U₁, O₁, φ₁, α₁, c₁, Q₁, _, H₁, I₁, _, _),
        (U₂, O₂, φ₂, α₂, c₂, Q₂, _, H₂, I₂, _, _),
        (U_can, O_can, φ_can, α_can, c_can, Q_can, _, _, _, _, _) =>
        IsContactSkyComparison
          U_can O_can φ_can α_can c_can Q_can
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          Q'Minus id W_can W'_can C_can f'_can μ_can ∧
        IsContactSkyComparison
          U₁ O₁ φ₁ α₁ c₁ Q₁
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          Q'Minus ψ₁ V₁_cot V₁'_cot f₁ f₁' μ₁ ∧
        IsContactSkyComparison
          U₂ O₂ φ₂ α₂ c₂ Q₂
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
          Q'Minus ψ₂ V₂_cot V₂'_cot f₂ f₂' μ₂ ∧
        ∀ (a b : Bool) (z₀ : ℂ × ℂ),
          ∃ (i₁ : ι₁) (i₂ : ι₂) (k : Bool × Bool) (jl : Bool × Fin 3)
            (A₁₂ A₁ A₂ A_can A₁_cot A₂_cot : P81SourceComparison) (U : Set P81RayChart),
            AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ ∧
            let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
            IsOpen U ∧ y₀ ∈ U ∧
            U ⊆ A₁₂.ray.source ∧ U ⊆ A₁.ray.source ∧ U ⊆ (A₁₂.comp A₂).ray.source ∧
            U ⊆ (A₁.comp A_can).ray.source ∧ U ⊆ A₁_cot.ray.source ∧
            U ⊆ (A₁₂.comp A₂_cot).ray.source ∧
            IsProp81ChartComparison S₁ S₂ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ i₁ i₂ A₁₂ ∧
            IsProp81ChartComparison S₁ S_can V₁_cal Tcal₁ V_can Tcal_can h₁ i₁ k A₁ ∧
            IsProp81ChartComparison S₂ S_can V₂_cal Tcal₂ V_can Tcal_can h₂ i₂ k A₂ ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α_can projCotAlpha
              W_can C_can μ_can k jl A_can ∧
            (∀ z ∈ A_can.ray.source, A_can.shift z = 0) ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₁ projCotAlpha
              V₁_cot f₁ μ₁ i₁ jl A₁_cot ∧
            IsCotangentChartLift (projCotO O3 φ3) (projCotPhi φ3) α₂ projCotAlpha
              V₂_cot f₂ μ₂ i₂ jl A₂_cot ∧
            Set.EqOn (A₁₂.comp A₂).ray A₁.ray U ∧
            Set.EqOn (A₁₂.comp A₂).unit A₁.unit U ∧
            Set.EqOn (A₁₂.comp A₂).shift A₁.shift U ∧
            Set.EqOn (A₁₂.comp A₂).affine A₁.affine (U ×ˢ Set.univ) ∧
            Set.EqOn (A₁.comp A_can).ray A₁_cot.ray U ∧
            Set.EqOn (A₁.comp A_can).unit A₁_cot.unit U ∧
            Set.EqOn (A₁.comp A_can).shift A₁_cot.shift U ∧
            Set.EqOn (A₁.comp A_can).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
            A₂_cot.ray.source ⊆ (A₂.comp A_can).ray.source ∧
            Set.EqOn (A₂.comp A_can).ray A₂_cot.ray A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).unit A₂_cot.unit A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).shift A₂_cot.shift A₂_cot.ray.source ∧
            Set.EqOn (A₂.comp A_can).affine A₂_cot.affine (A₂_cot.ray.source ×ˢ Set.univ) ∧
            Set.EqOn (A₁₂.comp A₂_cot).ray A₁_cot.ray U ∧
            Set.EqOn (A₁₂.comp A₂_cot).unit A₁_cot.unit U ∧
            Set.EqOn (A₁₂.comp A₂_cot).shift A₁_cot.shift U ∧
            Set.EqOn (A₁₂.comp A₂_cot).affine A₁_cot.affine (U ×ˢ Set.univ) ∧
            ∀ y ∈ U,
              bundleForm (H₁ i₁ y) (I₁ i₁ y) (I₁ i₁ y) = -Λ / 3 ∧
              bundleForm (H₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) (I₂ i₂ (A₁₂.ray y)) = -Λ / 3 := by
  have hg₁ : IsMarkedEinsteinGerm Λ g₁ := (hP81.2.2.2.2.1 Λ ι₁ hFin₁ S₁ hS₁ g₁ hRec₁).1
  have hg₂ : IsMarkedEinsteinGerm Λ g₂ := (hP81.2.2.2.2.1 Λ ι₂ hFin₂ S₂ hS₂ g₂ hRec₂).1
  obtain ⟨h, ρ, _, _, E, _, _, _, _, _, _, _, _, _, _, _, _,
    hhGerm, hhNorm, hhE, hgh₁, _, hASD, _, _, _, _, _, _⟩ := hOrdSwap Λ g₁ hg₁ hNeg₁
  have hRec_g1h := hRecInv Λ g₁ h hg₁ hhGerm hgh₁
  have hgh₂ : FixedMarkIsometric g₂ h :=
    hIsoUniq Λ g₂ h hg₂ hhGerm (hPeq.symm.trans hRec_g1h.1) (hMeq.symm.trans hRec_g1h.2)
  let h_sw := spinSwapMetric h
  let E_sw := spinSwapFrame E
  have hhGerm_sw : IsMarkedEinsteinGerm Λ h_sw := hSwapTr.1 Λ h hhGerm
  have hhNorm_sw : IsMarkedNormalEinsteinOn Λ h_sw ρ := hSwapTr.2.1 Λ h ρ hhNorm
  have hhE_sw : IsRadialFrameOn h_sw ρ E_sw := hSwapTr.2.2.1 h ρ E hhE
  have hSD_sw : IsSelfDualWeylOn Λ h_sw ρ E_sw := by
    intro x hx A B C D
    rw [hSwapTr.2.2.2.2.1 Λ h E x A B C D]
    have hx' : spinSwapPoint x ∈ ball (0 : Point) ρ := by
      rw [mem_ball_zero_iff, clc3_spinSwapPoint_norm]; exact mem_ball_zero_iff.mp hx
    exact hASD (spinSwapPoint x) hx' A B C D
  have hgh₁_sw : FixedMarkIsometric (spinSwapMetric g₁) h_sw := hSwapTr.2.2.2.1 g₁ h hgh₁
  have hgh₂_sw : FixedMarkIsometric (spinSwapMetric g₂) h_sw := hSwapTr.2.2.2.1 g₂ h hgh₂
  obtain ⟨_, _, _, _, h₁₂_raw, V₁_cal, Tcal₁, V₂_cal, Tcal₂, _, _, _, _, hh₁₂_raw, _,
    hCal₁, hCal₂, hSatCal₁, hSatCal₂, _⟩ :=
    hP81.1 Λ ι₁ ι₂ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq
  have hS₁_sw : IsRayObjectT Λ (spinSwapRayTuple S₁) := hSwapComp.1.2.2.2.1 Λ ι₁ S₁ hS₁
  have hS₂_sw : IsRayObjectT Λ (spinSwapRayTuple S₂) := hSwapComp.1.2.2.2.1 Λ ι₂ S₂ hS₂
  have hRec₁_sw : RayRecoversT (spinSwapRayTuple S₁) (spinSwapMetric g₁) :=
    hSwapComp.1.2.2.2.2.1 ι₁ S₁ g₁ hRec₁
  have hRec₂_sw : RayRecoversT (spinSwapRayTuple S₂) (spinSwapMetric g₂) :=
    hSwapComp.1.2.2.2.2.1 ι₂ S₂ g₂ hRec₂
  have hh₁₂_sw : IsRayComparisonT (spinSwapRayTuple S₁) (spinSwapRayTuple S₂) (spinSwapRayHom h₁₂_raw) :=
    hSwapComp.1.2.2.2.2.2.1 ι₁ ι₂ S₁ S₂ h₁₂_raw hh₁₂_raw
  have hCal₁_sw : IsContactDualTranslation (spinSwapRayTuple S₁) V₁_cal Tcal₁ :=
    hSwapComp.1.2.2.2.2.2.2.1 ι₁ S₁ V₁_cal Tcal₁ hCal₁
  have hCal₂_sw : IsContactDualTranslation (spinSwapRayTuple S₂) V₂_cal Tcal₂ :=
    hSwapComp.1.2.2.2.2.2.2.1 ι₂ S₂ V₂_cal Tcal₂ hCal₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  have hSatCal₁_sw : ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι₁),
      AtlasInChart O₁ (Q₁ (spinSwapPoint 0) b a (z₀.2, z₀.1)) i →
      atlasCoord φ₁ (Q₁ (spinSwapPoint 0) b a (z₀.2, z₀.1)) i ∈ V₁_cal i :=
    fun a b z₀ i hi => hSatCal₁ b a (z₀.2, z₀.1) i hi
  have hSatCal₂_sw : ∀ (a b : Bool) (z₀ : ℂ × ℂ) (j : ι₂),
      AtlasInChart O₂ (Q₂ (spinSwapPoint 0) b a (z₀.2, z₀.1)) j →
      atlasCoord φ₂ (Q₂ (spinSwapPoint 0) b a (z₀.2, z₀.1)) j ∈ V₂_cal j :=
    fun a b z₀ j hj => hSatCal₂ b a (z₀.2, z₀.1) j hj
  obtain ⟨w⟩ :=
    clc3_commutation_core hCurved hSwapComp hRecInv hSkyKod hRecog hCompKod hCal hP81 hSymm hTrans
      Λ hFin₁ hFin₂ _ _ hS₁_sw hS₂_sw (spinSwapMetric g₁) (spinSwapMetric g₂) h_sw ρ E_sw
      hRec₁_sw hRec₂_sw hhGerm_sw hhNorm_sw hhE_sw hSD_sw hgh₁_sw hgh₂_sw
      (spinSwapRayHom h₁₂_raw) hh₁₂_sw V₁_cal Tcal₁ V₂_cal Tcal₂ hCal₁_sw hCal₂_sw
      hSatCal₁_sw hSatCal₂_sw
  rcases w with ⟨⟨R₀, r, U3, O3, φ3, Ψ, H3, Γ, ℓ_swap, lam, aK, τ, β, κ⟩,
    ⟨S_can_sw, V_can, Tcal_can, h₁_sw, h₂_sw, W_can, W'_can, C_can, f'_can, μ_can⟩,
    ⟨ψ₁_sw, ψ₂_sw, V₁_cot, V₁'_cot, f₁, f₁', μ₁, V₂_cot, V₂'_cot, f₂, f₂', μ₂, h₁₂_sw⟩,
    hQuot, hβ0, hOrd, hScale, hScal_sw, hRayCan_sw, hRecCan_sw, hCan_sw, hCal_can_sw,
    hh₁_sw, hh₁_sw_base, hh₂_sw, hh₂_sw_base, hIso₁_sw, hIso₂_sw, hh₁₂_sw_sat, hIso₁₂_sw, hBaseComm_sw,
    hCmp_can_sw, hCmp₁_sw, hCmp₂_sw, hPtComm_sw⟩
  rcases S_can_sw with ⟨U_sw, O_sw, φ_sw, α_sw, c_sw, Q_sw, G_sw, H_sw, I_sw, Y_sw, T_sw⟩
  let S_can_sw_t : RayTuple (Bool × Bool) :=
    (U_sw, O_sw, φ_sw, α_sw, c_sw, Q_sw, G_sw, H_sw, I_sw, Y_sw, T_sw)
  let S_can := spinSwapRayTuple S_can_sw_t
  let ψ₁ : MPt → MPt := fun x => spinSwapPoint (ψ₁_sw (spinSwapPoint x))
  let ψ₂ : MPt → MPt := fun x => spinSwapPoint (ψ₂_sw (spinSwapPoint x))
  let h₁₂ := spinSwapRayHom h₁₂_sw
  let h₁ := spinSwapRayHom h₁_sw
  let h₂ := spinSwapRayHom h₂_sw
  have hRayCan : IsRayObjectT Λ S_can := hSwapComp.1.2.2.2.1 Λ _ S_can_sw_t hRayCan_sw
  have hRecCan : RayRecoversT S_can h := by
    simpa only [h_sw, clc3_spinSwapMetric_inv] using hSwapComp.1.2.2.2.2.1 _ S_can_sw_t h_sw hRecCan_sw
  have hCal_can : IsContactDualTranslation S_can V_can Tcal_can :=
    hSwapComp.1.2.2.2.2.2.2.1 _ S_can_sw_t V_can Tcal_can hCal_can_sw
  have hh₁ : IsRayComparisonT
      (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁) S_can h₁ := by
    have h1 := hSwapComp.1.2.2.2.2.2.1 ι₁ (Bool × Bool) _ _ h₁_sw hh₁_sw
    simpa only [hSwapComp.1.1] using h1
  have hh₁_base : h₁.1 = ψ₁ := by
    change (fun x => spinSwapPoint (h₁_sw.1 (spinSwapPoint x))) =
      fun x => spinSwapPoint (ψ₁_sw (spinSwapPoint x))
    rw [hh₁_sw_base]
  have hh₂ : IsRayComparisonT
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) S_can h₂ := by
    have h1 := hSwapComp.1.2.2.2.2.2.1 ι₂ (Bool × Bool) _ _ h₂_sw hh₂_sw
    simpa only [hSwapComp.1.1] using h1
  have hh₂_base : h₂.1 = ψ₂ := by
    change (fun x => spinSwapPoint (h₂_sw.1 (spinSwapPoint x))) =
      fun x => spinSwapPoint (ψ₂_sw (spinSwapPoint x))
    rw [hh₂_sw_base]
  have hIso₁ : IsFixedMarkIsometryVia ψ₁ g₁ h := by
    simpa only [h_sw, clc3_spinSwapMetric_inv] using hSwapComp.1.2.2.1 ψ₁_sw (spinSwapMetric g₁) h_sw hIso₁_sw
  have hIso₂ : IsFixedMarkIsometryVia ψ₂ g₂ h := by
    simpa only [h_sw, clc3_spinSwapMetric_inv] using hSwapComp.1.2.2.1 ψ₂_sw (spinSwapMetric g₂) h_sw hIso₂_sw
  have hIso₁₂ : IsFixedMarkIsometryVia (RayHom.base h₁₂) g₁ g₂ := by
    simpa only [h₁₂, spinSwapRayHom, RayHom.base, clc3_spinSwapMetric_inv] using
      hSwapComp.1.2.2.1 (RayHom.base h₁₂_sw) (spinSwapMetric g₁) (spinSwapMetric g₂) hIso₁₂_sw
  have hh₁₂ : IsRayComparisonT
      (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) h₁₂ := by
    have h1 := hSwapComp.1.2.2.2.2.2.1 ι₁ ι₂ _ _ h₁₂_sw hh₁₂_sw_sat
    simpa only [hSwapComp.1.1] using h1
  have hBaseComm : (fun x => ψ₂ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] ψ₁ := by
    filter_upwards [clc3_spinSwapPoint_tendsto0.eventually hBaseComm_sw] with x hx
    change spinSwapPoint (ψ₂_sw (spinSwapPoint (spinSwapPoint (RayHom.base h₁₂_sw (spinSwapPoint x))))) =
      spinSwapPoint (ψ₁_sw (spinSwapPoint x))
    rw [clc3_spinSwapPoint_inv, hx]
  have hCmp_can : IsContactSkyComparison
      U_sw O_sw φ_sw α_sw c_sw (fun x a b z => Q_sw (spinSwapPoint x) b a (z.2, z.1))
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
      (curvedConormalSkySwapped E_sw H3 Γ) id W_can W'_can C_can f'_can μ_can := by
    have hQ_inv : (fun x a b z =>
        (fun x' a' b' z' => Q_sw (spinSwapPoint x') b' a' (z'.2, z'.1)) (spinSwapPoint x) b a (z.2, z.1)) =
        Q_sw := by
      funext x a b z; simp only [clc3_spinSwapPoint_inv, Prod.mk.eta]
    have hId_inv : (fun x => spinSwapPoint (id (spinSwapPoint x))) = id := by
      funext x; exact clc3_spinSwapPoint_inv x
    have h1 := hSwapComp.2.2.2.1 (Bool × Bool) U_sw O_sw φ_sw α_sw c_sw
      (fun x a b z => Q_sw (spinSwapPoint x) b a (z.2, z.1))
      U3 O3 φ3 E_sw H3 Γ id W_can W'_can C_can f'_can μ_can (by rwa [hQ_inv])
    rwa [hId_inv] at h1
  have hCmp₁ := hSwapComp.2.2.2.1 ι₁ U₁ O₁ φ₁ α₁ c₁ Q₁ U3 O3 φ3 E_sw H3 Γ ψ₁_sw V₁_cot V₁'_cot f₁ f₁' μ₁ hCmp₁_sw
  have hCmp₂ := hSwapComp.2.2.2.1 ι₂ U₂ O₂ φ₂ α₂ c₂ Q₂ U3 O3 φ3 E_sw H3 Γ ψ₂_sw V₂_cot V₂'_cot f₂ f₂' μ₂ hCmp₂_sw
  refine clc3_ex11 h R₀ r E U3 O3 φ3 Ψ H3 Γ ℓ_swap ?_
  refine clc3_ex11 lam aK τ β κ S_can_sw_t V_can Tcal_can h₁ h₂ W_can ?_
  refine clc3_ex11 W'_can C_can f'_can μ_can ψ₁ ψ₂ V₁_cot V₁'_cot f₁ f₁' μ₁ ?_
  refine clc3_ex10 V₂_cot V₂'_cot f₂ f₂' μ₂ h₁₂ V₁_cal Tcal₁ V₂_cal Tcal₂ ?_
  refine clc3_and10 hQuot hβ0 hOrd hScale hScal_sw hRayCan_sw hRecCan_sw hCan_sw hRayCan hRecCan ?_
  refine clc3_and10 hCal_can hh₁ hh₁_base hh₂ hh₂_base hIso₁ hIso₂ hh₁₂ hIso₁₂ hBaseComm ?_
  refine ⟨hCal₁, hCal₂, hCmp_can, hCmp₁, hCmp₂, fun a b z₀ => ?_⟩
  obtain ⟨p⟩ := hPtComm_sw b a (z₀.2, z₀.1)
  have hP81_orig : IsProp81ChartComparison
      (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂)
      V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂ p.i₁ p.i₂ p.A₁₂ := by
    have h1 := hSwapComp.1.2.2.2.2.2.2.2 ι₁ ι₂ _ _ V₁_cal Tcal₁ V₂_cal Tcal₂ h₁₂_sw p.i₁ p.i₂ p.A₁₂ p.hP81_12
    simpa only [hSwapComp.1.1] using h1
  have hP81_A1_orig : IsProp81ChartComparison
      (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁) S_can
      V₁_cal Tcal₁ V_can Tcal_can h₁ p.i₁ p.k p.A₁ := by
    have h1 := hSwapComp.1.2.2.2.2.2.2.2 ι₁ (Bool × Bool) _ _ V₁_cal Tcal₁ V_can Tcal_can h₁_sw p.i₁ p.k p.A₁ p.hP81_1
    simpa only [hSwapComp.1.1] using h1
  have hP81_A2_orig : IsProp81ChartComparison
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) S_can
      V₂_cal Tcal₂ V_can Tcal_can h₂ p.i₂ p.k p.A₂ := by
    have h1 := hSwapComp.1.2.2.2.2.2.2.2 ι₂ (Bool × Bool) _ _ V₂_cal Tcal₂ V_can Tcal_can h₂_sw p.i₂ p.k p.A₂ p.hP81_2
    simpa only [hSwapComp.1.1] using h1
  exact Clc3PtWitness.pack {
    i₁ := p.i₁, i₂ := p.i₂, k := p.k, jl := p.jl,
    A₁₂ := p.A₁₂, A₁ := p.A₁, A₂ := p.A₂, A_can := p.A_can, A₁_cot := p.A₁_cot, A₂_cot := p.A₂_cot, U := p.U,
    hi₁ := p.hi₁, hUopen := p.hUopen, hy₀_U := p.hy₀_U,
    hU12 := p.hU12, hU1 := p.hU1, hU12_2 := p.hU12_2, hU1_can := p.hU1_can, hU1_cot := p.hU1_cot, hUcomp := p.hUcomp,
    hP81_12 := hP81_orig, hP81_1 := hP81_A1_orig, hP81_2 := hP81_A2_orig,
    hLift_can := p.hLift_can, hAcan_shift0 := p.hAcan_shift0, hLift₁ := p.hLift₁, hLift₂ := p.hLift₂,
    hEqRay0 := p.hEqRay0, hEqUnit0 := p.hEqUnit0, hEqShift0 := p.hEqShift0, hEqAff0 := p.hEqAff0,
    hEqFac1R := p.hEqFac1R, hEqFac1U := p.hEqFac1U, hEqFac1S := p.hEqFac1S, hEqFac1A := p.hEqFac1A,
    hSubFac2 := p.hSubFac2, hEqFac2R := p.hEqFac2R, hEqFac2U := p.hEqFac2U, hEqFac2S := p.hEqFac2S, hEqFac2A := p.hEqFac2A,
    hEqRay := p.hEqRay, hEqUnit := p.hEqUnit, hEqShift := p.hEqShift, hEqAff := p.hEqAff, hII := p.hII }

/-! ### Part 5: Clause (4) — explicit `ε = 1` generated ray object `B.ray p 1` specialization -/

private lemma clc3_generated_at_one
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hRecog : T_4_3_ray_recognition)
    (hOrdSwap : T_7_2_alpha_quotient_ordinary_swapped)
    (hSwapTr : T_7_2_swap_transport)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGenBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (ha : IsGenerationInput a) (hW : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (p : GenerationParam k) (hp : p ∈ B.nearby) :
    IsGeneratedRayAtOne a W B p ∧
    ((∀ r : ℕ, generationMinus (a.input p) r = 0) →
      ∃ g : MetricField,
        RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
        IsPurePositiveChiralRecord (a.label p) g ∧
        markScalarCurvature g / 4 = a.label p ∧
        (∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
          (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
          (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
          (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
          (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
          (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
          (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
          (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (aK : Bool → (Fin 3 → ℂ) → ℂ)
          (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
          (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (κ : Bool → ℂ → Bool → ℂ)
          (ψ : MPt → MPt) (V : K5Chart → Set (Fin 5 → ℂ))
          (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f : K5Chart × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
          (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
          IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H3 Γ ℓ ∧
          (∀ i j y, β i j y = 0) ∧
          IsOrdinaryObject (a.label p) U3 O3 φ3 ℓ lam aK τ β κ ∧
          IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
          IsFixedMarkIsometryVia ψ g h ∧
          match B.ray p 1 with
          | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
            (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
            IsContactSkyComparison
              U O φ α c Q
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              (curvedConormalSky E H3 Γ) ψ V V' f f' μ)) ∧
    ((∀ r : ℕ, generationPlus (a.input p) r = 0) →
      ∃ g : MetricField,
        RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
        IsPureNegativeChiralRecord (a.label p) g ∧
        markScalarCurvature g / 4 = a.label p ∧
        (∃ (h : MetricField) (R₀ r : ℝ) (E : Point → Matrix Index Index ℂ)
          (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
          (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
          (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
          (H3 : Bool → Point × ℂ → Fin 3 → ℂ)
          (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
          (ℓ_swap : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
          (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (aK : Bool → (Fin 3 → ℂ) → ℂ)
          (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
          (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
          (κ : Bool → ℂ → Bool → ℂ)
          (ψ : MPt → MPt) (V : K5Chart → Set (Fin 5 → ℂ))
          (V' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
          (f : K5Chart × (Fin 5 → ℂ) → (Bool × Fin 3) × (Fin 5 → ℂ))
          (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → K5Chart × (Fin 5 → ℂ))
          (μ : K5Chart → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ),
          IsShortLeafQuotient (spinSwapMetric h) (spinSwapFrame E) R₀ r U3 O3 φ3 Ψ H3 Γ ℓ_swap ∧
          (∀ i j y, β i j y = 0) ∧
          IsOrdinaryObject (a.label p) U3 O3 φ3 ℓ_swap lam aK τ β κ ∧
          IsOrdinaryPhysicalScale O3 φ3 ℓ_swap lam aK τ (spinSwapMetric h) ∧
          IsFixedMarkIsometryVia ψ g h ∧
          match B.ray p 1 with
          | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
            (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
            IsContactSkyComparison
              U O φ α c Q
              (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
              (curvedConormalSkySwapped (spinSwapFrame E) H3 Γ) ψ V V' f f' μ)) := by
  have hGen : IsGeneratedRayAtOne a W B p := hGenBridge.1 P k a W B ha hW hB p hp
  have hRayB : IsRayObjectT (a.label p) (B.ray p 1) := hGen.1
  obtain ⟨g, hRecB, _, hgGerm, _, _, _, _, _, hPlusEq, hMinusEq, _⟩ := hGen.2.2.2
  refine ⟨hGen, ?_, ?_⟩
  · intro hMinusZero
    have hPos : IsPurePositiveChiralRecord (a.label p) g := fun r => by
      rw [hMinusEq]; exact hMinusZero r
    obtain ⟨hScal, h, _ρ, R₀, r, E, U3, O3, φ3, Ψ, H3, Γ, ℓ, lam, aK, τ, β, κ,
      ψ, V, V', f, f', μ, _, _, _, hIso, _, _, _, _, _, hQuot, hβ0, hOrd, hScale, _, _, hMatch⟩ :=
      clc3_positive_single hCurved hSwapComp hRecog hP81 (a.label p) K5Chart inferInstance
        (B.ray p 1) hRayB g hRecB hPos
    refine ⟨g, hRecB, hgGerm, hPos, hScal, ?_⟩
    refine clc3_ex11 h R₀ r E U3 O3 φ3 Ψ H3 Γ ℓ ?_
    refine clc3_ex11 lam aK τ β κ ψ V V' f f' μ ?_
    refine clc3_and5 hQuot hβ0 hOrd hScale hIso ?_
    have hConv : ∀ (SB : RayTuple K5Chart),
        (match SB with
        | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
          (∀ i, ∀ y ∈ U i,
            bundleForm (H_S i y) (I_S i y) (I_S i y) = -(a.label p) / 3 ∧
            bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature h / 4) / 3) ∧
          IsContactSkyComparison U O φ α c Q
            (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
            (curvedConormalSky E H3 Γ) ψ V V' f f' μ) →
        match SB with
        | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
          (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
          IsContactSkyComparison U O φ α c Q
            (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
            (curvedConormalSky E H3 Γ) ψ V V' f f' μ := by
      rintro ⟨U, O, φ, α, c, Q, G, H_B, I_B, Y_B, T_B⟩ ⟨h1, h2⟩
      exact ⟨fun i y hy => (h1 i y hy).1, h2⟩
    exact hConv (B.ray p 1) hMatch
  · intro hPlusZero
    have hNeg : IsPureNegativeChiralRecord (a.label p) g := fun r => by
      rw [hPlusEq]; exact hPlusZero r
    obtain ⟨hScal, h, _ρ, R₀, r, E, U3, O3, φ3, Ψ, H3, Γ, ℓ_swap, lam, aK, τ, β, κ,
      ψ, V, V', f, f', μ, _, _, _, hIso, _, _, _, _, _, hQuot, hβ0, hOrd, hScale, _, _, hMatch⟩ :=
      clc3_negative_single hCurved hSwapComp hRecog hOrdSwap hSwapTr hP81 (a.label p) K5Chart
        inferInstance (B.ray p 1) hRayB g hRecB hNeg
    refine ⟨g, hRecB, hgGerm, hNeg, hScal, ?_⟩
    refine clc3_ex11 h R₀ r E U3 O3 φ3 Ψ H3 Γ ℓ_swap ?_
    refine clc3_ex11 lam aK τ β κ ψ V V' f f' μ ?_
    refine clc3_and5 hQuot hβ0 hOrd hScale hIso ?_
    have hConv : ∀ (SB : RayTuple K5Chart),
        (match SB with
        | (U, O, φ, α, c, Q, _, H_S, I_S, _, _) =>
          (∀ i, ∀ y ∈ U i,
            bundleForm (H_S i y) (I_S i y) (I_S i y) = -(a.label p) / 3 ∧
            bundleForm (H_S i y) (I_S i y) (I_S i y) = -(markScalarCurvature (spinSwapMetric h) / 4) / 3) ∧
          IsContactSkyComparison U O φ α c Q
            (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
            (curvedConormalSkySwapped (spinSwapFrame E) H3 Γ) ψ V V' f f' μ) →
        match SB with
        | (U, O, φ, α, c, Q, _, H_B, I_B, _, _) =>
          (∀ i, ∀ y ∈ U i, bundleForm (H_B i y) (I_B i y) (I_B i y) = -(a.label p) / 3) ∧
          IsContactSkyComparison U O φ α c Q
            (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3)
            (curvedConormalSkySwapped (spinSwapFrame E) H3 Γ) ψ V V' f f' μ := by
      rintro ⟨U, O, φ, α, c, Q, G, H_B, I_B, Y_B, T_B⟩ ⟨h1, h2⟩
      exact ⟨fun i y hy => (h1 i y hy).1, h2⟩
    exact hConv (B.ray p 1) hMatch

/-! ### Main Theorem Assembly -/

theorem S_8_2_curved_chiral_cotangent_atlas_v1_v1
    (hCurved : T_8_2_curved_alpha_submersion_v1)
    (hSwapComp : T_8_2_ray_spin_swap_and_comp_v1)
    (hIsoUniq : T_4_1_marked_isometry_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRecog : T_4_3_ray_recognition)
    (hCompKod : T_4_3_ray_comparison_kodaira)
    (hOrdPos : T_7_2_alpha_quotient_ordinary)
    (hOrdSwap : T_7_2_alpha_quotient_ordinary_swapped)
    (hSwapTr : T_7_2_swap_transport)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hP81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hGenBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans) :
    T_8_2_curved_chiral_cotangent_atlas_v1 :=
  ⟨fun Λ ι hFin S hS g hRec hPos =>
      clc3_positive_single hCurved hSwapComp hRecog hP81 Λ ι hFin S hS g hRec hPos,
   fun Λ ι hFin S hS g hRec hNeg =>
      clc3_negative_single hCurved hSwapComp hRecog hOrdSwap hSwapTr hP81 Λ ι hFin S hS g hRec hNeg,
   ⟨fun Λ _ι₁ _ι₂ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq hPos₁ =>
      clc3_commutation_positive hCurved hSwapComp hIsoUniq hRecInv hSkyKod hRecog hCompKod
        hOrdPos hCal hP81 hSymm hTrans Λ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq hPos₁,
    fun Λ _ι₁ _ι₂ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq hNeg₁ =>
      clc3_commutation_negative hCurved hSwapComp hIsoUniq hRecInv hSkyKod hRecog hCompKod
        hOrdSwap hSwapTr hCal hP81 hSymm hTrans Λ hFin₁ hFin₂ S₁ S₂ hS₁ hS₂ g₁ g₂ hRec₁ hRec₂ hPeq hMeq hNeg₁⟩,
   fun P k a W B ha hW hB p hp =>
      clc3_generated_at_one hCurved hSwapComp hRecog hOrdSwap hSwapTr hP81 hGenBridge
        P k a W B ha hW hB p hp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
