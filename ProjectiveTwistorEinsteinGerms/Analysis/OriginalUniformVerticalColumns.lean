module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalVerticalRecordPathDomain
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraEndpointODE
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointCoefficientPathDomain

/-!
Actual common-ball vertical record paths and inverse-defined column
fundamental operators, retaining the original source and numeric target.
The radius and budget precede ALL norm-bounded initial records, all column
labels and all initial columns. Initial b(X) is fixed in the new time.
The source-only six-generator assembly and finite Cartan induction remain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUniformVerticalColumns

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalCartanNativePrimitives
open OriginalSpinExponential OriginalSpinExponentialBound FullSpinBoundedParameters
open OriginalCartanTransport OriginalFlowPolynomialEvaluation OriginalRecordPolynomialSums
open OriginalCartanUniformCoefficientBounds OriginalJointCoefficientPathDomain
open OriginalVerticalRecordPathDomain OriginalCoefficientOperatorNorms
open AnalyticRadialLift AnalyticVolterraPath AnalyticVolterraCommonBall ActualVolterraUniformBounds
open UniformVolterraEndpointOperator UniformVolterraEndpointODE
open scoped Topology

def verticalFundamental {R t : ℝ} (Y : Record R × ℂ → C(Segment, Record t))
    (n : Fin 10) (y : Record R × ℂ) : NormedOperator Column Column :=
  endpointOperator (coefficientPath t n (Y y)) y.2

/-- Actual record/column properties on a supplied radius, constructed below. -/
def DomainOn {A M R : ℝ} (d : StepDomain 2 A M R) (N : ℝ)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F) (δ K : ℝ)
    (Y : Record R × ℂ → C(Segment, Record d.radius)) : Prop :=
      ∀ X₀ : Record R, ‖X₀‖ ≤ N →
        AnalyticOnNhd ℂ Y (Metric.ball (X₀, (0 : ℂ)) δ) ∧
        ∀ y ∈ Metric.ball (X₀, (0 : ℂ)) δ,
          (∀ s : Segment, Y y s = verticalStep d D F hD hF y.1 (((s : ℝ) : ℂ) * y.2)) ∧
          ∀ n : Fin 10,
            AnalyticAt ℂ (verticalFundamental Y n) y ∧
            ‖verticalFundamental Y n y‖ ≤ 2 ∧
            ‖verticalFundamental Y n y - ContinuousLinearMap.id ℂ Column‖ ≤
              2 * ‖y.2‖ * K ∧
            ∀ b : Record R → Column, AnalyticAt ℂ b y.1 →
              AnalyticAt ℂ (fun w => verticalFundamental Y n w (b w.1)) y ∧
              verticalFundamental Y n (y.1, 0) (b y.1) = b y.1 ∧
              HasDerivAt (fun z : ℂ => verticalFundamental Y n (y.1, z) (b y.1))
                (-(coefficientOperator n (evaluation d.radius (verticalStep d D F hD hF y.1 y.2))
                  (verticalFundamental Y n y (b y.1)))) y.2 ∧
              ‖verticalFundamental Y n y (b y.1)‖ ≤ 2 * ‖b y.1‖ ∧
              ‖verticalFundamental Y n y (b y.1) - b y.1‖ ≤
                2 * ‖y.2‖ * K * ‖b y.1‖

/-- A derived output property, not an assumed flow or column-solution field. -/
def UniformDomain {A M R : ℝ} (d : StepDomain 2 A M R) (B N : ℝ)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F) : Prop :=
  ∃ δ K : ℝ, 0 < δ ∧ δ ≤ timeRadius B ∧ 0 ≤ K ∧
    ∃ Y : Record R × ℂ → C(Segment, Record d.radius), DomainOn d N D F hD hF δ K Y

theorem domainOn_mono {A M R : ℝ} (d : StepDomain 2 A M R) (N : ℝ)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F) {r δ K : ℝ}
    (Y : Record R × ℂ → C(Segment, Record d.radius))
    (h : DomainOn d N D F hD hF r K Y) (hδ : δ ≤ r) : DomainOn d N D F hD hF δ K Y := by
  unfold DomainOn at h ⊢
  intro X₀ hX₀
  obtain ⟨hY, hfields⟩ := h X₀ hX₀
  have hsub : Metric.ball (X₀, (0 : ℂ)) δ ⊆ Metric.ball (X₀, (0 : ℂ)) r :=
    Metric.ball_subset_ball hδ
  exact ⟨hY.mono hsub, fun y hy => hfields y (hsub hy)⟩

/-- The same common ball carries literal vertical record paths, quantitative
fundamental operators and initialized negative complex column ODEs. -/
theorem exists_uniform_vertical_columns {A M R : ℝ} (d : StepDomain 2 A M R)
    (hstrict : d.radius * d.K^2 < R) (B N : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
    (hd : ∀ i j, ‖D i j‖ ≤ B) (hf : ∀ i j, ‖F i j‖ ≤ B) :
    UniformDomain d B N D F hD hF := by
  unfold UniformDomain
  obtain ⟨r, hr, htime, Y, hY⟩ := exists_vertical_record_path_domain
    d hstrict B hB D F hD hF hd hf
  let mass : ℝ := d.K^4 * (N + 1)
  have hmass : 0 ≤ mass := mul_nonneg (by positivity) (by linarith)
  obtain ⟨K, hK, hbound⟩ := coefficientOperator_uniform_bound d.radius mass hmass
  let δ : ℝ := min r (min 1 (commonTime K))
  have hδ : 0 < δ := lt_min hr (lt_min (by norm_num) (commonTime_pos K hK))
  have hδr : δ ≤ r := min_le_left _ _
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ ≤ commonTime K := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, K, hδ, hδr.trans htime, hK, Y, ?_⟩
  unfold DomainOn
  intro X₀ hX₀
  have hsmall (y : Record R × ℂ) (hy : y ∈ Metric.ball (X₀, (0 : ℂ)) δ) :
      ‖y.2‖ < δ ∧ ‖y.1‖ ≤ N + 1 := by
    have hn : ‖y - (X₀, (0 : ℂ))‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hz : ‖y.2‖ ≤ ‖y - (X₀, (0 : ℂ))‖ := by
      simpa only [Prod.snd_sub, sub_zero] using norm_snd_le (y - (X₀, (0 : ℂ)))
    have hx : ‖y.1 - X₀‖ ≤ ‖y - (X₀, (0 : ℂ))‖ := by
      simpa only [Prod.fst_sub] using! norm_fst_le (y - (X₀, (0 : ℂ)))
    have hsum := norm_add_le (y.1 - X₀) X₀
    simp only [sub_add_cancel] at hsum
    exact ⟨hz.trans_lt hn, by linarith⟩
  have hdata (y : Record R × ℂ) (hy : y ∈ Metric.ball (X₀, (0 : ℂ)) δ) :=
    hY y.1 y.2 ((hsmall y hy).1.trans_le hδr)
  have hpath (y : Record R × ℂ) (hy : y ∈ Metric.ball (X₀, (0 : ℂ)) δ)
      (s : Segment) : ‖Y y s‖ ≤ mass :=
    ((Y y).norm_coe_le_norm s).trans ((hdata y hy).2.1.trans
      (mul_le_mul_of_nonneg_left (hsmall y hy).2 (by positivity)))
  refine ⟨fun y hy => (hdata y hy).1, ?_⟩
  intro y hy
  refine ⟨(hdata y hy).2.2, ?_⟩
  intro n
  let C : Record R × ℂ → C(Segment, Column →L[ℂ] Column) :=
    fun w => coefficientPath d.radius n (Y w)
  let A₀ : Record R × ℂ → Column →L[ℂ] Column :=
    fun w => coefficientOperator n (evaluation d.radius (verticalStep d D F hD hF w.1 w.2))
  have hC : AnalyticOnNhd ℂ C (Metric.ball (X₀, (0 : ℂ)) δ) := by
    intro w hw
    exact (coefficientPath_analyticAt d.radius n (Y w)).comp (f := Y) (hdata w hw).1
  have hCK (w : Record R × ℂ) (hw : w ∈ Metric.ball (X₀, (0 : ℂ)) δ) : ‖C w‖ ≤ K :=
    (ContinuousMap.norm_le _ hK).mpr (fun s => hbound n (Y w s) (hpath w hw s))
  have hop (w : Record R × ℂ) (hw : w ∈ Metric.ball (X₀, (0 : ℂ)) δ) :
      ‖operator (C w) w.2‖ ≤ ‖w.2‖ * K :=
    (operator_norm_le (C w) w.2).trans (mul_le_mul_of_nonneg_left (hCK w hw) (norm_nonneg _))
  have hhalf (w : Record R × ℂ) (hw : w ∈ Metric.ball (X₀, (0 : ℂ)) δ) :
      ‖operator (C w) w.2‖ ≤ (1 / 2 : ℝ) :=
    (hop w hw).trans (commonTime_product K hK w.2 ((hsmall w hw).1.le.trans hδK))
  have hn (w : Record R × ℂ) (hw : w ∈ Metric.ball (X₀, (0 : ℂ)) δ) :
      ‖operator (C w) w.2‖ < 1 := by have hh := hhalf w hw; linarith
  have hactual (w : Record R × ℂ) (hw : w ∈ Metric.ball (X₀, (0 : ℂ)) δ)
      (s : Segment) : C w s = A₀ (timeScale s w) := by
    change coefficientOperator n (evaluation d.radius (Y w s)) = _
    rw [(hdata w hw).2.2 s]
    rfl
  have hP : AnalyticAt ℂ (verticalFundamental Y n) y :=
    analyticAt_endpointOperator C (fun w => w.2) y (hC y hy) analyticAt_snd (hn y hy)
  have hPN : ‖verticalFundamental Y n y‖ ≤ 2 := endpointOperator_norm_le_two (C y) y.2 (hhalf y hy)
  have hPD : ‖verticalFundamental Y n y - ContinuousLinearMap.id ℂ Column‖ ≤
      2 * ‖y.2‖ * K :=
    (endpointOperator_sub_id_norm_le (C y) y.2 (hhalf y hy)).trans (by
      have hh := hop y hy
      nlinarith)
  refine ⟨hP, hPN, hPD, ?_⟩
  intro b hb
  have hinit : verticalFundamental Y n (y.1, 0) (b y.1) = b y.1 := by
    change endpointOperator (coefficientPath d.radius n (Y (y.1, 0))) 0 (b y.1) = _
    rw [endpointOperator_zero]
    rfl
  refine ⟨analyticAt_variable_endpoint C (fun w => w.2) (fun w => b w.1) y
    (hC y hy) analyticAt_snd (hb.comp analyticAt_fst) (hn y hy), hinit,
    variable_initial_hasDerivAt A₀ C X₀ δ hδ hC hactual hn b y hy, ?_, ?_⟩
  · exact ((verticalFundamental Y n y).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hPN (norm_nonneg _))
  · change ‖(verticalFundamental Y n y - ContinuousLinearMap.id ℂ Column) (b y.1)‖ ≤ _
    exact ((verticalFundamental Y n y - ContinuousLinearMap.id ℂ Column).le_opNorm (b y.1)).trans
      (mul_le_mul_of_nonneg_right hPD (norm_nonneg _))

/-- Numeric StepDomain and strict target are CONCLUSIONS from the original
positive source radius and record bound, not extra input certificates. -/
theorem exists_source_uniform_vertical_columns (R B N : ℝ) (hR : 0 < R)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (D F : SpinMatrix)
    (hD : TraceFree D) (hF : TraceFree F)
    (hd : ∀ i j, ‖D i j‖ ≤ B) (hf : ∀ i j, ‖F i j‖ ≤ B) :
    ∃ d : StepDomain 2 0 N R,
      d.radius * d.K^2 < R ∧ UniformDomain d B N D F hD hF := by
  obtain ⟨d, hstrict, _normal⟩ := OriginalNormalFiniteDomains.nonempty_normal_strict_stepDomain
    2 0 N R (by norm_num) (by norm_num) hN hR
  exact ⟨d, hstrict, exists_uniform_vertical_columns d hstrict B N hB hN D F hD hF hd hf⟩

end ProjectiveTwistorEinsteinGerms.OriginalUniformVerticalColumns
