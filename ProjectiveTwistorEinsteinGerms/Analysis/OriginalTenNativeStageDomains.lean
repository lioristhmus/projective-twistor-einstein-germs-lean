module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformNativeColumnDomain
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSixVerticalSuppliedDomain
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalNativePathDomain

/-! All four horizontal and six vertical native stage domains at ONE target.
The structure below is CONSTRUCTED from the original R/N, not an input witness.
The subsequent ten-stage anchor/zero-defect/coframe induction remains separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTenNativeStageDomains

open FixedTangent PlaneWaves Spinor SpinConnectionAlgebra FullSpinGroup FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalFiniteStepDomains OriginalNormalFiniteDomains
open OriginalRadiusLossBanachFlow NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualRecordNonlinearMajorantSum
open OriginalCartanNativePrimitives OriginalNativeCartanChart OriginalJointRecordSeries
open OriginalRecordPolynomialSums OriginalFlowPolynomialEvaluation OriginalCartanTransport
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinInfinitesimalTangentAction
open OriginalUniformVerticalColumns OriginalSixVerticalUniformDomains
open OriginalFiniteSeriesInputs AnalyticRadialLift UniformNativeColumnDomain

def HorizontalOn {R N : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (δ K : ℝ) (L : Parameter R → C(Segment, Record d.radius)) : Prop :=
  ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ N → ‖a‖ ≤ horizontalBudget →
  ∀ n : Fin 10,
    AnalyticOnNhd ℂ (fundamental L n) (Metric.ball ((X, a), (0 : ℂ)) δ) ∧
    ∀ y ∈ Metric.ball ((X, a), (0 : ℂ)) δ,
      ‖fundamental L n y‖ ≤ 2 ∧
      ‖fundamental L n y - ContinuousLinearMap.id ℂ Column‖ ≤ 2 * ‖y.2‖ * K ∧
      ∀ b : (Record R × EuclideanSpace ℂ Index) → Column, AnalyticAt ℂ b y.1 →
        AnalyticAt ℂ (fun w => fundamental L n w (b w.1)) y ∧
        fundamental L n (y.1, 0) (b y.1) = b y.1 ∧
        HasDerivAt (fun z : ℂ => fundamental L n (y.1, z) (b y.1))
          (-(coefficientOperator n (evaluation d.radius (jointSum R d.radius y))
            (fundamental L n y (b y.1)))) y.2 ∧
        ‖fundamental L n y (b y.1)‖ ≤ 2 * ‖b y.1‖ ∧
        ‖fundamental L n y (b y.1) - b y.1‖ ≤ 2 * ‖y.2‖ * K * ‖b y.1‖

theorem horizontalOn_mono {R N r δ K : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (L : Parameter R → C(Segment, Record d.radius))
    (h : HorizontalOn d r K L) (hδ : δ ≤ r) : HorizontalOn d δ K L := by
  intro X a hX ha n
  obtain ⟨hP, hfields⟩ := h X a hX ha n
  have hs : Metric.ball ((X, a), (0 : ℂ)) δ ⊆ Metric.ball ((X, a), (0 : ℂ)) r :=
    Metric.ball_subset_ball hδ
  exact ⟨hP.mono hs, fun y hy => hfields y (hs hy)⟩

structure StageData {R N : ℝ} (d : StepDomain 2 horizontalBudget N R) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_time : radius ≤ d.time
  radius_le_vertical : radius ≤ timeRadius verticalBudget
  equationRadius : ℝ
  equationRadius_pos : 0 < equationRadius
  equationRadius_lt : equationRadius < d.radius
  equation_cap : theta groupedB equationRadius d.bound < 1
  horizontalMass : ℝ
  horizontalMass_nonneg : 0 ≤ horizontalMass
  horizontalK : ℝ
  horizontalK_nonneg : 0 ≤ horizontalK
  horizontalPath : Parameter R → C(Segment, Record d.radius)
  horizontalPath_fields : ∀ (X : Record R) (a : EuclideanSpace ℂ Index),
    ‖X‖ ≤ N → ‖a‖ ≤ horizontalBudget →
    ∀ y ∈ Metric.ball ((X, a), (0 : ℂ)) radius,
      AnalyticAt ℂ horizontalPath y ∧ ‖horizontalPath y‖ ≤ horizontalMass ∧
      ∀ s : Segment, horizontalPath y s = jointSum R d.radius (y.1, ((s : ℝ) : ℂ) * y.2)
  horizontalColumns : HorizontalOn d radius horizontalK horizontalPath
  leftTrace : ∀ s : Slot, TraceFree (leftGenerator s)
  rightTrace : ∀ s : Slot, TraceFree (rightGenerator s)
  verticalK : Slot → ℝ
  verticalK_nonneg : ∀ s, 0 ≤ verticalK s
  verticalPath : Slot → Record R × ℂ → C(Segment, Record d.radius)
  vertical_fields : ∀ s : Slot,
    tangentAction (leftGenerator s) (rightGenerator s) = verticalFrame s ∧
    DomainOn d N (leftGenerator s) (rightGenerator s) (leftTrace s) (rightTrace s)
      radius (verticalK s) (verticalPath s) ∧
    ∀ (X : Record R) (z : ℂ), ‖z‖ < radius → ∀ p : RecordPolynomial,
      HasDerivAt (fun w => evaluation d.radius
        (verticalStep d (leftGenerator s) (rightGenerator s) (leftTrace s) (rightTrace s) X w) p)
        (evaluation d.radius
          (verticalStep d (leftGenerator s) (rightGenerator s) (leftTrace s) (rightTrace s) X z)
          (direction (verticalIndex s) p)) z
  horizontal_equations : ∀ (a : Index) (X : Record R), ‖X‖ ≤ N →
    ∀ (z : ℂ), ‖z‖ < radius → ∀ p : RecordPolynomial,
      HasDerivAt (fun w => evaluation d.radius (horizontalStep d a X w) p)
        (evaluation d.radius (horizontalStep d a X z) (direction (horizontalIndex a) p)) z

/-- All domain and column data are constructed before every bounded original
record. The physical target is the SAME d.radius for all ten native generators. -/
theorem exists_native_stage_data (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    ∃ d : StepDomain 2 horizontalBudget N R,
      d.radius * d.K^2 < R ∧ Normal d ∧ Nonempty (StageData d) := by
  obtain ⟨d, hstrict, hnormal, δ₀, C, hδ₀, hδ₀time, hC, L, hpath⟩ :=
    OriginalHorizontalNativePathDomain.exists_horizontal_native_path_domain
      2 horizontalBudget N R (by norm_num) horizontalBudget_nonneg hN hR
  let centers : Set (Record R × EuclideanSpace ℂ Index) :=
    {q | ‖q.1‖ ≤ N ∧ ‖q.2‖ ≤ horizontalBudget}
  have hdata : ∀ q₀ ∈ centers, ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) δ₀,
      AnalyticAt ℂ L y ∧ ‖L y‖ ≤ C ∧
      ∀ s : Segment, L y s = jointSum R d.radius (y.1, ((s : ℝ) : ℂ) * y.2) := by
    intro q₀ hq₀ y hy
    have hh := hpath q₀.1 q₀.2 hq₀.1 hq₀.2 y hy
    exact ⟨hh.1, hh.2.1, fun s => (hh.2.2.2 s).1⟩
  obtain ⟨δH, KH, hδH, hδH₀, hKH, hH⟩ :=
    exists_common_fundamental_ball d.radius δ₀ C hδ₀ hC centers (jointSum R d.radius) L hdata
  have hHorizontal : HorizontalOn d δH KH L := by
    intro X a hX ha n
    exact hH (X, a) ⟨hX, ha⟩ n
  obtain ⟨hD, hF, δV, hδV, hδVtime, KV, hKV, Y, hV⟩ :=
    exists_six_vertical_uniform_domains_on d hstrict
  let δ : ℝ := min δH δV
  have hδ : 0 < δ := lt_min hδH hδV
  have hδHle : δ ≤ δH := min_le_left _ _
  have hδVle : δ ≤ δV := min_le_right _ _
  have hδtime : δ ≤ d.time := hδHle.trans (hδH₀.trans hδ₀time)
  obtain ⟨u, hu, hud, hcap⟩ := common_output_radius d.radius d.bound d.radius_pos
  refine ⟨d, hstrict, hnormal, ⟨{
    radius := δ, radius_pos := hδ, radius_le_time := hδtime,
    radius_le_vertical := hδVle.trans hδVtime,
    equationRadius := u, equationRadius_pos := hu, equationRadius_lt := hud, equation_cap := hcap,
    horizontalMass := C, horizontalMass_nonneg := hC,
    horizontalK := KH, horizontalK_nonneg := hKH, horizontalPath := L,
    horizontalPath_fields := ?_,
    horizontalColumns := horizontalOn_mono d L hHorizontal hδHle,
    leftTrace := hD, rightTrace := hF,
    verticalK := KV, verticalK_nonneg := hKV, verticalPath := Y,
    vertical_fields := ?_, horizontal_equations := ?_ }⟩⟩
  · intro X a hX ha y hy
    exact hdata (X, a) ⟨hX, ha⟩ y
      (Metric.ball_subset_ball (hδHle.trans hδH₀) hy)
  · intro s
    refine ⟨(hV s).1, domainOn_mono d N (leftGenerator s) (rightGenerator s)
      (hD s) (hF s) (Y s) (hV s).2.1 hδVle, ?_⟩
    intro X z hz p
    exact (hV s).2.2 X z (hz.trans_le hδVle) p
  · intro a X hX z hz p
    exact horizontalStep_hasDerivAt d u hu hud hcap a X hX
      (horizontalBudget_bound a) z (hz.trans_le hδtime) p

end ProjectiveTwistorEinsteinGerms.OriginalTenNativeStageDomains
