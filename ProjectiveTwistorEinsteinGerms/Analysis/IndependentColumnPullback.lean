module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformNativeColumnDomain
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTenNativeStageDomains

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.IndependentColumnPullback

open OriginalCartanTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem initialized_pullback
    (P B : E × ℂ → Column →L[ℂ] Column) (Q : F → E) (b : F → Column)
    (q : F) (z : ℂ) (η : ℝ)
    (hQ : AnalyticAt ℂ Q q) (hb : AnalyticAt ℂ b q)
    (hP : AnalyticAt ℂ P (Q q, z))
    (hzero : P (Q q, 0) = ContinuousLinearMap.id ℂ Column)
    (hODE : ∀ v : Column, HasDerivAt (fun t : ℂ => P (Q q, t) v)
      (-(B (Q q, z) (P (Q q, z) v))) z)
    (hPN : ‖P (Q q, z)‖ ≤ 2)
    (hPD : ‖P (Q q, z) - ContinuousLinearMap.id ℂ Column‖ ≤ η) :
    AnalyticAt ℂ (fun w : F × ℂ => P (Q w.1, w.2) (b w.1)) (q, z) ∧
    P (Q q, 0) (b q) = b q ∧
    HasDerivAt (fun t : ℂ => P (Q q, t) (b q))
      (-(B (Q q, z) (P (Q q, z) (b q)))) z ∧
    ‖P (Q q, z) (b q)‖ ≤ 2 * ‖b q‖ ∧
    ‖P (Q q, z) (b q) - b q‖ ≤ η * ‖b q‖ := by
  have hQpull : AnalyticAt ℂ (fun w : F × ℂ => Q w.1) (q, z) :=
    hQ.comp (f := fun w : F × ℂ => w.1) analyticAt_fst
  have hPair : AnalyticAt ℂ (fun w : F × ℂ => (Q w.1, w.2)) (q, z) :=
    hQpull.prod analyticAt_snd
  have hPpull : AnalyticAt ℂ (fun w : F × ℂ => P (Q w.1, w.2)) (q, z) :=
    hP.comp (f := fun w : F × ℂ => (Q w.1, w.2)) hPair
  have hbpull : AnalyticAt ℂ (fun w : F × ℂ => b w.1) (q, z) :=
    hb.comp (f := fun w : F × ℂ => w.1) analyticAt_fst
  have hApp : AnalyticAt ℂ (fun w : F × ℂ => P (Q w.1, w.2) (b w.1)) (q, z) :=
    ((ContinuousLinearMap.id ℂ (Column →L[ℂ] Column)).analyticAt_bilinear _).comp₂
      hPpull hbpull
  refine ⟨hApp, ?_, hODE (b q), ?_, ?_⟩
  · rw [hzero]
    rfl
  · exact ((P (Q q, z)).le_opNorm (b q)).trans
      (mul_le_mul_of_nonneg_right hPN (norm_nonneg (b q)))
  · change ‖(P (Q q, z) - ContinuousLinearMap.id ℂ Column) (b q)‖ ≤ _
    exact ((P (Q q, z) - ContinuousLinearMap.id ℂ Column).le_opNorm (b q)).trans
      (mul_le_mul_of_nonneg_right hPD (norm_nonneg (b q)))

section

open FixedTangent FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalFiniteStepDomains OriginalNormalFiniteDomains
open OriginalFlowPolynomialEvaluation OriginalActualCoefficientJacobiR1
open OriginalCartanJointAnchor OriginalCartanColumnExtension OriginalCartanNativePrimitives
open OriginalCartanNativeAnchorExtension OriginalNativeCartanChart
open OriginalSpinExponentialBound OriginalSpinExponentialFlow OriginalSpinInfinitesimalTangentAction
open OriginalJointRecordSeries OriginalUniformVerticalColumns
open OriginalSixVerticalUniformDomains OriginalTenNativeStageDomains
open UniformNativeColumnDomain UniformVolterraEndpointOperator DirectionalDerivatives
open scoped Topology BigOperators

def ColumnAt (P B : E × ℂ → Column →L[ℂ] Column) (b : E → Column)
    (q : E) (z : ℂ) (η : ℝ) : Prop :=
  AnalyticAt ℂ (fun w : E × ℂ => P w (b w.1)) (q, z) ∧
  P (q, 0) (b q) = b q ∧
  HasDerivAt (fun t : ℂ => P (q, t) (b q))
    (-(B (q, z) (P (q, z) (b q)))) z ∧
  ‖P (q, z) (b q)‖ ≤ 2 * ‖b q‖ ∧
  ‖P (q, z) (b q) - b q‖ ≤ η * ‖b q‖

def HorizontalColumns {R N : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (S : StageData d) (Q : E → Record R) (b : E → Column) (q : E) (z : ℂ) : Prop :=
  ∀ a : Index, ColumnAt
    (fun w : E × ℂ => fundamental S.horizontalPath (horizontalIndex a)
      ((Q w.1, basisDirection a), w.2))
    (fun w : E × ℂ => coefficientOperator (horizontalIndex a)
      (evaluation d.radius (jointSum R d.radius ((Q w.1, basisDirection a), w.2))))
    b q z (2 * ‖z‖ * S.horizontalK)

def VerticalColumns {R N : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (S : StageData d) (Q : E → Record R) (b : E → Column) (q : E) (z : ℂ) : Prop :=
  ∀ s : Slot, ColumnAt
    (fun w : E × ℂ => verticalFundamental (S.verticalPath s) (verticalIndex s) (Q w.1, w.2))
    (fun w : E × ℂ => coefficientOperator (verticalIndex s)
      (evaluation d.radius (verticalStep d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) (Q w.1) w.2)))
    b q z (2 * ‖z‖ * S.verticalK s)

theorem horizontal_columns {R N : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (S : StageData d) (Q : E → Record R) (b : E → Column) (q : E) (z : ℂ)
    (hQ : AnalyticAt ℂ Q q) (hb : AnalyticAt ℂ b q)
    (hN : ‖Q q‖ ≤ N) (hz : ‖z‖ < S.radius) : HorizontalColumns d S Q b q z := by
  intro a
  let P := fundamental S.horizontalPath (horizontalIndex a)
  let B : (Record R × EuclideanSpace ℂ Index) × ℂ → Column →L[ℂ] Column :=
    fun y => coefficientOperator (horizontalIndex a)
      (evaluation d.radius (jointSum R d.radius y))
  have hy : ((Q q, basisDirection a), z) ∈
      Metric.ball ((Q q, basisDirection a), (0 : ℂ)) S.radius := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖(Q q, basisDirection a) - (Q q, basisDirection a)‖ ‖z - 0‖ < S.radius
    rw [sub_self, norm_zero, sub_zero]
    exact max_lt S.radius_pos hz
  have h := S.horizontalColumns (Q q) (basisDirection a) hN (horizontalBudget_bound a)
    (horizontalIndex a)
  obtain ⟨hPN, hPD, hvar⟩ := h.2 _ hy
  have hzero : P ((Q q, basisDirection a), 0) = ContinuousLinearMap.id ℂ Column :=
    endpointOperator_zero _
  have hODE (v : Column) : HasDerivAt
      (fun t : ℂ => P ((Q q, basisDirection a), t) v)
      (-(B ((Q q, basisDirection a), z) (P ((Q q, basisDirection a), z) v))) z :=
    (hvar (fun _ => v) analyticAt_const).2.2.1
  exact initialized_pullback P B (fun w => (Q w, basisDirection a)) b q z
    (2 * ‖z‖ * S.horizontalK) (hQ.prod analyticAt_const) hb (h.1 _ hy)
    hzero hODE hPN hPD

theorem vertical_columns {R N : ℝ} (d : StepDomain 2 horizontalBudget N R)
    (S : StageData d) (Q : E → Record R) (b : E → Column) (q : E) (z : ℂ)
    (hQ : AnalyticAt ℂ Q q) (hb : AnalyticAt ℂ b q)
    (hN : ‖Q q‖ ≤ N) (hz : ‖z‖ < S.radius) : VerticalColumns d S Q b q z := by
  intro s
  let P := verticalFundamental (S.verticalPath s) (verticalIndex s)
  let B : Record R × ℂ → Column →L[ℂ] Column := fun y =>
    coefficientOperator (verticalIndex s)
      (evaluation d.radius (verticalStep d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) y.1 y.2))
  have hy : (Q q, z) ∈ Metric.ball (Q q, (0 : ℂ)) S.radius := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖Q q - Q q‖ ‖z - 0‖ < S.radius
    rw [sub_self, norm_zero, sub_zero]
    exact max_lt S.radius_pos hz
  have h := (S.vertical_fields s).2.1 (Q q) hN
  obtain ⟨hP, hPN, hPD, hvar⟩ := (h.2 _ hy).2 (verticalIndex s)
  have hzero : P (Q q, 0) = ContinuousLinearMap.id ℂ Column :=
    endpointOperator_zero _
  have hODE (v : Column) : HasDerivAt (fun t : ℂ => P (Q q, t) v)
      (-(B (Q q, z) (P (Q q, z) v))) z :=
    (hvar (fun _ => v) analyticAt_const).2.2.1
  exact initialized_pullback P B Q b q z (2 * ‖z‖ * S.verticalK s)
    hQ hb hP hzero hODE hPN hPD

/-- One domain is chosen before all independently analytic previous-record
and previous-column maps. Neither map must factor through the other. -/
theorem exists_native_independent_columns (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    ∃ d : StepDomain 2 horizontalBudget N R,
      d.radius * d.K^2 < R ∧ Normal d ∧
      ∃ S : StageData d, ∀ (Q : E → Record R) (b : E → Column) (q : E) (z : ℂ),
        AnalyticAt ℂ Q q → AnalyticAt ℂ b q → ‖Q q‖ ≤ N → ‖z‖ < S.radius →
        HorizontalColumns d S Q b q z ∧ VerticalColumns d S Q b q z := by
  obtain ⟨d, hstrict, hnormal, ⟨S⟩⟩ := exists_native_stage_data R N hR hN
  refine ⟨d, hstrict, hnormal, S, ?_⟩
  intro Q b q z hQ hb hbound hz
  exact ⟨horizontal_columns d S Q b q z hQ hb hbound hz,
    vertical_columns d S Q b q z hQ hb hbound hz⟩

def extendedColumns {m : ℕ} (n : Fin 10)
    (P : E × ℂ → Column →L[ℂ] Column) (b : E → Fin m → Column) :
    E × ℂ → Fin (m + 1) → Column :=
  fun y => Fin.snoc (fun i => P y (b y.1 i)) (Pi.single n (1 : ℂ))

/-- Finite column extension on a SUPPLIED common ball: constructs explicit
`Fin.snoc` columns with joint holomorphy, initialization, literal new standard
column, negative complex ODEs, and the whole polynomial anchor from
`joint_residual_zero_on_ball`. -/
theorem column_extension_on_ball {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (e₀ : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (P : E × ℂ → Column →L[ℂ] Column)
    (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E) (r : ℝ) (hr : 0 < r)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (hT : ∀ p y, y ∈ Metric.ball (q₀, 0) r →
      HasDerivAt (fun z : ℂ => e (y.1, z) p) (e y (direction n p)) y.2)
    (h0 : ∀ q ∈ Metric.ball q₀ r, ∀ p, e (q, 0) p = e₀ q p)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ r → ∀ p,
      directional (v i) (fun w => e₀ w p) q =
        ∑ k : Fin 10, b q i k * e₀ q (direction k p))
    (hcol : ∀ (i : Fin m) y, y ∈ Metric.ball (q₀, 0) r →
      AnalyticAt ℂ (fun w => P w (b w.1 i)) y ∧
      P (y.1, 0) (b y.1 i) = b y.1 i ∧
      HasDerivAt (fun z : ℂ => P (y.1, z) (b y.1 i))
        (-(coefficientOperator n (e y) (P y (b y.1 i)))) y.2) :
    ExtensionLaw n e b v q₀ (extendedColumns n P b) r := by
  have hderiv (i : Fin m) (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r) :
      HasDerivAt (fun z : ℂ => extendedColumns n P b (y.1, z) i.castSucc)
        (fun k => -(∑ l : Fin 10, e y (actualCoefficient n l k) *
          extendedColumns n P b y i.castSucc l)) y.2 := by
    have hfn : (fun z : ℂ => extendedColumns n P b (y.1, z) i.castSucc) =
        (fun z : ℂ => P (y.1, z) (b y.1 i)) := by
      funext z
      simp only [extendedColumns, Fin.snoc_castSucc]
    rw [hfn]
    refine (hcol i y hy).2.2.congr_deriv ?_
    funext k
    change -(coefficientOperator n (e y) (P y (b y.1 i)) k) =
      -(∑ l : Fin 10, e y (actualCoefficient n l k) * extendedColumns n P b y i.castSucc l)
    rw [coefficientOperator_apply]
    simp only [extendedColumns, Fin.snoc_castSucc]
  refine ⟨?_, ?_, ?_, hderiv, ?_⟩
  · intro y hy
    refine AnalyticAt.pi (f := fun j w => extendedColumns n P b w j) ?_
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hfn : (fun w : E × ℂ => extendedColumns n P b w (Fin.last m)) =
          (fun _ : E × ℂ => (Pi.single n (1 : ℂ) : Column)) := by
        funext w
        simp only [extendedColumns, Fin.snoc_last]
      rw [hfn]
      exact analyticAt_const
    · have hfn : (fun w : E × ℂ => extendedColumns n P b w i.castSucc) =
          (fun w : E × ℂ => P w (b w.1 i)) := by
        funext w
        simp only [extendedColumns, Fin.snoc_castSucc]
      rw [hfn]
      exact (hcol i y hy).1
  · intro y hy
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [extendedColumns, Fin.snoc_last]
    · simp only [extendedColumns, Fin.snoc_castSucc]
      exact (hcol i y hy).2.1
  · intro y _
    simp only [extendedColumns, Fin.snoc_last]
  · intro y hy j p
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have ht := (time_slice_hasDerivAt (fun w => e w p) y (he p y hy)).unique
        (hT p y hy)
      rw [show extendedDirections v (Fin.last m) = ((0 : E), (1 : ℂ)) by
        simp only [extendedDirections, Fin.snoc_last]]
      rw [ht]
      symm
      calc
        ∑ k : Fin 10, extendedColumns n P b y (Fin.last m) k * e y (direction k p)
            = ∑ k : Fin 10, (Pi.single n (1 : ℂ) : Column) k * e y (direction k p) := by
                simp only [extendedColumns, Fin.snoc_last]
        _ = e y (direction n p) := by
              simp [Pi.single_apply]
    · have hres : ∀ w ∈ Metric.ball (q₀, 0) r, ∀ f,
          jointResidual e (fun u => extendedColumns n P b u i.castSucc) (v i) f w = 0 := by
        apply joint_residual_zero_on_ball n e
          (fun u => extendedColumns n P b u i.castSucc) q₀ r hr (v i) he
        · intro w hw
          have hfn : (fun u : E × ℂ => extendedColumns n P b u i.castSucc) =
              (fun u : E × ℂ => P u (b u.1 i)) := by
            funext u
            simp only [extendedColumns, Fin.snoc_castSucc]
          rw [hfn]
          exact (hcol i w hw).1
        · exact hT
        · intro w hw k
          exact (ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
            w.2 (hderiv i w hw)
        · intro q hq f
          have hq0 : (q, (0 : ℂ)) ∈ Metric.ball (q₀, 0) r := by
            rw [Metric.mem_ball, dist_eq_norm]
            change max ‖q - q₀‖ ‖(0 : ℂ) - 0‖ < r
            rw [sub_self, norm_zero]
            rw [Metric.mem_ball, dist_eq_norm] at hq
            exact max_lt hq hr
          have hinit : (fun w : E => e (w, 0) f) =ᶠ[𝓝 q] (fun w => e₀ w f) :=
            Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hq) (fun w hw => h0 w hw f)
          have hcol0 : extendedColumns n P b (q, 0) i.castSucc = b q i := by
            simp only [extendedColumns, Fin.snoc_castSucc]
            exact (hcol i (q, 0) hq0).2.1
          unfold jointResidual parameterEvaluation
          rw [parameter_derivative_initial (fun u => e u f) (fun w => e₀ w f) q (v i)
            (he f (q, 0) hq0) hinit, hanchor i q hq f]
          simp_rw [hcol0, h0 q hq]
          exact sub_self _
      have hz := hres y hy p
      unfold jointResidual parameterEvaluation at hz
      rw [show extendedDirections v i.castSucc = (v i, (0 : ℂ)) by
        simp only [extendedDirections, Fin.snoc_castSucc]]
      exact sub_eq_zero.mp hz

def horizontalOperator {R N : ℝ} {d : StepDomain 2 horizontalBudget N R}
    (S : StageData d) (a : Index) (Q : E → Record R) :
    E × ℂ → Column →L[ℂ] Column :=
  fun w => fundamental S.horizontalPath (horizontalIndex a) ((Q w.1, basisDirection a), w.2)

def verticalOperator {R N : ℝ} {d : StepDomain 2 horizontalBudget N R}
    (S : StageData d) (s : Slot) (Q : E → Record R) :
    E × ℂ → Column →L[ℂ] Column :=
  fun w => verticalFundamental (S.verticalPath s) (verticalIndex s) (Q w.1, w.2)

theorem horizontalEvaluation_analyticOnNhd {R N : ℝ}
    (d : StepDomain 2 horizontalBudget N R) (S : StageData d) (a : Index)
    (r₀ : ℝ) (Q : E → Record R) (q₀ : E)
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball q₀ r₀))
    (hbound : ∀ q ∈ Metric.ball q₀ r₀, ‖Q q‖ ≤ N) :
    let r := min r₀ S.radius
    AnalyticOnNhd ℂ (fun w : E × ℂ => horizontalStep d a (Q w.1) w.2)
      (Metric.ball (q₀, 0) r) ∧
    ∀ p : RecordPolynomial,
      AnalyticOnNhd ℂ (fun y => horizontalEvaluation d a Q y p) (Metric.ball (q₀, 0) r) := by
  dsimp only
  let r : ℝ := min r₀ S.radius
  have hr0 : r ≤ r₀ := min_le_left r₀ S.radius
  have hrS : r ≤ S.radius := min_le_right r₀ S.radius
  have hrec : AnalyticOnNhd ℂ (fun w : E × ℂ => horizontalStep d a (Q w.1) w.2)
      (Metric.ball (q₀, 0) r) := by
    intro y hy
    have hp := ball_projections q₀ r y hy
    have hy1 : y.1 ∈ Metric.ball q₀ r₀ := Metric.ball_subset_ball hr0 hp.1
    have hy2 : ‖y.2‖ < d.time := (hp.2.trans_le hrS).trans_le S.radius_le_time
    exact horizontalStep_joint_analyticAt d a Q y (hQ y.1 hy1) (hbound y.1 hy1)
      (horizontalBudget_bound a) hy2
  refine ⟨hrec, fun p y hy => evaluation_analyticAt d.radius _ y (hrec y hy) p⟩

theorem verticalEvaluation_analyticOnNhd {R N : ℝ}
    (d : StepDomain 2 horizontalBudget N R) (hstrict : d.radius * d.K^2 < R)
    (S : StageData d) (s : Slot) (r₀ : ℝ) (Q : E → Record R) (q₀ : E)
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball q₀ r₀)) :
    let r := min r₀ S.radius
    AnalyticOnNhd ℂ (fun w : E × ℂ =>
      verticalStep d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) (Q w.1) w.2)
      (Metric.ball (q₀, 0) r) ∧
    ∀ p : RecordPolynomial,
      AnalyticOnNhd ℂ (fun y => verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q y p) (Metric.ball (q₀, 0) r) := by
  dsimp only
  let r : ℝ := min r₀ S.radius
  have hr0 : r ≤ r₀ := min_le_left r₀ S.radius
  have hrS : r ≤ S.radius := min_le_right r₀ S.radius
  have hrec : AnalyticOnNhd ℂ (fun w : E × ℂ =>
      verticalStep d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) (Q w.1) w.2)
      (Metric.ball (q₀, 0) r) := by
    intro y hy
    have hp := ball_projections q₀ r y hy
    have hy1 : y.1 ∈ Metric.ball q₀ r₀ := Metric.ball_subset_ball hr0 hp.1
    have hy2 : ‖y.2‖ ≤ timeRadius verticalBudget :=
      (hp.2.trans_le hrS).le.trans S.radius_le_vertical
    exact verticalStep_joint_analyticAt d hstrict (leftGenerator s) (rightGenerator s)
      (S.leftTrace s) (S.rightTrace s) Q y (hQ y.1 hy1)
      (entries_bound verticalBudget verticalBudget_nonneg
        (leftGenerator s) (rightGenerator s) (S.leftTrace s) (S.rightTrace s)
        (leftGenerator_bound s) (rightGenerator_bound s) y.2 hy2)
  refine ⟨hrec, fun p y hy => evaluation_analyticAt d.radius _ y (hrec y hy) p⟩

theorem horizontal_stage_extension {R N : ℝ}
    (d : StepDomain 2 horizontalBudget N R) (S : StageData d) (a : Index)
    {m : ℕ} (r₀ : ℝ) (hr₀ : 0 < r₀)
    (Q : E → Record R) (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E)
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball q₀ r₀))
    (hb : AnalyticOnNhd ℂ b (Metric.ball q₀ r₀))
    (hbound : ∀ q ∈ Metric.ball q₀ r₀, ‖Q q‖ ≤ N)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ r₀ → ∀ p,
      directional (v i) (fun w => evaluation R (Q w) p) q =
        ∑ k : Fin 10, b q i k * evaluation R (Q q) (direction k p)) :
    let r := min r₀ S.radius
    let c := extendedColumns (horizontalIndex a) (horizontalOperator S a Q) b
    0 < r ∧ r ≤ r₀ ∧ r ≤ S.radius ∧
    ExtensionLaw (horizontalIndex a) (horizontalEvaluation d a Q) b v q₀ c r ∧
    (∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ i : Fin m,
      ‖c y i.castSucc‖ ≤ 2 * ‖b y.1 i‖ ∧
      ‖c y i.castSucc - b y.1 i‖ ≤ 2 * ‖y.2‖ * S.horizontalK * ‖b y.1 i‖) ∧
    (∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
      horizontalEvaluation d a Q (q, 0) p = evaluation R (Q q) p) := by
  dsimp only
  let r : ℝ := min r₀ S.radius
  have hr : 0 < r := lt_min hr₀ S.radius_pos
  have hr0 : r ≤ r₀ := min_le_left r₀ S.radius
  have hrS : r ≤ S.radius := min_le_right r₀ S.radius
  have hparam : Metric.ball q₀ r ⊆ Metric.ball q₀ r₀ := Metric.ball_subset_ball hr0
  have hdom (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) r) :
      y.1 ∈ Metric.ball q₀ r₀ ∧ ‖y.2‖ < S.radius := by
    have hp := ball_projections q₀ r y hy
    exact ⟨hparam hp.1, hp.2.trans_le hrS⟩
  have h0_eval : ∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
      horizontalEvaluation d a Q (q, 0) p = evaluation R (Q q) p := by
    intro q hq p
    exact horizontalStep_initial d a (Q q) (hbound q (hparam hq)) (horizontalBudget_bound a) p
  have he : ∀ p, AnalyticOnNhd ℂ (fun y => horizontalEvaluation d a Q y p)
      (Metric.ball (q₀, 0) r) :=
    (horizontalEvaluation_analyticOnNhd d S a r₀ Q q₀ hQ hbound).2
  have hT : ∀ p y, y ∈ Metric.ball (q₀, 0) r →
      HasDerivAt (fun z : ℂ => horizontalEvaluation d a Q (y.1, z) p)
        (horizontalEvaluation d a Q y (direction (horizontalIndex a) p)) y.2 := by
    intro p y hy
    exact S.horizontal_equations a (Q y.1) (hbound y.1 (hdom y hy).1) y.2 (hdom y hy).2 p
  have hcolAt (i : Fin m) (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r) :
      ColumnAt (horizontalOperator S a Q)
        (fun w => coefficientOperator (horizontalIndex a) (horizontalEvaluation d a Q w))
        (fun q => b q i) y.1 y.2 (2 * ‖y.2‖ * S.horizontalK) := by
    have hy1 := (hdom y hy).1
    have hy2 := (hdom y hy).2
    have hbi : AnalyticAt ℂ (fun q => b q i) y.1 := analyticAt_pi_iff.mp (hb y.1 hy1) i
    exact horizontal_columns d S Q (fun q => b q i) y.1 y.2 (hQ y.1 hy1) hbi
      (hbound y.1 hy1) hy2 a
  have hext := column_extension_on_ball (horizontalIndex a) (horizontalEvaluation d a Q)
    (fun q => evaluation R (Q q)) (horizontalOperator S a Q) b v q₀ r hr he hT h0_eval
    (fun i q hq p => hanchor i q (hparam hq) p)
    (fun i y hy => ⟨(hcolAt i y hy).1, (hcolAt i y hy).2.1, (hcolAt i y hy).2.2.1⟩)
  refine ⟨hr, hr0, hrS, hext, ?_, h0_eval⟩
  intro y hy i
  have hc := (hcolAt i y hy).2.2.2
  simp only [extendedColumns, Fin.snoc_castSucc]
  exact hc

theorem vertical_stage_extension {R N : ℝ}
    (d : StepDomain 2 horizontalBudget N R) (hstrict : d.radius * d.K^2 < R)
    (S : StageData d) (s : Slot)
    {m : ℕ} (r₀ : ℝ) (hr₀ : 0 < r₀)
    (Q : E → Record R) (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E)
    (hQ : AnalyticOnNhd ℂ Q (Metric.ball q₀ r₀))
    (hb : AnalyticOnNhd ℂ b (Metric.ball q₀ r₀))
    (hbound : ∀ q ∈ Metric.ball q₀ r₀, ‖Q q‖ ≤ N)
    (hanchor : ∀ (i : Fin m) q, q ∈ Metric.ball q₀ r₀ → ∀ p,
      directional (v i) (fun w => evaluation R (Q w) p) q =
        ∑ k : Fin 10, b q i k * evaluation R (Q q) (direction k p)) :
    let r := min r₀ S.radius
    let c := extendedColumns (verticalIndex s) (verticalOperator S s Q) b
    0 < r ∧ r ≤ r₀ ∧ r ≤ S.radius ∧
    tangentAction (leftGenerator s) (rightGenerator s) = verticalFrame s ∧
    ExtensionLaw (verticalIndex s)
      (verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q) b v q₀ c r ∧
    (∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ i : Fin m,
      ‖c y i.castSucc‖ ≤ 2 * ‖b y.1 i‖ ∧
      ‖c y i.castSucc - b y.1 i‖ ≤ 2 * ‖y.2‖ * S.verticalK s * ‖b y.1 i‖) ∧
    (∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
      verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q (q, 0) p = evaluation R (Q q) p) := by
  dsimp only
  let r : ℝ := min r₀ S.radius
  have hr : 0 < r := lt_min hr₀ S.radius_pos
  have hr0 : r ≤ r₀ := min_le_left r₀ S.radius
  have hrS : r ≤ S.radius := min_le_right r₀ S.radius
  have hparam : Metric.ball q₀ r ⊆ Metric.ball q₀ r₀ := Metric.ball_subset_ball hr0
  have hdom (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) r) :
      y.1 ∈ Metric.ball q₀ r₀ ∧ ‖y.2‖ < S.radius := by
    have hp := ball_projections q₀ r y hy
    exact ⟨hparam hp.1, hp.2.trans_le hrS⟩
  have h0_eval : ∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
      verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q (q, 0) p = evaluation R (Q q) p := by
    intro q _ p
    exact verticalStep_initial d hstrict (leftGenerator s) (rightGenerator s)
      (S.leftTrace s) (S.rightTrace s) (Q q) p
  have he : ∀ p, AnalyticOnNhd ℂ (fun y =>
      verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q y p) (Metric.ball (q₀, 0) r) :=
    (verticalEvaluation_analyticOnNhd d hstrict S s r₀ Q q₀ hQ).2
  have hT : ∀ p y, y ∈ Metric.ball (q₀, 0) r →
      HasDerivAt (fun z : ℂ => verticalEvaluation d (leftGenerator s) (rightGenerator s)
        (S.leftTrace s) (S.rightTrace s) Q (y.1, z) p)
        (verticalEvaluation d (leftGenerator s) (rightGenerator s)
          (S.leftTrace s) (S.rightTrace s) Q y (direction (verticalIndex s) p)) y.2 := by
    intro p y hy
    exact (S.vertical_fields s).2.2 (Q y.1) y.2 (hdom y hy).2 p
  have hcolAt (i : Fin m) (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r) :
      ColumnAt (verticalOperator S s Q)
        (fun w => coefficientOperator (verticalIndex s)
          (verticalEvaluation d (leftGenerator s) (rightGenerator s)
            (S.leftTrace s) (S.rightTrace s) Q w))
        (fun q => b q i) y.1 y.2 (2 * ‖y.2‖ * S.verticalK s) := by
    have hy1 := (hdom y hy).1
    have hy2 := (hdom y hy).2
    have hbi : AnalyticAt ℂ (fun q => b q i) y.1 := analyticAt_pi_iff.mp (hb y.1 hy1) i
    exact vertical_columns d S Q (fun q => b q i) y.1 y.2 (hQ y.1 hy1) hbi
      (hbound y.1 hy1) hy2 s
  have hext := column_extension_on_ball (verticalIndex s)
    (verticalEvaluation d (leftGenerator s) (rightGenerator s)
      (S.leftTrace s) (S.rightTrace s) Q)
    (fun q => evaluation R (Q q)) (verticalOperator S s Q) b v q₀ r hr he hT h0_eval
    (fun i q hq p => hanchor i q (hparam hq) p)
    (fun i y hy => ⟨(hcolAt i y hy).1, (hcolAt i y hy).2.1, (hcolAt i y hy).2.2.1⟩)
  refine ⟨hr, hr0, hrS, (S.vertical_fields s).1, hext, ?_, h0_eval⟩
  intro y hy i
  have hc := (hcolAt i y hy).2.2.2
  simp only [extendedColumns, Fin.snoc_castSucc]
  exact hc

/-- Source-only uniform native append bridge: one strict Normal `d` and
`StageData d` precede all parameter spaces, previous stages and directions,
and `r = min r₀ S.radius` precedes all `Q` and `b`. -/
theorem exists_source_native_stage_extensions (R N : ℝ) (hR : 0 < R) (hN : 0 ≤ N) :
    ∃ d : StepDomain 2 horizontalBudget N R,
      d.radius * d.K^2 < R ∧ Normal d ∧
      ∃ S : StageData d,
        (∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
          (Q : G → Record R) (b : G → Column) (q : G) (z : ℂ),
          AnalyticAt ℂ Q q → AnalyticAt ℂ b q → ‖Q q‖ ≤ N → ‖z‖ < S.radius →
          HorizontalColumns d S Q b q z ∧ VerticalColumns d S Q b q z) ∧
        (∀ (r₀ : ℝ), 0 < r₀ →
          ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ S.radius ∧
            ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
              {m : ℕ} (Q : G → Record R) (b : G → Fin m → Column) (v : Fin m → G) (q₀ : G),
              AnalyticOnNhd ℂ Q (Metric.ball q₀ r₀) →
              AnalyticOnNhd ℂ b (Metric.ball q₀ r₀) →
              (∀ q ∈ Metric.ball q₀ r₀, ‖Q q‖ ≤ N) →
              (∀ (i : Fin m) q, q ∈ Metric.ball q₀ r₀ → ∀ p,
                directional (v i) (fun w => evaluation R (Q w) p) q =
                  ∑ k : Fin 10, b q i k * evaluation R (Q q) (direction k p)) →
              (∀ a : Index,
                ExtensionLaw (horizontalIndex a) (horizontalEvaluation d a Q) b v q₀
                  (extendedColumns (horizontalIndex a) (horizontalOperator S a Q) b) r ∧
                (∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ i : Fin m,
                  ‖extendedColumns (horizontalIndex a) (horizontalOperator S a Q) b y i.castSucc‖ ≤
                    2 * ‖b y.1 i‖ ∧
                  ‖extendedColumns (horizontalIndex a) (horizontalOperator S a Q) b y i.castSucc -
                    b y.1 i‖ ≤ 2 * ‖y.2‖ * S.horizontalK * ‖b y.1 i‖) ∧
                (∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
                  horizontalEvaluation d a Q (q, 0) p = evaluation R (Q q) p)) ∧
              (∀ s : Slot,
                tangentAction (leftGenerator s) (rightGenerator s) = verticalFrame s ∧
                ExtensionLaw (verticalIndex s)
                  (verticalEvaluation d (leftGenerator s) (rightGenerator s)
                    (S.leftTrace s) (S.rightTrace s) Q)
                  b v q₀
                  (extendedColumns (verticalIndex s) (verticalOperator S s Q) b) r ∧
                (∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ i : Fin m,
                  ‖extendedColumns (verticalIndex s) (verticalOperator S s Q) b y i.castSucc‖ ≤
                    2 * ‖b y.1 i‖ ∧
                  ‖extendedColumns (verticalIndex s) (verticalOperator S s Q) b y i.castSucc -
                    b y.1 i‖ ≤ 2 * ‖y.2‖ * S.verticalK s * ‖b y.1 i‖) ∧
                (∀ q ∈ Metric.ball q₀ r, ∀ p : RecordPolynomial,
                  verticalEvaluation d (leftGenerator s) (rightGenerator s)
                    (S.leftTrace s) (S.rightTrace s) Q (q, 0) p = evaluation R (Q q) p))) := by
  obtain ⟨d, hstrict, hnormal, ⟨S⟩⟩ := exists_native_stage_data R N hR hN
  refine ⟨d, hstrict, hnormal, S, ?_, ?_⟩
  · intro G _ _ Q b q z hQ hb hbound hz
    exact ⟨horizontal_columns d S Q b q z hQ hb hbound hz,
      vertical_columns d S Q b q z hQ hb hbound hz⟩
  · intro r₀ hr₀
    refine ⟨min r₀ S.radius, lt_min hr₀ S.radius_pos, min_le_left _ _, min_le_right _ _, ?_⟩
    intro G _ _ m Q b v q₀ hQ hb hbound hanchor
    refine ⟨fun a => ?_, fun s => ?_⟩
    · exact (horizontal_stage_extension d S a r₀ hr₀ Q b v q₀ hQ hb hbound hanchor).2.2.2
    · exact (vertical_stage_extension d hstrict S s r₀ hr₀ Q b v q₀ hQ hb hbound hanchor).2.2.2

end

end ProjectiveTwistorEinsteinGerms.IndependentColumnPullback
