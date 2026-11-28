module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_quotient_submersion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_contraction_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_vertical_flows_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeMetricRadical
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart OriginalNativeMetricRadical
open OriginalNativeHorizontalMetricPullback OriginalNativeQuotientMetric
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open AnalyticLocalFlow UniformNativeCartanFamily

private theorem norm_thetaProjection_le (x : Column) : ‖thetaProjection x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun a => ?_
  change ‖x (OriginalIndexSpinTenCoefficientBasisR1.tenSlotEquiv (Sum.inl a))‖ ≤ ‖x‖
  exact norm_le_pi_norm x _

private theorem norm_horizontalProjection_le (x : Column) :
    ‖horizontalProjection x‖ ≤ ‖x‖ := by
  rw [horizontalProjection_eq_embedding]
  exact (embedding_norm_le _).trans (norm_thetaProjection_le x)

private theorem embedding_verticalSlot_zero (z : Point) (s : VerticalIndex) :
    embedding z (verticalSlot s) = 0 := by
  simp [embedding_apply, verticalSlot]

private theorem composite_embedding_eq
    (Φ : VerticalIndex → Column × ℂ → Column) (r : ℝ)
    (hInit : ∀ s, ∀ x ∈ Metric.ball (0 : Column) r, Φ s (x, 0) = x)
    (z : Point) (hz : embedding z ∈ Metric.ball (0 : Column) r) (ss : List VerticalIndex) :
    composite Φ ss (embedding z) = embedding z := by
  induction ss with
  | nil =>
    change horizontalProjection (embedding z) = embedding z
    rw [horizontalProjection_eq_embedding, thetaProjection_embedding]
  | cons s ss ih =>
    change Φ s (composite Φ ss (embedding z), embedding z (verticalSlot s)) = embedding z
    rw [ih, embedding_verticalSlot_zero z s, hInit s (embedding z) hz]

private theorem composite_uniform_estimates {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (Ω : Set Q) (rVertFlow r0 : ℝ) (h16 : 16 * r0 ≤ rVertFlow)
    (ΦVert : VerticalIndex → Q × (Column × ℂ) → Column)
    (hAn : ∀ s, AnalyticOnNhd ℂ (ΦVert s) (Ω ×ˢ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow))
    (hDisp : ∀ s, ∀ q ∈ Ω, ∀ p ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow,
      ‖ΦVert s (q, p) - p.1‖ ≤ 2 * ‖p.2‖)
    (ss : List VerticalIndex) (hlen : ss.length ≤ 6) :
    AnalyticOnNhd ℂ (fun v : Q × Column => composite (fun s p => ΦVert s (v.1, p)) ss v.2)
      (Ω ×ˢ Metric.ball (0 : Column) r0) ∧
    ∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) r0,
      Admissible (fun s p => ΦVert s (q, p)) rVertFlow ss x ∧
      ‖composite (fun s p => ΦVert s (q, p)) ss x‖ ≤ (1 + 2 * (ss.length : ℝ)) * ‖x‖ := by
  induction ss with
  | nil =>
    refine ⟨fun v _ => (horizontalProjection.analyticAt v.2).comp analyticAt_snd, ?_⟩
    intro q _ x _
    refine ⟨True.intro, ?_⟩
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, one_mul]
    exact norm_horizontalProjection_le x
  | cons s ss ih =>
    have hlen' : ss.length ≤ 6 := by simp at hlen; omega
    have hlen5 : ss.length ≤ 5 := by simp at hlen; omega
    obtain ⟨hTailAn, hTail⟩ := ih hlen'
    have hPairMem : ∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) r0,
        (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s)) ∈
          Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow := by
      intro q hq x hx
      have hxNorm : ‖x‖ < r0 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hT := (hTail q hq x hx).2
      have hlen5R : (ss.length : ℝ) ≤ 5 := by exact_mod_cast hlen5
      rw [Metric.mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero, Prod.norm_def]
      refine max_lt ?_ ?_
      · calc ‖composite (fun t p => ΦVert t (q, p)) ss x‖
            ≤ (1 + 2 * (ss.length : ℝ)) * ‖x‖ := hT
          _ ≤ 11 * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < 11 * r0 := by linarith
          _ ≤ rVertFlow := by linarith [norm_nonneg x]
      · exact (norm_le_pi_norm x (verticalSlot s)).trans_lt (by linarith [norm_nonneg x])
    refine ⟨?_, ?_⟩
    · intro v hv
      have hPm := hPairMem v.1 hv.1 v.2 hv.2
      have hSlot : AnalyticAt ℂ (fun w : Q × Column => w.2 (verticalSlot s)) v :=
        ((ContinuousLinearMap.proj (verticalSlot s) : Column →L[ℂ] ℂ).analyticAt v.2).comp
          analyticAt_snd
      have hArg : AnalyticAt ℂ
          (fun w : Q × Column =>
            (w.1, (composite (fun t p => ΦVert t (w.1, p)) ss w.2, w.2 (verticalSlot s)))) v :=
        analyticAt_fst.prod ((hTailAn v hv).prod hSlot)
      exact AnalyticAt.comp (g := ΦVert s)
        (f := fun w : Q × Column =>
          (w.1, (composite (fun t p => ΦVert t (w.1, p)) ss w.2, w.2 (verticalSlot s))))
        (hAn s _ ⟨hv.1, hPm⟩) hArg
    · intro q hq x hx
      have hPm := hPairMem q hq x hx
      have hT := hTail q hq x hx
      refine ⟨⟨hT.1, hPm⟩, ?_⟩
      have hd := hDisp s q hq _ hPm
      have hSlotLe : ‖x (verticalSlot s)‖ ≤ ‖x‖ := norm_le_pi_norm x (verticalSlot s)
      have hTri : ‖ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s)))‖ ≤
          ‖composite (fun t p => ΦVert t (q, p)) ss x‖ +
            ‖ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s))) -
              composite (fun t p => ΦVert t (q, p)) ss x‖ := by
        have heq := sub_add_cancel
          (ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s))))
          (composite (fun t p => ΦVert t (q, p)) ss x)
        calc ‖ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s)))‖
            = ‖(ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s))) -
                composite (fun t p => ΦVert t (q, p)) ss x) +
                composite (fun t p => ΦVert t (q, p)) ss x‖ := congrArg norm heq.symm
          _ ≤ _ := by rw [add_comm]; exact norm_add_le _ _
      simp only [List.length_cons, Nat.cast_succ]
      change ‖ΦVert s (q, (composite (fun t p => ΦVert t (q, p)) ss x, x (verticalSlot s)))‖ ≤ _
      linarith [hT.2, hd, hSlotLe]

private theorem clm_right_inv_implies_left_inv (A B : Column →L[ℂ] Column)
    (hAB : A.comp B = ContinuousLinearMap.id ℂ Column) :
    B.comp A = ContinuousLinearMap.id ℂ Column := by
  let M : Matrix (Fin 10) (Fin 10) ℂ := Matrix.of fun i j => A (Pi.single j 1) i
  let N : Matrix (Fin 10) (Fin 10) ℂ := Matrix.of fun i j => B (Pi.single j 1) i
  have hApply (L : Column →L[ℂ] Column) (v : Column) :
      L v = (Matrix.of fun i j => L (Pi.single j 1) i).mulVec v := by
    have hv : v = ∑ j : Fin 10, v j • (Pi.single j (1 : ℂ) : Column) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    apply Finset.sum_congr rfl; intro j _; ring
  have hMN : M * N = 1 := by
    ext i j
    have h1 := congrArg (fun L : Column →L[ℂ] Column => L (Pi.single j 1) i) hAB
    change A (B (Pi.single j 1)) i = (Pi.single j (1 : ℂ) : Column) i at h1
    rw [hApply A (B (Pi.single j 1)), hApply B (Pi.single j 1), Matrix.mulVec_mulVec] at h1
    simpa only [M, N, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, Matrix.one_apply] using h1
  have hUnit := Matrix.isUnit_det_of_right_inverse hMN
  have hEq : N = M⁻¹ := (left_inv_eq_right_inv (Matrix.nonsing_inv_mul M hUnit) hMN).symm
  have hNM : N * M = 1 := by
    rw [hEq]
    exact Matrix.nonsing_inv_mul M hUnit
  ext v i
  change B (A v) i = v i
  rw [hApply B (A v), hApply A v, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]

theorem S_6_1_uniform_quotient_submersion_v1_v1
    (hInv : T_6_1_uniform_contraction_inverse_v1)
    (hVert : T_6_1_uniform_vertical_flows_v1) :
    T_6_1_uniform_quotient_submersion_v1 := by
  intro R M S ρSlice hρPos hρInv hSliceSmall Q _ _ _ Ω Z hΩ hZ hZM
  obtain ⟨rVertFlow, hrVPos, hrVHalf, hBuild⟩ := hVert R M S
  have hrVInv : rVertFlow ≤ S.invRadius := hrVHalf.trans (half_le_self S.invRadius_pos.le)
  obtain ⟨ΦVert, hΦAn, hΦProps⟩ := hBuild Q Ω Z hΩ hZ hZM
  let r0 : ℝ := rVertFlow / 16
  have hr0Pos : 0 < r0 := by dsimp [r0]; positivity
  have h16 : 16 * r0 ≤ rVertFlow := by dsimp [r0]; linarith
  let eQuot : Q × Column → Column :=
    fun v => composite (fun s p => ΦVert s (v.1, p)) verticalOrder v.2
  have hLenVO : verticalOrder.length ≤ 6 := by decide
  obtain ⟨heQuotAn0, heQuotEst0⟩ :=
    composite_uniform_estimates Ω rVertFlow r0 h16 ΦVert hΦAn
      (fun s q hq p hp => ((hΦProps q hq (hZM q hq) s).2 p hp).2.1)
      verticalOrder hLenVO
  -- Marked derivative of eQuot (q, ·) at 0 is id
  have heQuotMark (q : Q) (hq : q ∈ Ω) :
      eQuot (q, 0) = 0 ∧
      HasFDerivAt (fun z => eQuot (q, z)) (ContinuousLinearMap.id ℂ Column) 0 := by
    have hZq := hZM q hq
    let C := S.chart (Z q) hZq
    have hΦqAn (s : VerticalIndex) : AnalyticAt ℂ (fun w => ΦVert s (q, w)) (0, 0) :=
      (hΦAn s (q, (0, 0)) ⟨hq, Metric.mem_ball_self hrVPos⟩).comp
        (analyticAt_const.prod analyticAt_id)
    have hΦq0 (s : VerticalIndex) : ΦVert s (q, (0, 0)) = 0 :=
      (hΦProps q hq hZq s).1 0 (Metric.mem_ball_self hrVPos)
    have hΦqD (s : VerticalIndex) (u : Column) (t : ℂ) :
        fderiv ℂ (fun w => ΦVert s (q, w)) (0, 0) (u, t) = u + t • Pi.single (verticalSlot s) 1 := by
      have hInitD : ∀ u : Column, fderiv ℂ (fun w => ΦVert s (q, w)) (0, 0) (u, 0) = u := by
        intro u
        have hd := spatial_initial_derivative (fun w => ΦVert s (q, w)) 0 rVertFlow
          (hΦProps q hq hZq s).1 0 (Metric.mem_ball_self hrVPos)
        rw [← spatial_fderiv_apply (fun w => ΦVert s (q, w)) (0, 0)
          (hΦqAn s).differentiableAt u, hd]
        rfl
      exact marked_joint_derivative C s (fun w => ΦVert s (q, w)) (hΦqAn s).differentiableAt
        (hΦq0 s) hInitD (((hΦProps q hq hZq s).2 (0, 0) (Metric.mem_ball_self hrVPos)).2.2.1) u t
    refine ⟨composite_zero (fun s p => ΦVert s (q, p)) hΦq0 verticalOrder, ?_⟩
    have hFD := hasFDerivAt_composite (fun s p => ΦVert s (q, p)) hΦqAn hΦq0 hΦqD verticalOrder
    rw [compositeDifferential_verticalOrder C] at hFD
    exact hFD
  -- Apply Part 1 of Contraction Inverse to get uniform rChart with ‖D eQuot - id‖ ≤ 1/2
  let rChart : ℝ := min (r0 / 4) (r0 ^ 2 / (64 * (max (14 * r0) 0 + 1)))
  have hrChartPos : 0 < rChart := by dsimp [rChart]; positivity
  have hrChartLe0 : rChart ≤ r0 := (min_le_left _ _).trans (by linarith)
  have hrChartV : rChart ≤ rVertFlow := hrChartLe0.trans (by linarith)
  have heQuotAn : AnalyticOnNhd ℂ eQuot (Ω ×ˢ Metric.ball (0 : Column) rChart) :=
    heQuotAn0.mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hrChartLe0 hp.2⟩)
  have heQuotLip : ∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Column) rChart,
      ‖fderiv ℂ (fun z => eQuot (q, z)) x - ContinuousLinearMap.id ℂ Column‖ ≤ 1 / 2 := by
    intro q hq x hx
    let φ : Column → Column := fun z => eQuot (q, z) - z
    have hφAn : AnalyticOnNhd ℂ φ (Metric.ball (0 : Column) r0) := fun z hz =>
      ((heQuotAn0 (q, z) ⟨hq, hz⟩).comp (analyticAt_const.prod analyticAt_id)).sub analyticAt_id
    have hφBnd : ∀ z ∈ Metric.ball (0 : Column) r0, ‖φ z‖ ≤ 14 * r0 := by
      intro z hz
      have hzNorm : ‖z‖ < r0 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      have hez := (heQuotEst0 q hq z hz).2
      have hlen6 : (verticalOrder.length : ℝ) = 6 := by
        exact_mod_cast (by decide : verticalOrder.length = 6)
      rw [hlen6] at hez
      dsimp [φ]
      calc ‖eQuot (q, z) - z‖ ≤ ‖eQuot (q, z)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ (1 + 2 * 6) * ‖z‖ + ‖z‖ := add_le_add hez le_rfl
        _ = 14 * ‖z‖ := by ring
        _ ≤ 14 * r0 := by linarith
    have hφD0 : fderiv ℂ φ 0 = 0 := by
      have hD : HasFDerivAt φ (ContinuousLinearMap.id ℂ Column - ContinuousLinearMap.id ℂ Column) 0 :=
        (heQuotMark q hq).2.sub (hasFDerivAt_id (0 : Column))
      simpa only [sub_self] using hD.fderiv
    have hB := hInv.1 Column r0 (14 * r0) φ hr0Pos hφAn hφBnd hφD0 x hx
    have hEq : fderiv ℂ φ x =
        fderiv ℂ (fun z => eQuot (q, z)) x - ContinuousLinearMap.id ℂ Column := by
      have hSlice : DifferentiableAt ℂ (fun z => eQuot (q, z)) x :=
        ((heQuotAn (q, x) ⟨hq, hx⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      exact (hSlice.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    rwa [← hEq]
  -- Apply Part 2 of Contraction Inverse to construct eQuotInv
  obtain ⟨eQuotInv, heQuotInvAn0, heQuotInvProps⟩ :=
    hInv.2 Q Column Ω rChart eQuot hΩ hrChartPos heQuotAn (fun q hq => (heQuotMark q hq).1) heQuotLip
  -- Choose uniform rSubm and rSliceSubm
  let rSubm : ℝ := min (rChart / 4) (ρSlice / 2)
  have hrSubmPos : 0 < rSubm := lt_min (by positivity) (by positivity)
  have hrSubmC4 : rSubm ≤ rChart / 4 := min_le_left _ _
  have hrSubmRho2 : rSubm ≤ ρSlice / 2 := min_le_right _ _
  have hrSubmInv : rSubm ≤ S.invRadius :=
    hrSubmC4.trans ((by linarith : rChart / 4 ≤ rChart).trans (hrChartV.trans hrVInv))
  let rSliceSubm : ℝ := min (rSubm / 2) (min (rChart / 8) ρSlice)
  have hrSlicePos : 0 < rSliceSubm := lt_min (by positivity) (lt_min (by positivity) hρPos)
  have hrSliceSubm : rSliceSubm ≤ rSubm := (min_le_left _ _).trans (by linarith)
  have hrSliceC8 : rSliceSubm ≤ rChart / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hrSliceChart : rSliceSubm ≤ rChart := hrSliceC8.trans (by linarith)
  have hrSliceRho : rSliceSubm ≤ ρSlice := (min_le_right _ _).trans (min_le_right _ _)
  let qQuot : Q × Column → Point := fun v => thetaProjection (eQuotInv v)
  have heQuotInvAn : AnalyticOnNhd ℂ eQuotInv (Ω ×ˢ Metric.ball (0 : Column) rSubm) :=
    heQuotInvAn0.mono (fun _ hp => ⟨hp.1, Metric.ball_subset_ball hrSubmC4 hp.2⟩)
  have hqQuotAn : AnalyticOnNhd ℂ qQuot (Ω ×ˢ Metric.ball (0 : Column) rSubm) := fun v hv =>
    (thetaProjection.analyticAt (eQuotInv v)).comp (heQuotInvAn v hv)
  refine ⟨rVertFlow, rChart, rSubm, rSliceSubm, ΦVert, eQuot, eQuotInv, qQuot,
    hrVPos, hrVInv, hrChartPos, hrChartV, hrSubmPos, hrSubmInv,
    hrSlicePos, hrSliceRho, hrSliceChart, hrSliceSubm,
    hΦAn, heQuotAn, heQuotInvAn, hqQuotAn, ?_, ?_, ?_⟩
  -- Uniform L^∞ bound on eQuot
  · intro q hq x hx
    have hEst := (heQuotEst0 q hq x (Metric.ball_subset_ball hrChartLe0 hx)).2
    have hlen6 : (verticalOrder.length : ℝ) = 6 := by
      exact_mod_cast (by decide : verticalOrder.length = 6)
    rw [hlen6] at hEst
    have hxNorm : ‖x‖ < rChart := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    linarith
  -- Uniform L^∞ bounds on eQuotInv and qQuot
  · intro q hq y hy
    have hInvY := (heQuotInvProps q hq).2.2.1 y (Metric.ball_subset_ball hrSubmC4 hy)
    have hyNorm : ‖y‖ < rSubm := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have hIchart : ‖eQuotInv (q, y)‖ < rChart / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hInvY.2.1
    refine ⟨by linarith, ?_⟩
    dsimp [qQuot]
    calc ‖thetaProjection (eQuotInv (q, y))‖ ≤ ‖eQuotInv (q, y)‖ := norm_thetaProjection_le _
      _ ≤ 2 * ‖y‖ := hInvY.1
      _ ≤ 2 * rSubm := by linarith
      _ ≤ ρSlice := by linarith
  -- Pointwise geometric properties for each q ∈ Ω
  · intro q hq hZq
    let C := S.chart (Z q) hZq
    obtain ⟨hInv0, hInvD0, hInvRight, hInvLeft⟩ := heQuotInvProps q hq
    have hΦqProps := hΦProps q hq hZq
    have hE0 := (heQuotMark q hq).1
    have hED0 := (heQuotMark q hq).2
    have hQ0 : qQuot (q, 0) = 0 := by simp [qQuot, hInv0]
    -- Helper: eQuot (q, x) ∈ ball 0 rSubm for x ∈ ball 0 rSliceSubm
    have hEInSubm : ∀ x ∈ Metric.ball (0 : Column) rSliceSubm,
        eQuot (q, x) ∈ Metric.ball (0 : Column) rSubm := by
      intro x hx
      have hxC : x ∈ Metric.ball (0 : Column) rChart := Metric.ball_subset_ball hrSliceChart hx
      have hxNorm : ‖x‖ < rSliceSubm := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hSub : ‖eQuot (q, x) - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
        -- Use derivative bound on eQuot - id along segment from 0 to x
        let φ : Column → Column := fun z => eQuot (q, z) - z
        have hSlice (z : Column) (hz : z ∈ Metric.ball (0 : Column) rChart) :
            DifferentiableAt ℂ (fun w => eQuot (q, w)) z :=
          ((heQuotAn (q, z) ⟨hq, hz⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
        have hφDiff (z : Column) (hz : z ∈ Metric.ball (0 : Column) rChart) :
            DifferentiableAt ℂ φ z := (hSlice z hz).sub differentiableAt_id
        have hφB (z : Column) (hz : z ∈ Metric.ball (0 : Column) rChart) :
            ‖fderiv ℂ φ z‖ ≤ 1 / 2 := by
          have hfd : fderiv ℂ φ z =
              fderiv ℂ (fun w => eQuot (q, w)) z - ContinuousLinearMap.id ℂ Column :=
            ((hSlice z hz).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
          rw [hfd]
          exact heQuotLip q hq z hz
        -- Mean value theorem on convex ball 0 rChart via real segment
        let γ : ℝ → Column := fun t => φ ((t : ℂ) • x)
        have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
            (t : ℂ) • x ∈ Metric.ball (0 : Column) rChart := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg ht.1]
          have : ‖x‖ < rChart := by simpa only [Metric.mem_ball, dist_zero_right] using hxC
          calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ < rChart := by rw [one_mul]; exact this
        have hpath (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ) • x) x t := by
          have h := (hasDerivAt_id t).smul_const x
          simp only [one_smul] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => by dsimp only [id]; rw [Complex.coe_smul])
        have hγD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
            HasDerivWithinAt γ (fderiv ℂ φ ((t : ℂ) • x) x) (Set.Icc (0 : ℝ) 1) t := by
          change HasDerivWithinAt (φ ∘ fun u : ℝ => (u : ℂ) • x) (fderiv ℂ φ ((t : ℂ) • x) x) (Set.Icc (0 : ℝ) 1) t
          exact (((hφDiff _ (hseg t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
            (hpath t)).hasDerivWithinAt
        have hγB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
            ‖fderiv ℂ φ ((t : ℂ) • x) x‖ ≤ (1 / 2 : ℝ) * ‖x‖ :=
          ((fderiv ℂ φ _).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hφB _ (hseg t ht)) (norm_nonneg _))
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγD hγB
          (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
          (Set.right_mem_Icc.mpr zero_le_one)
        have hγ0 : γ 0 = 0 := by simp [γ, φ, hE0]
        have hγ1 : γ 1 = eQuot (q, x) - x := by simp [γ, φ]
        rw [hγ1, hγ0, sub_zero, sub_zero, norm_one, mul_one] at hmvt
        exact hmvt
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖eQuot (q, x)‖ ≤ ‖x‖ + ‖eQuot (q, x) - x‖ := by
        have heq := add_sub_cancel x (eQuot (q, x))
        calc ‖eQuot (q, x)‖ = ‖x + (eQuot (q, x) - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖eQuot (q, x) - x‖ := norm_add_le _ _
      have hrS2 : rSliceSubm ≤ rSubm / 2 := min_le_left _ _
      linarith
    refine ⟨?_, fun _ => rfl, fun _ => rfl, hE0, hED0, hInv0, hInvD0 hED0, hQ0,
      ?_, ?_, ?_, ?_, ?_⟩
    -- Six vertical flows
    · intro s
      refine ⟨(hΦqProps s).1, fun p hp => ?_⟩
      obtain ⟨hStay, _, hODE, hMet⟩ := (hΦqProps s).2 p hp
      exact ⟨hStay, hODE, hMet⟩
    -- Admissibility on ball 0 rChart
    · intro x hx
      exact (heQuotEst0 q hq x (Metric.ball_subset_ball hrChartLe0 hx)).1
    -- Right inverse on ball 0 rSubm
    · intro y hy
      obtain ⟨_, hBall, hEq⟩ := hInvRight y (Metric.ball_subset_ball hrSubmC4 hy)
      exact ⟨Metric.ball_subset_ball (by linarith) hBall, hEq⟩
    -- Left inverse & vertical-flow trivialization on ball 0 rSliceSubm
    · intro x hx
      have hIn := hEInSubm x hx
      have hL := (hInvLeft x (Metric.ball_subset_ball hrSliceC8 hx)).2
      refine ⟨hIn, hL, ?_⟩
      dsimp [qQuot]
      rw [hL]
    -- Horizontal slice section on ball 0 rSliceSubm
    · intro z hz
      have hEmbSlice : embedding z ∈ Metric.ball (0 : Column) rSliceSubm := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (embedding_norm_le z).trans_lt
          (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
      have hEmbSubm : embedding z ∈ Metric.ball (0 : Column) rSubm :=
        Metric.ball_subset_ball hrSliceSubm hEmbSlice
      have hEmbV : embedding z ∈ Metric.ball (0 : Column) rVertFlow :=
        Metric.ball_subset_ball (hrSliceChart.trans hrChartV) hEmbSlice
      have hFix : eQuot (q, embedding z) = embedding z :=
        composite_embedding_eq (fun s p => ΦVert s (q, p)) rVertFlow
          (fun s => (hΦqProps s).1) z hEmbV verticalOrder
      have hL := (hInvLeft (embedding z) (Metric.ball_subset_ball hrSliceC8 hEmbSlice)).2
      rw [hFix] at hL
      refine ⟨hEmbSubm, ?_⟩
      dsimp [qQuot]
      rw [hL, thetaProjection_embedding]
    -- Submersion, exact kernel, vertical-field annihilation, and metric descent on ball 0 rSubm
    · intro y hy
      let x := eQuotInv (q, y)
      obtain ⟨hNormX, hxBall2, hRightEq⟩ := hInvRight y (Metric.ball_subset_ball hrSubmC4 hy)
      have hxChart : x ∈ Metric.ball (0 : Column) rChart :=
        Metric.ball_subset_ball (by linarith) hxBall2
      have hQyRho : qQuot (q, y) ∈ Metric.ball (0 : Point) ρSlice := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [qQuot]
        have hyNorm : ‖y‖ < rSubm := by simpa only [Metric.mem_ball, dist_zero_right] using hy
        calc ‖thetaProjection x‖ ≤ ‖x‖ := norm_thetaProjection_le x
          _ ≤ 2 * ‖y‖ := hNormX
          _ < 2 * rSubm := by linarith
          _ ≤ ρSlice := by linarith
      have hEDiff : DifferentiableAt ℂ (fun z => eQuot (q, z)) x :=
        ((heQuotAn (q, x) ⟨hq, hxChart⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hIDiff : DifferentiableAt ℂ (fun z => eQuotInv (q, z)) y :=
        ((heQuotInvAn (q, y) ⟨hq, hy⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
      have hCompRight : (fderiv ℂ (fun z => eQuot (q, z)) x).comp
          (fderiv ℂ (fun z => eQuotInv (q, z)) y) = ContinuousLinearMap.id ℂ Column := by
        have hEv : (fun z => eQuot (q, eQuotInv (q, z))) =ᶠ[𝓝 y] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw
          exact (hInvRight w (Metric.ball_subset_ball hrSubmC4 hw)).2.2
        have hC := hEDiff.hasFDerivAt.comp y hIDiff.hasFDerivAt
        have hId := (hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq hEv
        exact hC.unique hId
      have hCompLeft : (fderiv ℂ (fun z => eQuotInv (q, z)) y).comp
          (fderiv ℂ (fun z => eQuot (q, z)) x) = ContinuousLinearMap.id ℂ Column :=
        clm_right_inv_implies_left_inv _ _ hCompRight
      have hQDeriv : fderiv ℂ (fun z => qQuot (q, z)) y =
          thetaProjection.comp (fderiv ℂ (fun z => eQuotInv (q, z)) y) :=
        (thetaProjection.hasFDerivAt.comp y hIDiff.hasFDerivAt).fderiv
      have hSurj : Function.Surjective (fderiv ℂ (fun z => qQuot (q, z)) y) := by
        intro w
        refine ⟨fderiv ℂ (fun z => eQuot (q, z)) x (embedding w), ?_⟩
        rw [hQDeriv, ContinuousLinearMap.comp_apply]
        have hL := congrArg (fun L : Column →L[ℂ] Column => L (embedding w)) hCompLeft
        change fderiv ℂ (fun z => eQuotInv (q, z)) y
            (fderiv ℂ (fun z => eQuot (q, z)) x (embedding w)) = embedding w at hL
        rw [hL, thetaProjection_embedding]
      have hDescent : ∀ u v : Column,
          nativeMetric C y u v =
            MetricFrameOperations.pair (actualMetric C (qQuot (q, y)))
              (fderiv ℂ (fun z => qQuot (q, z)) y u)
              (fderiv ℂ (fun z => qQuot (q, z)) y v) := by
        intro u v
        have hΦqAn (s : VerticalIndex) :
            AnalyticOnNhd ℂ (fun w => ΦVert s (q, w)) (Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow) :=
          fun w hw => (hΦAn s (q, w) ⟨hq, hw⟩).comp (analyticAt_const.prod analyticAt_id)
        have hAdmX : Admissible (fun s p => ΦVert s (q, p)) rVertFlow verticalOrder x :=
          (heQuotEst0 q hq x (Metric.ball_subset_ball hrChartLe0 hxChart)).1
        have hPull := metric_pullback_to_actualMetric C (fun s p => ΦVert s (q, p)) rVertFlow
          hΦqAn (fun s p hp => ((hΦqProps s).2 p hp).2.2.1)
          (fun s p hp => ((hΦqProps s).2 p hp).2.2.2)
          verticalOrder x hAdmX
          (fderiv ℂ (fun z => eQuotInv (q, z)) y u) (fderiv ℂ (fun z => eQuotInv (q, z)) y v)
        have hRu : fderiv ℂ (fun z => eQuot (q, z)) x
            (fderiv ℂ (fun z => eQuotInv (q, z)) y u) = u :=
          congrArg (fun L : Column →L[ℂ] Column => L u) hCompRight
        have hRv : fderiv ℂ (fun z => eQuot (q, z)) x
            (fderiv ℂ (fun z => eQuotInv (q, z)) y v) = v :=
          congrArg (fun L : Column →L[ℂ] Column => L v) hCompRight
        change nativeMetric C (eQuot (q, x))
            (fderiv ℂ (fun z => eQuot (q, z)) x (fderiv ℂ (fun z => eQuotInv (q, z)) y u))
            (fderiv ℂ (fun z => eQuot (q, z)) x (fderiv ℂ (fun z => eQuotInv (q, z)) y v)) = _
          at hPull
        rw [hRightEq, hRu, hRv] at hPull
        simpa only [qQuot, hQDeriv, ContinuousLinearMap.comp_apply] using hPull
      have hCoSmall : ‖1 - coframe C y‖ < (1 / 2 : ℝ) :=
        ((S.uniform_inverse (Z q) hZq).2 y (Metric.ball_subset_ball hrSubmInv hy)).1
      have hKer : ∀ u : Column, fderiv ℂ (fun z => qQuot (q, z)) y u = 0 ↔ theta C y u = 0 :=
        fun u => quotient_kernel_iff C (fun z => qQuot (q, z)) y hSurj
          (hSliceSmall (Z q) hZq (qQuot (q, y)) hQyRho)
          (fun w => nativeMetric_radical_iff C y w hCoSmall) hDescent u
      have hVertZero : ∀ B : Matrix Index Index ℂ, EtaSkew B →
          fderiv ℂ (fun z => qQuot (q, z)) y (verticalField C B y) = 0 := by
        intro B hB
        exact (hKer (verticalField C B y)).mpr (theta_vertical C B hB y hCoSmall)
      exact ⟨hQyRho, hSurj, hKer, hVertZero, hDescent⟩

end ProjectiveTwistorEinsteinGerms.Cards
