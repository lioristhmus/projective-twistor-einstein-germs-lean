module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_swap_transport
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Metric Filter
open scoped BigOperators Matrix Topology

private def sSwapCLM : Point →L[ℂ] Point :=
  ({ toFun := spinSwapPoint
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] Point).toContinuousLinearMap

private theorem sSwapCLM_apply (x : Point) : sSwapCLM x = spinSwapPoint x := rfl

private theorem s_swapIdx_invol (i : Index) : spinSwapIdx (spinSwapIdx i) = i := by
  rcases i with ⟨A, A'⟩; rfl

private theorem s_swapPoint_invol (x : Point) : spinSwapPoint (spinSwapPoint x) = x := by
  funext i; exact congrArg x (s_swapIdx_invol i)

private theorem s_swapPoint_zero : spinSwapPoint 0 = 0 := rfl

private theorem s_sum_swapIdx (g : Index → ℂ) :
    (∑ i : Index, g (spinSwapIdx i)) = ∑ i : Index, g i :=
  Equiv.sum_comp spinSwapEquiv g

private theorem s_sum2_swapIdx (g : Index → Index → ℂ) :
    (∑ i : Index, ∑ j : Index, g (spinSwapIdx i) (spinSwapIdx j)) =
      ∑ i : Index, ∑ j : Index, g i j :=
  (s_sum_swapIdx (fun i => ∑ j : Index, g i (spinSwapIdx j))).trans
    (Finset.sum_congr rfl fun i _ => s_sum_swapIdx (fun j => g i j))

private theorem s_sum4_swapIdx (g : Index → Index → Index → Index → ℂ) :
    (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
      g (spinSwapIdx i) (spinSwapIdx j) (spinSwapIdx k) (spinSwapIdx l)) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, g i j k l :=
  (s_sum2_swapIdx (fun i j => ∑ k : Index, ∑ l : Index, g i j (spinSwapIdx k) (spinSwapIdx l))).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => s_sum2_swapIdx (fun k l => g i j k l))

private theorem s_norm_swapPoint (x : Point) : ‖spinSwapPoint x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; exact norm_le_pi_norm x (spinSwapIdx i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have h1 := norm_le_pi_norm (spinSwapPoint x) (spinSwapIdx i)
    simpa only [spinSwapPoint, s_swapIdx_invol] using h1

private theorem s_mem_ball_swapPoint {ρ : ℝ} {x : Point} :
    spinSwapPoint x ∈ ball (0 : Point) ρ ↔ x ∈ ball (0 : Point) ρ := by
  simp only [mem_ball_zero_iff, s_norm_swapPoint]

private theorem s_swapMatrix_eq_reindex (M : Matrix Index Index ℂ) :
    spinSwapMatrix M = Matrix.reindex spinSwapEquiv spinSwapEquiv M := by
  ext i j; rfl

private theorem s_swapMatrix_det (M : Matrix Index Index ℂ) :
    (spinSwapMatrix M).det = M.det := by
  rw [s_swapMatrix_eq_reindex, Matrix.det_reindex_self]

private theorem s_swapMatrix_mul (M N : Matrix Index Index ℂ) :
    spinSwapMatrix (M * N) = spinSwapMatrix M * spinSwapMatrix N := by
  ext i j
  simp only [spinSwapMatrix, Matrix.mul_apply]
  exact (s_sum_swapIdx (fun k => M (spinSwapIdx i) k * N k (spinSwapIdx j))).symm

private theorem s_swapMatrix_transpose (M : Matrix Index Index ℂ) :
    (spinSwapMatrix M)ᵀ = spinSwapMatrix Mᵀ := rfl

private theorem s_swapMatrix_one : spinSwapMatrix (1 : Matrix Index Index ℂ) = 1 := by
  ext i j
  simp only [spinSwapMatrix, Matrix.one_apply]
  have hiff : spinSwapIdx i = spinSwapIdx j ↔ i = j := spinSwapEquiv.injective.eq_iff
  simp only [hiff]

private theorem s_swapMatrix_metric : spinSwapMatrix metric = metric := by
  ext ⟨A, A'⟩ ⟨B, B'⟩
  simp only [spinSwapMatrix, spinSwapIdx, metric]
  ring

private theorem s_swapMatrix_inv (M : Matrix Index Index ℂ) :
    (spinSwapMatrix M)⁻¹ = spinSwapMatrix M⁻¹ := by
  ext i j
  have hadj : (spinSwapMatrix M).adjugate i j = M.adjugate (spinSwapIdx i) (spinSwapIdx j) := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    have hupd : (spinSwapMatrix M).updateRow j (Pi.single i 1) =
        spinSwapMatrix (M.updateRow (spinSwapIdx j) (Pi.single (spinSwapIdx i) 1)) := by
      ext r c
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self, spinSwapMatrix, Pi.single_apply]
        have hiff : spinSwapIdx c = spinSwapIdx i ↔ c = i := spinSwapEquiv.injective.eq_iff
        simp only [hiff]
      · have hr' : spinSwapIdx r ≠ spinSwapIdx j := fun h => hr (spinSwapEquiv.injective h)
        simp only [Matrix.updateRow_ne hr, spinSwapMatrix, Matrix.updateRow_ne hr']
    rw [hupd, s_swapMatrix_det]
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, s_swapMatrix_det, hadj, spinSwapMatrix]

private theorem s_swapPoint_shift (x : Point) (i : Index) (t : ℂ) :
    spinSwapPoint (shift x i t) = shift (spinSwapPoint x) (spinSwapIdx i) t := by
  funext j
  simp only [spinSwapPoint, shift]
  have hiff : spinSwapIdx j = i ↔ j = spinSwapIdx i := by
    constructor
    · intro h; rw [← s_swapIdx_invol j, h]
    · intro h; rw [h, s_swapIdx_invol]
  simp only [hiff]

private theorem s_coordPartial_swap (i : Index) (f : Point → ℂ) (x : Point) :
    coordPartial i (fun y => f (spinSwapPoint y)) x =
      coordPartial (spinSwapIdx i) f (spinSwapPoint x) := by
  unfold coordPartial
  simp only [s_swapPoint_shift]

private theorem s_metricFirst_swap (h : MetricField) (x : Point) (i b c : Index) :
    metricFirst (spinSwapMetric h) x i b c =
      metricFirst h (spinSwapPoint x) (spinSwapIdx i) (spinSwapIdx b) (spinSwapIdx c) :=
  s_coordPartial_swap i (fun y => h y (spinSwapIdx b) (spinSwapIdx c)) x

private theorem s_lowerConnection_swap (h : MetricField) (x : Point) (a b d : Index) :
    lowerConnection (metricFirst (spinSwapMetric h) x) a b d =
      lowerConnection (metricFirst h (spinSwapPoint x)) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx d) := by
  simp only [lowerConnection, s_metricFirst_swap]

private theorem s_ordinaryInverse_swap (h : MetricField) (x : Point) :
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h) x =
      spinSwapMatrix (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (spinSwapPoint x)) :=
  s_swapMatrix_inv (h (spinSwapPoint x))

private theorem s_connection_swap (h : MetricField) (x : Point) (b c m : Index) :
    connection (spinSwapMetric h)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x b c m =
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx m) := by
  simp only [connection, Matrix.mulVec, dotProduct, s_ordinaryInverse_swap, spinSwapMatrix,
    s_lowerConnection_swap]
  exact s_sum_swapIdx (fun n =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (spinSwapPoint x) (spinSwapIdx m) n *
      lowerConnection (metricFirst h (spinSwapPoint x)) (spinSwapIdx b) (spinSwapIdx c) n)

private theorem s_raisedCurvature_swap (h : MetricField) (x : Point) (a b c m : Index) :
    raisedCurvature (spinSwapMetric h)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a b c m =
      raisedCurvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx m) := by
  unfold raisedCurvature
  have h1 : coordPartial a (fun y => connection (spinSwapMetric h)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) y b c m) x =
      coordPartial (spinSwapIdx a) (fun y => connection h
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        y (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx m)) (spinSwapPoint x) := by
    simp_rw [s_connection_swap]
    exact s_coordPartial_swap a
      (fun y => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        y (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx m)) x
  have h2 : coordPartial b (fun y => connection (spinSwapMetric h)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) y a c m) x =
      coordPartial (spinSwapIdx b) (fun y => connection h
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        y (spinSwapIdx a) (spinSwapIdx c) (spinSwapIdx m)) (spinSwapPoint x) := by
    simp_rw [s_connection_swap]
    exact s_coordPartial_swap b
      (fun y => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        y (spinSwapIdx a) (spinSwapIdx c) (spinSwapIdx m)) x
  have h3 : (∑ n : Index,
      (connection (spinSwapMetric h)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a n m *
        connection (spinSwapMetric h)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x b c n -
      connection (spinSwapMetric h)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x b n m *
        connection (spinSwapMetric h)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a c n)) =
      ∑ n : Index,
      (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx a) n (spinSwapIdx m) *
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx c) n -
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx b) n (spinSwapIdx m) *
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx c) n) := by
    simp_rw [s_connection_swap]
    exact s_sum_swapIdx (fun n =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx a) n (spinSwapIdx m) *
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx c) n -
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx b) n (spinSwapIdx m) *
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx c) n)
  rw [h1, h2, h3]

private theorem s_curvature_swap (h : MetricField) (x : Point) (a b c d : Index) :
    curvature (spinSwapMetric h)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a b c d =
      curvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx d) := by
  unfold curvature
  simp_rw [spinSwapMetric, spinSwapMatrix, s_raisedCurvature_swap]
  exact s_sum_swapIdx (fun m =>
    h (spinSwapPoint x) (spinSwapIdx d) m *
      raisedCurvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) m)

private theorem s_ricci_swap (h : MetricField) (x : Point) (b c : Index) :
    WaveMetricGeometry.ricci (spinSwapMetric h)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x b c =
      WaveMetricGeometry.ricci h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx c) := by
  unfold WaveMetricGeometry.ricci
  simp_rw [s_ordinaryInverse_swap, spinSwapMatrix, s_curvature_swap]
  exact s_sum2_swapIdx (fun a d =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h (spinSwapPoint x) a d *
      curvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) a (spinSwapIdx b) (spinSwapIdx c) d)

private theorem s_framedCurvature_swap (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (a b c d : Index) :
    framedCurvature (spinSwapMetric h) (spinSwapFrame E) x a b c d =
      framedCurvature h E (spinSwapPoint x)
        (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx d) := by
  unfold framedCurvature
  change (∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      curvature (spinSwapMetric h)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h))
          x a' b' c' d' *
        spinSwapFrame E x a' a * spinSwapFrame E x b' b *
        spinSwapFrame E x c' c * spinSwapFrame E x d' d) =
    ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      curvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (spinSwapPoint x) a' b' c' d' *
        E (spinSwapPoint x) a' (spinSwapIdx a) * E (spinSwapPoint x) b' (spinSwapIdx b) *
        E (spinSwapPoint x) c' (spinSwapIdx c) * E (spinSwapPoint x) d' (spinSwapIdx d)
  simp_rw [s_curvature_swap, spinSwapFrame, spinSwapMatrix]
  exact s_sum4_swapIdx (fun a' b' c' d' =>
    curvature h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (spinSwapPoint x) a' b' c' d' *
      E (spinSwapPoint x) a' (spinSwapIdx a) * E (spinSwapPoint x) b' (spinSwapIdx b) *
      E (spinSwapPoint x) c' (spinSwapIdx c) * E (spinSwapPoint x) d' (spinSwapIdx d))

private theorem s_scalarPart_swap (Λ : ℂ) (a b c d : Index) :
    OrderZeroCurvature.scalarPart Λ (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx d) =
      OrderZeroCurvature.scalarPart Λ a b c d := by
  have hm (i j : Index) : metric (spinSwapIdx i) (spinSwapIdx j) = metric i j :=
    congrArg (fun M : Matrix Index Index ℂ => M i j) s_swapMatrix_metric
  simp only [OrderZeroCurvature.scalarPart, hm]

private theorem s_weylPart_swap (Λ : ℂ) (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (a b c d : Index) :
    OrderZeroCurvature.weylPart Λ (framedCurvature (spinSwapMetric h) (spinSwapFrame E) x) a b c d =
      OrderZeroCurvature.weylPart Λ (framedCurvature h E (spinSwapPoint x))
        (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx c) (spinSwapIdx d) := by
  unfold OrderZeroCurvature.weylPart
  rw [s_framedCurvature_swap, s_scalarPart_swap]

private theorem s_analyticAt_comp_swap {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (spinSwapPoint x)) :
    AnalyticAt ℂ (fun y => f (spinSwapPoint y)) x :=
  hf.comp (g := f) (f := sSwapCLM) (sSwapCLM.analyticAt x)

private theorem s_tendsto_swap (x : Point) :
    Tendsto spinSwapPoint (𝓝 x) (𝓝 (spinSwapPoint x)) :=
  sSwapCLM.continuous.continuousAt.tendsto

/-- Proof of `T_7_2_swap_transport` (Block PB-3a): transports marked Einstein germs, marked normal
coordinates, radial orthonormal frames, fixed-mark isometries, and chiral Weyl spinors under
`spinSwap`. -/
theorem S_7_2_swap_transport_v1 : T_7_2_swap_transport := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `IsMarkedEinsteinGerm`
    intro Λ g ⟨hAn, hSym, h0, hEin⟩
    refine ⟨fun i j => s_analyticAt_comp_swap (f := fun y => g y (spinSwapIdx i) (spinSwapIdx j))
        (x := 0) (hAn (spinSwapIdx i) (spinSwapIdx j)),
      ?_, ?_, ?_⟩
    · have ht := s_tendsto_swap 0
      rw [s_swapPoint_zero] at ht
      filter_upwards [ht.eventually hSym] with x hx i j
      exact hx (spinSwapIdx i) (spinSwapIdx j)
    · change spinSwapMatrix (g (spinSwapPoint 0)) = metric
      rw [s_swapPoint_zero, h0, s_swapMatrix_metric]
    · have ht := s_tendsto_swap 0
      rw [s_swapPoint_zero] at ht
      filter_upwards [ht.eventually hEin] with x hx b c
      rw [s_ricci_swap]
      exact hx (spinSwapIdx b) (spinSwapIdx c)
  · -- 2. `IsMarkedNormalEinsteinOn`
    intro Λ h ρ ⟨hρ, h0, hAll⟩
    refine ⟨hρ, ?_, fun x hx => ?_⟩
    · change spinSwapMatrix (h (spinSwapPoint 0)) = metric
      rw [s_swapPoint_zero, h0, s_swapMatrix_metric]
    · have hx' : spinSwapPoint x ∈ ball (0 : Point) ρ := s_mem_ball_swapPoint.mpr hx
      obtain ⟨hAn, hDet, hSym, hEin, hGeo⟩ := hAll (spinSwapPoint x) hx'
      refine ⟨fun i j => s_analyticAt_comp_swap (hAn (spinSwapIdx i) (spinSwapIdx j)),
        by rw [spinSwapMetric, s_swapMatrix_det]; exact hDet,
        fun i j => hSym (spinSwapIdx i) (spinSwapIdx j),
        fun b c => by rw [s_ricci_swap]; exact hEin (spinSwapIdx b) (spinSwapIdx c),
        fun m => ?_⟩
      have hx_eq (i : Index) : x i = spinSwapPoint x (spinSwapIdx i) :=
        (congrArg x (s_swapIdx_invol i)).symm
      have hsum : (∑ a : Index, ∑ b : Index,
          connection (spinSwapMetric h)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a b m *
            x a * x b) =
          ∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (spinSwapPoint x) a b (spinSwapIdx m) *
              (spinSwapPoint x) a * (spinSwapPoint x) b := by
        simp_rw [s_connection_swap]
        have hstep : (∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx m) *
              x a * x b) =
            ∑ a : Index, ∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx m) *
                (spinSwapPoint x) (spinSwapIdx a) * (spinSwapPoint x) (spinSwapIdx b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hx_eq a, hx_eq b]
        exact hstep.trans (s_sum2_swapIdx (fun a b =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (spinSwapPoint x) a b (spinSwapIdx m) *
            (spinSwapPoint x) a * (spinSwapPoint x) b))
      rw [hsum]
      exact hGeo (spinSwapIdx m)
  · -- 3. `IsRadialFrameOn`
    intro h ρ E ⟨hE0, hAll⟩
    refine ⟨?_, fun x hx => ?_⟩
    · change spinSwapMatrix (E (spinSwapPoint 0)) = 1
      rw [s_swapPoint_zero, hE0, s_swapMatrix_one]
    · have hx' : spinSwapPoint x ∈ ball (0 : Point) ρ := s_mem_ball_swapPoint.mpr hx
      obtain ⟨hAn, hOrth, hPar⟩ := hAll (spinSwapPoint x) hx'
      refine ⟨fun i k => s_analyticAt_comp_swap (hAn (spinSwapIdx i) (spinSwapIdx k)), ?_, fun m k => ?_⟩
      · change (spinSwapMatrix (E (spinSwapPoint x)))ᵀ * spinSwapMatrix (h (spinSwapPoint x)) *
            spinSwapMatrix (E (spinSwapPoint x)) = metric
        rw [s_swapMatrix_transpose, ← s_swapMatrix_mul, ← s_swapMatrix_mul, hOrth, s_swapMatrix_metric]
      · have hfd : fderiv ℂ (fun y => spinSwapFrame E y m k) x x =
            fderiv ℂ (fun y => E y (spinSwapIdx m) (spinSwapIdx k)) (spinSwapPoint x) (spinSwapPoint x) := by
          have hdE := (hAn (spinSwapIdx m) (spinSwapIdx k)).differentiableAt.hasFDerivAt
          have hdComp := hdE.comp x (sSwapCLM.hasFDerivAt (x := x))
          have hv := congrArg (fun L : Point →L[ℂ] ℂ => L x) hdComp.fderiv
          exact hv
        have hx_eq (i : Index) : x i = spinSwapPoint x (spinSwapIdx i) :=
          (congrArg x (s_swapIdx_invol i)).symm
        have hsum : (∑ a : Index, ∑ b : Index,
            connection (spinSwapMetric h)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (spinSwapMetric h)) x a b m *
              x a * spinSwapFrame E x b k) =
            ∑ a : Index, ∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (spinSwapPoint x) a b (spinSwapIdx m) *
                (spinSwapPoint x) a * E (spinSwapPoint x) b (spinSwapIdx k) := by
          simp_rw [s_connection_swap, spinSwapFrame, spinSwapMatrix]
          have hstep : (∑ a : Index, ∑ b : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx m) *
                x a * E (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx k)) =
              ∑ a : Index, ∑ b : Index,
                connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx b) (spinSwapIdx m) *
                  (spinSwapPoint x) (spinSwapIdx a) * E (spinSwapPoint x) (spinSwapIdx b) (spinSwapIdx k) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hx_eq a]
          exact hstep.trans (s_sum2_swapIdx (fun a b =>
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (spinSwapPoint x) a b (spinSwapIdx m) *
              (spinSwapPoint x) a * E (spinSwapPoint x) b (spinSwapIdx k)))
        rw [hfd, hsum]
        exact hPar (spinSwapIdx m) (spinSwapIdx k)
  · -- 4. `FixedMarkIsometric`
    intro g h ⟨F, hFAn, hF0, hFD, hFPull⟩
    let Fsw : Point → Point := fun x => spinSwapPoint (F (spinSwapPoint x))
    have hFsw_an : AnalyticAt ℂ Fsw 0 := by
      have h1 : AnalyticAt ℂ (fun x => F (spinSwapPoint x)) 0 :=
        hFAn.comp_of_eq (sSwapCLM.analyticAt 0) s_swapPoint_zero
      exact (sSwapCLM.analyticAt (F (spinSwapPoint 0))).comp (g := sSwapCLM)
        (f := fun x => F (spinSwapPoint x)) h1
    have hFsw_0 : Fsw 0 = 0 := by simp [Fsw, s_swapPoint_zero, hF0]
    have hFsw_D : HasFDerivAt Fsw (ContinuousLinearMap.id ℂ Point) 0 := by
      have hFD' : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) (spinSwapPoint 0) := hFD
      have h1 : HasFDerivAt (fun x => F (spinSwapPoint x))
          ((ContinuousLinearMap.id ℂ Point).comp sSwapCLM) 0 :=
        hFD'.comp 0 sSwapCLM.hasFDerivAt
      have h2 := (sSwapCLM.hasFDerivAt (x := F (spinSwapPoint 0))).comp 0 h1
      have hid : sSwapCLM.comp ((ContinuousLinearMap.id ℂ Point).comp sSwapCLM) =
          ContinuousLinearMap.id ℂ Point := by
        apply ContinuousLinearMap.ext; intro v; exact s_swapPoint_invol v
      rwa [hid] at h2
    have hFsw_pull : ActualNonlinearMetricPullback.pullback Fsw (spinSwapMetric h) =ᶠ[𝓝 (0 : Point)]
        spinSwapMetric g := by
      have hFdiffNear : ∀ᶠ y in 𝓝 (0 : Point), DifferentiableAt ℂ F y :=
        hFAn.eventually_analyticAt.mono (fun _ hy => hy.differentiableAt)
      have ht := s_tendsto_swap 0
      rw [s_swapPoint_zero] at ht
      filter_upwards [ht.eventually hFPull, ht.eventually hFdiffNear] with x hpx hdx
      have hJac : ActualNonlinearMetricPullback.jacobian Fsw x =
          spinSwapMatrix (ActualNonlinearMetricPullback.jacobian F (spinSwapPoint x)) := by
        have h1 := hdx.hasFDerivAt.comp x (sSwapCLM.hasFDerivAt (x := x))
        have h2 := (sSwapCLM.hasFDerivAt (x := F (spinSwapPoint x))).comp x h1
        ext a i
        change ActualNonlinearMetricPullback.jacobian Fsw x a i =
          ActualNonlinearMetricPullback.jacobian F (spinSwapPoint x) (spinSwapIdx a) (spinSwapIdx i)
        rw [ActualNonlinearMetricPullback.jacobian_apply, ActualNonlinearMetricPullback.jacobian_apply]
        have hFsw_eq : Fsw = (⇑sSwapCLM ∘ F ∘ spinSwapPoint) := rfl
        rw [hFsw_eq, h2.fderiv]
        have hsingle : sSwapCLM (Pi.single i (1 : ℂ)) = Pi.single (spinSwapIdx i) (1 : ℂ) := by
          funext j
          simp only [sSwapCLM_apply, spinSwapPoint, Pi.single_apply]
          have hiff : spinSwapIdx j = i ↔ j = spinSwapIdx i := by
            constructor
            · intro h; rw [← s_swapIdx_invol j, h]
            · intro h; rw [h, s_swapIdx_invol]
          simp only [hiff]
        change spinSwapPoint (fderiv ℂ F (spinSwapPoint x) (sSwapCLM (Pi.single i 1))) a = _
        rw [hsingle]; rfl
      change (ActualNonlinearMetricPullback.jacobian Fsw x)ᵀ *
          spinSwapMatrix (h (spinSwapPoint (Fsw x))) *
          ActualNonlinearMetricPullback.jacobian Fsw x =
        spinSwapMatrix (g (spinSwapPoint x))
      have harg : spinSwapPoint (Fsw x) = F (spinSwapPoint x) := s_swapPoint_invol _
      rw [hJac, harg, s_swapMatrix_transpose, ← s_swapMatrix_mul, ← s_swapMatrix_mul]
      exact congrArg spinSwapMatrix hpx
    exact ⟨Fsw, hFsw_an, hFsw_0, hFsw_D, hFsw_pull⟩
  · -- 5. `negativeWeylSpinor (spinSwap) = positiveWeylSpinor`
    intro Λ h E x A B C D
    unfold negativeWeylSpinor positiveWeylSpinor OrderZeroCurvature.readMinus
      OrderZeroCurvature.readPlus
    refine congrArg (-(1 / 4 : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
    exact congrArg (epsilonUpper a' b' * epsilonUpper c' d' * ·)
      (s_weylPart_swap Λ h E x (a', A) (b', B) (c', C) (d', D))
  · -- 6. `positiveWeylSpinor (spinSwap) = negativeWeylSpinor`
    intro Λ h E x A B C D
    unfold negativeWeylSpinor positiveWeylSpinor OrderZeroCurvature.readMinus
      OrderZeroCurvature.readPlus
    refine congrArg (-(1 / 4 : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
    exact congrArg (epsilonUpper a' b' * epsilonUpper c' d' * ·)
      (s_weylPart_swap Λ h E x (A, a') (B, b') (C, c') (D, d'))

end ProjectiveTwistorEinsteinGerms.Cards
