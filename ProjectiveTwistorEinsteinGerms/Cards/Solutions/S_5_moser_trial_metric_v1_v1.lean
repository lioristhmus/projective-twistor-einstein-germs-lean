module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_direction_analytic_recovery

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields FixedTangent Filter Metric
open scoped Topology BigOperators

private theorem mtm_nineSystemSample {K : Type} [CommRing K]
    (ell : Fin 9 → Fin 4 → K) (j : Fin 9) :
    nineDirectionSystem ell j.castSucc = nineQuadRow (ell j) := by
  fin_cases j <;> rfl

private theorem mtm_nineSystemAtFlat (ell : Fin 9 → Fin 4 → ℂ)
    (h : ∀ k a, ell k a = algebraMap ℚ ℂ (nineFlatCovectors k a)) :
    nineDirectionSystem ell =
      (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  funext i j
  change nineDirectionSystem ell i j = algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) j =
      algebraMap ℚ ℂ ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) j)
    fin_cases j <;> norm_num
  · rw [mtm_nineSystemSample, mtm_nineSystemSample]
    fin_cases j <;> simp [nineQuadRow, h]

private theorem mtm_unpack_null (u : Fin 10 → ℂ) (v : Index → ℂ) :
    dotProduct v ((trialUnpack u).mulVec v) = dotProduct (nineQuadRow (nineSpinEntries v)) u := by
  simp [trialUnpack, trialMetricSpinIndex, nineSpinEntries, nineQuadRow, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

private theorem mtm_unpack_trace (u : Fin 10 → ℂ) :
    (∑ i : Index, ∑ j : Index, metric i j * trialUnpack u i j) =
      dotProduct (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) u := by
  simp [trialUnpack, trialMetricSpinIndex, metric, epsilonLower, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  ring

private theorem mtm_gridFull (r s : ℂ) (hr : r ∈ ({-1, 0, 1} : Set ℂ))
    (hs : s ∈ ({-1, 0, 1} : Set ℂ)) :
    ∃ j : Fin 9, nineDirectionGrid j = (r, s) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
  rcases hr with h | h | h <;> rcases hs with k | k | k <;> rw [h, k]
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
    exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩

private def mtm_flatAnswer : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]

private theorem mtm_unpackFlat : trialUnpack mtm_flatAnswer = metric := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [trialUnpack, trialMetricSpinIndex, mtm_flatAnswer, metric, epsilonLower]

private theorem mtm_flatSolves :
    ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).mulVec mtm_flatAnswer =
      nineTraceRhs := by
  change Matrix.mulVec (fun i j => algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j))
    mtm_flatAnswer = nineTraceRhs
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, nineDirectionSystem, nineFlatCovectors,
    nineDirectionGrid, nineQuadRow, nineTraceRhs, mtm_flatAnswer, Fin.sum_univ_succ] <;> rfl

theorem S_5_moser_trial_metric_v1_v1
    (rightInv : T_5_2_nine_grid_right_inverse)
    (recovery : T_5_2_nine_direction_analytic_recovery) :
    T_5_moser_trial_metric_v1 := by
  intro f hol flat
  let b₀ : ℂ × MPt := (0, 0)
  have atFlat : trialNineDirectionSystem f b₀ = _ := mtm_nineSystemAtFlat _ flat
  have unit : (trialNineDirectionSystem f b₀).det ≠ 0 := by
    rw [atFlat, ← RingHom.map_det]
    exact ((Matrix.isUnit_det_of_right_inverse rightInv).map (algebraMap ℚ ℂ)).ne_zero
  have analytic (i j : Fin 10) : AnalyticAt ℂ (fun b => trialNineDirectionSystem f b i j) b₀ := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact analyticAt_const
    · have row (b) : trialNineDirectionSystem f b k.castSucc j =
          nineQuadRow (nineSpinEntries (nineGraphCovectors (f b.1) b.2 k)) j := by
        fin_cases k <;> rfl
      simp_rw [row]
      fin_cases j <;> dsimp only [nineQuadRow] <;>
        first | exact (hol k _).mul (hol k _) | exact (analyticAt_const.mul (hol k _)).mul (hol k _)
  have near := (AnalyticMatrixInverse.analyticAt_det _ analytic).continuousAt.eventually_ne unit
  have solved (b) (ok : (trialNineDirectionSystem f b).det ≠ 0) :
      (trialNineDirectionSystem f b).mulVec (trialNineDirectionCoefficients f b) = nineTraceRhs := by
    simp only [trialNineDirectionCoefficients, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ok), Matrix.one_mulVec]
  have flatS : trialNineDirectionCoefficients f b₀ = mtm_flatAnswer := by
    unfold trialNineDirectionCoefficients
    rw [← mtm_flatSolves, ← atFlat, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit), Matrix.one_mulVec]
  have holU := (recovery b₀ (trialNineDirectionSystem f) (trialNineDirectionCoefficients f)
    analytic atFlat nineTraceRhs (near.mono fun b hb => solved b hb)).2
  have holH (i j : Index) :
      AnalyticAt ℂ (fun b => trialUnpack (trialNineDirectionCoefficients f b) i j) b₀ := by
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> apply holU
  have detH : (trialUnpack (trialNineDirectionCoefficients f b₀)).det ≠ 0 := by
    rw [flatS, mtm_unpackFlat]
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  refine ⟨?_, AnalyticMatrixInverse.analyticAt_inverse_component _ holH detH, ?_⟩
  · change (trialUnpack (trialNineDirectionCoefficients f b₀))⁻¹ = metric
    rw [flatS, mtm_unpackFlat]
    exact Matrix.inv_eq_right_inv metric_mul_self
  have both := near.and ((AnalyticMatrixInverse.analyticAt_det _ holH).continuousAt.eventually_ne detH)
  obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp both
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with e he
  intro x hx
  have eb : (e, x) ∈ ball b₀ r := by
    simpa only [Metric.mem_ball, b₀, Prod.dist_eq, max_lt_iff] using And.intro he hx
  obtain ⟨ok, det⟩ := inside eb
  let b : ℂ × MPt := (e, x)
  let U := trialNineDirectionCoefficients f b
  have invH : (trialMetricOfGraph f e x)⁻¹ = trialUnpack U :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr det)
  refine ⟨(Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr det)).ne_zero, ?_, ?_⟩
  · rw [invH, mtm_unpack_trace]
    exact congrFun (solved b ok) (Fin.last 9)
  · intro r' s hr' hs
    obtain ⟨j, dir⟩ := mtm_gridFull r' s hr' hs
    have sample : dotProduct (nineGraphCovectors (f e) x j)
        ((trialUnpack U).mulVec (nineGraphCovectors (f e) x j)) = 0 := by
      rw [mtm_unpack_null]
      have hj := congrFun (solved b ok) j.castSucc
      fin_cases j <;> exact hj
    rw [invH]
    simpa only [nineGraphCovectors, dir] using sample

end ProjectiveTwistorEinsteinGerms.Cards
