module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCurvatureSpinSplit

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontalBracket OriginalRecordRankZeroCurvature
open SpinConnectionAlgebra
open scoped BigOperators

def raiseTensor (T : Tensor) (a b c e : Index) : ℂ :=
  ∑ d : Index, metricInverse e d * T a b c d

theorem metric_inverse_column (j d : Index) :
    (∑ k : Index, metric k j * metricInverse k d) = if j = d then 1 else 0 := by
  have hm : (∑ k : Index, metric j k * metric k d) = if j = d then 1 else 0 := by
    have h := congrArg (fun M : Matrix Index Index ℂ => M j d) metric_mul_self
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    _ = ∑ k : Index, metric j k * metric k d := by
      apply Finset.sum_congr rfl
      intro k _
      rw [metric_symmetric k j, metricInverse_eq_metric]
    _ = _ := hm

theorem lower_raiseTensor (T : Tensor) (a b c j : Index) :
    (∑ k : Index, metric k j * raiseTensor T a b c k) = T a b c j := by
  calc
    _ = ∑ d : Index, (∑ k : Index, metric k j * metricInverse k d) * T a b c d := by
      unfold raiseTensor
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ d : Index, (if j = d then 1 else 0) * T a b c d := by
      simp only [metric_inverse_column]
    _ = _ := by simp

theorem raiseTensor_eta_skew (T : Tensor) (hT : IsAlgebraic T) (a b : Index) :
    EtaSkew (fun e c => raiseTensor T a b c e) := by
  rcases hT with ⟨_, hs, _, _⟩
  intro i j
  change (∑ k, metric k j * raiseTensor T a b i k) +
    (∑ k, metric i k * raiseTensor T a b j k) = 0
  have hr : (∑ k, metric i k * raiseTensor T a b j k) = T a b j i := by
    simp_rw [metric_symmetric i]
    exact lower_raiseTensor T a b j i
  rw [lower_raiseTensor, hr]
  linear_combination hs a b i j

def evaluatedMatrix (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) : Matrix Index Index ℂ :=
  fun e c => recordEvaluation U Λ (raisedPolynomialCurvature a b c e)

theorem evaluatedMatrix_actual (U : FreeLists ℂ) (Λ : ℂ) (a b e c : Index) :
    evaluatedMatrix U Λ a b e c =
      raiseTensor (candidateJet U Λ 0 (Fin.elim0 : Fin 0 → Index)) a b c e := by
  unfold evaluatedMatrix raisedPolynomialCurvature raiseTensor
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul]
  have hc : recordEvaluation U Λ (MvPolynomial.C (metricInverse e d)) = metricInverse e d := by
    simp [recordEvaluation]
  rw [hc]
  exact congrArg (fun z : ℂ => metricInverse e d * z)
    (congrFun (congrFun (congrFun (congrFun (congrFun
      (evaluate_polynomialCandidate U Λ 0) (Fin.elim0 : Fin 0 → Index)) a) b) c) d)

theorem zero_candidate_algebraic (U : FreeLists ℂ) (Λ : ℂ) :
    IsAlgebraic (candidateJet U Λ 0 (Fin.elim0 : Fin 0 → Index)) := by
  rw [candidateJet_zero]
  change IsAlgebraic (ofInputs (U 0).1 (U 0).2 (Fin.elim0 : Fin 0 → Index) + scalarPart Λ)
  have hs : scalarPart (-Λ) = -(scalarPart Λ) := by
    funext a b c d
    simp only [scalarPart, neg_div, neg_mul, Pi.neg_apply]
  have h := ((ofInputs_compatible (U 0).1 (U 0).2).algebraic (Fin.elim0 : Fin 0 → Index)).sub
    (IsAlgebraic.scalarPart (-Λ))
  simpa only [hs, sub_neg_eq_add] using h

/-- The curvature used by K is actually eta-skew, with no supplied skew,
geometry, completion or frame witness. Its scalar part is the original one. -/
theorem evaluatedMatrix_eta_skew (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) :
    EtaSkew (evaluatedMatrix U Λ a b) := by
  have he : evaluatedMatrix U Λ a b =
      fun e c => raiseTensor (candidateJet U Λ 0 (Fin.elim0 : Fin 0 → Index)) a b c e :=
    funext (fun e => funext (fun c => evaluatedMatrix_actual U Λ a b e c))
  rw [he]
  exact raiseTensor_eta_skew _ (zero_candidate_algebraic U Λ) a b

/-- The original HALF partial traces. Matrix row is raised output, column
is the original input: no transpose or lower-index sign is silently changed. -/
def plusSpin (a b : Index) (i j : SpinIndex) : RecordPolynomial :=
  MvPolynomial.C (1 / 2 : ℂ) * ∑ c : SpinIndex, raisedPolynomialCurvature a b (j, c) (i, c)

def minusSpin (a b : Index) (i j : SpinIndex) : RecordPolynomial :=
  MvPolynomial.C (1 / 2 : ℂ) * ∑ c : SpinIndex, raisedPolynomialCurvature a b (c, j) (c, i)

theorem evaluate_plusSpin (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    recordEvaluation U Λ (plusSpin a b i j) = alpha (evaluatedMatrix U Λ a b) i j := by
  simp only [plusSpin, map_mul, map_sum, alpha, evaluatedMatrix]
  have hc : recordEvaluation U Λ (MvPolynomial.C (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
    simp [recordEvaluation]
  rw [hc]

theorem evaluate_minusSpin (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    recordEvaluation U Λ (minusSpin a b i j) = beta (evaluatedMatrix U Λ a b) i j := by
  simp only [minusSpin, map_mul, map_sum, beta, evaluatedMatrix]
  have hc : recordEvaluation U Λ (MvPolynomial.C (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
    simp [recordEvaluation]
  rw [hc]

theorem plusSpin_trace (a b : Index) : (∑ i : SpinIndex, plusSpin a b i i) = 0 := by
  apply recordEvaluation_ext
  intro U Λ
  simp only [map_sum, evaluate_plusSpin, map_zero]
  exact trace_alpha _ (evaluatedMatrix_eta_skew U Λ a b)

theorem minusSpin_trace (a b : Index) : (∑ i : SpinIndex, minusSpin a b i i) = 0 := by
  apply recordEvaluation_ext
  intro U Λ
  simp only [map_sum, evaluate_minusSpin, map_zero]
  exact trace_beta _ (evaluatedMatrix_eta_skew U Λ a b)

/-- Unrestricted polynomial equality for the SAME full R, including Lambda.
The two original spin factors are recovered in their specified order. -/
theorem raisedCurvature_spin_split (a b c e : Index) :
    raisedPolynomialCurvature a b c e =
      plusSpin a b e.1 c.1 * MvPolynomial.C (if e.2 = c.2 then 1 else 0) +
        MvPolynomial.C (if e.1 = c.1 then 1 else 0) * minusSpin a b e.2 c.2 := by
  apply recordEvaluation_ext
  intro U Λ
  have hc (z : ℂ) : recordEvaluation U Λ (MvPolynomial.C z) = z := by simp [recordEvaluation]
  simp only [map_add, map_mul, hc, evaluate_plusSpin, evaluate_minusSpin]
  exact decomposition_apply _ (evaluatedMatrix_eta_skew U Λ a b) e c

def scalarCoefficient (a b c e : Index) : ℂ :=
  (1 / 3 : ℂ) * ((if e = a then 1 else 0) * metric b c -
    (if e = b then 1 else 0) * metric a c)

def plusWeylSpin (a b : Index) (i j : SpinIndex) : RecordPolynomial :=
  MvPolynomial.C (1 / 2 : ℂ) * ∑ c : SpinIndex, raisedWeylPolynomial a b (j, c) (i, c)

def minusWeylSpin (a b : Index) (i j : SpinIndex) : RecordPolynomial :=
  MvPolynomial.C (1 / 2 : ℂ) * ∑ c : SpinIndex, raisedWeylPolynomial a b (c, j) (c, i)

def scalarPlus (a b : Index) (i j : SpinIndex) : ℂ :=
  (1 / 2 : ℂ) * ∑ c : SpinIndex, scalarCoefficient a b (j, c) (i, c)

def scalarMinus (a b : Index) (i j : SpinIndex) : ℂ :=
  (1 / 2 : ℂ) * ∑ c : SpinIndex, scalarCoefficient a b (c, j) (c, i)

theorem plusSpin_scalar_normalization (a b : Index) (i j : SpinIndex) :
    plusSpin a b i j = plusWeylSpin a b i j + cosmologicalVariable * MvPolynomial.C (scalarPlus a b i j) := by
  unfold plusSpin plusWeylSpin scalarPlus scalarCoefficient
  simp_rw [raisedPolynomialCurvature_eq_paper]
  simp only [Fin.sum_univ_two, map_add, map_mul]
  ring

theorem minusSpin_scalar_normalization (a b : Index) (i j : SpinIndex) :
    minusSpin a b i j = minusWeylSpin a b i j + cosmologicalVariable * MvPolynomial.C (scalarMinus a b i j) := by
  unfold minusSpin minusWeylSpin scalarMinus scalarCoefficient
  simp_rw [raisedPolynomialCurvature_eq_paper]
  simp only [Fin.sum_univ_two, map_add, map_mul]
  ring

end ProjectiveTwistorEinsteinGerms.OriginalCurvatureSpinSplit
end
