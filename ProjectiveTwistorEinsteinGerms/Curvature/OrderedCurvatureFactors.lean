module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCandidateWeight
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureSpinSplit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvatureFactors

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OriginalCandidateWeightedHomogeneity
open OriginalCurvatureSpinSplit OriginalRecordHorizontalBracket
open scoped BigOperators

def CurvatureFactor : RecordVariable → Prop
  | .inl _ => True
  | .inr ⟨j, _⟩ => j = 0

def SingletonCurvature (P : RecordWords) : Prop :=
  ∀ t ∈ P, t.1 ≠ 0 → ∃ z, t.2 = [z] ∧ CurvatureFactor z

theorem variable_weight_ge_two (z : RecordVariable) : 2 ≤ recordWeight z := by
  rcases z with u | ⟨j, q⟩
  · exact Nat.le_refl 2
  · change 2 ≤ j + 2
    omega

theorem length_weight (v : List RecordVariable) : 2 * v.length ≤ wordWeight recordWeight v := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons z v ih =>
      have hz := variable_weight_ge_two z
      change 2 * (v.length + 1) ≤ recordWeight z + wordWeight recordWeight v
      omega

theorem weight_two_singleton {P : RecordWords} (hP : Homogeneous recordWeight 2 P) :
    SingletonCurvature P := by
  intro t ht hc
  have hw := hP t ht hc
  rcases t with ⟨c, v⟩
  cases v with
  | nil =>
      change 0 = 2 at hw
      omega
  | cons z v =>
      have hl := length_weight (z :: v)
      rw [hw] at hl
      have hn : v.length = 0 := by
        simp only [List.length_cons] at hl
        omega
      have he : v = [] := by
        cases v with
        | nil => rfl
        | cons x xs => simp at hn
      subst v
      refine ⟨z, rfl, ?_⟩
      rcases z with u | ⟨j, q⟩
      · trivial
      · change j + 2 + 0 = 2 at hw
        change j = 0
        omega

def plusSpinWord (a b : Index) (i j : SpinIndex) : RecordWords :=
  finiteSum (fun c : SpinIndex => finiteSum (fun d : Index =>
    scale ((1 / 2 : ℂ) * metricInverse (i, c) d)
      (candidateWord 0 (Fin.elim0 : Fin 0 → Index) a b (j, c) d)))

def minusSpinWord (a b : Index) (i j : SpinIndex) : RecordWords :=
  finiteSum (fun c : SpinIndex => finiteSum (fun d : Index =>
    scale ((1 / 2 : ℂ) * metricInverse (c, i) d)
      (candidateWord 0 (Fin.elim0 : Fin 0 → Index) a b (c, j) d)))

theorem candidate_value (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    evaluate MvPolynomial.X (candidateWord r v a b c d) = polynomialCandidate r v a b c d :=
  congrFun (congrFun (congrFun (congrFun (congrFun (aggregate_candidate r) v) a) b) c) d

theorem aggregate_plusSpinWord (a b : Index) (i j : SpinIndex) :
    aggregate (plusSpinWord a b i j) = plusSpin a b i j := by
  unfold aggregate plusSpinWord plusSpin raisedPolynomialCurvature
  rw [evaluate_finiteSum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [evaluate_finiteSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [evaluate_scale, candidate_value, ← MvPolynomial.C_mul', map_mul, mul_assoc]

theorem aggregate_minusSpinWord (a b : Index) (i j : SpinIndex) :
    aggregate (minusSpinWord a b i j) = minusSpin a b i j := by
  unfold aggregate minusSpinWord minusSpin raisedPolynomialCurvature
  rw [evaluate_finiteSum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [evaluate_finiteSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [evaluate_scale, candidate_value, ← MvPolynomial.C_mul', map_mul, mul_assoc]

theorem plusSpinWord_weight (a b : Index) (i j : SpinIndex) :
    Homogeneous recordWeight 2 (plusSpinWord a b i j) :=
  homogeneous_finiteSum _ (fun _ => homogeneous_finiteSum _ (fun _ =>
    homogeneous_scale _ (candidate_weight 0 _ _ _ _ _)))

theorem minusSpinWord_weight (a b : Index) (i j : SpinIndex) :
    Homogeneous recordWeight 2 (minusSpinWord a b i j) :=
  homogeneous_finiteSum _ (fun _ => homogeneous_finiteSum _ (fun _ =>
    homogeneous_scale _ (candidate_weight 0 _ _ _ _ _)))

theorem plusSpinWord_singleton (a b : Index) (i j : SpinIndex) :
    SingletonCurvature (plusSpinWord a b i j) := weight_two_singleton (plusSpinWord_weight a b i j)

theorem minusSpinWord_singleton (a b : Index) (i j : SpinIndex) :
    SingletonCurvature (minusSpinWord a b i j) := weight_two_singleton (minusSpinWord_weight a b i j)

end ProjectiveTwistorEinsteinGerms.OrderedCurvatureFactors
end
