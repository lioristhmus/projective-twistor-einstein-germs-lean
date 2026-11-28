module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedKMixedInputs
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalKPolynomialSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKIndependentAction

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCurvatureFactors NormalizedKWords NormalizedKCoefficients
open NormalizedKMixedInputs OriginalRecordHorizontalBracket OriginalCurvatureRecordAction
open OriginalKPolynomialSource HighestSpinPolynomialAction TwoSpinPolynomialAction BiTensorDiagonal
open JetSpinProjection TwoSpinSlotAction
open scoped BigOperators

theorem bilinear_append {σ : Type*} (x y : σ → ℂ) (P Q : Expansion σ) :
    bilinearEvaluate x y (P ++ Q) = bilinearEvaluate x y P + bilinearEvaluate x y Q := by
  induction P with
  | nil => simp [bilinearEvaluate]
  | cons t P ih =>
      rcases t with ⟨c, v⟩
      simp only [List.cons_append, bilinearEvaluate, ih, add_assoc]

theorem bilinear_flatMap {ι σ : Type*} (x y : σ → ℂ) (L : List ι)
    (F : ι → Expansion σ) :
    bilinearEvaluate x y (L.flatMap F) = (L.map (fun i => bilinearEvaluate x y (F i))).sum := by
  induction L with
  | nil => simp [bilinearEvaluate]
  | cons i L ih =>
      simp only [List.flatMap_cons, bilinear_append, List.map_cons, List.sum_cons, ih]

theorem bilinear_finiteSum {ι σ : Type*} [Fintype ι] (x y : σ → ℂ)
    (F : ι → Expansion σ) :
    bilinearEvaluate x y (finiteSum F) = ∑ i : ι, bilinearEvaluate x y (F i) := by
  rw [finiteSum, bilinear_flatMap]
  exact Finset.sum_map_toList _ _

/-- The first position is evaluated at x and the appended target at y.
No diagonal specialization or polarization is used. -/
theorem bilinear_multiply_atom {σ : Type*} (x y : σ → ℂ) (P : Expansion σ) (z : σ)
    (hP : ∀ t ∈ P, t.1 ≠ 0 → ∃ w, t.2 = [w]) :
    bilinearEvaluate x y (multiply P (atom z)) = evaluate x P * y z := by
  revert hP
  induction P with
  | nil => intro hP; simp [multiply, bilinearEvaluate, evaluate]
  | cons t P ih =>
      intro hP
      rcases t with ⟨c, v⟩
      have ht := ih (fun t ht hc => hP t (List.mem_cons_of_mem (c, v) ht) hc)
      have hm : multiply ((c, v) :: P) (atom z) =
          (c, v ++ [z]) :: multiply P (atom z) := by
        simp [multiply, atom, word]
      rw [hm]
      change c * twoFactorValue (v ++ [z]) x y + _ =
        (c • wordValue x v + evaluate x P) * y z
      rw [ht]
      by_cases hc : c = 0
      · simp [hc]
      · obtain ⟨w, hw⟩ := hP (c, v) List.mem_cons_self hc
        change v = [w] at hw
        subst v
        simp [twoFactorValue, wordValue, smul_eq_mul, add_mul, mul_assoc]

theorem bilinear_pairedWord (x y : RecordVariable → ℂ)
    (F G : SpinIndex → SpinIndex → RecordWords)
    (hF : ∀ i j, SingletonCurvature (F i j)) (hG : ∀ i j, SingletonCurvature (G i j))
    (r : ℕ) (c : Fin 2) (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    bilinearEvaluate x y (pairedWord F G r c u p) =
      action (fun i j => evaluate x (F i j)) (fun i j => evaluate x (G i j))
        (fun v w => y (.inr ⟨r, (c, (HighestSpinor.count v, onesCount w))⟩)) u p := by
  have hf i j : ∀ t ∈ F i j, t.1 ≠ 0 → ∃ w, t.2 = [w] := by
    intro t ht hc
    obtain ⟨w, hw, _⟩ := hF i j t ht hc
    exact ⟨w, hw⟩
  have hg i j : ∀ t ∈ G i j, t.1 ≠ 0 → ∃ w, t.2 = [w] := by
    intro t ht hc
    obtain ⟨w, hw, _⟩ := hG i j t ht hc
    exact ⟨w, hw⟩
  simp only [pairedWord, bilinear_append, bilinear_finiteSum]
  simp only [bilinear_multiply_atom x y _ _ (hf _ _),
    bilinear_multiply_atom x y _ _ (hg _ _)]
  rfl

/-- A zero extension used only to evaluate the original curvature words.
The target W is independent of this extension, including at rank zero. -/
def curvatureList (V : CurvatureInput) : FreeLists ℂ
  | 0 => V.1
  | _ + 1 => 0

theorem curvatureCoordinates_assignment (V : CurvatureInput) :
    curvatureCoordinates V = recordAssignment (curvatureList V) V.2 := by
  funext z
  rcases z with u | ⟨j, q⟩
  · cases u
    rfl
  · cases j with
    | zero => exact rowLinear_record (curvatureList V) V.2 0 q
    | succ j =>
        by_cases h : q.1 = 0 <;>
          simp [curvatureCoordinates, curvatureValue, recordAssignment, curvatureList, h]

theorem evaluate_curvature_plus (V : CurvatureInput) (a b : Index) (i j : SpinIndex) :
    evaluate (curvatureCoordinates V) (plusSpinWord a b i j) =
      spinPlus (curvatureList V) V.2 a b i j := by
  rw [curvatureCoordinates_assignment, evaluate_plusSpinWord]

theorem evaluate_curvature_minus (V : CurvatureInput) (a b : Index) (i j : SpinIndex) :
    evaluate (curvatureCoordinates V) (minusSpinWord a b i j) =
      spinMinus (curvatureList V) V.2 a b i j := by
  rw [curvatureCoordinates_assignment, evaluate_minusSpinWord]

theorem target_positive (r : ℕ) (W : TargetInput r) :
    (fun u p => targetCoordinates r W (.inr ⟨r, ((0 : Fin 2),
      (HighestSpinor.count u, onesCount p))⟩)) = HighestSpinor.ofInput W.1 := by
  funext u p
  simp [targetCoordinates, targetValue, rowLinear, HighestSpinor.ofInput]

theorem target_negative (r : ℕ) (W : TargetInput r) :
    (fun u p => targetCoordinates r W (.inr ⟨r, ((1 : Fin 2),
      (HighestSpinor.count u, onesCount p))⟩)) = HighestSpinor.ofNegative W.2 := by
  funext u p
  rw [HighestSpinor.ofNegative_component]
  simp [targetCoordinates, targetValue, rowLinear]

/-- Equality of the original ordered coefficient map on TWO INDEPENDENT inputs. -/
theorem mixedCoefficientMap_plus (V : CurvatureInput) (r : ℕ) (W : TargetInput r)
    (a b : Index) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    mixedCoefficientMap a b r (0, k) V W =
      mixedComponent ℂ (r + 4) r k.1 k.2
        (plusInputAction (spinPlus (curvatureList V) V.2 a b)
          (spinMinus (curvatureList V) V.2 a b) r W.1) := by
  change bilinearEvaluate (curvatureCoordinates V) (targetCoordinates r W)
    (pairedWord (plusSpinWord a b) (minusSpinWord a b) r 0
      (HighestSpinor.canonical k.1) (canonicalSlots k.2)) = _
  rw [bilinear_pairedWord _ _ _ _ (plusSpinWord_singleton a b) (minusSpinWord_singleton a b)]
  simp only [evaluate_curvature_plus, evaluate_curvature_minus]
  rw [target_positive]
  exact (plusInputAction_component _ _ r W.1 k).symm

theorem mixedCoefficientMap_minus (V : CurvatureInput) (r : ℕ) (W : TargetInput r)
    (a b : Index) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    mixedCoefficientMap a b r (1, k) V W =
      mixedComponent ℂ r (r + 4) k.2 k.1
        (minusInputAction (spinPlus (curvatureList V) V.2 a b)
          (spinMinus (curvatureList V) V.2 a b) r W.2) := by
  change bilinearEvaluate (curvatureCoordinates V) (targetCoordinates r W)
    (pairedWord (minusSpinWord a b) (plusSpinWord a b) r 1
      (HighestSpinor.canonical k.1) (canonicalSlots k.2)) = _
  rw [bilinear_pairedWord _ _ _ _ (minusSpinWord_singleton a b) (plusSpinWord_singleton a b)]
  simp only [evaluate_curvature_plus, evaluate_curvature_minus]
  rw [target_negative]
  exact (minusInputAction_component _ _ r W.2 k).symm

/-- Reconstruct the literal positive tensor from the existing coefficient map. -/
def plusCoefficient (V : CurvatureInput) (r : ℕ) (W : TargetInput r) (a b : Index) :
    FreePlus ℂ r :=
  (mixedRecordLinearEquiv ℂ (r + 4) r).symm
    (fun k => mixedCoefficientMap a b r (0, k) V W)

/-- Reconstruct the literal negative tensor with the original component swap. -/
def minusCoefficient (V : CurvatureInput) (r : ℕ) (W : TargetInput r) (a b : Index) :
    FreeMinus ℂ r :=
  (mixedRecordLinearEquiv ℂ r (r + 4)).symm
    (fun k => mixedCoefficientMap a b r (1, (k.2, k.1)) V W)

theorem plusCoefficient_action (V : CurvatureInput) (r : ℕ) (W : TargetInput r) (a b : Index) :
    plusCoefficient V r W a b = plusInputAction (spinPlus (curvatureList V) V.2 a b)
      (spinMinus (curvatureList V) V.2 a b) r W.1 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [plusCoefficient, mixedComponent_inverse]
  exact mixedCoefficientMap_plus V r W a b (i, j)

theorem minusCoefficient_action (V : CurvatureInput) (r : ℕ) (W : TargetInput r) (a b : Index) :
    minusCoefficient V r W a b = minusInputAction (spinPlus (curvatureList V) V.2 a b)
      (spinMinus (curvatureList V) V.2 a b) r W.2 := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [minusCoefficient, mixedComponent_inverse]
  exact mixedCoefficientMap_minus V r W a b (j, i)

/-- The independent map specializes to the unchanged ORIGINAL positive K tensor. -/
theorem plusCoefficient_original (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    plusCoefficient (U 0, Λ) r (U r) a b =
      OriginalHorizontalQRecursion.Kplus U Λ r a b := by
  unfold plusCoefficient OriginalHorizontalQRecursion.Kplus
    OriginalUpperRowsTensorBridge.plusRows
  apply congrArg (fun v => (mixedRecordLinearEquiv ℂ (r + 4) r).symm v)
  funext k
  exact mixedCoefficientMap_original U Λ a b r (0, k)

/-- The negative tensor preserves the original native component-count swap. -/
theorem minusCoefficient_original (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    minusCoefficient (U 0, Λ) r (U r) a b =
      OriginalHorizontalQRecursion.Kminus U Λ r a b := by
  unfold minusCoefficient OriginalHorizontalQRecursion.Kminus
    OriginalUpperRowsTensorBridge.minusRows
  apply congrArg (fun v => (mixedRecordLinearEquiv ℂ r (r + 4)).symm v)
  funext k
  exact mixedCoefficientMap_original U Λ a b r (1, (k.2, k.1))

/-- Both native spin degrees, all ranks, arbitrary independent original inputs. -/
theorem joint_plusCoefficient_epsilon (V : CurvatureInput) (r : ℕ) (W : TargetInput r)
    (a b : Index) :
    jointDiagonal (r + 4) r (plusCoefficient V r W a b) =
      leftPolynomialAction
        (CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ V.1.1) a b +
          V.2 • CurvatureEpsilonFormula.plusScalar a b) (jointDiagonal (r + 4) r W.1) +
      rightPolynomialAction
        (CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ V.1.2) a b +
          V.2 • CurvatureEpsilonFormula.minusScalar a b) (jointDiagonal (r + 4) r W.1) := by
  rw [plusCoefficient_action, joint_plusInputAction, spinPlus_epsilon, spinMinus_epsilon]
  rfl

theorem joint_minusCoefficient_epsilon (V : CurvatureInput) (r : ℕ) (W : TargetInput r)
    (a b : Index) :
    jointDiagonal r (r + 4) (minusCoefficient V r W a b) =
      leftPolynomialAction
        (CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ V.1.1) a b +
          V.2 • CurvatureEpsilonFormula.plusScalar a b) (jointDiagonal r (r + 4) W.2) +
      rightPolynomialAction
        (CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ V.1.2) a b +
          V.2 • CurvatureEpsilonFormula.minusScalar a b) (jointDiagonal r (r + 4) W.2) := by
  rw [minusCoefficient_action, joint_minusInputAction, spinPlus_epsilon, spinMinus_epsilon]
  rfl

end ProjectiveTwistorEinsteinGerms.NormalizedKIndependentAction
end
