module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCurvatureFactors
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureRecordAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedKWords

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OrderedCurvatureFactors
open OriginalCandidateWeightedHomogeneity OriginalRecordPolynomialIdentities
open OriginalRecordHorizontalBracket OriginalCurvatureSpinSplit OriginalCurvatureRecordAction
open OriginalHorizontalQRecursion OriginalUpperRowsTensorBridge JetSpinProjection TwoSpinSlotAction
open scoped BigOperators

theorem plusInputAction_component (A B : SpinConnectionAlgebra.SpinMatrix) (r : ℕ)
    (U : FreePlus ℂ r) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    mixedComponent ℂ (r + 4) r k.1 k.2 (plusInputAction A B r U) =
      action A B (HighestSpinor.ofInput U) (HighestSpinor.canonical k.1) (canonicalSlots k.2) := by
  have hm : HighestSpinor.average (action A B (HighestSpinor.ofInput U)) =
      action A B (HighestSpinor.ofInput U) := by
    rw [← highest_average_action, HighestSpinor.average_eq (HighestSpinor.ofInput_compatible U)]
  unfold plusInputAction HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [mixedComponent_inverse]
  change HighestSpinor.average (action A B (HighestSpinor.ofInput U))
    (HighestSpinor.canonical k.1) (canonicalSlots k.2) = _
  rw [hm]

theorem minusInputAction_component (A B : SpinConnectionAlgebra.SpinMatrix) (r : ℕ)
    (U : FreeMinus ℂ r) (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    mixedComponent ℂ r (r + 4) k.2 k.1 (minusInputAction A B r U) =
      action B A (HighestSpinor.ofNegative U) (HighestSpinor.canonical k.1) (canonicalSlots k.2) := by
  have hm : HighestSpinor.average (action B A (HighestSpinor.ofNegative U)) =
      action B A (HighestSpinor.ofNegative U) := by
    rw [← highest_average_action, HighestSpinor.average_eq (HighestSpinor.ofNegative_compatible U)]
  rw [← mixedComponent_comm ℂ r (r + 4) (minusInputAction A B r U) k.2 k.1]
  change mixedComponent ℂ (r + 4) r k.1 k.2
    ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4)))
      ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))).symm
        (HighestSpinor.plusProjection (action B A (HighestSpinor.ofNegative U))))) = _
  rw [LinearEquiv.apply_symm_apply]
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [mixedComponent_inverse]
  change HighestSpinor.average (action B A (HighestSpinor.ofNegative U))
    (HighestSpinor.canonical k.1) (canonicalSlots k.2) = _
  rw [hm]

/-- First factor is curvature; the second is the specified target record.
Even when r=0 and the variable labels coincide, their positions stay distinct. -/
def pairedWord (F G : SpinIndex → SpinIndex → RecordWords) (r : ℕ) (c : Fin 2)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) : RecordWords :=
  finiteSum (fun s : HighestSpinor.Slots r => finiteSum (fun e : SpinIndex =>
    multiply (F e (u s)) (atom (.inr ⟨r, (c,
      (HighestSpinor.count (Function.update u s e), onesCount p))⟩)))) ++
  finiteSum (fun s : Fin r => finiteSum (fun e : SpinIndex =>
    multiply (G e (p s)) (atom (.inr ⟨r, (c,
      (HighestSpinor.count u, onesCount (Function.update p s e)))⟩))))

def arrayWord (negative : Bool) (a b : Index) (r : ℕ)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) : RecordWords :=
  if negative then pairedWord (minusSpinWord a b) (plusSpinWord a b) r 1 u p
  else pairedWord (plusSpinWord a b) (minusSpinWord a b) r 0 u p

def KWord (a b : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  arrayWord (q.1 != 0) a b r (HighestSpinor.canonical q.2.1) (canonicalSlots q.2.2)

theorem evaluate_record (U : FreeLists ℂ) (Λ : ℂ) (P : RecordWords) :
    evaluate (recordAssignment U Λ) P = recordEvaluation U Λ (aggregate P) := by
  have h := map_evaluate (recordEvaluation U Λ) (MvPolynomial.X : RecordVariable → RecordPolynomial) P
  simpa only [aggregate, recordEvaluation, MvPolynomial.aeval_X] using h.symm

theorem evaluate_plusSpinWord (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    evaluate (recordAssignment U Λ) (plusSpinWord a b i j) = spinPlus U Λ a b i j := by
  rw [evaluate_record, aggregate_plusSpinWord]
  exact evaluate_plusSpin U Λ a b i j

theorem evaluate_minusSpinWord (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (i j : SpinIndex) :
    evaluate (recordAssignment U Λ) (minusSpinWord a b i j) = spinMinus U Λ a b i j := by
  rw [evaluate_record, aggregate_minusSpinWord]
  exact evaluate_minusSpin U Λ a b i j

theorem evaluate_pairedWord (x : RecordVariable → ℂ) (F G : SpinIndex → SpinIndex → RecordWords)
    (r : ℕ) (c : Fin 2) (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    evaluate x (pairedWord F G r c u p) =
      action (fun i j => evaluate x (F i j)) (fun i j => evaluate x (G i j))
        (fun v w => x (.inr ⟨r, (c, (HighestSpinor.count v, onesCount w))⟩)) u p := by
  simp [pairedWord, evaluate_append, evaluate_finiteSum, evaluate_multiply, evaluate_atom,
    action, leftAction, rightAction]

theorem assignment_positive (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (fun u p => recordAssignment U Λ (.inr ⟨r, ((0 : Fin 2),
      (HighestSpinor.count u, onesCount p))⟩)) = HighestSpinor.ofInput (U r).1 := by
  funext u p
  simp [recordAssignment, HighestSpinor.ofInput]

theorem assignment_negative (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    (fun u p => recordAssignment U Λ (.inr ⟨r, ((1 : Fin 2),
      (HighestSpinor.count u, onesCount p))⟩)) = HighestSpinor.ofNegative (U r).2 := by
  funext u p
  rw [HighestSpinor.ofNegative_component]
  simp [recordAssignment]

theorem evaluate_arrayWord (U : FreeLists ℂ) (Λ : ℂ) (negative : Bool) (a b : Index) (r : ℕ)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    evaluate (recordAssignment U Λ) (arrayWord negative a b r u p) =
      if negative then action (spinMinus U Λ a b) (spinPlus U Λ a b) (HighestSpinor.ofNegative (U r).2) u p
      else action (spinPlus U Λ a b) (spinMinus U Λ a b) (HighestSpinor.ofInput (U r).1) u p := by
  cases negative
  · change evaluate _ (pairedWord (plusSpinWord a b) (minusSpinWord a b) r 0 u p) = _
    rw [evaluate_pairedWord]
    simp only [evaluate_plusSpinWord, evaluate_minusSpinWord]
    rw [assignment_positive]
    rfl
  · change evaluate _ (pairedWord (minusSpinWord a b) (plusSpinWord a b) r 1 u p) = _
    rw [evaluate_pairedWord]
    simp only [evaluate_plusSpinWord, evaluate_minusSpinWord]
    rw [assignment_negative]
    rfl

/-- Exact ORIGINAL K values for ALL complex inputs/Lambda and all ranks.
The coefficient word construction precedes this equality. -/
theorem evaluate_KWord (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    evaluate (recordAssignment U Λ) (KWord a b r q) = KRows U Λ r a (b, q) := by
  rcases q with ⟨c, k⟩
  fin_cases c
  · change evaluate _ (arrayWord false a b r (HighestSpinor.canonical k.1) (canonicalSlots k.2)) = _
    rw [evaluate_arrayWord]
    change action (spinPlus U Λ a b) (spinMinus U Λ a b) (HighestSpinor.ofInput (U r).1)
      (HighestSpinor.canonical k.1) (canonicalSlots k.2) = _
    rw [← plusInputAction_component, ← Kplus_free_record]
    unfold Kplus plusRows
    rw [mixedComponent_inverse]
    rfl
  · change evaluate _ (arrayWord true a b r (HighestSpinor.canonical k.1) (canonicalSlots k.2)) = _
    rw [evaluate_arrayWord]
    change action (spinMinus U Λ a b) (spinPlus U Λ a b) (HighestSpinor.ofNegative (U r).2)
      (HighestSpinor.canonical k.1) (canonicalSlots k.2) = _
    rw [← minusInputAction_component, ← Kminus_free_record]
    unfold Kminus minusRows
    rw [mixedComponent_inverse]
    rfl

theorem aggregate_KWord (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (KWord a b r q) =
      VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r q) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [← evaluate_record, evaluate_KWord]
  rfl

/-- Literal factor placement, not the support of a collected polynomial. -/
def Placement (r : ℕ) (c : Fin 2) (P : RecordWords) : Prop :=
  ∀ t ∈ P, t.1 ≠ 0 → ∃ z k, t.2 = [z, .inr ⟨r, (c, k)⟩] ∧ CurvatureFactor z

theorem placement_product (P : RecordWords) (hP : SingletonCurvature P) (r : ℕ) (c : Fin 2)
    (k : Fin (r + 4 + 1) × Fin (r + 1)) :
    Placement r c (multiply P (atom (.inr ⟨r, (c, k)⟩))) := by
  intro t ht hc
  obtain ⟨⟨a, u⟩, ha, hr⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨b, v⟩, hb, rfl⟩ := List.mem_map.mp hr
  have he : (b, v) = (1, [.inr ⟨r, (c, k)⟩]) := by
    simpa only [atom, word, List.mem_singleton] using hb
  cases he
  obtain ⟨z, hz, hf⟩ := hP (a, u) ha (mul_ne_zero_iff.mp hc).1
  refine ⟨z, k, ?_, hf⟩
  change u = [z] at hz
  subst u
  rfl

theorem placement_append {r : ℕ} {c : Fin 2} {P T : RecordWords}
    (hP : Placement r c P) (hT : Placement r c T) : Placement r c (P ++ T) := by
  intro t ht hc
  rcases List.mem_append.mp ht with h | h
  · exact hP t h hc
  · exact hT t h hc

theorem placement_finiteSum {ι : Type*} [Fintype ι] (r : ℕ) (c : Fin 2)
    (P : ι → RecordWords) (hP : ∀ i, Placement r c (P i)) : Placement r c (finiteSum P) := by
  intro t ht hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  exact hP i t hi hc

theorem pairedWord_placement (F G : SpinIndex → SpinIndex → RecordWords)
    (hF : ∀ i j, SingletonCurvature (F i j)) (hG : ∀ i j, SingletonCurvature (G i j))
    (r : ℕ) (c : Fin 2) (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    Placement r c (pairedWord F G r c u p) :=
  placement_append
    (placement_finiteSum _ _ _ (fun _ => placement_finiteSum _ _ _
      (fun _ => placement_product _ (hF _ _) _ _ _)))
    (placement_finiteSum _ _ _ (fun _ => placement_finiteSum _ _ _
      (fun _ => placement_product _ (hG _ _) _ _ _)))

theorem KWord_placement (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    Placement r q.1 (KWord a b r q) := by
  rcases q with ⟨c, k⟩
  fin_cases c
  · exact pairedWord_placement _ _ (plusSpinWord_singleton a b) (minusSpinWord_singleton a b) _ _ _ _
  · exact pairedWord_placement _ _ (minusSpinWord_singleton a b) (plusSpinWord_singleton a b) _ _ _ _

theorem pairedWord_weight (F G : SpinIndex → SpinIndex → RecordWords)
    (hF : ∀ i j, Homogeneous recordWeight 2 (F i j))
    (hG : ∀ i j, Homogeneous recordWeight 2 (G i j)) (r : ℕ) (c : Fin 2)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    Homogeneous recordWeight (r + 4) (pairedWord F G r c u p) := by
  have hp (P : RecordWords) (hP : Homogeneous recordWeight 2 P)
      (k : Fin (r + 4 + 1) × Fin (r + 1)) :
      Homogeneous recordWeight (r + 4) (multiply P (atom (.inr ⟨r, (c, k)⟩))) := by
    have h := homogeneous_multiply hP (record_atom r (c, k))
    have he : 2 + (r + 2) = r + 4 := by omega
    rwa [he] at h
  exact homogeneous_append
    (homogeneous_finiteSum _ (fun _ => homogeneous_finiteSum _ (fun _ => hp _ (hF _ _) _)))
    (homogeneous_finiteSum _ (fun _ => homogeneous_finiteSum _ (fun _ => hp _ (hG _ _) _)))

theorem KWord_weight (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 4) (KWord a b r q) := by
  rcases q with ⟨c, k⟩
  fin_cases c
  · exact pairedWord_weight _ _ (plusSpinWord_weight a b) (minusSpinWord_weight a b) _ _ _ _
  · exact pairedWord_weight _ _ (minusSpinWord_weight a b) (plusSpinWord_weight a b) _ _ _ _

theorem KWord_term_length (a b : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ KWord a b r q) (hc : t.1 ≠ 0) : t.2.length = 2 := by
  obtain ⟨z, k, he, _⟩ := KWord_placement a b r q t ht hc
  rw [he]
  rfl

end ProjectiveTwistorEinsteinGerms.NormalizedKWords
end
