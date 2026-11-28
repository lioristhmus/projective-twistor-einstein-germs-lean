module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalIncidentOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalLowerPairRepresentation

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceOpeningAtoms
open NormalizedContractionDiagram BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open DiagramBlockEmbedding OuterPairRepresentationCore OuterAtomReadout OrientedOuterEdge
open DiagramOrderCanonical AtomicOutputTransport CrossEdgeSubstitution ActualChosenFactorTransfer
open scoped BigOperators

variable {a b : ℕ} {P Q : Fin (a + 1) → ℕ} {p q : Fin b → ℕ} {k n m : ℕ}

def LeftResult (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (C : Atom p q k (Q v)) : Prop :=
  ∃ R : Atom (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m →₀ ℂ,
    FiniteAtomicMass.coefficientMass R ≤ 2 / ((n + 1 : ℕ) : ℝ) ∧
      ∀ U : Inputs (Function.update P v k) Q v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
          stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (transferTensorLeft n m
            (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp
              (atomMap A) (atomMap C) U) c))

def RightResult (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (C : Atom p q (P v) k) : Prop :=
  ∃ R : Atom (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m →₀ ℂ,
    FiniteAtomicMass.coefficientMass R ≤ 2 / ((m + 1 : ℕ) : ℝ) ∧
      ∀ U : Inputs P (Function.update Q v k) v p q,
        AtomicCrossEdgeMass.observation _ _ p q n m U (FiniteAtomicMass.synthesis atomMap R) =
          stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (transferTensorRight n m
            (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq
              (atomMap A) (atomMap C) U) c))

private theorem zero_incident {d e : ℕ} (D : Diagram d e) (he : e = 0) (v : Fin d) :
    incidentPorts D v = [] := by
  cases he
  cases h : incidentPorts D v with
  | nil => rfl
  | cons t ts => exact Fin.elim0 t.1

private theorem incident_endpoint {d e : ℕ} (D : Diagram d e) (he : e = 1) (v : Fin d)
    (hv : incidentPorts D v ≠ []) :
    D.owner (uniqueEdge e he, 0) = v ∨ D.owner (uniqueEdge e he, 1) = v := by
  cases h : incidentPorts D v with
  | nil => exact (hv h).elim
  | cons t ts =>
      have ht : t ∈ incidentPorts D v := by rw [h]; exact List.mem_cons_self
      have ho := (incidentPorts_mem D v t).mp ht
      have hj : t.1 = uniqueEdge e he := by
        apply Fin.ext
        have h₀ := t.1.isLt
        have h₁ := (uniqueEdge e he).isLt
        have h₀' : t.1.val < 1 := lt_of_lt_of_le h₀ (Nat.le_of_eq he)
        have h₁' : (uniqueEdge e he).val < 1 := lt_of_lt_of_le h₁ (Nat.le_of_eq he)
        omega
      rcases t with ⟨j, c⟩
      change j = uniqueEdge e he at hj
      rw [hj] at ho
      fin_cases c
      · exact Or.inl ho
      · exact Or.inr ho

theorem left_incident (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (C : Atom p q k (Q v)) (hl : A.leftEdges = 1) (hr : A.rightEdges = 0)
    (hv : incidentPorts A.left v ≠ []) : LeftResult A v hp C := by
  let s := fun i => Function.update P v k (v.succAbove i)
  let t := fun i => Q (v.succAbove i)
  let Kfam := fun (i : Fin a) (U : Inputs (Function.update P v k) Q v p q) (c : SpinIndex) =>
    leftKernel s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i (k + 1)
      (lowerLeft (jointDiagonal k (Q v) (atomMap C (innerInputs s t p q U))) c)
  have hs : (fun i => P (v.succAbove i)) = s := by
    funext i
    dsimp only [s]
    rw [Function.update_of_ne (Fin.succAbove_ne v i)]
  have hL : (∑ i, s i) + k = n + 2 := by
    have h := left_position_balance A v (k + 1) hp
    rw [hl, hs] at h
    change (n + 1) + 2 * 1 = (∑ i : Fin a, s i) + (k + 1) at h
    omega
  have hR : (∑ i, t i) + Q v = m := by
    have h := right_position_balance A v (Q v) rfl
    rw [hr] at h
    change m + 2 * 0 = (∑ i, t i) + Q v at h
    omega
  let u := A.left.owner (uniqueEdge A.leftEdges hl, 0)
  let w := A.left.owner (uniqueEdge A.leftEdges hl, 1)
  have huw : u ≠ w := A.left_loopFree _
  have hu : 0 < P u := owner_degree_pos A.left P A.left_valid _
  have hw : 0 < P w := owner_degree_pos A.left P A.left_valid _
  have hPick : ∃ (i : Fin a) (z : ℂ), 0 < s i ∧ ‖z‖ = 1 ∧
      ∀ U : Inputs (Function.update P v k) Q v p q,
        ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) (atomMap C) U =
          z • Kfam i U := by
    rcases incident_endpoint A.left hl v hv with h₀ | h₁
    · have hwv : w ≠ v := by intro h; exact huw (h₀.trans h.symm)
      obtain ⟨i, hi⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left hwv
      have hip : 0 < P (v.succAbove i) := by simpa only [hi] using hw
      have his : 0 < s i := by
        dsimp only [s]
        rw [Function.update_of_ne (Fin.succAbove_ne v i)]
        exact hip
      refine ⟨i, -1, his, by simp, ?_⟩
      exact OriginalIncidentOrientation.left_oriented A v hp (atomMap C) hl hr i hip (-1)
        (Or.inr ⟨h₀, hi, rfl⟩)
    · have huv : u ≠ v := by intro h; exact huw (h.trans h₁.symm)
      obtain ⟨i, hi⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left huv
      have hip : 0 < P (v.succAbove i) := by simpa only [hi] using hu
      have his : 0 < s i := by
        dsimp only [s]
        rw [Function.update_of_ne (Fin.succAbove_ne v i)]
        exact hip
      refine ⟨i, 1, his, by simp, ?_⟩
      exact OriginalIncidentOrientation.left_oriented A v hp (atomMap C) hl hr i hip 1
        (Or.inl ⟨hi, h₁, rfl⟩)
  obtain ⟨i, z, hi, hz, hf⟩ := hPick
  obtain ⟨R, hR₀, hR₁⟩ := IncidentKernelRepresentation.left_exists C s t i hi hL hR
  refine ⟨z • R, ?_, ?_⟩
  · rw [FiniteAtomicMass.coefficientMass_smul, hz, one_mul]
    exact hR₀
  · intro U
    rw [map_smul, map_smul, hR₁ U]
    simp_rw [transferTensorLeft_joint]
    change z • (-((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1) (Kfam i U)) =
      stripLeft (n + 1) (transferLeft (n + 1)
        (ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) (atomMap C) U))
    rw [stripLeft_transfer _ _ (by omega), hf U, map_smul]
    exact smul_comm z (-((n + 1 : ℕ) : ℂ)⁻¹) _

theorem right_incident (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (C : Atom p q (P v) k) (hl : A.leftEdges = 0) (hr : A.rightEdges = 1)
    (hv : incidentPorts A.right v ≠ []) : RightResult A v hq C := by
  let s := fun i => P (v.succAbove i)
  let t := fun i => Function.update Q v k (v.succAbove i)
  let Kfam := fun (i : Fin a) (U : Inputs P (Function.update Q v k) v p q) (c : SpinIndex) =>
    rightKernel s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i (k + 1)
      (lowerRight (jointDiagonal (P v) k (atomMap C (innerInputs s t p q U))) c)
  have ht : (fun i => Q (v.succAbove i)) = t := by
    funext i
    dsimp only [t]
    rw [Function.update_of_ne (Fin.succAbove_ne v i)]
  have hL : (∑ i, s i) + P v = n := by
    have h := left_position_balance A v (P v) rfl
    rw [hl] at h
    change n + 2 * 0 = (∑ i, s i) + P v at h
    omega
  have hR : (∑ i, t i) + k = m + 2 := by
    have h := right_position_balance A v (k + 1) hq
    rw [hr, ht] at h
    change (m + 1) + 2 * 1 = (∑ i : Fin a, t i) + (k + 1) at h
    omega
  let u := A.right.owner (uniqueEdge A.rightEdges hr, 0)
  let w := A.right.owner (uniqueEdge A.rightEdges hr, 1)
  have huw : u ≠ w := A.right_loopFree _
  have hu : 0 < Q u := owner_degree_pos A.right Q A.right_valid _
  have hw : 0 < Q w := owner_degree_pos A.right Q A.right_valid _
  have hPick : ∃ (i : Fin a) (z : ℂ), 0 < t i ∧ ‖z‖ = 1 ∧
      ∀ U : Inputs P (Function.update Q v k) v p q,
        ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) (atomMap C) U =
          z • Kfam i U := by
    rcases incident_endpoint A.right hr v hv with h₀ | h₁
    · have hwv : w ≠ v := by intro h; exact huw (h₀.trans h.symm)
      obtain ⟨i, hi⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left hwv
      have hip : 0 < Q (v.succAbove i) := by simpa only [hi] using hw
      have hit : 0 < t i := by
        dsimp only [t]
        rw [Function.update_of_ne (Fin.succAbove_ne v i)]
        exact hip
      refine ⟨i, -1, hit, by simp, ?_⟩
      exact OriginalIncidentOrientation.right_oriented A v hq (atomMap C) hl hr i hip (-1)
        (Or.inr ⟨h₀, hi, rfl⟩)
    · have huv : u ≠ v := by intro h; exact huw (h.trans h₁.symm)
      obtain ⟨i, hi⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left huv
      have hip : 0 < Q (v.succAbove i) := by simpa only [hi] using hu
      have hit : 0 < t i := by
        dsimp only [t]
        rw [Function.update_of_ne (Fin.succAbove_ne v i)]
        exact hip
      refine ⟨i, 1, hit, by simp, ?_⟩
      exact OriginalIncidentOrientation.right_oriented A v hq (atomMap C) hl hr i hip 1
        (Or.inl ⟨hi, h₁, rfl⟩)
  obtain ⟨i, z, hi, hz, hf⟩ := hPick
  obtain ⟨R, hR₀, hR₁⟩ := IncidentKernelRepresentation.right_exists C s t i hi hL hR
  refine ⟨z • R, ?_, ?_⟩
  · rw [FiniteAtomicMass.coefficientMass_smul, hz, one_mul]
    exact hR₀
  · intro U
    rw [map_smul, map_smul, hR₁ U]
    simp_rw [transferTensorRight_joint]
    change z • (-((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1) (Kfam i U)) =
      stripRight (m + 1) (transferRight (m + 1)
        (ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) (atomMap C) U))
    rw [stripRight_transfer _ _ (by omega), hf U, map_smul]
    exact smul_comm z (-((m + 1 : ℕ) : ℂ)⁻¹) _

private theorem gain_le (n : ℕ) : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
  apply div_le_div_of_nonneg_right
  · norm_num
  · positivity

/-- Every ORIGINAL atom in the <=1 fixed-valence outer budget is covered.
No selected atom class or alternative mass is substituted. -/
theorem left_all (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (C : Atom p q k (Q v)) (hbudget : edgeBudget P Q (n + 1) m ≤ 1) : LeftResult A v hp C := by
  by_cases hv : incidentPorts A.left v = []
  · obtain ⟨R, hR, he⟩ := UnhitLowerSubstitution.left_transferred_exists A v hp hv hbudget C
    exact ⟨R, hR.trans (gain_le n), he⟩
  · have hs : A.leftEdges + A.rightEdges ≤ 1 := by rw [total_edges_eq A]; exact hbudget
    have hne : A.leftEdges ≠ 0 := by intro h; exact hv (zero_incident A.left h v)
    exact left_incident A v hp C (by omega) (by omega) hv

theorem right_all (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (C : Atom p q (P v) k) (hbudget : edgeBudget P Q n (m + 1) ≤ 1) : RightResult A v hq C := by
  by_cases hv : incidentPorts A.right v = []
  · obtain ⟨R, hR, he⟩ := UnhitLowerSubstitution.right_transferred_exists A v hq hv hbudget C
    exact ⟨R, hR.trans (gain_le m), he⟩
  · have hs : A.leftEdges + A.rightEdges ≤ 1 := by rw [total_edges_eq A]; exact hbudget
    have hne : A.rightEdges ≠ 0 := by intro h; exact hv (zero_incident A.right h v)
    exact right_incident A v hq C (by omega) (by omega) hv

end ProjectiveTwistorEinsteinGerms.OriginalLowerPairRepresentation
end
