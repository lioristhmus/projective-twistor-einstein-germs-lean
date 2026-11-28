module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicSlotMass
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualFirstOpening
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualPrimedOpening
public import Mathlib.Data.List.Nodup

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FixedValenceOpeningAtoms

open FixedTangent Spinor MvPolynomial FiniteTensorProduct FixedValenceDiagram
open FixedValenceShiftAtoms NormalizedContractionDiagram ActualContractionTensor
open ActualFirstOpening ActualPrimedOpening ActualPrimedReplacement
open ContractionEdgeDeletion ContractionOpeningFormula BiTensorDiagonal
open AtomicMassTransfer
open scoped BigOperators

/-- Determined by the original input and output valences; not an atom cap. -/
def edgeBudget {a : ℕ} (p q : Fin a → ℕ) (N M : ℕ) : ℕ :=
  ((∑ i : Fin a, p i) + (∑ i : Fin a, q i) - (N + M)) / 2

theorem incident_count_le_edges {a e : ℕ} (D : Diagram a e) (v : Fin a)
    (hD : LoopFree D) : (incidentPorts D v).length ≤ e := by
  have ports (t u : Port e) (ht : t ∈ incidentPorts D v) (hu : u ∈ incidentPorts D v)
      (he : t.1 = u.1) : t = u := by
    have htv := (incidentPorts_mem D v t).mp ht
    have huv := (incidentPorts_mem D v u).mp hu
    rcases t with ⟨x, i⟩
    rcases u with ⟨y, j⟩
    dsimp only at he
    subst y
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hD x (htv.trans huv.symm))
    · exact False.elim (hD x (huv.trans htv.symm))
    · rfl
  have hi : Function.Injective (fun j : Fin (incidentPorts D v).length =>
      ((incidentPorts D v).get j).1) := by
    intro i j hij
    apply (incidentPorts_nodup D v).injective_get
    exact ports _ _ (List.get_mem _ _) (List.get_mem _ _) hij
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem sum_get {α E : Type*} [AddCommMonoid E] (L : List α) (F : α → E) :
    (∑ j : Fin L.length, F (L.get j)) = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
      change (∑ j : Fin (L.length + 1), F ((x :: L).get j)) = F x + (L.map F).sum
      rw [Fin.sum_univ_succ]
      change F x + (∑ j : Fin L.length, F (L.get j)) = F x + (L.map F).sum
      exact congrArg (fun y => F x + y) ih

theorem get_owner {a e : ℕ} (D : Diagram a e) (v : Fin a)
    (j : Fin (incidentPorts D v).length) : D.owner ((incidentPorts D v).get j) = v :=
  (incidentPorts_mem D v _).mp (List.get_mem _ _)

/-- Delete exactly the incident edge; preserve all remaining ordered ports,
admissibility, loop freedom and the actual raised output valence. -/
def deletedLeft {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (k : ℕ) (t : Port A.leftEdges) (hp : p (A.left.owner t) = k + 1) :
    Atom (Function.update p (A.left.owner t) k) q (N + 1) M := by
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ e =>
      exact {
        leftEdges := e, rightEdges := f, left := deleteDiagram D t.1, right := E
        left_valid := ContractionGeneralValidity.deleted_admissible D t.1 t.2 p k hp hD
        right_valid := hE
        left_loopFree := ContractionOpeningValidity.deleted_loopFree D t.1 lD
        right_loopFree := lE
        left_output := by rw [deleted_actual_output_rank D t p k hp hD, hN]
        right_output := hM }

def deletedRight {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (k : ℕ) (t : Port A.rightEdges) (hq : q (A.right.owner t) = k + 1) :
    Atom p (Function.update q (A.right.owner t) k) N (M + 1) := by
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases f with
  | zero => exact Fin.elim0 t.1
  | succ f =>
      exact {
        leftEdges := e, rightEdges := f, left := D, right := deleteDiagram E t.1
        left_valid := hD
        right_valid := ContractionGeneralValidity.deleted_admissible E t.1 t.2 q k hq hE
        left_loopFree := lD
        right_loopFree := ContractionOpeningValidity.deleted_loopFree E t.1 lE
        left_output := hN
        right_output := by rw [deleted_actual_output_rank E t q k hq hE, hM] }

def openedLeftAt {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (t : Port A.leftEdges)
    (ht : A.left.owner t = v) : Atom (Function.update p v k) q (N + 1) M := by
  cases ht
  exact deletedLeft A k t hp

def openedRightAt {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (t : Port A.rightEdges)
    (ht : A.right.owner t = v) : Atom p (Function.update q v k) N (M + 1) := by
  cases ht
  exact deletedRight A k t hq

def coefficient (k : ℕ) {e : ℕ} (t : Port e) : ℂ :=
  (((k + 1 : ℕ) : ℂ))⁻¹ * portSign t

def leftRepresentation {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) :
    Atom (Function.update p v k) q (N + 1) M →₀ ℂ :=
  ∑ j : Fin (incidentPorts A.left v).length, Finsupp.single
    (openedLeftAt A v k hp ((incidentPorts A.left v).get j) (get_owner A.left v j))
    (coefficient k ((incidentPorts A.left v).get j))

def rightRepresentation {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) :
    Atom p (Function.update q v k) N (M + 1) →₀ ℂ :=
  ∑ j : Fin (incidentPorts A.right v).length, Finsupp.single
    (openedRightAt A v k hq ((incidentPorts A.right v).get j) (get_owner A.right v j))
    (coefficient k ((incidentPorts A.right v).get j))

theorem portSign_norm {e : ℕ} (t : Port e) : ‖portSign t‖ = 1 := by
  unfold portSign orientationSign
  split <;> simp

theorem coefficient_norm (k : ℕ) {e : ℕ} (t : Port e) :
    ‖coefficient k t‖ = 1 / ((k + 1 : ℕ) : ℝ) := by
  simp only [coefficient, norm_mul, norm_inv, Complex.norm_natCast,
    portSign_norm, mul_one, one_div]

theorem leftRepresentation_mass_le {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (A : Atom p q N M) (v : Fin a) (k : ℕ) (hp : p v = k + 1) :
    FiniteAtomicMass.coefficientMass (leftRepresentation A v k hp) ≤
      (edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  classical
  have hc : (incidentPorts A.left v).length ≤ edgeBudget p q N M := by
    change (incidentPorts A.left v).length ≤
      ((∑ i, p i) + (∑ i, q i) - (N + M)) / 2
    rw [← total_edges_eq A]
    have h := incident_count_le_edges A.left v A.left_loopFree
    omega
  calc
    _ ≤ ∑ j : Fin (incidentPorts A.left v).length,
        ‖coefficient k ((incidentPorts A.left v).get j)‖ := by
      exact (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = ((incidentPorts A.left v).length : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      simp only [coefficient_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem rightRepresentation_mass_le {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ}
    (A : Atom p q N M) (v : Fin a) (k : ℕ) (hq : q v = k + 1) :
    FiniteAtomicMass.coefficientMass (rightRepresentation A v k hq) ≤
      (edgeBudget p q N M : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  classical
  have hc : (incidentPorts A.right v).length ≤ edgeBudget p q N M := by
    change (incidentPorts A.right v).length ≤
      ((∑ i, p i) + (∑ i, q i) - (N + M)) / 2
    rw [← total_edges_eq A]
    have h := incident_count_le_edges A.right v A.right_loopFree
    omega
  calc
    _ ≤ ∑ j : Fin (incidentPorts A.right v).length,
        ‖coefficient k ((incidentPorts A.right v).get j)‖ := by
      exact (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = ((incidentPorts A.right v).length : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      simp only [coefficient_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem deletedLeft_joint {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (k : ℕ) (t : Port A.leftEdges) (hp : p (A.left.owner t) = k + 1)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q (A.left.owner t))) :
    jointDiagonal (N + 1) M (atomMap (deletedLeft A k t hp)
      (replaceInputFamily p q U (A.left.owner t) k W)) =
      openedActualJoint A.left A.right p q U k t W := by
  rw [joint_atomMap]
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ e => rfl

theorem deletedRight_joint {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (k : ℕ) (t : Port A.rightEdges) (hq : q (A.right.owner t) = k + 1)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p (A.right.owner t)) k) :
    jointDiagonal N (M + 1) (atomMap (deletedRight A k t hq)
      (replaceInputFamilyRight p q U (A.right.owner t) k W)) =
      openedActualRightJoint A.left A.right p q U k t W := by
  rw [joint_atomMap]
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases f with
  | zero => exact Fin.elim0 t.1
  | succ f => rfl

theorem openedLeftAt_joint {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (t : Port A.leftEdges) (ht : A.left.owner t = v)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v)) :
    jointDiagonal (N + 1) M (atomMap (openedLeftAt A v k hp t ht)
      (replaceInputFamily p q U v k W)) = openedAtVertex A.left A.right p q U v k W t := by
  cases ht
  simpa only [openedLeftAt, openedAtVertex, dite_true, castTensor] using deletedLeft_joint A k t hp U W

theorem openedRightAt_joint {a : ℕ} {p q : Fin a → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (t : Port A.rightEdges) (ht : A.right.owner t = v)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v) k) :
    jointDiagonal N (M + 1) (atomMap (openedRightAt A v k hq t ht)
      (replaceInputFamilyRight p q U v k W)) = openedAtVertexRight A.left A.right p q U v k W t := by
  cases ht
  simpa only [openedRightAt, openedAtVertexRight, dite_true, castTensor] using deletedRight_joint A k t hq U W

end ProjectiveTwistorEinsteinGerms.FixedValenceOpeningAtoms
end
