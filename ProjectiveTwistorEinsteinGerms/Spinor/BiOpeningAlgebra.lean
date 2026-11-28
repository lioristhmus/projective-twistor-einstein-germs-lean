module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiContractionSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiOpeningAlgebra

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorSeparation BiContractionSeparation
open NormalizedContractionDiagram ActualContractionTensor
open scoped BigOperators

def contractLeft (T : SpinIndex → BiPoly) : BiPoly := C (X 0) * T 0 + C (X 1) * T 1

def lowerLeft (P : BiPoly) (c : SpinIndex) : BiPoly :=
  if c = 0 then -(C (X 1) * P) else C (X 0) * P

theorem separate_add_left (f h g : Poly) : separate (f + h) g = separate f g + separate h g := by
  simp only [separate, map_add, add_mul]

theorem separate_smul_left (c : ℂ) (f g : Poly) : separate (c • f) g = c • separate f g := by
  simpa only [one_smul, mul_one] using separate_smul c 1 f g

theorem separate_list_sum_left {α : Type*} (L : List α) (F : α → Poly) (g : Poly) :
    separate (L.map F).sum g = (L.map (fun t => separate (F t) g)).sum := by
  induction L with
  | nil => simp [separate]
  | cons a L ih => simp only [List.map_cons, List.sum_cons, separate_add_left, ih]

theorem contractLeft_sum {ι : Type*} [Fintype ι] (T : ι → SpinIndex → BiPoly) :
    contractLeft (fun c => ∑ i, T i c) = ∑ i, contractLeft (T i) := by
  simp only [contractLeft, Finset.mul_sum, Finset.sum_add_distrib]

theorem contractLeft_separate (T : SpinIndex → Poly) (g : Poly) :
    contractLeft (fun c => separate (T c) g) = separate (contract T) g := by
  simp only [contractLeft, contract, separate, leftLift_apply, map_add, map_mul]
  ring

theorem lowerLeft_sum {ι : Type*} [Fintype ι] (F : ι → BiPoly) (c : SpinIndex) :
    lowerLeft (∑ i, F i) c = ∑ i, lowerLeft (F i) c := by
  fin_cases c <;> simp [lowerLeft, Finset.mul_sum, Finset.sum_neg_distrib]

theorem lowerLeft_separate (f g : Poly) (c : SpinIndex) :
    lowerLeft (separate f g) c = separate (lower f c) g := by
  fin_cases c <;> simp [lowerLeft, lower, separate, leftLift_apply, mul_assoc]
  ring

theorem separate_update {ι : Type*} [DecidableEq ι] (A B : ι → Poly) (v : ι) (g : Poly) :
    (fun i => separate (Function.update A v g i) (B i)) =
      Function.update (fun i => separate (A i) (B i)) v (separate g (B v)) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp
  · simp [Function.update, hi]

theorem sum_update_inputs {ι : Type*} [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (F : ∀ i, κ i → BiPoly) (v : ι) (G : κ v → BiPoly) :
    (fun i => ∑ k, Function.update F v G i k) =
      Function.update (fun i => ∑ k, F i k) v (∑ k, G k) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp
  · simp [Function.update, hi]

theorem eval_update_inputs {ι : Type*} [DecidableEq ι] {κ : ι → Type*}
    (F : ∀ i, κ i → BiPoly) (v : ι) (G : κ v → BiPoly) (r : ∀ i, κ i) :
    (fun i => Function.update F v G i (r i)) =
      Function.update (fun i => F i (r i)) v (G (r v)) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp
  · simp [Function.update, hi]

theorem jointValue_update_sum {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ v, Fintype (κ v)]
    (F : ∀ v, κ v → BiPoly) (v : Fin a) (G : κ v → BiPoly) :
    jointValue D E p q (Function.update (fun i => ∑ k, F i k) v (∑ k, G k)) =
      ∑ r : ∀ i, κ i, jointValue D E p q (Function.update (fun i => F i (r i)) v (G (r v))) := by
  calc
    _ = jointValue D E p q (fun i => ∑ k, Function.update F v G i k) :=
      congrArg (jointValue D E p q) (sum_update_inputs F v G).symm
    _ = ∑ r : ∀ i, κ i, jointValue D E p q (fun i => Function.update F v G i (r i)) :=
      jointValue_sum_inputs D E p q _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (jointValue D E p q) (eval_update_inputs F v G r)

theorem jointValue_update_separate {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (A B : Fin a → Poly) (v : Fin a) (g : Poly) :
    jointValue D E p q (Function.update (fun i => separate (A i) (B i)) v (separate g (B v))) =
      separate (value D p (Function.update A v g)) (value E q B) := by
  rw [← separate_update, jointValue_separate]

theorem lower_replacement_expansion {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ v, Fintype (κ v)]
    (A B : ∀ v, κ v → Poly) (v : Fin a) (G : κ v → Poly) (c : SpinIndex) :
    jointValue D E p q (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
      (lowerLeft (∑ k, separate (G k) (B v k)) c)) =
      ∑ r : ∀ i, κ i, separate
        (value D p (Function.update (fun i => A i (r i)) v (lower (G (r v)) c)))
        (value E q (fun i => B i (r i))) := by
  rw [lowerLeft_sum, jointValue_update_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [lowerLeft_separate]
  exact jointValue_update_separate D E p q _ _ v _

theorem finite_list_sum_swap {ι α R : Type*} [Fintype ι] [AddCommMonoid R]
    (L : List α) (T : ι → α → R) :
    (∑ r : ι, (L.map (T r)).sum) = (L.map (fun t => ∑ r : ι, T r t)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

end ProjectiveTwistorEinsteinGerms.BiOpeningAlgebra
end
