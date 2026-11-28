module

public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.LinearCombination

/-!
# The two original symplectic spin factors and their actual vector action

The original ordered epsilon matrices and four-component vector indices are
used. The kernel is computed on the actual matrices, retaining the nontrivial
full-spin element (-I,-I). Surjectivity onto an orthogonal group and analytic
covering/lift assertions are separate, and are not assumed here.
The natural action is on S and S' and their vector tensor product. A wave
covector or a covariant spinor transforms by the dual action; the product
coordinate formula below does not identify that dual action with this one.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FullSpinGroup

open FixedTangent PlaneWaves
open scoped BigOperators

abbrev Factor := Matrix.SpecialLinearGroup SpinIndex ℂ
abbrev Spin := Factor × Factor
abbrev Spinor := SpinIndex → ℂ

def spinorAction (A : Factor) : Spinor ≃ₗ[ℂ] Spinor := A.toLin'

theorem spinorAction_apply (A : Factor) (v : Spinor) (a : SpinIndex) :
    spinorAction A v a = ∑ b, A a b * v b := rfl

theorem determinant_one (A : Factor) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

theorem epsilon_transform (A : Matrix SpinIndex SpinIndex ℂ) (a b : SpinIndex) :
    (∑ i, ∑ j, A a i * A b j * epsilonLower i j) = A.det * epsilonLower a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two, epsilonLower, Matrix.det_fin_two] <;> ring

theorem epsilon_preserved (A : Factor) (a b : SpinIndex) :
    (∑ i, ∑ j, A a i * A b j * epsilonLower i j) = epsilonLower a b := by
  rw [epsilon_transform, A.det_coe, one_mul]

def epsilonPair (u v : Spinor) : ℂ := u 0 * v 1 - u 1 * v 0

theorem epsilonPair_preserved (A : Factor) (u v : Spinor) :
    epsilonPair (spinorAction A u) (spinorAction A v) = epsilonPair u v := by
  calc
    _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * epsilonPair u v := by
      simp only [epsilonPair, spinorAction_apply, Fin.sum_univ_two]
      ring
    _ = _ := by rw [determinant_one, one_mul]

def vectorMatrix (g : Spin) : Matrix Index Index ℂ :=
  fun a b => g.1 a.1 b.1 * g.2 a.2 b.2

theorem vectorMatrix_one : vectorMatrix (1 : Spin) = 1 := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [vectorMatrix, Matrix.one_apply]

theorem vectorMatrix_mul (g h : Spin) : vectorMatrix (g * h) = vectorMatrix g * vectorMatrix h := by
  ext a b
  simp only [vectorMatrix, Prod.fst_mul, Prod.snd_mul,
    Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

def vectorAction : Spin →* (Point ≃ₗ[ℂ] Point) where
  toFun g := LinearEquiv.ofLinearMap (Matrix.toLin' (vectorMatrix g))
    (Matrix.toLin' (vectorMatrix g⁻¹))
    (by rw [← Matrix.toLin'_mul, ← vectorMatrix_mul, mul_inv_cancel, vectorMatrix_one,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← vectorMatrix_mul, inv_mul_cancel, vectorMatrix_one,
      Matrix.toLin'_one])
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    change Matrix.toLin' (vectorMatrix 1) = LinearMap.id
    rw [vectorMatrix_one, Matrix.toLin'_one]
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    change Matrix.toLin' (vectorMatrix (g * h)) =
      (Matrix.toLin' (vectorMatrix g)).comp (Matrix.toLin' (vectorMatrix h))
    rw [vectorMatrix_mul, Matrix.toLin'_mul]

theorem vectorAction_apply (g : Spin) (v : Point) (a : Index) :
    vectorAction g v a = ∑ b, g.1 a.1 b.1 * g.2 a.2 b.2 * v b := rfl

theorem vectorAction_product_coordinates (g : Spin) (κ lam : Spinor) :
    vectorAction g (spinCovector κ lam) =
      spinCovector (spinorAction g.1 κ) (spinorAction g.2 lam) := by
  funext a
  simp only [vectorAction_apply, spinCovector, spinorAction_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem metric_tensor_factorization (A B : Matrix SpinIndex SpinIndex ℂ) (a b : Index) :
    (∑ i : Index, ∑ j : Index,
      (A a.1 i.1 * B a.2 i.2) * (A b.1 j.1 * B b.2 j.2) * metric i j) =
      (∑ i, ∑ j, A a.1 i * A b.1 j * epsilonLower i j) *
        (∑ i, ∑ j, B a.2 i * B b.2 j * epsilonLower i j) := by
  simp only [metric, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem metric_tensor_preserved (g : Spin) (a b : Index) :
    (∑ i, ∑ j, vectorMatrix g a i * vectorMatrix g b j * metric i j) = metric a b := by
  unfold vectorMatrix
  rw [metric_tensor_factorization, epsilon_preserved, epsilon_preserved]
  rfl

theorem metric_columns_preserved (g : Spin) (a b : Index) :
    (∑ i, ∑ j, vectorMatrix g i a * vectorMatrix g j b * metric i j) = metric a b := by
  change (∑ i : Index, ∑ j : Index,
    ((g.1 : Matrix SpinIndex SpinIndex ℂ).transpose a.1 i.1 *
      (g.2 : Matrix SpinIndex SpinIndex ℂ).transpose a.2 i.2) *
    ((g.1 : Matrix SpinIndex SpinIndex ℂ).transpose b.1 j.1 *
      (g.2 : Matrix SpinIndex SpinIndex ℂ).transpose b.2 j.2) * metric i j) = _
  rw [metric_tensor_factorization, epsilon_transform, epsilon_transform,
    Matrix.det_transpose, Matrix.det_transpose, g.1.det_coe, g.2.det_coe, one_mul, one_mul]
  rfl

def minusIdentity : Factor := ⟨-1, by norm_num [Matrix.det_fin_two]⟩

theorem minusIdentity_apply (a b : SpinIndex) :
    minusIdentity a b = -(1 : Matrix SpinIndex SpinIndex ℂ) a b := rfl

theorem spinorAction_minusIdentity (v : Spinor) : spinorAction minusIdentity v = -v := by
  funext a
  simp [spinorAction_apply, minusIdentity_apply, Matrix.one_apply]

theorem minusIdentity_ne_one : minusIdentity ≠ 1 := by
  intro h
  have he := congrArg (fun A : Factor => A 0 0) h
  norm_num [minusIdentity, ] at he

def central : Spin := (minusIdentity, minusIdentity)

theorem central_ne_one : central ≠ 1 := by
  intro h
  exact minusIdentity_ne_one (congrArg Prod.fst h)

theorem vectorMatrix_central : vectorMatrix central = 1 := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [vectorMatrix, central, minusIdentity, Matrix.one_apply]

theorem vectorMatrix_kernel (g : Spin) : vectorMatrix g = 1 ↔ g = 1 ∨ g = central := by
  constructor
  · intro h
    have hc (a a' b b' : SpinIndex) :
        g.1 a b * g.2 a' b' = (1 : Matrix Index Index ℂ) (a, a') (b, b') :=
      congrArg (fun M : Matrix Index Index ℂ => M (a, a') (b, b')) h
    have h00 : g.1 0 0 * g.2 0 0 = 1 := by simpa using hc 0 0 0 0
    have ha : g.1 0 0 ≠ 0 := by
      intro he
      rw [he, zero_mul] at h00
      exact zero_ne_one h00
    have hb : g.2 0 0 ≠ 0 := by
      intro he
      rw [he, mul_zero] at h00
      exact zero_ne_one h00
    have ha10 : g.1 1 0 = 0 := by
      have he : g.1 1 0 * g.2 0 0 = 0 := by simpa using hc 1 0 0 0
      exact (mul_eq_zero.mp he).resolve_right hb
    have ha01 : g.1 0 1 = 0 := by
      have he : g.1 0 1 * g.2 0 0 = 0 := by simpa using hc 0 0 1 0
      exact (mul_eq_zero.mp he).resolve_right hb
    have hb10 : g.2 1 0 = 0 := by
      have he : g.1 0 0 * g.2 1 0 = 0 := by simpa using hc 0 1 0 0
      exact (mul_eq_zero.mp he).resolve_left ha
    have hb01 : g.2 0 1 = 0 := by
      have he : g.1 0 0 * g.2 0 1 = 0 := by simpa using hc 0 0 0 1
      exact (mul_eq_zero.mp he).resolve_left ha
    have ha11 : g.1 1 1 = g.1 0 0 := by
      apply mul_right_cancel₀ hb
      have he : g.1 1 1 * g.2 0 0 = 1 := by simpa using hc 1 0 1 0
      exact he.trans h00.symm
    have hb11 : g.2 1 1 = g.2 0 0 := by
      apply mul_left_cancel₀ ha
      have he : g.1 0 0 * g.2 1 1 = 1 := by simpa using hc 0 1 0 1
      exact he.trans h00.symm
    have hd := determinant_one g.1
    rw [ha11, ha01, ha10, zero_mul, sub_zero] at hd
    have he : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by
      linear_combination hd
    rcases mul_eq_zero.mp he with hp | hm
    · have hap : g.1 0 0 = 1 := sub_eq_zero.mp hp
      have hbp : g.2 0 0 = 1 := by simpa only [hap, one_mul] using h00
      left
      apply Prod.ext
      · apply Matrix.SpecialLinearGroup.ext
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [hap, ha01, ha10, ha11]
      · apply Matrix.SpecialLinearGroup.ext
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [hbp, hb01, hb10, hb11]
    · have ham : g.1 0 0 = -1 := by linear_combination hm
      have hbm : g.2 0 0 = -1 := by
        simpa only [ham, neg_one_mul, neg_neg] using congrArg Neg.neg h00
      right
      apply Prod.ext
      · apply Matrix.SpecialLinearGroup.ext
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [central, minusIdentity, ham, ha01, ha10, ha11]
      · apply Matrix.SpecialLinearGroup.ext
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [central, minusIdentity, hbm, hb01, hb10, hb11]
  · rintro (rfl | rfl)
    · exact vectorMatrix_one
    · exact vectorMatrix_central

theorem vectorAction_kernel (g : Spin) : vectorAction g = 1 ↔ g = 1 ∨ g = central := by
  rw [← vectorMatrix_kernel]
  constructor
  · intro h
    apply Matrix.toLin'.injective
    have he := congrArg LinearEquiv.toLinearMap h
    change Matrix.toLin' (vectorMatrix g) = LinearMap.id at he
    simpa only [Matrix.toLin'_one] using he
  · intro h
    apply LinearEquiv.toLinearMap_injective
    change Matrix.toLin' (vectorMatrix g) = LinearMap.id
    rw [h, Matrix.toLin'_one]

theorem vectorAction_central : vectorAction central = 1 :=
  (vectorAction_kernel central).mpr (Or.inr rfl)

theorem vectorAction_not_injective : ¬ Function.Injective vectorAction := by
  intro h
  exact central_ne_one (h (vectorAction_central.trans vectorAction.map_one.symm))

end ProjectiveTwistorEinsteinGerms.FullSpinGroup
