module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_3_contact_local_optical_obstruction_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition 9.3 (`S_9_3_contact_local_optical_obstruction_v1_v1`)

Self-contained proof of all seven clauses of `T_9_3_contact_local_optical_obstruction_v1`:
1. Explicit simplicity of `sp_4(ℂ)` via Cartan eigenspace isolation (`ad(H_1 + 5 H_2)`) and
   root-bracket generation, combined with `dim gl_2 = 4 < 5 ≤ 10`, forcing every Lie hom
   `sp_4(ℂ) → gl_2(ℂ)` to vanish.
2. Explicit symplectic basis completion proving `Sp_4(ℂ)` transitivity on `H \ {0}`.
3. Exact symmetric Darboux contact bracket `{z^a ℓ, z^b m}`.
4. Vanishing of finite-order contact-jet Lie homomorphisms on `sp_4(ℂ)`, every `z^a Sym^d H^*`
   (`d > 0`), and every `z^k` (`k ≥ 2`), factoring through contact dilation `ℂ · z`.
5. Classification of holomorphic `ℂ^* → GL_2(ℂ)` homomorphisms by 2x2 upper-triangularization
   and scalar ODEs, Chern-class matching on `Q = ℙ^1 × ℙ^1`, and nonzero fixed fiber vector.
6. Integration of flat `Hess_0 σ = 0` on `Metric.ball 0 R`, small translation rigidity,
   weight-one conformal dilation killing, and the combined non-existence obstruction.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent
open scoped BigOperators

/-! ### Section 1: Explicit simplicity of `sp_4(ℂ)` and vanishing of `sp_4(ℂ) → gl_2(ℂ)` -/

private def p93H1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

private def p93H2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]

private def p93X1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private def p93Y1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

private def p93X2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

private def p93Y2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0]

private def p93Ep : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0]

private def p93Em : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

private def p93Bp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private def p93Cm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 1, 0, 0, 0]

private def p93H0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 5, 0, 0; 0, 0, -1, 0; 0, 0, 0, -5]

private theorem p93_mat_mul_entry (A B : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]

private theorem p93_mat_mul_entry2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem p93_pderiv_smul {σ : Type*} [DecidableEq σ] (i : σ) (c : ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (c • p) = c • MvPolynomial.pderiv i p := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul]

private theorem p93_sp4_add {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : IsP93Sp4Lie X) (hY : IsP93Sp4Lie Y) : IsP93Sp4Lie (X + Y) := by
  unfold IsP93Sp4Lie at *
  rw [Matrix.transpose_add, add_mul, mul_add]
  calc
    X.transpose * p93J + Y.transpose * p93J + (p93J * X + p93J * Y) =
        (X.transpose * p93J + p93J * X) + (Y.transpose * p93J + p93J * Y) := by abel
    _ = 0 := by rw [hX, hY, add_zero]

private theorem p93_sp4_smul (c : ℂ) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : IsP93Sp4Lie X) : IsP93Sp4Lie (c • X) := by
  unfold IsP93Sp4Lie at *
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]

private theorem p93_sp4_basis_mem :
    IsP93Sp4Lie p93H1 ∧ IsP93Sp4Lie p93H2 ∧ IsP93Sp4Lie p93X1 ∧ IsP93Sp4Lie p93Y1 ∧
    IsP93Sp4Lie p93X2 ∧ IsP93Sp4Lie p93Y2 ∧ IsP93Sp4Lie p93Ep ∧ IsP93Sp4Lie p93Em ∧
    IsP93Sp4Lie p93Bp ∧ IsP93Sp4Lie p93Cm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93H1]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93H2]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93X1]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Y1]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93X2]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Y2]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Ep]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Em]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Bp]
  · ext i j; rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J, p93Cm]

private theorem p93_sp4_H0_mem : IsP93Sp4Lie p93H0 := by
  ext i j
  rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [p93J, p93H0]

private theorem p93_sp4_expand (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : IsP93Sp4Lie X) :
    X = X 0 0 • p93H1 + X 1 1 • p93H2 + X 0 2 • p93X1 + X 2 0 • p93Y1 +
      X 1 3 • p93X2 + X 3 1 • p93Y2 + X 0 1 • p93Ep + X 1 0 • p93Em +
      X 0 3 • p93Bp + X 2 1 • p93Cm := by
  have hent : ∀ i j : Fin 4, (X.transpose * p93J + p93J * X) i j = 0 := fun i j =>
    congrFun (congrFun hX i) j
  have h22 : X 2 2 = -X 0 0 := by
    have h := hent 0 2
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination h
  have h33 : X 3 3 = -X 1 1 := by
    have h := hent 1 3
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination h
  have h32 : X 3 2 = -X 0 1 := by
    have h := hent 1 2
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination h
  have h23 : X 2 3 = -X 1 0 := by
    have h := hent 0 3
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination h
  have h12 : X 1 2 = X 0 3 := by
    have h := hent 2 3
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination h
  have h30 : X 3 0 = X 2 1 := by
    have h := hent 0 1
    rw [Matrix.add_apply, p93_mat_mul_entry, p93_mat_mul_entry] at h
    simp only [Matrix.transpose_apply] at h
    simp [p93J] at h
    linear_combination -h
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [p93H1, p93H2, p93X1, p93Y1, p93X2, p93Y2, p93Ep, p93Em, p93Bp, p93Cm,
      h22, h33, h32, h23, h12, h30]

private theorem p93_sp4_H0_eigs :
    p93MatBracket p93H0 p93H1 = (0 : ℂ) • p93H1 ∧
    p93MatBracket p93H0 p93H2 = (0 : ℂ) • p93H2 ∧
    p93MatBracket p93H0 p93X1 = (2 : ℂ) • p93X1 ∧
    p93MatBracket p93H0 p93Y1 = (-2 : ℂ) • p93Y1 ∧
    p93MatBracket p93H0 p93X2 = (10 : ℂ) • p93X2 ∧
    p93MatBracket p93H0 p93Y2 = (-10 : ℂ) • p93Y2 ∧
    p93MatBracket p93H0 p93Ep = (-4 : ℂ) • p93Ep ∧
    p93MatBracket p93H0 p93Em = (4 : ℂ) • p93Em ∧
    p93MatBracket p93H0 p93Bp = (6 : ℂ) • p93Bp ∧
    p93MatBracket p93H0 p93Cm = (-6 : ℂ) • p93Cm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93H1]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93H2]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93X1]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Y1]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93X2]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Y2]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Ep] <;> norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Em] <;> norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Bp] <;> norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H0, p93Cm] <;> norm_num

private theorem p93_sp4_root_brackets :
    p93MatBracket p93Ep p93Bp = (2 : ℂ) • p93X1 ∧
    p93MatBracket p93Em p93X1 = p93Bp ∧
    p93MatBracket p93Em p93Bp = (2 : ℂ) • p93X2 ∧
    p93MatBracket p93Cm p93X1 = -p93Ep ∧
    p93MatBracket p93Cm p93X2 = -p93Em ∧
    p93MatBracket p93Y1 p93Ep = p93Cm ∧
    p93MatBracket p93Ep p93Cm = (-2 : ℂ) • p93Y2 ∧
    p93MatBracket p93Em p93Cm = (-2 : ℂ) • p93Y1 ∧
    p93MatBracket p93X1 p93Y1 = p93H1 ∧
    p93MatBracket p93X2 p93Y2 = p93H2 ∧
    p93MatBracket p93Ep p93X2 = p93Bp ∧
    p93MatBracket p93H1 p93X1 = (2 : ℂ) • p93X1 ∧
    p93MatBracket p93H2 p93X2 = (2 : ℂ) • p93X2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Ep, p93Bp, p93X1]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
    fin_cases i <;> fin_cases j <;> simp [p93Em, p93X1, p93Bp]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Em, p93Bp, p93X2]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Cm, p93X1, p93Ep]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Cm, p93X2, p93Em]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
    fin_cases i <;> fin_cases j <;> simp [p93Y1, p93Ep, p93Cm]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Ep, p93Cm, p93Y2]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Em, p93Cm, p93Y1]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
    fin_cases i <;> fin_cases j <;> simp [p93X1, p93Y1, p93H1]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
    fin_cases i <;> fin_cases j <;> simp [p93X2, p93Y2, p93H2]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
    fin_cases i <;> fin_cases j <;> simp [p93Ep, p93X2, p93Bp]
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H1, p93X1]
    norm_num
  · ext i j; rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [p93H2, p93X2]
    norm_num

private theorem p93_eig_isolate {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : M →ₗ[ℂ] M) (I : Submodule ℂ M) (hTI : ∀ m ∈ I, T m ∈ I) :
    ∀ (S : Finset ℂ) (f : ℂ → M),
      (∀ c ∈ S, T (f c) = c • f c) → (∑ c ∈ S, f c) ∈ I → ∀ c ∈ S, f c ∈ I := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ hc
    exact absurd hc (Finset.notMem_empty _)
  | @insert a s ha ih =>
    intro f hTf hsum
    rw [Finset.sum_insert ha] at hsum
    have hstep : T (f a + ∑ c ∈ s, f c) - a • (f a + ∑ c ∈ s, f c) ∈ I :=
      I.sub_mem (hTI _ hsum) (I.smul_mem a hsum)
    have hrew : T (f a + ∑ c ∈ s, f c) - a • (f a + ∑ c ∈ s, f c) =
        ∑ c ∈ s, (c - a) • f c := by
      rw [map_add, map_sum, hTf a (Finset.mem_insert_self a s), smul_add, Finset.smul_sum,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c hc
      rw [hTf c (Finset.mem_insert_of_mem hc), sub_smul]
    rw [hrew] at hstep
    have hih := ih (fun c => (c - a) • f c)
      (fun c hc => by rw [map_smul, hTf c (Finset.mem_insert_of_mem hc), smul_comm])
      hstep
    have hs : ∀ c ∈ s, f c ∈ I := by
      intro c hc
      have hne : c - a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (heq ▸ hc))
      have hmul := I.smul_mem (c - a)⁻¹ (hih c hc)
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
    have hfa : f a ∈ I := by
      have hsub := I.sub_mem hsum (I.sum_mem hs)
      rwa [add_sub_cancel_right] at hsub
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · exact hfa
    · exact hs c hcs

private theorem p93_lin_dep :
    ∀ (n : ℕ) (v : Fin (n + 1) → Fin n → ℂ),
      ∃ c : Fin (n + 1) → ℂ, (∃ i, c i ≠ 0) ∧ ∑ i, c i • v i = 0 := by
  intro n
  induction n with
  | zero =>
    intro v
    refine ⟨fun _ => 1, ⟨0, one_ne_zero⟩, ?_⟩
    funext k
    exact k.elim0
  | succ n ih =>
    intro v
    by_cases hall : ∀ i : Fin (n + 2), v i 0 = 0
    · obtain ⟨d, ⟨i0, hi0⟩, hsum⟩ := ih (fun i : Fin (n + 1) => fun j : Fin n => v i.castSucc j.succ)
      refine ⟨Fin.snoc d 0, ⟨i0.castSucc, by simpa using hi0⟩, ?_⟩
      funext k
      rw [Finset.sum_apply, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, zero_mul,
        add_zero, Pi.zero_apply]
      refine Fin.cases ?_ ?_ k
      · simp [hall]
      · intro j
        simpa [Finset.sum_apply] using congrFun hsum j
    · have hex : ∃ i0 : Fin (n + 2), v i0 0 ≠ 0 := by
        by_contra hno
        exact hall fun i => by by_contra hne; exact hno ⟨i, hne⟩
      obtain ⟨i0, hi0⟩ := hex
      let w : Fin (n + 1) → Fin n → ℂ := fun k j =>
        v (i0.succAbove k) j.succ - (v (i0.succAbove k) 0 / v i0 0) * v i0 j.succ
      obtain ⟨d, ⟨k0, hk0⟩, hd⟩ := ih w
      let c0 : ℂ := -∑ k : Fin (n + 1), d k * (v (i0.succAbove k) 0 / v i0 0)
      let c : Fin (n + 2) → ℂ := i0.insertNth c0 d
      refine ⟨c, ⟨i0.succAbove k0, by simpa [c] using hk0⟩, ?_⟩
      funext j
      rw [Finset.sum_apply, Fin.sum_univ_succAbove _ i0]
      simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Fin.cases ?_ ?_ j
      · dsimp only [c0]
        rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
        apply Finset.sum_congr rfl
        intro k _
        field_simp [hi0]
      · intro r
        have hdr : ∑ k : Fin (n + 1), d k * w k r = 0 := by
          simpa [Finset.sum_apply] using congrFun hd r
        dsimp only [c0]
        rw [neg_mul, Finset.sum_mul]
        calc
          -(∑ k : Fin (n + 1), d k * (v (i0.succAbove k) 0 / v i0 0) * v i0 r.succ) +
              ∑ k : Fin (n + 1), d k * v (i0.succAbove k) r.succ =
              ∑ k : Fin (n + 1), d k * w k r := by
            rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            dsimp only [w]
            ring
          _ = 0 := hdr

private theorem p93_sp4_hom_eq_zero (rho : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hrho : IsP93Sp4LieHom rho) : ∀ X, IsP93Sp4Lie X → rho X = 0 := by
  have hb := p93_sp4_basis_mem
  have hbr := p93_sp4_root_brackets
  have hzero_of_X1 : rho p93X1 = 0 → ∀ X, IsP93Sp4Lie X → rho X = 0 := by
    intro hX1
    have hBp : rho p93Bp = 0 := by
      rw [← hbr.2.1, hrho.2.2 _ _ hb.2.2.2.2.2.2.2.1 hb.2.2.1, hX1]
      simp [p93MatBracket]
    have hX2 : rho p93X2 = 0 := by
      have h2 : (2 : ℂ) • rho p93X2 = 0 := by
        rw [← hrho.2.1 2 _ hb.2.2.2.2.1, ← hbr.2.2.1,
          hrho.2.2 _ _ hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1, hBp]
        simp [p93MatBracket]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hEp : rho p93Ep = 0 := by
      have hneg : (-1 : ℂ) • rho p93Ep = 0 := by
        rw [← hrho.2.1 (-1) _ hb.2.2.2.2.2.2.1, neg_one_smul, ← hbr.2.2.2.1,
          hrho.2.2 _ _ hb.2.2.2.2.2.2.2.2.2 hb.2.2.1, hX1]
        simp [p93MatBracket]
      exact (smul_eq_zero.mp hneg).resolve_left (by norm_num)
    have hEm : rho p93Em = 0 := by
      have hneg : (-1 : ℂ) • rho p93Em = 0 := by
        rw [← hrho.2.1 (-1) _ hb.2.2.2.2.2.2.2.1, neg_one_smul, ← hbr.2.2.2.2.1,
          hrho.2.2 _ _ hb.2.2.2.2.2.2.2.2.2 hb.2.2.2.2.1, hX2]
        simp [p93MatBracket]
      exact (smul_eq_zero.mp hneg).resolve_left (by norm_num)
    have hCm : rho p93Cm = 0 := by
      rw [← hbr.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.2.1 hb.2.2.2.2.2.2.1, hEp]
      simp [p93MatBracket]
    have hY2 : rho p93Y2 = 0 := by
      have h2 : (-2 : ℂ) • rho p93Y2 = 0 := by
        rw [← hrho.2.1 (-2) _ hb.2.2.2.2.2.1, ← hbr.2.2.2.2.2.2.1,
          hrho.2.2 _ _ hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2, hCm]
        simp [p93MatBracket]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hY1 : rho p93Y1 = 0 := by
      have h2 : (-2 : ℂ) • rho p93Y1 = 0 := by
        rw [← hrho.2.1 (-2) _ hb.2.2.2.1, ← hbr.2.2.2.2.2.2.2.1,
          hrho.2.2 _ _ hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2, hCm]
        simp [p93MatBracket]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hH1 : rho p93H1 = 0 := by
      rw [← hbr.2.2.2.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.1 hb.2.2.2.1, hX1]
      simp [p93MatBracket]
    have hH2 : rho p93H2 = 0 := by
      rw [← hbr.2.2.2.2.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.2.2.1 hb.2.2.2.2.2.1, hX2]
      simp [p93MatBracket]
    intro X hX
    rw [p93_sp4_expand X hX]
    have h1 := p93_sp4_smul (X 0 0) hb.1
    have h2 := p93_sp4_smul (X 1 1) hb.2.1
    have h3 := p93_sp4_smul (X 0 2) hb.2.2.1
    have h4 := p93_sp4_smul (X 2 0) hb.2.2.2.1
    have h5 := p93_sp4_smul (X 1 3) hb.2.2.2.2.1
    have h6 := p93_sp4_smul (X 3 1) hb.2.2.2.2.2.1
    have h7 := p93_sp4_smul (X 0 1) hb.2.2.2.2.2.2.1
    have h8 := p93_sp4_smul (X 1 0) hb.2.2.2.2.2.2.2.1
    have h9 := p93_sp4_smul (X 0 3) hb.2.2.2.2.2.2.2.2.1
    have h10 := p93_sp4_smul (X 2 1) hb.2.2.2.2.2.2.2.2.2
    have h12 := p93_sp4_add h1 h2
    have h13 := p93_sp4_add h12 h3
    have h14 := p93_sp4_add h13 h4
    have h15 := p93_sp4_add h14 h5
    have h16 := p93_sp4_add h15 h6
    have h17 := p93_sp4_add h16 h7
    have h18 := p93_sp4_add h17 h8
    have h19 := p93_sp4_add h18 h9
    rw [hrho.1 _ _ h19 h10, hrho.1 _ _ h18 h9, hrho.1 _ _ h17 h8, hrho.1 _ _ h16 h7,
      hrho.1 _ _ h15 h6, hrho.1 _ _ h14 h5, hrho.1 _ _ h13 h4, hrho.1 _ _ h12 h3,
      hrho.1 _ _ h1 h2]
    simp only [hrho.2.1 _ _ hb.1, hrho.2.1 _ _ hb.2.1, hrho.2.1 _ _ hb.2.2.1,
      hrho.2.1 _ _ hb.2.2.2.1, hrho.2.1 _ _ hb.2.2.2.2.1, hrho.2.1 _ _ hb.2.2.2.2.2.1,
      hrho.2.1 _ _ hb.2.2.2.2.2.2.1, hrho.2.1 _ _ hb.2.2.2.2.2.2.2.1,
      hrho.2.1 _ _ hb.2.2.2.2.2.2.2.2.1, hrho.2.1 _ _ hb.2.2.2.2.2.2.2.2.2,
      hH1, hH2, hX1, hY1, hX2, hY2, hEp, hEm, hBp, hCm, smul_zero, add_zero]
  -- Find a nonzero element Z ∈ ker rho using dim gl_2 = 4 < 5
  let B5 : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ := ![p93H1, p93H2, p93X1, p93Y1, p93X2]
  let flat : Matrix (Fin 2) (Fin 2) ℂ → Fin 4 → ℂ := fun M => ![M 0 0, M 0 1, M 1 0, M 1 1]
  obtain ⟨c, ⟨i0, hi0⟩, hc⟩ := p93_lin_dep 4 (fun i => flat (rho (B5 i)))
  let Z : Matrix (Fin 4) (Fin 4) ℂ :=
    c 0 • p93H1 + c 1 • p93H2 + c 2 • p93X1 + c 3 • p93Y1 + c 4 • p93X2
  have hZmem : IsP93Sp4Lie Z :=
    p93_sp4_add (p93_sp4_add (p93_sp4_add (p93_sp4_add (p93_sp4_smul _ hb.1)
      (p93_sp4_smul _ hb.2.1)) (p93_sp4_smul _ hb.2.2.1))
      (p93_sp4_smul _ hb.2.2.2.1)) (p93_sp4_smul _ hb.2.2.2.2.1)
  have hZne : Z ≠ 0 := by
    intro h0
    have hent : ∀ i j : Fin 4, Z i j = 0 := fun i j => congrFun (congrFun h0 i) j
    have hZeval : ∀ i j : Fin 4,
        c 0 * p93H1 i j + c 1 * p93H2 i j + c 2 * p93X1 i j + c 3 * p93Y1 i j + c 4 * p93X2 i j = 0 := by
      intro i j
      have h := hent i j
      simp only [Z, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      exact h
    fin_cases i0
    · exact hi0 (by simpa [p93H1, p93H2, p93X1, p93Y1, p93X2] using hZeval 0 0)
    · exact hi0 (by simpa [p93H1, p93H2, p93X1, p93Y1, p93X2] using hZeval 1 1)
    · exact hi0 (by simpa [p93H1, p93H2, p93X1, p93Y1, p93X2] using hZeval 0 2)
    · exact hi0 (by simpa [p93H1, p93H2, p93X1, p93Y1, p93X2] using hZeval 2 0)
    · exact hi0 (by simpa [p93H1, p93H2, p93X1, p93Y1, p93X2] using hZeval 1 3)
  have hZker : rho Z = 0 := by
    have hsum_rho : rho Z = ∑ i : Fin 5, c i • rho (B5 i) := by
      dsimp only [Z]
      have s0 := p93_sp4_smul (c 0) hb.1
      have s1 := p93_sp4_smul (c 1) hb.2.1
      have s2 := p93_sp4_smul (c 2) hb.2.2.1
      have s3 := p93_sp4_smul (c 3) hb.2.2.2.1
      have s4 := p93_sp4_smul (c 4) hb.2.2.2.2.1
      rw [hrho.1 _ _ (p93_sp4_add (p93_sp4_add (p93_sp4_add s0 s1) s2) s3) s4,
        hrho.1 _ _ (p93_sp4_add (p93_sp4_add s0 s1) s2) s3,
        hrho.1 _ _ (p93_sp4_add s0 s1) s2,
        hrho.1 _ _ s0 s1,
        hrho.2.1 _ _ hb.1, hrho.2.1 _ _ hb.2.1, hrho.2.1 _ _ hb.2.2.1,
        hrho.2.1 _ _ hb.2.2.2.1, hrho.2.1 _ _ hb.2.2.2.2.1]
      simp [Fin.sum_univ_five, B5]
    rw [hsum_rho]
    ext r s
    fin_cases r <;> fin_cases s
    · simpa [flat, Finset.sum_apply, Fin.sum_univ_five] using congrFun hc 0
    · simpa [flat, Finset.sum_apply, Fin.sum_univ_five] using congrFun hc 1
    · simpa [flat, Finset.sum_apply, Fin.sum_univ_five] using congrFun hc 2
    · simpa [flat, Finset.sum_apply, Fin.sum_univ_five] using congrFun hc 3
  -- Build the kernel ideal inside M_4(ℂ) and isolate the 5 eigenspace components of Z
  let adH0 : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    { toFun := fun M => p93MatBracket p93H0 M
      map_add' := fun A B => by simp [p93MatBracket, mul_add, add_mul]; abel
      map_smul' := fun a A => by simp [p93MatBracket, smul_sub] }
  let K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
    { carrier := {M | IsP93Sp4Lie M ∧ rho M = 0}
      zero_mem' := by
        refine ⟨by simp [IsP93Sp4Lie], ?_⟩
        have h0 : rho ((0 : ℂ) • p93H1) = (0 : ℂ) • rho p93H1 := hrho.2.1 0 _ hb.1
        simpa using h0
      add_mem' := fun {A B} hA hB => ⟨p93_sp4_add hA.1 hB.1, by rw [hrho.1 A B hA.1 hB.1, hA.2, hB.2, add_zero]⟩
      smul_mem' := fun a {A} hA => ⟨p93_sp4_smul a hA.1, by rw [hrho.2.1 a A hA.1, hA.2, smul_zero]⟩ }
  have hTK : ∀ M ∈ K, adH0 M ∈ K := by
    intro M hM
    refine ⟨?_, ?_⟩
    · unfold IsP93Sp4Lie at *
      have hH0 := p93_sp4_H0_mem
      have hM1 : M.transpose * p93J = -(p93J * M) := eq_neg_of_add_eq_zero_left hM.1
      have hH1 : p93H0.transpose * p93J = -(p93J * p93H0) := eq_neg_of_add_eq_zero_left hH0
      change (p93H0 * M - M * p93H0).transpose * p93J + p93J * (p93H0 * M - M * p93H0) = 0
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub]
      calc
        M.transpose * p93H0.transpose * p93J - p93H0.transpose * M.transpose * p93J +
            (p93J * (p93H0 * M) - p93J * (M * p93H0)) =
            M.transpose * (p93H0.transpose * p93J) - p93H0.transpose * (M.transpose * p93J) +
              (p93J * p93H0 * M - p93J * M * p93H0) := by simp only [Matrix.mul_assoc]
        _ = M.transpose * (-(p93J * p93H0)) - p93H0.transpose * (-(p93J * M)) +
              (p93J * p93H0 * M - p93J * M * p93H0) := by rw [hH1, hM1]
        _ = -(M.transpose * p93J) * p93H0 + (p93H0.transpose * p93J) * M +
              (p93J * p93H0 * M - p93J * M * p93H0) := by
            simp only [mul_neg, neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
        _ = -(-(p93J * M)) * p93H0 + (-(p93J * p93H0)) * M +
              (p93J * p93H0 * M - p93J * M * p93H0) := by rw [hM1, hH1]
        _ = 0 := by simp only [neg_neg, neg_mul]; abel
    · dsimp only [adH0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hrho.2.2 p93H0 M p93_sp4_H0_mem hM.1, hM.2]
      simp [p93MatBracket]
  -- Decompose Z into 4 distinct eigenspaces of adH0: {0, 2, -2, 10}
  let S : Finset ℂ := {0, 2, -2, 10}
  let f : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun lam =>
    if lam = 0 then c 0 • p93H1 + c 1 • p93H2
    else if lam = 2 then c 2 • p93X1
    else if lam = -2 then c 3 • p93Y1
    else if lam = 10 then c 4 • p93X2
    else 0
  have heig := p93_sp4_H0_eigs
  have hfEig : ∀ lam ∈ S, adH0 (f lam) = lam • f lam := by
    intro lam hlam
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl | rfl | rfl
    · simp only [f, ite_true, zero_smul, map_add, map_smul]
      change c 0 • p93MatBracket p93H0 p93H1 + c 1 • p93MatBracket p93H0 p93H2 = 0
      rw [heig.1, heig.2.1]
      simp
    · simp only [f, show (2 : ℂ) ≠ 0 by norm_num, ite_false, ite_true, map_smul]
      change c 2 • p93MatBracket p93H0 p93X1 = (2 : ℂ) • (c 2 • p93X1)
      rw [heig.2.2.1, smul_comm]
    · simp only [f, show (-2 : ℂ) ≠ 0 by norm_num, show (-2 : ℂ) ≠ 2 by norm_num,
        ite_false, ite_true, map_smul]
      change c 3 • p93MatBracket p93H0 p93Y1 = (-2 : ℂ) • (c 3 • p93Y1)
      rw [heig.2.2.2.1, smul_comm]
    · simp only [f, show (10 : ℂ) ≠ 0 by norm_num, show (10 : ℂ) ≠ 2 by norm_num,
        show (10 : ℂ) ≠ -2 by norm_num, ite_false, ite_true, map_smul]
      change c 4 • p93MatBracket p93H0 p93X2 = (10 : ℂ) • (c 4 • p93X2)
      rw [heig.2.2.2.2.1, smul_comm]
  have hfSum : ∑ lam ∈ S, f lam = Z := by
    have h01 : (0 : ℂ) ∉ ({2, -2, 10} : Finset ℂ) := by norm_num
    have h21 : (2 : ℂ) ∉ ({-2, 10} : Finset ℂ) := by norm_num
    have h31 : (-2 : ℂ) ∉ ({10} : Finset ℂ) := by norm_num
    simp only [S, Finset.sum_insert h01, Finset.sum_insert h21, Finset.sum_insert h31,
      Finset.sum_singleton, f, show (2 : ℂ) ≠ 0 by norm_num, show (-2 : ℂ) ≠ 0 by norm_num,
      show (-2 : ℂ) ≠ 2 by norm_num, show (10 : ℂ) ≠ 0 by norm_num,
      show (10 : ℂ) ≠ 2 by norm_num, show (10 : ℂ) ≠ -2 by norm_num, ite_true, ite_false, Z]
    abel
  have hZinK : (∑ lam ∈ S, f lam) ∈ K := hfSum.symm ▸ ⟨hZmem, hZker⟩
  have hiso := p93_eig_isolate adH0 K hTK S f hfEig hZinK
  have hX1_zero : rho p93X1 = 0 := by
    by_cases hc2 : c 2 ≠ 0
    · have hm := hiso 2 (by simp [S])
      simp only [f, show (2 : ℂ) ≠ 0 by norm_num, ite_false, ite_true] at hm
      have hrho2 : c 2 • rho p93X1 = 0 := by rw [← hrho.2.1 (c 2) _ hb.2.2.1]; exact hm.2
      exact (smul_eq_zero.mp hrho2).resolve_left hc2
    · by_cases hc3 : c 3 ≠ 0
      · have hm := hiso (-2) (by simp [S])
        simp only [f, show (-2 : ℂ) ≠ 0 by norm_num, show (-2 : ℂ) ≠ 2 by norm_num,
          ite_false, ite_true] at hm
        have hY1 : rho p93Y1 = 0 :=
          (smul_eq_zero.mp (by rw [← hrho.2.1 (c 3) _ hb.2.2.2.1]; exact hm.2)).resolve_left hc3
        have hH1 : rho p93H1 = 0 := by
          rw [← hbr.2.2.2.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.1 hb.2.2.2.1, hY1]
          simp [p93MatBracket]
        have h2X1 : (2 : ℂ) • rho p93X1 = 0 := by
          rw [← hrho.2.1 2 _ hb.2.2.1, ← hbr.2.2.2.2.2.2.2.2.2.2.2.1,
            hrho.2.2 _ _ hb.1 hb.2.2.1, hH1]
          simp [p93MatBracket]
        exact (smul_eq_zero.mp h2X1).resolve_left (by norm_num)
      · by_cases hc4 : c 4 ≠ 0
        · have hm := hiso 10 (by simp [S])
          simp only [f, show (10 : ℂ) ≠ 0 by norm_num, show (10 : ℂ) ≠ 2 by norm_num,
            show (10 : ℂ) ≠ -2 by norm_num, ite_false, ite_true] at hm
          have hX2 : rho p93X2 = 0 :=
            (smul_eq_zero.mp (by rw [← hrho.2.1 (c 4) _ hb.2.2.2.2.1]; exact hm.2)).resolve_left hc4
          have hBp : rho p93Bp = 0 := by
            rw [← hbr.2.2.2.2.2.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.2.2.2.2.1 hb.2.2.2.2.1, hX2]
            simp [p93MatBracket]
          have h2X1 : (2 : ℂ) • rho p93X1 = 0 := by
            rw [← hrho.2.1 2 _ hb.2.2.1, ← hbr.1,
              hrho.2.2 _ _ hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1, hBp]
            simp [p93MatBracket]
          exact (smul_eq_zero.mp h2X1).resolve_left (by norm_num)
        · have hc2' : c 2 = 0 := not_not.mp hc2
          have hc3' : c 3 = 0 := not_not.mp hc3
          have hc4' : c 4 = 0 := not_not.mp hc4
          have hm := hiso 0 (by simp [S])
          simp only [f, ite_true] at hm
          by_cases hc0 : c 0 ≠ 0
          · have hbrX1 : p93MatBracket (c 0 • p93H1 + c 1 • p93H2) p93X1 =
                (2 * c 0) • p93X1 := by
              ext i j
              rw [p93MatBracket, Matrix.sub_apply, p93_mat_mul_entry, p93_mat_mul_entry]
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              fin_cases i <;> fin_cases j <;>
                simp [p93H1, p93H2, p93X1]
              ring
            have h2c0 : (2 * c 0) • rho p93X1 = 0 := by
              rw [← hrho.2.1 (2 * c 0) _ hb.2.2.1, ← hbrX1,
                hrho.2.2 _ _ hm.1 hb.2.2.1, hm.2]
              simp [p93MatBracket]
            exact (smul_eq_zero.mp h2c0).resolve_left (mul_ne_zero (by norm_num) hc0)
          · have hc0' : c 0 = 0 := not_not.mp hc0
            have hc1 : c 1 ≠ 0 := by
              intro hc1'
              apply hZne
              simp [Z, hc0', hc1', hc2', hc3', hc4']
            have hH2 : rho p93H2 = 0 := by
              have h0 := hm.2
              simp only [hc0', zero_smul, zero_add] at h0
              rw [hrho.2.1 (c 1) _ hb.2.1] at h0
              exact (smul_eq_zero.mp h0).resolve_left hc1
            have hX2 : rho p93X2 = 0 := by
              have h2 : (2 : ℂ) • rho p93X2 = 0 := by
                rw [← hrho.2.1 2 _ hb.2.2.2.2.1, ← hbr.2.2.2.2.2.2.2.2.2.2.2.2,
                  hrho.2.2 _ _ hb.2.1 hb.2.2.2.2.1, hH2]
                simp [p93MatBracket]
              exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
            have hBp : rho p93Bp = 0 := by
              rw [← hbr.2.2.2.2.2.2.2.2.2.2.1, hrho.2.2 _ _ hb.2.2.2.2.2.2.1 hb.2.2.2.2.1, hX2]
              simp [p93MatBracket]
            have h2X1 : (2 : ℂ) • rho p93X1 = 0 := by
              rw [← hrho.2.1 2 _ hb.2.2.1, ← hbr.1,
                hrho.2.2 _ _ hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1, hBp]
              simp [p93MatBracket]
            exact (smul_eq_zero.mp h2X1).resolve_left (by norm_num)
  exact hzero_of_X1 hX1_zero

/-! ### Section 2: `Sp_4(ℂ)` transitivity on `H \ {0}` -/

private theorem p93_J_sq : p93J * p93J = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  rw [p93_mat_mul_entry]
  fin_cases i <;> fin_cases j <;> simp [p93J]

private theorem p93_J_trans : p93J.transpose = -p93J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p93J]

private theorem p93_sp4Group_mul {g h : Matrix (Fin 4) (Fin 4) ℂ}
    (hg : IsP93Sp4Group g) (hh : IsP93Sp4Group h) : IsP93Sp4Group (g * h) := by
  unfold IsP93Sp4Group at *
  rw [Matrix.transpose_mul]
  calc
    h.transpose * g.transpose * p93J * (g * h) =
        h.transpose * (g.transpose * p93J * g) * h := by simp only [Matrix.mul_assoc]
    _ = p93J := by rw [hg, hh]

private theorem p93_sp4Group_inv {g : Matrix (Fin 4) (Fin 4) ℂ} (hg : IsP93Sp4Group g) :
    ∃ h : Matrix (Fin 4) (Fin 4) ℂ, IsP93Sp4Group h ∧ h * g = 1 ∧ g * h = 1 := by
  let h : Matrix (Fin 4) (Fin 4) ℂ := -(p93J * g.transpose * p93J)
  have hhg : h * g = 1 := by
    dsimp only [h]
    calc
      -(p93J * g.transpose * p93J) * g = -(p93J * (g.transpose * p93J * g)) := by
        simp only [neg_mul, Matrix.mul_assoc]
      _ = -(p93J * p93J) := by rw [hg]
      _ = 1 := by rw [p93_J_sq, neg_neg]
  have hdet : IsUnit g.det := by
    have hd : h.det * g.det = 1 := by rw [← Matrix.det_mul, hhg, Matrix.det_one]
    exact ⟨⟨g.det, h.det, by rw [mul_comm, hd], hd⟩, rfl⟩
  have hgh : g * h = 1 := by
    have heq : h = g⁻¹ := by
      calc
        h = h * (g * g⁻¹) := by rw [Matrix.mul_nonsing_inv g hdet, mul_one]
        _ = (h * g) * g⁻¹ := by rw [Matrix.mul_assoc]
        _ = g⁻¹ := by rw [hhg, one_mul]
    rw [heq, Matrix.mul_nonsing_inv g hdet]
  have hmem : IsP93Sp4Group h := by
    unfold IsP93Sp4Group
    calc
      h.transpose * p93J * h = h.transpose * (g.transpose * p93J * g) * h := by rw [hg]
      _ = (g * h).transpose * p93J * (g * h) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = p93J := by rw [hgh, Matrix.transpose_one, one_mul, mul_one]
  exact ⟨h, hmem, hhg, hgh⟩

private def p93Swap : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

private theorem p93_sp4_base_mats :
    IsP93Sp4Group p93Swap ∧ IsP93Sp4Group p93J := by
  constructor
  · ext i j
    rw [p93_mat_mul_entry]
    simp only [p93_mat_mul_entry, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93Swap, p93J]
  · ext i j
    rw [p93_mat_mul_entry]
    simp only [p93_mat_mul_entry, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [p93J]

private theorem p93_sp4_from_e0_first (v : Fin 4 → ℂ) (hv0 : v 0 ≠ 0) :
    ∃ g : Matrix (Fin 4) (Fin 4) ℂ, IsP93Sp4Group g ∧ g.mulVec ![1, 0, 0, 0] = v := by
  let g : Matrix (Fin 4) (Fin 4) ℂ :=
    !![v 0, 0, 0, 0;
       v 1, 1, 0, 0;
       v 2, (v 0)⁻¹ * v 3, (v 0)⁻¹, -(v 0)⁻¹ * v 1;
       v 3, 0, 0, 1]
  have hmul_inv : v 0 * (v 0)⁻¹ = 1 := mul_inv_cancel₀ hv0
  have hinv_mul : (v 0)⁻¹ * v 0 = 1 := inv_mul_cancel₀ hv0
  have h1 : v 0 * ((v 0)⁻¹ * v 3) = v 3 := by linear_combination v 3 * hmul_inv
  have h2 : (v 0)⁻¹ * v 3 * v 0 = v 3 := by linear_combination v 3 * hinv_mul
  have h5 : v 0 * ((v 0)⁻¹ * v 1) = v 1 := by linear_combination v 1 * hmul_inv
  have h6 : (v 0)⁻¹ * v 1 * v 0 = v 1 := by linear_combination v 1 * hinv_mul
  refine ⟨g, ?_, ?_⟩
  · ext i j
    rw [p93_mat_mul_entry]
    simp only [p93_mat_mul_entry, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [g, p93J, hmul_inv, hinv_mul, h1, h2, h5, h6]
    ring
  · funext i
    fin_cases i <;> simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem p93_sp4_from_e0 (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    ∃ g : Matrix (Fin 4) (Fin 4) ℂ, IsP93Sp4Group g ∧ g.mulVec ![1, 0, 0, 0] = v := by
  by_cases h0 : v 0 ≠ 0
  · exact p93_sp4_from_e0_first v h0
  · by_cases h1 : v 1 ≠ 0
    · obtain ⟨g, hg, hgv⟩ := p93_sp4_from_e0_first (p93Swap.mulVec v)
        (by simpa [p93Swap, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1)
      have hsq : p93Swap * p93Swap = 1 := by
        ext i j; rw [p93_mat_mul_entry]; fin_cases i <;> fin_cases j <;> simp [p93Swap]
      refine ⟨p93Swap * g, p93_sp4Group_mul p93_sp4_base_mats.1 hg, ?_⟩
      rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
    · by_cases h2 : v 2 ≠ 0
      · obtain ⟨g, hg, hgv⟩ := p93_sp4_from_e0_first (p93J.mulVec v)
          (by simpa [p93J, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h2)
        have hnegJ : IsP93Sp4Group (-p93J) := by
          unfold IsP93Sp4Group
          simp only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg]
          exact p93_sp4_base_mats.2
        refine ⟨(-p93J) * g, p93_sp4Group_mul hnegJ hg, ?_⟩
        rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_mulVec, neg_mul, p93_J_sq, neg_neg,
          Matrix.one_mulVec]
      · have h3 : v 3 ≠ 0 := by
          intro h3
          apply hv
          funext i
          fin_cases i
          · exact not_not.mp h0
          · exact not_not.mp h1
          · exact not_not.mp h2
          · exact h3
        let P : Matrix (Fin 4) (Fin 4) ℂ := p93Swap * p93J
        have hP : IsP93Sp4Group P := p93_sp4Group_mul p93_sp4_base_mats.1 p93_sp4_base_mats.2
        obtain ⟨Pinv, hPinv, hPP, _⟩ := p93_sp4Group_inv hP
        obtain ⟨g, hg, hgv⟩ := p93_sp4_from_e0_first (P.mulVec v) (by
          have hPv0 : P.mulVec v 0 = v 3 := by
            dsimp only [P]
            rw [← Matrix.mulVec_mulVec]
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, p93Swap, p93J]
          rw [hPv0]
          exact h3)
        refine ⟨Pinv * g, p93_sp4Group_mul hPinv hg, ?_⟩
        rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]

private theorem p93_sp4_transitive (u v : Fin 4 → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g : Matrix (Fin 4) (Fin 4) ℂ, IsP93Sp4Group g ∧ g.mulVec u = v := by
  obtain ⟨gu, hgu, hgu0⟩ := p93_sp4_from_e0 u hu
  obtain ⟨gv, hgv, hgv0⟩ := p93_sp4_from_e0 v hv
  obtain ⟨gui, hgui, hgui_l, _⟩ := p93_sp4Group_inv hgu
  refine ⟨gv * gui, p93_sp4Group_mul hgv hgui, ?_⟩
  rw [← hgu0, Matrix.mulVec_mulVec, Matrix.mul_assoc, hgui_l, mul_one, hgv0]

/-! ### Section 3 & 4: Symmetric Darboux contact-jet Lie algebra and dilation factorization -/

private theorem p93_pderiv_monomial_one (j : Fin 5) (e : Fin 5 →₀ ℕ) :
    MvPolynomial.pderiv j (MvPolynomial.monomial e (1 : ℂ)) =
      if e j = 0 then 0 else (e j : ℂ) • MvPolynomial.monomial (e - Finsupp.single j 1) (1 : ℂ) := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h : e j = 0
  · simp [h]
  · simp [h, MvPolynomial.smul_monomial]

private theorem p93_X_mul_pderiv_monomial (j : Fin 5) (e : Fin 5 →₀ ℕ) :
    MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial e (1 : ℂ)) =
      (e j : ℂ) • MvPolynomial.monomial e (1 : ℂ) := by
  rw [p93_pderiv_monomial_one]
  by_cases h : e j = 0
  · simp [h]
  · simp only [h, ite_false, mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul]
    have hadd : Finsupp.single j 1 + (e - Finsupp.single j 1) = e := by
      ext k
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hk : k = j
      · subst hk
        simp only [Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hk]
    rw [hadd]

private theorem p93_eulerH_monomial (e : Fin 5 →₀ ℕ) :
    p93EulerH (MvPolynomial.monomial e (1 : ℂ)) =
      (((e 1 + e 2 + e 3 + e 4 : ℕ) : ℂ)) • MvPolynomial.monomial e (1 : ℂ) := by
  unfold p93EulerH
  rw [p93_X_mul_pderiv_monomial, p93_X_mul_pderiv_monomial, p93_X_mul_pderiv_monomial,
    p93_X_mul_pderiv_monomial]
  simp only [Nat.cast_add, add_smul]

private theorem p93_pderiv_X_pow (i j : Fin 5) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : P93Poly) ^ n) =
      if i = j then
        if n = 0 then 0 else (n : ℂ) • (MvPolynomial.X j : P93Poly) ^ (n - 1)
      else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Pi.single_eq_same, smul_eq_mul, mul_one, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          Algebra.mul_smul_comm, Nat.cast_add, Nat.cast_one]
        rw [mul_comm (MvPolynomial.X i), ← pow_succ, add_smul ((m : ℂ) + 1) 1, one_smul, add_comm]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, ite_false, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero, add_zero]

private theorem p93_horiz_linear_expand (l : P93Poly) (hl : IsP93HorizModule 0 1 l) :
    l = l.coeff (Finsupp.single 1 1) • MvPolynomial.X 1 +
      l.coeff (Finsupp.single 2 1) • MvPolynomial.X 2 +
      l.coeff (Finsupp.single 3 1) • MvPolynomial.X 3 +
      l.coeff (Finsupp.single 4 1) • MvPolynomial.X 4 := by
  have hsub : l.support ⊆
      ({Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1, Finsupp.single 4 1} :
        Finset (Fin 5 →₀ ℕ)) := by
    intro e he
    have ⟨he0, hed⟩ := hl e he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcases : (e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0) ∨
        (e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 0 ∧ e 4 = 0) ∨
        (e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1 ∧ e 4 = 0) ∨
        (e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 1) := by omega
    rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; ext k; fin_cases k <;> simp [he0, h1, h2, h3, h4]
    · right; left; ext k; fin_cases k <;> simp [he0, h1, h2, h3, h4]
    · right; right; left; ext k; fin_cases k <;> simp [he0, h1, h2, h3, h4]
    · right; right; right; ext k; fin_cases k <;> simp [he0, h1, h2, h3, h4]
  calc
    l = ∑ e ∈ l.support, MvPolynomial.monomial e (l.coeff e) := l.as_sum
    _ = ∑ e ∈ ({Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1, Finsupp.single 4 1} :
          Finset (Fin 5 →₀ ℕ)), MvPolynomial.monomial e (l.coeff e) := by
      apply Finset.sum_subset hsub
      intro e _ hne
      have h0 : l.coeff e = 0 := by simpa [MvPolynomial.mem_support_iff] using hne
      rw [h0, map_zero]
    _ = _ := by
      have hne_s : ∀ i j : Fin 5, i ≠ j →
          (Finsupp.single i 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single j 1 := fun i j hij h => by
        have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f i) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h1
      have hd1 : (Finsupp.single (1 : Fin 5) 1 : Fin 5 →₀ ℕ) ∉
          ({Finsupp.single 2 1, Finsupp.single 3 1, Finsupp.single 4 1} : Finset (Fin 5 →₀ ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_s 1 2 (by decide), hne_s 1 3 (by decide), hne_s 1 4 (by decide)⟩
      have hd2 : (Finsupp.single (2 : Fin 5) 1 : Fin 5 →₀ ℕ) ∉
          ({Finsupp.single 3 1, Finsupp.single 4 1} : Finset (Fin 5 →₀ ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_s 2 3 (by decide), hne_s 2 4 (by decide)⟩
      have hd3 : (Finsupp.single (3 : Fin 5) 1 : Fin 5 →₀ ℕ) ∉
          ({Finsupp.single 4 1} : Finset (Fin 5 →₀ ℕ)) := by
        simp only [Finset.mem_singleton]
        exact hne_s 3 4 (by decide)
      simp only [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_singleton, MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      abel

private theorem p93_horiz_bracket_identity (l m : P93Poly)
    (hl : IsP93HorizModule 0 1 l) (hm : IsP93HorizModule 0 1 m) :
    p93PoissonH l m = MvPolynomial.C ((p93PoissonH l m).coeff 0) ∧
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      p93ContactBracket (MvPolynomial.X 0 ^ a * l) (MvPolynomial.X 0 ^ b * m) =
        MvPolynomial.C ((p93PoissonH l m).coeff 0) * MvPolynomial.X 0 ^ (a + b) +
          (((b : ℂ) - (a : ℂ)) / 2) • (MvPolynomial.X 0 ^ (a + b - 1) * l * m) := by
  have hl_eq := p93_horiz_linear_expand l hl
  have hm_eq := p93_horiz_linear_expand m hm
  have hd0l : MvPolynomial.pderiv 0 l = 0 := by
    rw [hl_eq]
    simp [MvPolynomial.pderiv_X]
  have hd0m : MvPolynomial.pderiv 0 m = 0 := by
    rw [hm_eq]
    simp [MvPolynomial.pderiv_X]
  have heul_l : p93EulerH l = l := by
    rw [hl_eq]
    simp only [p93EulerH, map_add, p93_pderiv_smul, MvPolynomial.pderiv_X]
    simp
  have heul_m : p93EulerH m = m := by
    rw [hm_eq]
    simp only [p93EulerH, map_add, p93_pderiv_smul, MvPolynomial.pderiv_X]
    simp
  have hpoiss_const : p93PoissonH l m = MvPolynomial.C ((p93PoissonH l m).coeff 0) := by
    have hval : p93PoissonH l m = MvPolynomial.C
        (l.coeff (Finsupp.single 1 1) * m.coeff (Finsupp.single 3 1) -
         l.coeff (Finsupp.single 3 1) * m.coeff (Finsupp.single 1 1) +
         l.coeff (Finsupp.single 2 1) * m.coeff (Finsupp.single 4 1) -
         l.coeff (Finsupp.single 4 1) * m.coeff (Finsupp.single 2 1)) := by
      conv_lhs => rw [hl_eq, hm_eq]
      simp only [p93PoissonH, map_add, p93_pderiv_smul, MvPolynomial.pderiv_X, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 2 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 3 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 4 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 4 by decide),
        Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 2 by decide),
        Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 4 by decide),
        Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 2 by decide),
        Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide),
        smul_zero, add_zero, zero_add]
      simp only [MvPolynomial.smul_eq_C_mul, mul_one, map_add, map_sub, map_mul]
    rw [hval, MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  refine ⟨hpoiss_const, ?_⟩
  intro a b ha hb
  have hd_horiz_pow : ∀ (k : ℕ) (i : Fin 5) (p : P93Poly), i ≠ 0 →
      MvPolynomial.pderiv i (MvPolynomial.X 0 ^ k * p) =
        MvPolynomial.X 0 ^ k * MvPolynomial.pderiv i p := by
    intro k i p hi
    rw [Derivation.leibniz, p93_pderiv_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hi)]
    simp
  have heul_pow : ∀ (k : ℕ) (p : P93Poly), p93EulerH p = p →
      p93EulerH (MvPolynomial.X 0 ^ k * p) = MvPolynomial.X 0 ^ k * p := by
    intro k p hp
    unfold p93EulerH at hp ⊢
    rw [hd_horiz_pow k 1 p (by decide), hd_horiz_pow k 2 p (by decide),
      hd_horiz_pow k 3 p (by decide), hd_horiz_pow k 4 p (by decide)]
    calc
      MvPolynomial.X 1 * (MvPolynomial.X 0 ^ k * MvPolynomial.pderiv 1 p) +
          MvPolynomial.X 2 * (MvPolynomial.X 0 ^ k * MvPolynomial.pderiv 2 p) +
          MvPolynomial.X 3 * (MvPolynomial.X 0 ^ k * MvPolynomial.pderiv 3 p) +
          MvPolynomial.X 4 * (MvPolynomial.X 0 ^ k * MvPolynomial.pderiv 4 p) =
          MvPolynomial.X 0 ^ k * (MvPolynomial.X 1 * MvPolynomial.pderiv 1 p +
            MvPolynomial.X 2 * MvPolynomial.pderiv 2 p +
            MvPolynomial.X 3 * MvPolynomial.pderiv 3 p +
            MvPolynomial.X 4 * MvPolynomial.pderiv 4 p) := by ring
      _ = MvPolynomial.X 0 ^ k * p := by rw [hp]
  have hpoiss_pow : p93PoissonH (MvPolynomial.X 0 ^ a * l) (MvPolynomial.X 0 ^ b * m) =
      MvPolynomial.C ((p93PoissonH l m).coeff 0) * MvPolynomial.X 0 ^ (a + b) := by
    conv_lhs => unfold p93PoissonH
    rw [hd_horiz_pow a 1 l (by decide), hd_horiz_pow a 2 l (by decide),
      hd_horiz_pow a 3 l (by decide), hd_horiz_pow a 4 l (by decide),
      hd_horiz_pow b 1 m (by decide), hd_horiz_pow b 2 m (by decide),
      hd_horiz_pow b 3 m (by decide), hd_horiz_pow b 4 m (by decide)]
    have hfac : MvPolynomial.X 0 ^ a * MvPolynomial.pderiv 1 l *
          (MvPolynomial.X 0 ^ b * MvPolynomial.pderiv 3 m) -
        MvPolynomial.X 0 ^ a * MvPolynomial.pderiv 3 l *
          (MvPolynomial.X 0 ^ b * MvPolynomial.pderiv 1 m) +
        MvPolynomial.X 0 ^ a * MvPolynomial.pderiv 2 l *
          (MvPolynomial.X 0 ^ b * MvPolynomial.pderiv 4 m) -
        MvPolynomial.X 0 ^ a * MvPolynomial.pderiv 4 l *
          (MvPolynomial.X 0 ^ b * MvPolynomial.pderiv 2 m) =
        p93PoissonH l m * MvPolynomial.X 0 ^ (a + b) := by
      unfold p93PoissonH
      rw [pow_add]
      ring
    rw [hfac]
    conv_lhs => rw [hpoiss_const]
  have hd0_a : MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ a * l) =
      (a : ℂ) • (MvPolynomial.X 0 ^ (a - 1) * l) := by
    rw [Derivation.leibniz, hd0l, p93_pderiv_X_pow]
    have ha0 : a ≠ 0 := by omega
    simp [ha0, smul_eq_mul, Algebra.mul_smul_comm, mul_comm]
  have hd0_b : MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ b * m) =
      (b : ℂ) • (MvPolynomial.X 0 ^ (b - 1) * m) := by
    rw [Derivation.leibniz, hd0m, p93_pderiv_X_pow]
    have hb0 : b ≠ 0 := by omega
    simp [hb0, smul_eq_mul, Algebra.mul_smul_comm, mul_comm]
  unfold p93ContactBracket
  rw [hpoiss_pow, heul_pow a l heul_l, heul_pow b m heul_m, hd0_a, hd0_b]
  have hpow1 : (MvPolynomial.X 0 : P93Poly) ^ a * MvPolynomial.X 0 ^ (b - 1) =
      MvPolynomial.X 0 ^ (a + b - 1) := by
    rw [← pow_add, show a + (b - 1) = a + b - 1 by omega]
  have hpow2 : (MvPolynomial.X 0 : P93Poly) ^ b * MvPolynomial.X 0 ^ (a - 1) =
      MvPolynomial.X 0 ^ (a + b - 1) := by
    rw [← pow_add, show b + (a - 1) = a + b - 1 by omega]
  have hsub1 : ∀ p : P93Poly, p - (1 / 2 : ℂ) • p = (1 / 2 : ℂ) • p := fun p => by
    calc
      p - (1 / 2 : ℂ) • p = (1 : ℂ) • p - (1 / 2 : ℂ) • p := by rw [one_smul]
      _ = ((1 : ℂ) - 1 / 2) • p := (sub_smul _ _ _).symm
      _ = (1 / 2 : ℂ) • p := by norm_num
  rw [hsub1, hsub1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hm1 : (MvPolynomial.X 0 : P93Poly) ^ a * l * (MvPolynomial.X 0 ^ (b - 1) * m) =
      MvPolynomial.X 0 ^ (a + b - 1) * l * m := by
    calc
      MvPolynomial.X 0 ^ a * l * (MvPolynomial.X 0 ^ (b - 1) * m) =
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 0 ^ (b - 1)) * l * m := by ring
      _ = _ := by rw [hpow1]
  have hm2 : (MvPolynomial.X 0 : P93Poly) ^ b * m * (MvPolynomial.X 0 ^ (a - 1) * l) =
      MvPolynomial.X 0 ^ (a + b - 1) * l * m := by
    calc
      MvPolynomial.X 0 ^ b * m * (MvPolynomial.X 0 ^ (a - 1) * l) =
          (MvPolynomial.X 0 ^ b * MvPolynomial.X 0 ^ (a - 1)) * l * m := by ring
      _ = _ := by rw [hpow2]
  rw [hm1, hm2, add_sub_assoc, ← sub_smul]
  congr 1
  congr 1
  ring

private theorem p93_jetTrunc_of_isIsoJet (N : ℕ) (f : P93Poly) (hf : IsP93IsoJet N f) :
    p93JetTrunc N f = f := by
  unfold p93JetTrunc
  rw [Finset.filter_true_of_mem (fun e he => hf e he)]
  exact f.as_sum.symm

private theorem p93_isIsoJet_add (N : ℕ) {f g : P93Poly}
    (hf : IsP93IsoJet N f) (hg : IsP93IsoJet N g) : IsP93IsoJet N (f + g) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hf e h
  · exact hg e h

private theorem p93_isIsoJet_smul (N : ℕ) (c : ℂ) {f : P93Poly}
    (hf : IsP93IsoJet N f) : IsP93IsoJet N (c • f) := by
  intro e he
  exact hf e (MvPolynomial.support_smul he)

private theorem p93_isIsoJet_monomial (N : ℕ) (e : Fin 5 →₀ ℕ) (c : ℂ)
    (hw1 : 2 ≤ p93ContactWeight e) (hw2 : p93ContactWeight e ≤ N) :
    IsP93IsoJet N (MvPolynomial.monomial e c) := by
  intro d hd
  have hde : d = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  exact hde ▸ ⟨hw1, hw2⟩

private theorem p93_isIsoJet_sum (N : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P93Poly)
    (hf : ∀ i ∈ s, IsP93IsoJet N (f i)) : IsP93IsoJet N (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro e he
    simp at he
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact p93_isIsoJet_add N (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem p93_rho_sum (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (hrho : IsP93ContactJetLieHom N rho) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P93Poly)
    (hf : ∀ i ∈ s, IsP93IsoJet N (f i)) :
    rho (∑ i ∈ s, f i) = ∑ i ∈ s, rho (f i) := by
  have hzero : rho 0 = 0 := by
    have h0 : IsP93IsoJet N (0 : P93Poly) := by intro e he; simp at he
    have := hrho.2.1 0 0 h0
    simpa using this
  induction s using Finset.induction_on with
  | empty =>
    simpa using hzero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hrho.1 _ _ (hf a (Finset.mem_insert_self a s))
        (p93_isIsoJet_sum N s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem p93_sp4ToQuad_isIsoJet (N : ℕ) (hN : 2 ≤ N) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    IsP93IsoJet N (p93Sp4ToQuad X) := by
  unfold p93Sp4ToQuad
  apply p93_isIsoJet_smul
  apply p93_isIsoJet_sum
  intro i _
  apply p93_isIsoJet_sum
  intro j _
  apply p93_isIsoJet_smul
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  apply p93_isIsoJet_monomial
  · simp only [p93ContactWeight, Finsupp.coe_add, Pi.add_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [p93ContactWeight, Finsupp.coe_add, Pi.add_apply]
    fin_cases i <;> fin_cases j <;> simpa using hN

private theorem p93_sp4ToQuad_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    p93Sp4ToQuad (X + Y) = p93Sp4ToQuad X + p93Sp4ToQuad Y := by
  unfold p93Sp4ToQuad
  simp only [mul_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

private theorem p93_sp4ToQuad_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    p93Sp4ToQuad (c • X) = c • p93Sp4ToQuad X := by
  unfold p93Sp4ToQuad
  rw [mul_smul_comm]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

private theorem p93_pderiv_quad_form (M : Fin 4 → Fin 4 → ℂ) (hsym : ∀ i j, M i j = M j i)
    (k : Fin 4) :
    MvPolynomial.pderiv k.succ
      ((-(1 / 2 : ℂ)) • ∑ i : Fin 4, ∑ j : Fin 4,
        M i j • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)) =
    -∑ j : Fin 4, M k j • (MvPolynomial.X j.succ : P93Poly) := by
  simp only [p93_pderiv_smul, map_sum, Derivation.leibniz, smul_eq_mul]
  have hterm : ∀ i j : Fin 4,
      (MvPolynomial.X i.succ : P93Poly) * MvPolynomial.pderiv k.succ (MvPolynomial.X j.succ) +
        MvPolynomial.X j.succ * MvPolynomial.pderiv k.succ (MvPolynomial.X i.succ) =
      (if j = k then MvPolynomial.X i.succ else 0) +
        (if i = k then MvPolynomial.X j.succ else 0) := by
    intro i j
    rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    by_cases hjk : j = k <;> by_cases hik : i = k
    · subst hjk hik; simp
    · subst hjk; simp [Fin.succ_inj, hik]
    · subst hik; simp [Fin.succ_inj, hjk]
    · simp [Fin.succ_inj, hik, hjk]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin 4, ∑ j : Fin 4,
      M i j • if j = k then (MvPolynomial.X i.succ : P93Poly) else 0) =
      ∑ i : Fin 4, M k i • MvPolynomial.X i.succ := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsym i k]
  have h2 : (∑ i : Fin 4, ∑ j : Fin 4,
      M i j • if i = k then (MvPolynomial.X j.succ : P93Poly) else 0) =
      ∑ j : Fin 4, M k j • MvPolynomial.X j.succ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp
  rw [h1, h2, ← two_smul ℂ, smul_smul, show (-(1 / 2 : ℂ)) * 2 = -1 by norm_num, neg_one_smul]

private theorem p93_sp4ToQuad_bracket (X Y : Matrix (Fin 4) (Fin 4) ℂ)
    (hX : IsP93Sp4Lie X) (hY : IsP93Sp4Lie Y) :
    p93ContactBracket (p93Sp4ToQuad X) (p93Sp4ToQuad Y) =
      p93Sp4ToQuad (p93MatBracket X Y) := by
  have hJX_sym : (p93J * X).transpose = p93J * X := by
    rw [Matrix.transpose_mul, p93_J_trans, mul_neg]
    have h := eq_neg_of_add_eq_zero_left hX
    rw [h, neg_neg]
  have hJY_sym : (p93J * Y).transpose = p93J * Y := by
    rw [Matrix.transpose_mul, p93_J_trans, mul_neg]
    have h := eq_neg_of_add_eq_zero_left hY
    rw [h, neg_neg]
  have hd0 : ∀ Z : Matrix (Fin 4) (Fin 4) ℂ, MvPolynomial.pderiv 0 (p93Sp4ToQuad Z) = 0 := by
    intro Z
    let MZ : Fin 4 → Fin 4 → ℂ := fun i j => (p93J * Z) i j
    change MvPolynomial.pderiv 0 ((-(1 / 2 : ℂ)) • ∑ i : Fin 4, ∑ j : Fin 4,
        MZ i j • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)) = 0
    simp only [p93_pderiv_smul, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
    have hne : ∀ i : Fin 4, i.succ ≠ (0 : Fin 5) := fun i => Fin.succ_ne_zero i
    simp [hne]
  have hd_succ : ∀ (Z : Matrix (Fin 4) (Fin 4) ℂ), (p93J * Z).transpose = p93J * Z →
      ∀ k : Fin 4, MvPolynomial.pderiv k.succ (p93Sp4ToQuad Z) =
        -∑ j : Fin 4, ((p93J * Z) k j) • MvPolynomial.X j.succ := fun Z hsym k =>
    p93_pderiv_quad_form (fun i j => (p93J * Z) i j)
      (fun i j => by simpa using congrFun (congrFun hsym j) i) k
  let Jf : Fin 4 → Fin 4 → ℂ := fun a b => p93J a b
  have hpoiss_mat : ∀ f g : P93Poly, p93PoissonH f g =
      ∑ a : Fin 4, ∑ b : Fin 4,
        Jf a b • (MvPolynomial.pderiv a.succ f * MvPolynomial.pderiv b.succ g) := by
    intro f g
    unfold p93PoissonH
    simp [Fin.sum_univ_four, Jf, p93J]
    ring
  unfold p93ContactBracket
  rw [hd0 X, hd0 Y, mul_zero, mul_zero, add_zero, sub_zero, hpoiss_mat]
  simp_rw [hd_succ X hJX_sym, hd_succ Y hJY_sym]
  let MX : Fin 4 → Fin 4 → ℂ := fun a i => (p93J * X) a i
  let MY : Fin 4 → Fin 4 → ℂ := fun b j => (p93J * Y) b j
  change ∑ a : Fin 4, ∑ b : Fin 4,
      Jf a b • ((-∑ i : Fin 4, MX a i • (MvPolynomial.X i.succ : P93Poly)) *
        (-∑ j : Fin 4, MY b j • (MvPolynomial.X j.succ : P93Poly))) = _
  simp only [neg_mul, mul_neg, neg_neg]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.smul_sum]
  have hswap : (∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
      Jf a b • ((MX a i • (MvPolynomial.X i.succ : P93Poly)) *
        (MY b j • MvPolynomial.X j.succ))) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (-(p93J * X * Y) i j) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
    have hinner : ∀ a b i j : Fin 4,
        Jf a b • ((MX a i • (MvPolynomial.X i.succ : P93Poly)) *
          (MY b j • MvPolynomial.X j.succ)) =
        (MX i a * Jf a b * MY b j) •
          (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
      intro a b i j
      have hs : MX a i = MX i a := by
        simpa [MX] using congrFun (congrFun hJX_sym i) a
      rw [hs, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
      congr 1
      ring
    simp_rw [hinner]
    calc
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          (MX i a * Jf a b * MY b j) •
            (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) =
          ∑ a : Fin 4, ∑ i : Fin 4, ∑ b : Fin 4, ∑ j : Fin 4,
            (MX i a * Jf a b * MY b j) •
              (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ j : Fin 4,
            (MX i a * Jf a b * MY b j) •
              (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4,
            (MX i a * Jf a b * MY b j) •
              (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            (MX i a * Jf a b * MY b j) •
              (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4,
            (-(p93J * X * Y) i j) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp_rw [← Finset.sum_smul]
        congr 1
        have hmat : (p93J * X) * p93J * (p93J * Y) = -(p93J * X * Y) := by
          calc
            (p93J * X) * p93J * (p93J * Y) = p93J * X * (p93J * p93J) * Y := by
              simp only [Matrix.mul_assoc]
            _ = p93J * X * (-1) * Y := by rw [p93_J_sq]
            _ = -(p93J * X * Y) := by simp
        rw [Finset.sum_comm]
        have hstep : (∑ b : Fin 4, ∑ a : Fin 4, MX i a * Jf a b * MY b j) =
            (((p93J * X) * p93J) * (p93J * Y)) i j := by
          simp only [Matrix.mul_apply, MX, MY, Jf, Finset.sum_mul]
        rw [hstep, hmat, Matrix.neg_apply]
  rw [hswap]
  have htrans_XY : (p93J * X * Y).transpose = -(p93J * Y * X) := by
    calc
      (p93J * X * Y).transpose = Y.transpose * (p93J * X).transpose := by
        rw [Matrix.transpose_mul]
      _ = Y.transpose * (p93J * X) := by rw [hJX_sym]
      _ = (Y.transpose * p93J) * X := by rw [Matrix.mul_assoc]
      _ = (-(p93J * Y)) * X := by rw [eq_neg_of_add_eq_zero_left hY]
      _ = -(p93J * Y * X) := by simp
  have hsym_sum : (∑ i : Fin 4, ∑ j : Fin 4,
      (-(p93J * X * Y) i j) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)) =
      (-(1 / 2 : ℂ)) • ∑ i : Fin 4, ∑ j : Fin 4,
        ((p93J * X * Y) i j + (p93J * X * Y) j i) •
          (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
    let MXY : Fin 4 → Fin 4 → ℂ := fun i j => (p93J * X * Y) i j
    change (∑ i : Fin 4, ∑ j : Fin 4, (-MXY i j) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)) =
      (-(1 / 2 : ℂ)) • ∑ i : Fin 4, ∑ j : Fin 4,
        (MXY i j + MXY j i) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)
    have hflip : (∑ i : Fin 4, ∑ j : Fin 4,
        MXY j i • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          MXY i j • (MvPolynomial.X i.succ * MvPolynomial.X j.succ : P93Poly) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (MvPolynomial.X j.succ)]
    simp_rw [add_smul, Finset.sum_add_distrib, hflip, ← two_smul ℂ, smul_smul]
    norm_num
  rw [hsym_sum]
  unfold p93Sp4ToQuad p93MatBracket
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hji : (p93J * X * Y) j i = -(p93J * Y * X) i j := by
    simpa using congrFun (congrFun htrans_XY i) j
  rw [hji]
  have hmulsub : (p93J * (X * Y - Y * X)) i j = (p93J * X * Y) i j - (p93J * Y * X) i j := by
    simp [mul_sub, Matrix.mul_assoc]
  rw [hmulsub, sub_eq_add_neg]

private theorem p93_sp4ToQuad_specials :
    p93Sp4ToQuad p93H1 = MvPolynomial.X 1 * MvPolynomial.X 3 ∧
    p93Sp4ToQuad p93H2 = MvPolynomial.X 2 * MvPolynomial.X 4 ∧
    p93Sp4ToQuad p93Y1 = (-(1 / 2 : ℂ)) • (MvPolynomial.X 1 ^ 2 : P93Poly) ∧
    p93Sp4ToQuad p93Y2 = (-(1 / 2 : ℂ)) • (MvPolynomial.X 2 ^ 2 : P93Poly) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold p93Sp4ToQuad
    simp only [Fin.sum_univ_four, p93_mat_mul_entry]
    simp [p93J, p93H1, smul_add]
    rw [mul_comm (MvPolynomial.X 3), ← add_smul]
    norm_num
  · unfold p93Sp4ToQuad
    simp only [Fin.sum_univ_four, p93_mat_mul_entry]
    simp [p93J, p93H2, smul_add]
    rw [mul_comm (MvPolynomial.X 4), ← add_smul]
    norm_num
  · unfold p93Sp4ToQuad
    simp only [Fin.sum_univ_four, p93_mat_mul_entry]
    simp [p93J, p93Y1, pow_two]
  · unfold p93Sp4ToQuad
    simp only [Fin.sum_univ_four, p93_mat_mul_entry]
    simp [p93J, p93Y2, pow_two]

private theorem p93_contactBracket_diag1 (e : Fin 5 →₀ ℕ) :
    p93ContactBracket (MvPolynomial.X 1 * MvPolynomial.X 3) (MvPolynomial.monomial e (1 : ℂ)) =
      ((e 3 : ℂ) - (e 1 : ℂ)) • MvPolynomial.monomial e (1 : ℂ) := by
  have hE : (MvPolynomial.X 1 * MvPolynomial.X 3 : P93Poly) -
      (1 / 2 : ℂ) • p93EulerH (MvPolynomial.X 1 * MvPolynomial.X 3) = 0 := by
    simp only [p93EulerH, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
    simp only [Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 4 by decide),
      Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 4 by decide),
      mul_zero, mul_one, add_zero, zero_add]
    rw [mul_comm (MvPolynomial.X 3), ← two_smul ℂ, smul_smul]
    norm_num
  have hd0 : MvPolynomial.pderiv 0 (MvPolynomial.X 1 * MvPolynomial.X 3 : P93Poly) = 0 := by
    simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  unfold p93ContactBracket
  rw [hE, hd0, zero_mul, mul_zero, add_zero, sub_zero]
  unfold p93PoissonH
  simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 3 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 4 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 4 by decide),
    mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
  rw [p93_X_mul_pderiv_monomial, p93_X_mul_pderiv_monomial, sub_smul]

private theorem p93_contactBracket_diag2 (e : Fin 5 →₀ ℕ) :
    p93ContactBracket (MvPolynomial.X 2 * MvPolynomial.X 4) (MvPolynomial.monomial e (1 : ℂ)) =
      ((e 4 : ℂ) - (e 2 : ℂ)) • MvPolynomial.monomial e (1 : ℂ) := by
  have hE : (MvPolynomial.X 2 * MvPolynomial.X 4 : P93Poly) -
      (1 / 2 : ℂ) • p93EulerH (MvPolynomial.X 2 * MvPolynomial.X 4) = 0 := by
    simp only [p93EulerH, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul]
    simp only [Pi.single_eq_same,
      Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 4 by decide),
      Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 1 by decide),
      Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 2 by decide),
      Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide),
      mul_zero, mul_one, add_zero, zero_add]
    rw [mul_comm (MvPolynomial.X 4), ← two_smul ℂ, smul_smul]
    norm_num
  have hd0 : MvPolynomial.pderiv 0 (MvPolynomial.X 2 * MvPolynomial.X 4 : P93Poly) = 0 := by
    simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  unfold p93ContactBracket
  rw [hE, hd0, zero_mul, mul_zero, add_zero, sub_zero]
  unfold p93PoissonH
  simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 3 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 4 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 3 by decide),
    mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
  rw [p93_X_mul_pderiv_monomial, p93_X_mul_pderiv_monomial, sub_smul]

private theorem p93_contactBracket_sq1 (e : Fin 5 →₀ ℕ) (h1 : 1 ≤ e 1) :
    let e' : Fin 5 →₀ ℕ := e - Finsupp.single 1 1 + Finsupp.single 3 1
    p93ContactWeight e' = p93ContactWeight e ∧
    p93ContactBracket (MvPolynomial.X 1 ^ 2) (MvPolynomial.monomial e' (1 : ℂ)) =
      (2 * ((e 3 : ℂ) + 1)) • MvPolynomial.monomial e (1 : ℂ) := by
  intro e'
  have he'0 : e' 0 = e 0 := by simp [e']
  have he'1 : e' 1 = e 1 - 1 := by simp [e']
  have he'2 : e' 2 = e 2 := by simp [e']
  have he'3 : e' 3 = e 3 + 1 := by simp [e']
  have he'4 : e' 4 = e 4 := by simp [e']
  have hwt : p93ContactWeight e' = p93ContactWeight e := by
    simp only [p93ContactWeight, he'0, he'1, he'2, he'3, he'4]
    omega
  have hE : (MvPolynomial.X 1 ^ 2 : P93Poly) -
      (1 / 2 : ℂ) • p93EulerH (MvPolynomial.X 1 ^ 2) = 0 := by
    simp only [p93EulerH, p93_pderiv_X_pow]
    simp only [show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (4 : Fin 5) ≠ 1 by decide, ite_true, ite_false, Nat.reduceEqDiff,
      mul_zero, add_zero, Nat.cast_ofNat]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Algebra.mul_smul_comm, smul_smul, ← pow_two]
    norm_num
  have hd0 : MvPolynomial.pderiv 0 (MvPolynomial.X 1 ^ 2 : P93Poly) = 0 := by
    simp
  refine ⟨hwt, ?_⟩
  unfold p93ContactBracket
  rw [hE, hd0, zero_mul, mul_zero, add_zero, sub_zero]
  unfold p93PoissonH
  simp only [p93_pderiv_X_pow, show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
    show (4 : Fin 5) ≠ 1 by decide, ite_true, ite_false, Nat.reduceEqDiff,
    zero_mul, sub_zero, add_zero, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, p93_pderiv_monomial_one, he'3]
  have hnz : e 3 + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [hnz, ite_false, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, Nat.cast_add, Nat.cast_one]
  have hexp : Finsupp.single (1 : Fin 5) 1 + (e' - Finsupp.single 3 1) = e := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    fin_cases k
    · simp [he'0]
    · change (Finsupp.single (1 : Fin 5) 1 : Fin 5 →₀ ℕ) 1 +
          (e' 1 - (Finsupp.single (3 : Fin 5) 1 : Fin 5 →₀ ℕ) 1) = e 1
      simp [he'1]; omega
    · simp [he'2]
    · simp [he'3]
    · simp [he'4]
  rw [hexp, mul_comm]

private theorem p93_contactBracket_sq2 (e : Fin 5 →₀ ℕ) (h2 : 1 ≤ e 2) :
    let e' : Fin 5 →₀ ℕ := e - Finsupp.single 2 1 + Finsupp.single 4 1
    p93ContactWeight e' = p93ContactWeight e ∧
    p93ContactBracket (MvPolynomial.X 2 ^ 2) (MvPolynomial.monomial e' (1 : ℂ)) =
      (2 * ((e 4 : ℂ) + 1)) • MvPolynomial.monomial e (1 : ℂ) := by
  intro e'
  have he'0 : e' 0 = e 0 := by simp [e']
  have he'1 : e' 1 = e 1 := by simp [e']
  have he'2 : e' 2 = e 2 - 1 := by simp [e']
  have he'3 : e' 3 = e 3 := by simp [e']
  have he'4 : e' 4 = e 4 + 1 := by simp [e']
  have hwt : p93ContactWeight e' = p93ContactWeight e := by
    simp only [p93ContactWeight, he'0, he'1, he'2, he'3, he'4]
    omega
  have hE : (MvPolynomial.X 2 ^ 2 : P93Poly) -
      (1 / 2 : ℂ) • p93EulerH (MvPolynomial.X 2 ^ 2) = 0 := by
    simp only [p93EulerH, p93_pderiv_X_pow]
    simp only [show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
      show (4 : Fin 5) ≠ 2 by decide, ite_true, ite_false, Nat.reduceEqDiff,
      mul_zero, add_zero, zero_add, Nat.cast_ofNat]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Algebra.mul_smul_comm, smul_smul, ← pow_two]
    norm_num
  have hd0 : MvPolynomial.pderiv 0 (MvPolynomial.X 2 ^ 2 : P93Poly) = 0 := by
    simp
  refine ⟨hwt, ?_⟩
  unfold p93ContactBracket
  rw [hE, hd0, zero_mul, mul_zero, add_zero, sub_zero]
  unfold p93PoissonH
  simp only [p93_pderiv_X_pow, show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
    show (4 : Fin 5) ≠ 2 by decide, ite_true, ite_false, Nat.reduceEqDiff,
    zero_mul, sub_zero, zero_add, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, p93_pderiv_monomial_one, he'4]
  have hnz : e 4 + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [hnz, ite_false, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, Nat.cast_add, Nat.cast_one]
  have hexp : Finsupp.single (2 : Fin 5) 1 + (e' - Finsupp.single 4 1) = e := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    fin_cases k
    · simp [he'0]
    · simp [he'1]
    · change (Finsupp.single (2 : Fin 5) 1 : Fin 5 →₀ ℕ) 2 +
          (e' 2 - (Finsupp.single (4 : Fin 5) 1 : Fin 5 →₀ ℕ) 2) = e 2
      simp [he'2]; omega
    · simp [he'3]
    · simp [he'4]
  rw [hexp, mul_comm]

/-! ### Section 5: Holomorphic `ℂ^* → GL_2(ℂ)` classification & Chern classes -/

private theorem p93_complex_sqrt (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℂ) * (Complex.log w / 2) = Complex.log w := by ring
    simp only [Nat.cast_ofNat, h2, Complex.exp_log hw]

private theorem p93_upper_tri_2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ (P⁻¹ * A * P) 1 0 = 0 := by
  by_cases h10 : A 1 0 = 0
  · exact ⟨1, by simp, by simp [h10]⟩
  · obtain ⟨r, hr⟩ := p93_complex_sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)
    let lam : ℂ := (A 0 0 + A 1 1 + r) / 2
    have hchar : (A 0 0 - lam) * (A 1 1 - lam) = A 0 1 * A 1 0 := by
      dsimp only [lam]
      linear_combination (1 / 4 : ℂ) * hr
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![lam - A 1 1, 1; A 1 0, 0]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![0, (A 1 0)⁻¹; 1, -((lam - A 1 1) * (A 1 0)⁻¹)]
    have hdet : P.det = -A 1 0 := by simp [P, Matrix.det_fin_two_of]
    have hu : IsUnit P.det := by
      rw [hdet]
      exact Ne.isUnit (neg_ne_zero.mpr h10)
    have hinv_mul : (A 1 0)⁻¹ * A 1 0 = 1 := inv_mul_cancel₀ h10
    have hPinvP : Pinv * P = 1 := by
      ext i j
      rw [p93_mat_mul_entry2]
      fin_cases i <;> fin_cases j <;> simp [P, Pinv, mul_assoc, hinv_mul]
    have hPinv : P⁻¹ = Pinv := by
      calc
        P⁻¹ = (Pinv * P) * P⁻¹ := by rw [hPinvP, one_mul]
        _ = Pinv * (P * P⁻¹) := by rw [Matrix.mul_assoc]
        _ = Pinv := by rw [Matrix.mul_nonsing_inv P hu, mul_one]
    refine ⟨P, hu, ?_⟩
    rw [hPinv, p93_mat_mul_entry2, p93_mat_mul_entry2, p93_mat_mul_entry2]
    simp only [P, Pinv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination -hchar - (lam - A 1 1) ^ 2 * hinv_mul - (lam - A 1 1) * A 1 1 * hinv_mul

private theorem p93_exp_int_mul_log (w : ℂ) (hw : w ≠ 0) (k : ℤ) :
    Complex.exp ((k : ℂ) * Complex.log w) = w ^ k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Complex.exp_nat_mul, Complex.exp_log hw,
      zpow_natCast]
  | negSucc n =>
    simp only [Int.cast_negSucc, neg_mul, Complex.exp_neg, zpow_negSucc]
    rw [Complex.exp_nat_mul, Complex.exp_log hw]

private theorem p93_holo_cstar_weights (Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hPhi : IsP93HoloCStarRep Phi) :
    ∃ a b : ℤ, HasP93CharWeights Phi a b := by
  let Psi : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => Phi (Complex.exp z)
  have hPsi_diff : ∀ i j : Fin 2, Differentiable ℂ (fun z => Psi z i j) := fun i j z =>
    (hPhi.1 i j (Complex.exp z) (Complex.exp_ne_zero z)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero z))
      |>.comp z (Complex.differentiableAt_exp)
  have hPsi0 : Psi 0 = 1 := by simp [Psi, hPhi.2.1]
  have hPsi_add : ∀ z w : ℂ, Psi (z + w) = Psi z * Psi w := fun z w => by
    simp only [Psi, Complex.exp_add]
    exact hPhi.2.2 _ _ (Complex.exp_ne_zero z) (Complex.exp_ne_zero w)
  have hPsi_per : Psi (2 * Real.pi * Complex.I) = 1 := by
    simp only [Psi, Complex.exp_two_pi_mul_I, hPhi.2.1]
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun z => Psi z i j) 0
  have hPsi_ode : ∀ z : ℂ, ∀ i j : Fin 2,
      HasDerivAt (fun t => Psi t i j) ((A * Psi z) i j) z := by
    intro z i j
    have hshift : (fun w => Psi (w + z) i j) =
        fun w => ∑ k : Fin 2, Psi w i k * Psi z k j := by
      funext w
      rw [hPsi_add w z, Matrix.mul_apply]
    have hd0 : HasDerivAt (fun w => Psi (w + z) i j) ((A * Psi z) i j) 0 := by
      rw [hshift]
      have hsum : HasDerivAt (fun w => ∑ k : Fin 2, Psi w i k * Psi z k j)
          (∑ k : Fin 2, A i k * Psi z k j) 0 :=
        HasDerivAt.fun_sum fun k _ => (hPsi_diff i k 0).hasDerivAt.mul_const (Psi z k j)
      simpa only [Matrix.mul_apply] using hsum
    let subZ : ℂ → ℂ := fun t => t - z
    have hsz : subZ z = 0 := sub_self z
    have hd0' : HasDerivAt (fun w => Psi (w + z) i j) ((A * Psi z) i j) (subZ z) :=
      hsz.symm ▸ hd0
    have hsub : HasDerivAt subZ 1 z := (hasDerivAt_id' z).sub_const z
    have hcomp : HasDerivAt ((fun w => Psi (w + z) i j) ∘ subZ)
        ((A * Psi z) i j * 1) z :=
      hd0'.comp z hsub
    have heq : ((fun w => Psi (w + z) i j) ∘ subZ) = fun t => Psi t i j := by
      funext t
      simp [subZ]
    rw [heq] at hcomp
    exact hcomp.congr_deriv (mul_one _)
  obtain ⟨P, hPu, hB10⟩ := p93_upper_tri_2x2 A
  let B : Matrix (Fin 2) (Fin 2) ℂ := P⁻¹ * A * P
  have hB10' : B 1 0 = 0 := hB10
  let Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => P⁻¹ * Psi z * P
  have hY0 : Y 0 = 1 := by
    dsimp only [Y]
    rw [hPsi0, mul_one, Matrix.nonsing_inv_mul P hPu]
  have hY_per : Y (2 * Real.pi * Complex.I) = 1 := by
    dsimp only [Y]
    rw [hPsi_per, mul_one, Matrix.nonsing_inv_mul P hPu]
  have hY_ode : ∀ z : ℂ, ∀ i j : Fin 2, HasDerivAt (fun t => Y t i j) ((B * Y z) i j) z := by
    intro z i j
    have hexp : (fun t => Y t i j) =
        fun t => ∑ r : Fin 2, ∑ s : Fin 2, P⁻¹ i r * Psi t r s * P s j := by
      funext t
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hd : HasDerivAt (fun t => ∑ r : Fin 2, ∑ s : Fin 2, P⁻¹ i r * Psi t r s * P s j)
        (∑ r : Fin 2, ∑ s : Fin 2, P⁻¹ i r * (A * Psi z) r s * P s j) z :=
      HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
        ((hPsi_ode z r s).const_mul (P⁻¹ i r)).mul_const (P s j)
    have hval : (∑ r : Fin 2, ∑ s : Fin 2, P⁻¹ i r * (A * Psi z) r s * P s j) = (B * Y z) i j := by
      have hBY : B * Y z = P⁻¹ * (A * Psi z) * P := by
        dsimp only [B, Y]
        calc
          (P⁻¹ * A * P) * (P⁻¹ * Psi z * P) = P⁻¹ * A * (P * P⁻¹) * Psi z * P := by
            simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (A * Psi z) * P := by
            rw [Matrix.mul_nonsing_inv P hPu, mul_one]; simp only [Matrix.mul_assoc]
      rw [hBY]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hexp, ← hval]
    exact hd
  let l1 : ℂ := B 0 0
  let mu : ℂ := B 0 1
  let l2 : ℂ := B 1 1
  have hode_solve : ∀ (f : ℂ → ℂ) (lam : ℂ),
      (∀ z, HasDerivAt f (lam * f z) z) → ∀ z, f z = f 0 * Complex.exp (lam * z) := by
    intro f lam hfd z
    let g : ℂ → ℂ := fun t => f t * Complex.exp (-lam * t)
    have hgd : ∀ t, HasDerivAt g 0 t := by
      intro t
      have he : HasDerivAt (fun s => Complex.exp (-lam * s))
          (Complex.exp (-lam * t) * (-lam)) t :=
        ((hasDerivAt_id' t).const_mul (-lam)).cexp.congr_deriv (by ring)
      have hm := (hfd t).fun_mul he
      exact hm.congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt)
      (fun t => (hgd t).deriv) z 0
    have hg0 : g 0 = f 0 := by simp [g]
    have hmul := congrArg (· * Complex.exp (lam * z)) (hconst.trans hg0)
    dsimp only [g] at hmul
    rw [mul_assoc, ← Complex.exp_add, show -lam * z + lam * z = 0 by ring,
      Complex.exp_zero, mul_one] at hmul
    exact hmul
  have hY10 : ∀ z, Y z 1 0 = 0 := by
    have h := hode_solve (fun t => Y t 1 0) l2 (fun z => by
      have hd := hY_ode z 1 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hB10', l2] using hd)
    intro z
    have h0 : Y 0 1 0 = 0 := by simp [hY0]
    rw [h z, h0, zero_mul]
  have hY11 : ∀ z, Y z 1 1 = Complex.exp (l2 * z) := by
    have h := hode_solve (fun t => Y t 1 1) l2 (fun z => by
      have hd := hY_ode z 1 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hB10', l2] using hd)
    intro z
    have h0 : Y 0 1 1 = 1 := by simp [hY0]
    rw [h z, h0, one_mul]
  have hY00 : ∀ z, Y z 0 0 = Complex.exp (l1 * z) := by
    have h := hode_solve (fun t => Y t 0 0) l1 (fun z => by
      have hd := hY_ode z 0 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hY10 z, l1] using hd)
    intro z
    have h0 : Y 0 0 0 = 1 := by simp [hY0]
    rw [h z, h0, one_mul]
  have hper1 : Complex.exp (l1 * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← hY00, hY_per]
    simp
  have hper2 : Complex.exp (l2 * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← hY11, hY_per]
    simp
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hper1
  obtain ⟨b, hb⟩ := Complex.exp_eq_one_iff.mp hper2
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hl1a : l1 = (a : ℂ) := by
    have heq : l1 * (2 * Real.pi * Complex.I) = (a : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa only [mul_assoc] using ha
    exact mul_right_cancel₀ h2piI heq
  have hl2b : l2 = (b : ℂ) := by
    have heq : l2 * (2 * Real.pi * Complex.I) = (b : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa only [mul_assoc] using hb
    exact mul_right_cancel₀ h2piI heq
  refine ⟨a, b, ?_⟩
  by_cases heql : l1 = l2
  · have hY01 : ∀ z, Y z 0 1 = mu * z * Complex.exp (l1 * z) := by
      let g : ℂ → ℂ := fun t => Y t 0 1 * Complex.exp (-l1 * t) - mu * t
      have hgd : ∀ t, HasDerivAt g 0 t := by
        intro t
        have hdY : HasDerivAt (fun s => Y s 0 1) (l1 * Y t 0 1 + mu * Complex.exp (l1 * t)) t := by
          have hd := hY_ode t 0 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two, hY11 t, heql.symm, l1, mu] using hd
        have hde : HasDerivAt (fun s => Complex.exp (-l1 * s))
            (Complex.exp (-l1 * t) * (-l1)) t :=
          ((hasDerivAt_id' t).const_mul (-l1)).cexp.congr_deriv (by ring)
        have hdm : HasDerivAt (fun s => mu * s) mu t :=
          ((hasDerivAt_id' t).const_mul mu).congr_deriv (mul_one mu)
        have htot := (hdY.fun_mul hde).fun_sub hdm
        refine htot.congr_deriv ?_
        have he0 : Complex.exp (l1 * t) * Complex.exp (-l1 * t) = 1 := by
          rw [← Complex.exp_add, show l1 * t + -l1 * t = 0 by ring, Complex.exp_zero]
        linear_combination mu * he0
      intro z
      have hconst := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt)
        (fun t => (hgd t).deriv) z 0
      have hg0 : g 0 = 0 := by simp [g, hY0]
      have hmul := congrArg (· * Complex.exp (l1 * z)) (hconst.trans hg0)
      dsimp only [g] at hmul
      rw [sub_mul, mul_assoc, ← Complex.exp_add, show -l1 * z + l1 * z = 0 by ring,
        Complex.exp_zero, mul_one, zero_mul, sub_eq_zero] at hmul
      exact hmul
    have hmu0 : mu = 0 := by
      have h0 : Y (2 * Real.pi * Complex.I) 0 1 = 0 := by simp [hY_per]
      rw [hY01, hper1, mul_one] at h0
      exact (mul_eq_zero.mp h0).resolve_right h2piI
    refine ⟨P, hPu, ?_⟩
    intro w hw
    have hPsi_eq : Psi (Complex.log w) = P * Y (Complex.log w) * P⁻¹ := by
      dsimp only [Y]
      calc
        Psi (Complex.log w) = (P * P⁻¹) * Psi (Complex.log w) * (P * P⁻¹) := by
          rw [Matrix.mul_nonsing_inv P hPu, one_mul, mul_one]
        _ = P * (P⁻¹ * Psi (Complex.log w) * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    have hPhi_eq : Phi w = Psi (Complex.log w) := by
      dsimp only [Psi]
      rw [Complex.exp_log hw]
    rw [hPhi_eq, hPsi_eq]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j
    · simp [hY00, hl1a, p93_exp_int_mul_log w hw a]
    · simp [hY01, hmu0]
    · simp [hY10]
    · simp [hY11, hl2b, p93_exp_int_mul_log w hw b]
  · have hdiff_l : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm heql)
    let c : ℂ := mu / (l2 - l1)
    have hY01 : ∀ z, Y z 0 1 = c * (Complex.exp (l2 * z) - Complex.exp (l1 * z)) := by
      let g : ℂ → ℂ := fun t => Y t 0 1 * Complex.exp (-l1 * t) - c * Complex.exp ((l2 - l1) * t)
      have hgd : ∀ t, HasDerivAt g 0 t := by
        intro t
        have hdY : HasDerivAt (fun s => Y s 0 1) (l1 * Y t 0 1 + mu * Complex.exp (l2 * t)) t := by
          have hd := hY_ode t 0 1
          simpa [Matrix.mul_apply, Fin.sum_univ_two, hY11 t, l1, mu] using hd
        have hde : HasDerivAt (fun s => Complex.exp (-l1 * s))
            (Complex.exp (-l1 * t) * (-l1)) t :=
          ((hasDerivAt_id' t).const_mul (-l1)).cexp.congr_deriv (by ring)
        have hde2 : HasDerivAt (fun s => c * Complex.exp ((l2 - l1) * s))
            (c * (Complex.exp ((l2 - l1) * t) * (l2 - l1))) t :=
          (((hasDerivAt_id' t).const_mul (l2 - l1)).cexp.const_mul c).congr_deriv (by ring)
        have htot := (hdY.fun_mul hde).fun_sub hde2
        refine htot.congr_deriv ?_
        have he12 : Complex.exp (l2 * t) * Complex.exp (-l1 * t) = Complex.exp ((l2 - l1) * t) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        have hc_eq : c * (l2 - l1) = mu := div_mul_cancel₀ mu hdiff_l
        linear_combination mu * he12 - Complex.exp ((l2 - l1) * t) * hc_eq
      intro z
      have hconst := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt)
        (fun t => (hgd t).deriv) z 0
      have hg0 : g 0 = -c := by simp [g, hY0]
      have hmul := congrArg (· * Complex.exp (l1 * z)) (hconst.trans hg0)
      dsimp only [g] at hmul
      rw [sub_mul, mul_assoc, ← Complex.exp_add, show -l1 * z + l1 * z = 0 by ring,
        Complex.exp_zero, mul_one, mul_assoc, ← Complex.exp_add,
        show (l2 - l1) * z + l1 * z = l2 * z by ring] at hmul
      linear_combination hmul
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, c; 0, 1]
    have hQdet : Q.det = 1 := by simp [Q, Matrix.det_fin_two_of]
    have hQu : IsUnit Q.det := hQdet ▸ isUnit_one
    have hPQu : IsUnit (P * Q).det := by rw [Matrix.det_mul]; exact hPu.mul hQu
    refine ⟨P * Q, hPQu, ?_⟩
    have hQinv : Q⁻¹ = !![1, -c; 0, 1] := by
      have hmul : Q * !![1, -c; 0, 1] = 1 := by
        ext i j; rw [p93_mat_mul_entry2]; fin_cases i <;> fin_cases j <;> simp [Q]
      calc
        Q⁻¹ = Q⁻¹ * (Q * !![1, -c; 0, 1]) := by rw [hmul, mul_one]
        _ = (Q⁻¹ * Q) * !![1, -c; 0, 1] := by rw [Matrix.mul_assoc]
        _ = !![1, -c; 0, 1] := by rw [Matrix.nonsing_inv_mul Q hQu, one_mul]
    intro w hw
    have hdiag : Y (Complex.log w) = Q * !![w ^ a, 0; 0, w ^ b] * Q⁻¹ := by
      rw [hQinv]
      ext i j
      rw [p93_mat_mul_entry2, p93_mat_mul_entry2, p93_mat_mul_entry2]
      fin_cases i <;> fin_cases j
      · simp [Q, hY00, hl1a, p93_exp_int_mul_log w hw a]
      · simp [Q, hY01, hl1a, hl2b, p93_exp_int_mul_log w hw a, p93_exp_int_mul_log w hw b]
        ring
      · simp [Q, hY10]
      · simp [Q, hY11, hl2b, p93_exp_int_mul_log w hw b]
    have hPhi_eq : Phi w = P * Y (Complex.log w) * P⁻¹ := by
      have h1 : Phi w = Psi (Complex.log w) := by dsimp only [Psi]; rw [Complex.exp_log hw]
      rw [h1]
      dsimp only [Y]
      calc
        Psi (Complex.log w) = (P * P⁻¹) * Psi (Complex.log w) * (P * P⁻¹) := by
          rw [Matrix.mul_nonsing_inv P hPu, one_mul, mul_one]
        _ = P * (P⁻¹ * Psi (Complex.log w) * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    have hPQinv : (P * Q)⁻¹ = Q⁻¹ * P⁻¹ := by
      have hmul : (P * Q) * (Q⁻¹ * P⁻¹) = 1 := by
        calc
          (P * Q) * (Q⁻¹ * P⁻¹) = P * (Q * Q⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * P⁻¹ := by rw [Matrix.mul_nonsing_inv Q hQu, mul_one]
          _ = 1 := Matrix.mul_nonsing_inv P hPu
      calc
        (P * Q)⁻¹ = (P * Q)⁻¹ * ((P * Q) * (Q⁻¹ * P⁻¹)) := by rw [hmul, mul_one]
        _ = ((P * Q)⁻¹ * (P * Q)) * (Q⁻¹ * P⁻¹) := by rw [← Matrix.mul_assoc]
        _ = Q⁻¹ * P⁻¹ := by rw [Matrix.nonsing_inv_mul (P * Q) hPQu, one_mul]
    rw [hPhi_eq, hdiag, hPQinv]
    simp only [Matrix.mul_assoc]

/-! ### Section 6: Flat whole-neighborhood optical sections `Hess_0 σ = 0` -/

private theorem p93_space_anaD (f : P93SpacePt → ℂ) (U : Set P93SpacePt)
    (hf : AnalyticOnNhd ℂ f U) (a : FixedTangent.Index) :
    AnalyticOnNhd ℂ (p93SpaceD a f) U := by
  intro x hx
  have e : (⇑(ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : P93SpacePt)) ∘ fderiv ℂ f) =
      p93SpaceD a f :=
    funext fun _ => ContinuousLinearMap.apply_apply _ _
  rw [← e]
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : P93SpacePt)).analyticAt _).comp
    (hf.fderiv x hx)

private theorem p93_space_symm (f : P93SpacePt → ℂ) (U : Set P93SpacePt)
    (hf : AnalyticOnNhd ℂ f U) (x : P93SpacePt) (hx : x ∈ U) (a b : FixedTangent.Index) :
    p93SpaceD a (p93SpaceD b f) x = p93SpaceD b (p93SpaceD a f) x := by
  have hdiff : DifferentiableAt ℂ (fderiv ℂ f) x := (hf.fderiv x hx).differentiableAt
  have hsym : IsSymmSndFDerivAt ℂ f x := (hf x hx).contDiffAt.isSymmSndFDerivAt le_top
  have key : ∀ p q : FixedTangent.Index, p93SpaceD p (p93SpaceD q f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single p 1 : P93SpacePt) (Pi.single q 1 : P93SpacePt) := by
    intro p q
    show fderiv ℂ (fun y => fderiv ℂ f y (Pi.single q 1 : P93SpacePt)) x
      (Pi.single p 1 : P93SpacePt) = _
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [key a b, key b a]
  exact hsym _ _

private theorem p93_space_fderiv_decomp (L : P93SpacePt →L[ℂ] ℂ) (v : P93SpacePt) :
    L v = ∑ a : FixedTangent.Index, v a * L (Pi.single a 1) := by
  have hv : v = ∑ a : FixedTangent.Index, v a • (Pi.single a 1 : P93SpacePt) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul]

private theorem p93_const_on_ball (R : ℝ) (f : P93SpacePt → ℂ)
    (hdiff : ∀ x ∈ Metric.ball (0 : P93SpacePt) R, DifferentiableAt ℂ f x)
    (hzero : ∀ x ∈ Metric.ball (0 : P93SpacePt) R, ∀ a, p93SpaceD a f x = 0) :
    ∀ x ∈ Metric.ball (0 : P93SpacePt) R, f x = f 0 := by
  intro x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  let phi : ℝ → ℝ := fun t => (2 * t) / (1 + t * t)
  have hden_pos : ∀ t : ℝ, 0 < 1 + t * t := fun t => by
    have hsq : 0 ≤ t * t := mul_self_nonneg t
    linarith
  have hphi_abs : ∀ t : ℝ, |phi t| ≤ 1 := by
    intro t
    have hpos : 0 < 1 + t * t := hden_pos t
    rw [show |phi t| = |2 * t| / (1 + t * t) by
      dsimp only [phi]; rw [abs_div, abs_of_pos hpos]]
    rw [div_le_one hpos, abs_le]
    have h1 : 0 ≤ t * t + 2 * t + 1 := by
      have h := mul_self_nonneg (t + 1)
      linarith [show (t + 1) * (t + 1) = t * t + 2 * t + 1 by ring]
    have h2 : 0 ≤ t * t - 2 * t + 1 := by
      have h := mul_self_nonneg (t - 1)
      linarith [show (t - 1) * (t - 1) = t * t - 2 * t + 1 by ring]
    constructor <;> linarith
  have hmem : ∀ t : ℝ, phi t • x ∈ Metric.ball (0 : P93SpacePt) R := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc
      |phi t| * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hphi_abs t) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < R := hxR
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (phi s • x)) 0 t := by
    intro t
    have hnum : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) (2 * 1) t :=
      (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => (1 : ℝ) + s * s) (1 * t + t * 1) t :=
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_add (1 : ℝ)
    have hphi : HasDerivAt phi
        (((2 * 1) * (1 + t * t) - (2 * t) * (1 * t + t * 1)) / (1 + t * t) ^ 2) t :=
      hnum.fun_div hden (ne_of_gt (hden_pos t))
    have hline : HasDerivAt (fun s : ℝ => phi s • x)
        ((((2 * 1) * (1 + t * t) - (2 * t) * (1 * t + t * 1)) / (1 + t * t) ^ 2) • x) t :=
      hphi.smul_const x
    have hfR : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (phi t • x)).restrictScalars ℝ) (phi t • x) :=
      (hdiff (phi t • x) (hmem t)).hasFDerivAt.restrictScalars ℝ
    have hcomp0 : HasDerivAt (f ∘ fun s : ℝ => phi s • x)
        (((fderiv ℂ f (phi t • x)).restrictScalars ℝ)
          ((((2 * 1) * (1 + t * t) - (2 * t) * (1 * t + t * 1)) / (1 + t * t) ^ 2) • x)) t :=
      HasFDerivAt.comp_hasDerivAt t hfR hline
    have hcomp : HasDerivAt (fun s : ℝ => f (phi s • x))
        (((fderiv ℂ f (phi t • x)).restrictScalars ℝ)
          ((((2 * 1) * (1 + t * t) - (2 * t) * (1 * t + t * 1)) / (1 + t * t) ^ 2) • x)) t :=
      hcomp0
    have h0 : ((fderiv ℂ f (phi t • x)).restrictScalars ℝ)
        ((((2 * 1) * (1 + t * t) - (2 * t) * (1 * t + t * 1)) / (1 + t * t) ^ 2) • x) = 0 := by
      change fderiv ℂ f (phi t • x) _ = 0
      rw [p93_space_fderiv_decomp]
      exact Finset.sum_eq_zero fun a _ => by
        have ha := hzero (phi t • x) (hmem t) a
        unfold p93SpaceD at ha
        rw [ha, mul_zero]
    exact hcomp.congr_deriv h0
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  have hphi1 : phi 1 = 1 := by norm_num [phi]
  have hphi0 : phi 0 = 0 := by norm_num [phi]
  simpa only [hphi1, hphi0, one_smul, zero_smul] using hconst

private theorem p93_model_derivs (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ) :
    AnalyticOnNhd ℂ (p93OpticalModel A B C) Set.univ ∧
    (∀ b x, p93SpaceD b (p93OpticalModel A B C) x =
      B b + 2 * C * ∑ p : FixedTangent.Index, FixedTangent.metric b p * x p) ∧
    (∀ a b x, p93SpaceD a (p93SpaceD b (p93OpticalModel A B C)) x =
      2 * C * FixedTangent.metric a b) := by
  have hana : AnalyticOnNhd ℂ (p93OpticalModel A B C) Set.univ := by
    intro x _
    have hcoord : ∀ a : FixedTangent.Index, AnalyticAt ℂ (fun y : P93SpacePt => y a) x := fun a =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FixedTangent.Index => ℂ) a).analyticAt x
    have hlin : AnalyticAt ℂ (fun y : P93SpacePt => ∑ a, B a * y a) x :=
      Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hcoord a)
    have hquad : AnalyticAt ℂ
        (fun y : P93SpacePt => ∑ a, ∑ b, FixedTangent.metric a b * y a * y b) x :=
      Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
        (analyticAt_const.mul (hcoord a)).mul (hcoord b)
    exact (analyticAt_const.add hlin).add (analyticAt_const.mul hquad)
  have hD1 : ∀ b x, p93SpaceD b (p93OpticalModel A B C) x =
      B b + 2 * C * ∑ p : FixedTangent.Index, FixedTangent.metric b p * x p := by
    intro b x
    have hlin : HasDerivAt (fun t : ℂ => p93OpticalModel A B C (x + t • Pi.single b 1))
        (B b + 2 * C * ∑ p : FixedTangent.Index, FixedTangent.metric b p * x p) 0 := by
      have hexp : (fun t : ℂ => p93OpticalModel A B C (x + t • Pi.single b 1)) =
          fun t => p93OpticalModel A B C x +
            (B b + 2 * C * ∑ p, FixedTangent.metric b p * x p) * t +
            (C * FixedTangent.metric b b) * t ^ 2 := by
        funext t
        unfold p93OpticalModel
        have hs1 : ∑ a, B a * (x a + t * (Pi.single b (1 : ℂ) : P93SpacePt) a) =
            (∑ a, B a * x a) + B b * t := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; simp [Pi.single_eq_of_ne hab]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        have hs2 : ∑ a, ∑ q, FixedTangent.metric a q *
              (x a + t * (Pi.single b (1 : ℂ) : P93SpacePt) a) *
              (x q + t * (Pi.single b (1 : ℂ) : P93SpacePt) q) =
            (∑ a, ∑ q, FixedTangent.metric a q * x a * x q) +
              (2 * ∑ p, FixedTangent.metric b p * x p) * t +
              FixedTangent.metric b b * t ^ 2 := by
          have hex : ∀ a q, FixedTangent.metric a q *
                (x a + t * (Pi.single b (1 : ℂ) : P93SpacePt) a) *
                (x q + t * (Pi.single b (1 : ℂ) : P93SpacePt) q) =
              FixedTangent.metric a q * x a * x q +
                (FixedTangent.metric a q * (Pi.single b (1 : ℂ) : P93SpacePt) a * x q +
                 FixedTangent.metric a q * x a * (Pi.single b (1 : ℂ) : P93SpacePt) q) * t +
                FixedTangent.metric a q * (Pi.single b (1 : ℂ) : P93SpacePt) a *
                  (Pi.single b (1 : ℂ) : P93SpacePt) q * t ^ 2 := fun a q => by ring
          simp_rw [hex, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          · congr 1
            congr 1
            simp_rw [Finset.sum_add_distrib]
            have ht1 : ∑ a, ∑ q, FixedTangent.metric a q *
                (Pi.single b (1 : ℂ) : P93SpacePt) a * x q =
                ∑ p, FixedTangent.metric b p * x p := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro a _ hab; simp [Pi.single_eq_of_ne hab]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            have ht2 : ∑ a, ∑ q, FixedTangent.metric a q * x a *
                (Pi.single b (1 : ℂ) : P93SpacePt) q =
                ∑ p, FixedTangent.metric b p * x p := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.sum_eq_single b]
              · simp [FixedTangent.metric_symmetric]
              · intro q _ hqb; simp [Pi.single_eq_of_ne hqb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [ht1, ht2, two_mul]
          · congr 1
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro q _ hqb; simp [Pi.single_eq_of_ne hqb]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro a _ hab; simp [Pi.single_eq_of_ne hab]
            · intro hb; exact absurd (Finset.mem_univ b) hb
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hs1, hs2]
        ring
      rw [hexp]
      have hd1 : HasDerivAt (fun t : ℂ =>
          p93OpticalModel A B C x + (B b + 2 * C * ∑ p, FixedTangent.metric b p * x p) * t)
          (B b + 2 * C * ∑ p, FixedTangent.metric b p * x p) 0 :=
        (((hasDerivAt_id' (0 : ℂ)).const_mul _).const_add (p93OpticalModel A B C x)).congr_deriv
          (mul_one _)
      have hd2 : HasDerivAt (fun t : ℂ => (C * FixedTangent.metric b b) * t ^ 2) 0 0 := by
        have hsq : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
          have h : HasDerivAt (fun t : ℂ => t * t) 0 0 :=
            ((hasDerivAt_id' (0 : ℂ)).fun_mul (hasDerivAt_id' (0 : ℂ))).congr_deriv (by ring)
          have hfun : (fun t : ℂ => t * t) = (fun t : ℂ => t ^ 2) :=
            funext fun t => (pow_two t).symm
          exact hfun ▸ h
        exact (hsq.const_mul (C * FixedTangent.metric b b)).congr_deriv (mul_zero _)
      exact (hd1.fun_add hd2).congr_deriv (add_zero _)
    have hline : HasDerivAt (fun t : ℂ => x + t • (Pi.single b 1 : P93SpacePt))
        (Pi.single b 1) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single b 1 : P93SpacePt)).const_add x).congr_deriv
        (one_smul _ _)
    have hx0 : x + (0 : ℂ) • (Pi.single b 1 : P93SpacePt) = x := by simp
    have hf' : HasFDerivAt (p93OpticalModel A B C) (fderiv ℂ (p93OpticalModel A B C) x)
        (x + (0 : ℂ) • (Pi.single b 1 : P93SpacePt)) :=
      hx0.symm ▸ (hana x (Set.mem_univ x)).differentiableAt.hasFDerivAt
    have hcomp0 : HasDerivAt
        ((p93OpticalModel A B C) ∘ fun t : ℂ => x + t • (Pi.single b 1 : P93SpacePt))
        (p93SpaceD b (p93OpticalModel A B C) x) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℂ) hf' hline
    have hcomp : HasDerivAt
        (fun t : ℂ => p93OpticalModel A B C (x + t • (Pi.single b 1 : P93SpacePt)))
        (p93SpaceD b (p93OpticalModel A B C) x) 0 := hcomp0
    exact hcomp.unique hlin
  have hD2 : ∀ a b x, p93SpaceD a (p93SpaceD b (p93OpticalModel A B C)) x =
      2 * C * FixedTangent.metric a b := by
    intro a b x
    have hfun : p93SpaceD b (p93OpticalModel A B C) =
        fun y => B b + 2 * C * ∑ p, FixedTangent.metric b p * y p := funext (hD1 b)
    have hdiff : DifferentiableAt ℂ
        (fun y : P93SpacePt => B b + 2 * C * ∑ p, FixedTangent.metric b p * y p) x :=
      hfun ▸ (p93_space_anaD _ Set.univ hana b x (Set.mem_univ x)).differentiableAt
    rw [hfun]
    have hexp : (fun t : ℂ => B b + 2 * C * ∑ p, FixedTangent.metric b p *
          (x + t • (Pi.single a 1 : P93SpacePt)) p) =
        fun t => (B b + 2 * C * ∑ p, FixedTangent.metric b p * x p) +
          (2 * C * FixedTangent.metric a b) * t := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hs : ∑ p, FixedTangent.metric b p * (t * (Pi.single a (1 : ℂ) : P93SpacePt) p) =
          FixedTangent.metric a b * t := by
        rw [Finset.sum_eq_single a]
        · simp [FixedTangent.metric_symmetric, mul_comm]
        · intro p _ hpa; simp [Pi.single_eq_of_ne hpa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hs]
      ring
    have hlin : HasDerivAt (fun t : ℂ => B b + 2 * C * ∑ p, FixedTangent.metric b p *
        (x + t • (Pi.single a 1 : P93SpacePt)) p) (2 * C * FixedTangent.metric a b) 0 := by
      rw [hexp]
      exact (((hasDerivAt_id' (0 : ℂ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hline : HasDerivAt (fun t : ℂ => x + t • (Pi.single a 1 : P93SpacePt))
        (Pi.single a 1) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single a 1 : P93SpacePt)).const_add x).congr_deriv
        (one_smul _ _)
    have hx0 : x + (0 : ℂ) • (Pi.single a 1 : P93SpacePt) = x := by simp
    have hf' : HasFDerivAt
        (fun y : P93SpacePt => B b + 2 * C * ∑ p, FixedTangent.metric b p * y p)
        (fderiv ℂ (fun y : P93SpacePt => B b + 2 * C * ∑ p, FixedTangent.metric b p * y p) x)
        (x + (0 : ℂ) • (Pi.single a 1 : P93SpacePt)) :=
      hx0.symm ▸ hdiff.hasFDerivAt
    have hcomp : HasDerivAt
        (fun t : ℂ => B b + 2 * C * ∑ p, FixedTangent.metric b p *
          (x + t • (Pi.single a 1 : P93SpacePt)) p)
        (p93SpaceD a (fun y : P93SpacePt => B b + 2 * C * ∑ p, FixedTangent.metric b p * y p) x) 0 :=
      hf'.comp_hasDerivAt (0 : ℂ) hline
    exact hcomp.unique hlin
  exact ⟨hana, hD1, hD2⟩

private theorem p93_metric_trace_four :
    ∑ a : FixedTangent.Index, ∑ b : FixedTangent.Index,
      FixedTangent.metricInverse a b * FixedTangent.metric a b = 4 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
    FixedTangent.metric, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]
  norm_num

private theorem p93_metric_contract (c : FixedTangent.Index) (v : FixedTangent.Index → ℂ) :
    ∑ a : FixedTangent.Index, ∑ b : FixedTangent.Index,
      FixedTangent.metricInverse a b * (v a * FixedTangent.metric c b) = v c := by
  rcases c with ⟨c1, c2⟩
  fin_cases c1 <;> fin_cases c2 <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metricInverse,
      FixedTangent.metric, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]

private theorem p93_spaceD_const_mul_eq (f g : P93SpacePt → ℂ) (U : Set P93SpacePt)
    (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U) (c : ℂ) (x : P93SpacePt) (hx : x ∈ U)
    (hEq : ∀ y ∈ U, f y = g y * c) (q : FixedTangent.Index) :
    p93SpaceD q f x = p93SpaceD q g x * c := by
  have hev : f =ᶠ[nhds x] (c • g) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => by
      rw [hEq y hy, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h1 : p93SpaceD q f x = fderiv ℂ (c • g) x (Pi.single q 1) := by
    simp only [p93SpaceD, hev.fderiv_eq]
  rw [h1, ((hg x hx).differentiableAt.hasFDerivAt.const_smul c).fderiv]
  change c * fderiv ℂ g x (Pi.single q 1) = fderiv ℂ g x (Pi.single q 1) * c
  exact mul_comm _ _

private theorem p93_integrate_flat_optical (R : ℝ) (sigma : P93SpacePt → ℂ) (hR : 0 < R)
    (hopt : IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) sigma) :
    ∃ (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ),
      ∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = p93OpticalModel A B C x := by
  let U : Set P93SpacePt := Metric.ball (0 : P93SpacePt) R
  have hU0 : (0 : P93SpacePt) ∈ U := by simpa [U] using hR
  have hD1_ana : ∀ b, AnalyticOnNhd ℂ (p93SpaceD b sigma) U := fun b =>
    p93_space_anaD sigma U hopt.1 b
  have hD2_ana : ∀ a b, AnalyticOnNhd ℂ (p93SpaceD a (p93SpaceD b sigma)) U := fun a b =>
    p93_space_anaD _ U (hD1_ana b) a
  let tau : P93SpacePt → ℂ := fun x => (1 / 4 : ℂ) * p93SpaceLap sigma x
  have htau_ana : AnalyticOnNhd ℂ tau U := fun x hx =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ =>
      Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul (hD2_ana a b x hx))
  have hD_tau : ∀ x ∈ U, ∀ c, p93SpaceD c tau x = 0 := by
    intro x hx c
    have hcomm : ∀ a b, p93SpaceD c tau x * FixedTangent.metric a b =
        p93SpaceD a tau x * FixedTangent.metric c b := by
      intro a b
      have hd_eq : ∀ q p, p93SpaceD q (p93SpaceD p (p93SpaceD b sigma)) x =
          p93SpaceD q tau x * FixedTangent.metric p b := fun q p =>
        p93_spaceD_const_mul_eq (p93SpaceD p (p93SpaceD b sigma)) tau U Metric.isOpen_ball
          htau_ana (FixedTangent.metric p b) x hx (fun y hy => hopt.2 y hy p b) q
      rw [← hd_eq c a, ← hd_eq a c]
      exact p93_space_symm (p93SpaceD b sigma) U (hD1_ana b) x hx c a
    have h4 : (4 : ℂ) * p93SpaceD c tau x = p93SpaceD c tau x := by
      calc
        (4 : ℂ) * p93SpaceD c tau x =
            (∑ a, ∑ b, FixedTangent.metricInverse a b * FixedTangent.metric a b) *
              p93SpaceD c tau x := by rw [p93_metric_trace_four]
        _ = ∑ a, ∑ b, FixedTangent.metricInverse a b *
              (p93SpaceD c tau x * FixedTangent.metric a b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = ∑ a, ∑ b, FixedTangent.metricInverse a b *
              (p93SpaceD a tau x * FixedTangent.metric c b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [hcomm a b]
        _ = p93SpaceD c tau x := p93_metric_contract c (fun a => p93SpaceD a tau x)
    linear_combination (1 / 3 : ℂ) * h4
  have htau_const : ∀ x ∈ U, tau x = tau 0 :=
    p93_const_on_ball R tau (fun x hx => (htau_ana x hx).differentiableAt) hD_tau
  let A : ℂ := sigma 0
  let B : FixedTangent.Index → ℂ := fun a => p93SpaceD a sigma 0
  let C : ℂ := tau 0 / 2
  let g : P93SpacePt → ℂ := fun x => sigma x - p93OpticalModel A B C x
  have hmod := p93_model_derivs A B C
  have hg_ana : AnalyticOnNhd ℂ g U := fun x hx =>
    (hopt.1 x hx).sub (hmod.1 x (Set.mem_univ x))
  have hDg : ∀ b, ∀ x ∈ U, p93SpaceD b g x =
      p93SpaceD b sigma x - p93SpaceD b (p93OpticalModel A B C) x := by
    intro b x hx
    show fderiv ℂ (fun y => sigma y - p93OpticalModel A B C y) x (Pi.single b 1) = _
    rw [fderiv_fun_sub (hopt.1 x hx).differentiableAt (hmod.1 x (Set.mem_univ x)).differentiableAt]
    rfl
  have hD2g : ∀ a b, ∀ x ∈ U, p93SpaceD a (p93SpaceD b g) x = 0 := by
    intro a b x hx
    have hev : p93SpaceD b g =ᶠ[nhds x]
        fun y => p93SpaceD b sigma y - p93SpaceD b (p93OpticalModel A B C) y :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) (hDg b)
    have h1 : p93SpaceD a (p93SpaceD b g) x =
        fderiv ℂ (fun y => p93SpaceD b sigma y - p93SpaceD b (p93OpticalModel A B C) y)
          x (Pi.single a 1) := by
      simp only [p93SpaceD, hev.fderiv_eq]
    rw [h1, fderiv_fun_sub (hD1_ana b x hx).differentiableAt
      (p93_space_anaD _ Set.univ hmod.1 b x (Set.mem_univ x)).differentiableAt]
    change p93SpaceD a (p93SpaceD b sigma) x - p93SpaceD a (p93SpaceD b (p93OpticalModel A B C)) x = 0
    rw [hopt.2 x hx a b, hmod.2.2 a b x]
    change tau x * FixedTangent.metric a b - 2 * (tau 0 / 2) * FixedTangent.metric a b = 0
    rw [htau_const x hx]
    ring
  have hDg_zero : ∀ x ∈ U, ∀ b, p93SpaceD b g x = 0 := by
    intro x hx b
    have hconst := p93_const_on_ball R (p93SpaceD b g)
      (fun y hy => (p93_space_anaD g U hg_ana b y hy).differentiableAt)
      (fun y hy a => hD2g a b y hy) x hx
    rw [hconst, hDg b 0 hU0, hmod.2.1 b 0]
    simp [B]
  have hg_zero : ∀ x ∈ U, g x = 0 := by
    intro x hx
    have hconst := p93_const_on_ball R g (fun y hy => (hg_ana y hy).differentiableAt) hDg_zero x hx
    rw [hconst]
    simp [g, p93OpticalModel, A]
  exact ⟨A, B, C, fun x hx => sub_eq_zero.mp (hg_zero x hx)⟩

private theorem p93_contact_jet_factor (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (hN : 2 ≤ N) (hrho : IsP93ContactJetLieHom N rho) :
    (∀ X, IsP93Sp4Lie X → rho (p93Sp4ToQuad X) = 0) ∧
    (∀ (a d : ℕ), 0 < d → 2 ≤ 2 * a + d → 2 * a + d ≤ N →
      ∀ f, IsP93HorizModule a d f → rho f = 0) ∧
    (∀ k : ℕ, 2 ≤ k → 2 * k ≤ N → rho (MvPolynomial.X 0 ^ k) = 0) ∧
    (∀ f, IsP93IsoJet N f →
      rho f = f.coeff (Finsupp.single 0 1) • rho (MvPolynomial.X 0)) := by
    have hSp4_zero : ∀ X, IsP93Sp4Lie X → rho (p93Sp4ToQuad X) = 0 := by
      have hhom : IsP93Sp4LieHom (fun X => rho (p93Sp4ToQuad X)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro X Y _ _
          dsimp only
          rw [p93_sp4ToQuad_add, hrho.1 _ _ (p93_sp4ToQuad_isIsoJet N hN X)
            (p93_sp4ToQuad_isIsoJet N hN Y)]
        · intro c X _
          dsimp only
          rw [p93_sp4ToQuad_smul, hrho.2.1 c _ (p93_sp4ToQuad_isIsoJet N hN X)]
        · intro X Y hX hY
          dsimp only
          have hjb : p93JetBracket N (p93Sp4ToQuad X) (p93Sp4ToQuad Y) =
              p93Sp4ToQuad (p93MatBracket X Y) := by
            unfold p93JetBracket
            rw [p93_sp4ToQuad_bracket X Y hX hY,
              p93_jetTrunc_of_isIsoJet N _ (p93_sp4ToQuad_isIsoJet N hN _)]
          rw [← hjb, hrho.2.2 _ _ (p93_sp4ToQuad_isIsoJet N hN X)
            (p93_sp4ToQuad_isIsoJet N hN Y)]
      exact p93_sp4_hom_eq_zero _ hhom
    have hsp := p93_sp4ToQuad_specials
    have hb := p93_sp4_basis_mem
    have hX13_jet : IsP93IsoJet N (MvPolynomial.X 1 * MvPolynomial.X 3) :=
      hsp.1 ▸ p93_sp4ToQuad_isIsoJet N hN p93H1
    have hX24_jet : IsP93IsoJet N (MvPolynomial.X 2 * MvPolynomial.X 4) :=
      hsp.2.1 ▸ p93_sp4ToQuad_isIsoJet N hN p93H2
    have hX1sq_jet : IsP93IsoJet N (MvPolynomial.X 1 ^ 2) := by
      have h := p93_isIsoJet_smul N (-2 : ℂ) (p93_sp4ToQuad_isIsoJet N hN p93Y1)
      have hc : (-2 : ℂ) * (-(1 / 2 : ℂ)) = 1 := by norm_num
      rw [hsp.2.2.1, smul_smul, hc, one_smul] at h
      exact h
    have hX2sq_jet : IsP93IsoJet N (MvPolynomial.X 2 ^ 2) := by
      have h := p93_isIsoJet_smul N (-2 : ℂ) (p93_sp4ToQuad_isIsoJet N hN p93Y2)
      have hc : (-2 : ℂ) * (-(1 / 2 : ℂ)) = 1 := by norm_num
      rw [hsp.2.2.2, smul_smul, hc, one_smul] at h
      exact h
    have hrho_X13 : rho (MvPolynomial.X 1 * MvPolynomial.X 3) = 0 := by
      rw [← hsp.1]; exact hSp4_zero p93H1 hb.1
    have hrho_X24 : rho (MvPolynomial.X 2 * MvPolynomial.X 4) = 0 := by
      rw [← hsp.2.1]; exact hSp4_zero p93H2 hb.2.1
    have hrho_X1sq : rho (MvPolynomial.X 1 ^ 2) = 0 := by
      have h0 := hSp4_zero p93Y1 hb.2.2.2.1
      rw [hsp.2.2.1, hrho.2.1 _ _ hX1sq_jet] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have hrho_X2sq : rho (MvPolynomial.X 2 ^ 2) = 0 := by
      have h0 := hSp4_zero p93Y2 hb.2.2.2.2.2.1
      rw [hsp.2.2.2, hrho.2.1 _ _ hX2sq_jet] at h0
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    have hmon_horiz_zero : ∀ e : Fin 5 →₀ ℕ,
        0 < e 1 + e 2 + e 3 + e 4 → 2 ≤ p93ContactWeight e → p93ContactWeight e ≤ N →
        rho (MvPolynomial.monomial e (1 : ℂ)) = 0 := by
      intro e hd hw1 hw2
      have he_jet : IsP93IsoJet N (MvPolynomial.monomial e (1 : ℂ)) :=
        p93_isIsoJet_monomial N e 1 hw1 hw2
      by_cases h13 : e 1 ≠ e 3
      · have hne : (e 3 : ℂ) - (e 1 : ℂ) ≠ 0 := by
          intro h0
          exact h13 (Nat.cast_injective (sub_eq_zero.mp h0)).symm
        have hjb : p93JetBracket N (MvPolynomial.X 1 * MvPolynomial.X 3)
            (MvPolynomial.monomial e 1) =
            ((e 3 : ℂ) - (e 1 : ℂ)) • MvPolynomial.monomial e 1 := by
          unfold p93JetBracket
          rw [p93_contactBracket_diag1, p93_jetTrunc_of_isIsoJet N _ (p93_isIsoJet_smul N _ he_jet)]
        have hbr0 : rho (((e 3 : ℂ) - (e 1 : ℂ)) • MvPolynomial.monomial e 1) = 0 := by
          rw [← hjb, hrho.2.2 _ _ hX13_jet he_jet, hrho_X13]
          simp [p93MatBracket]
        rw [hrho.2.1 _ _ he_jet] at hbr0
        exact (smul_eq_zero.mp hbr0).resolve_left hne
      · by_cases h24 : e 2 ≠ e 4
        · have hne : (e 4 : ℂ) - (e 2 : ℂ) ≠ 0 := by
            intro h0
            exact h24 (Nat.cast_injective (sub_eq_zero.mp h0)).symm
          have hjb : p93JetBracket N (MvPolynomial.X 2 * MvPolynomial.X 4)
              (MvPolynomial.monomial e 1) =
              ((e 4 : ℂ) - (e 2 : ℂ)) • MvPolynomial.monomial e 1 := by
            unfold p93JetBracket
            rw [p93_contactBracket_diag2,
              p93_jetTrunc_of_isIsoJet N _ (p93_isIsoJet_smul N _ he_jet)]
          have hbr0 : rho (((e 4 : ℂ) - (e 2 : ℂ)) • MvPolynomial.monomial e 1) = 0 := by
            rw [← hjb, hrho.2.2 _ _ hX24_jet he_jet, hrho_X24]
            simp [p93MatBracket]
          rw [hrho.2.1 _ _ he_jet] at hbr0
          exact (smul_eq_zero.mp hbr0).resolve_left hne
        · have he13 : e 1 = e 3 := not_not.mp h13
          have he24 : e 2 = e 4 := not_not.mp h24
          by_cases h1pos : 1 ≤ e 1
          · have hsq := p93_contactBracket_sq1 e h1pos
            let e' : Fin 5 →₀ ℕ := e - Finsupp.single 1 1 + Finsupp.single 3 1
            have he'_jet : IsP93IsoJet N (MvPolynomial.monomial e' (1 : ℂ)) :=
              p93_isIsoJet_monomial N e' 1 (hsq.1.symm ▸ hw1) (hsq.1.symm ▸ hw2)
            have hjb : p93JetBracket N (MvPolynomial.X 1 ^ 2) (MvPolynomial.monomial e' 1) =
                (2 * ((e 3 : ℂ) + 1)) • MvPolynomial.monomial e 1 := by
              unfold p93JetBracket
              rw [hsq.2, p93_jetTrunc_of_isIsoJet N _ (p93_isIsoJet_smul N _ he_jet)]
            have hbr0 : rho ((2 * ((e 3 : ℂ) + 1)) • MvPolynomial.monomial e 1) = 0 := by
              rw [← hjb, hrho.2.2 _ _ hX1sq_jet he'_jet, hrho_X1sq]
              simp [p93MatBracket]
            rw [hrho.2.1 _ _ he_jet] at hbr0
            exact (smul_eq_zero.mp hbr0).resolve_left
              (mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero _))
          · have h2pos : 1 ≤ e 2 := by omega
            have hsq := p93_contactBracket_sq2 e h2pos
            let e' : Fin 5 →₀ ℕ := e - Finsupp.single 2 1 + Finsupp.single 4 1
            have he'_jet : IsP93IsoJet N (MvPolynomial.monomial e' (1 : ℂ)) :=
              p93_isIsoJet_monomial N e' 1 (hsq.1.symm ▸ hw1) (hsq.1.symm ▸ hw2)
            have hjb : p93JetBracket N (MvPolynomial.X 2 ^ 2) (MvPolynomial.monomial e' 1) =
                (2 * ((e 4 : ℂ) + 1)) • MvPolynomial.monomial e 1 := by
              unfold p93JetBracket
              rw [hsq.2, p93_jetTrunc_of_isIsoJet N _ (p93_isIsoJet_smul N _ he_jet)]
            have hbr0 : rho ((2 * ((e 4 : ℂ) + 1)) • MvPolynomial.monomial e 1) = 0 := by
              rw [← hjb, hrho.2.2 _ _ hX2sq_jet he'_jet, hrho_X2sq]
              simp [p93MatBracket]
            rw [hrho.2.1 _ _ he_jet] at hbr0
            exact (smul_eq_zero.mp hbr0).resolve_left
              (mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero _))
    have hhoriz : ∀ (a d : ℕ), 0 < d → 2 ≤ 2 * a + d → 2 * a + d ≤ N →
        ∀ f, IsP93HorizModule a d f → rho f = 0 := by
      intro a d hd hw1 hw2 f hf
      have hdecomp : f = ∑ e ∈ f.support, f.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
        calc
          f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) := f.as_sum
          _ = _ := by
            apply Finset.sum_congr rfl
            intro e _
            simp [MvPolynomial.smul_monomial]
      rw [hdecomp, p93_rho_sum N rho hrho f.support]
      · apply Finset.sum_eq_zero
        intro e he
        have ⟨he0, hed⟩ := hf e he
        have hwt : p93ContactWeight e = 2 * a + d := by
          unfold p93ContactWeight; omega
        rw [hrho.2.1 _ _ (p93_isIsoJet_monomial N e 1 (hwt ▸ hw1) (hwt ▸ hw2)),
          hmon_horiz_zero e (hed ▸ hd) (hwt ▸ hw1) (hwt ▸ hw2), smul_zero]
      · intro e he
        have ⟨he0, hed⟩ := hf e he
        have hwt : p93ContactWeight e = 2 * a + d := by
          unfold p93ContactWeight; omega
        exact p93_isIsoJet_smul N _ (p93_isIsoJet_monomial N e 1 (hwt ▸ hw1) (hwt ▸ hw2))
    have hzk : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ N → rho (MvPolynomial.X 0 ^ k) = 0 := by
      intro k hk1 hk2
      have hX1_mod : IsP93HorizModule 0 1 (MvPolynomial.X 1) := by
        intro e he
        have hde : e = Finsupp.single 1 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        subst hde
        simp
      have hX3_mod : IsP93HorizModule 0 1 (MvPolynomial.X 3) := by
        intro e he
        have hde : e = Finsupp.single 3 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        subst hde
        simp
      have hbr := (p93_horiz_bracket_identity (MvPolynomial.X 1) (MvPolynomial.X 3)
        hX1_mod hX3_mod).2 1 (k - 1) (le_refl 1) (by omega)
      have hc1 : (p93PoissonH (MvPolynomial.X 1) (MvPolynomial.X 3)).coeff 0 = 1 := by
        simp [p93PoissonH, MvPolynomial.pderiv_X]
      rw [hc1, map_one, one_mul, show 1 + (k - 1) = k by omega, pow_one] at hbr
      let f1 : P93Poly := MvPolynomial.X 0 * MvPolynomial.X 1
      let f2 : P93Poly := MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 3
      let g2 : P93Poly := MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 * MvPolynomial.X 3
      have hf1_eq : f1 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [f1, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      have hf2_eq : f2 = MvPolynomial.monomial (Finsupp.single 0 (k - 1) + Finsupp.single 3 1) 1 := by
        dsimp only [f2]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          one_mul]
      have hg2_eq : g2 = MvPolynomial.monomial
          (Finsupp.single 0 (k - 1) + Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
        dsimp only [g2]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
      have hwt_f1 : p93ContactWeight (Finsupp.single (0 : Fin 5) 1 + Finsupp.single 1 1) = 3 := by
        simp [p93ContactWeight]
      have hwt_f2 : p93ContactWeight (Finsupp.single (0 : Fin 5) (k - 1) + Finsupp.single 3 1) =
          2 * (k - 1) + 1 := by
        simp [p93ContactWeight]
      have hwt_g2 : p93ContactWeight
          (Finsupp.single (0 : Fin 5) (k - 1) + Finsupp.single 1 1 + Finsupp.single 3 1) =
          2 * (k - 1) + 2 := by
        simp [p93ContactWeight]
      have hwt_zk : p93ContactWeight (Finsupp.single (0 : Fin 5) k) = 2 * k := by
        simp [p93ContactWeight]
      have hf1_jet : IsP93IsoJet N f1 := by
        rw [hf1_eq]
        exact p93_isIsoJet_monomial N _ 1 (by rw [hwt_f1]; omega) (by rw [hwt_f1]; omega)
      have hf2_jet : IsP93IsoJet N f2 := by
        rw [hf2_eq]
        exact p93_isIsoJet_monomial N _ 1 (by rw [hwt_f2]; omega) (by rw [hwt_f2]; omega)
      have hg2_jet : IsP93IsoJet N g2 := by
        rw [hg2_eq]
        exact p93_isIsoJet_monomial N _ 1 (by rw [hwt_g2]; omega) (by rw [hwt_g2]; omega)
      have hzk_jet : IsP93IsoJet N (MvPolynomial.X 0 ^ k) := by
        rw [MvPolynomial.X_pow_eq_monomial]
        exact p93_isIsoJet_monomial N _ 1 (by rw [hwt_zk]; omega) (by rw [hwt_zk]; omega)
      have hrf1 : rho f1 = 0 := by
        rw [hf1_eq]
        exact hmon_horiz_zero _ (by simp) (by rw [hwt_f1]; omega) (by rw [hwt_f1]; omega)
      have hrg2 : rho g2 = 0 := by
        rw [hg2_eq]
        exact hmon_horiz_zero _ (by simp) (by rw [hwt_g2]; omega) (by rw [hwt_g2]; omega)
      have hjb : p93JetBracket N f1 f2 =
          MvPolynomial.X 0 ^ k + ((((k - 1 : ℕ) : ℂ) - 1) / 2) • g2 := by
        unfold p93JetBracket
        have hbr' : p93ContactBracket f1 f2 =
            MvPolynomial.X 0 ^ k + ((((k - 1 : ℕ) : ℂ) - 1) / 2) • g2 := by
          simpa only [f1, f2, g2, Nat.cast_one] using hbr
        rw [hbr', p93_jetTrunc_of_isIsoJet N _ (p93_isIsoJet_add N hzk_jet
          (p93_isIsoJet_smul N _ hg2_jet))]
      have h0 : rho (p93JetBracket N f1 f2) = 0 := by
        rw [hrho.2.2 f1 f2 hf1_jet hf2_jet, hrf1]
        simp [p93MatBracket]
      rw [hjb, hrho.1 _ _ hzk_jet (p93_isIsoJet_smul N _ hg2_jet),
        hrho.2.1 _ _ hg2_jet, hrg2, smul_zero, add_zero] at h0
      exact h0
    refine ⟨hSp4_zero, hhoriz, hzk, ?_⟩
    intro f hf
    have hdecomp : f = ∑ e ∈ f.support, f.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
      calc
        f = ∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) := f.as_sum
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          simp [MvPolynomial.smul_monomial]
    rw [hdecomp, p93_rho_sum N rho hrho f.support]
    · have hterm : ∀ e ∈ f.support,
          rho (f.coeff e • MvPolynomial.monomial e (1 : ℂ)) =
            if e = Finsupp.single 0 1 then f.coeff e • rho (MvPolynomial.X 0) else 0 := by
        intro e he
        have ⟨hw1, hw2⟩ := hf e he
        rw [hrho.2.1 _ _ (p93_isIsoJet_monomial N e 1 hw1 hw2)]
        by_cases hsingle : e = Finsupp.single 0 1
        · subst hsingle
          simp [MvPolynomial.X]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hsingle)]
          by_cases hd : 0 < e 1 + e 2 + e 3 + e 4
          · rw [hmon_horiz_zero e hd hw1 hw2, smul_zero]
          · have hd0 : e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0 := by omega
            have he_eq : e = Finsupp.single 0 (e 0) := by
              ext k
              fin_cases k <;> simp [hd0]
            have hk1 : 2 ≤ e 0 := by
              have hwt : 2 ≤ 2 * e 0 := by
                simp only [p93ContactWeight, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2, add_zero] at hw1
                exact hw1
              have hne1 : e 0 ≠ 1 := by
                intro h1
                apply hsingle
                rw [he_eq, h1]
              omega
            have hk2 : 2 * e 0 ≤ N := by
              simp only [p93ContactWeight, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2, add_zero] at hw2
              exact hw2
            have hmon : MvPolynomial.monomial e (1 : ℂ) = MvPolynomial.X 0 ^ (e 0) := by
              conv_lhs => rw [he_eq]
              rw [MvPolynomial.X_pow_eq_monomial]
            rw [hmon, hzk (e 0) hk1 hk2, smul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : Finsupp.single (0 : Fin 5) 1 ∈ f.support
      · simp [hmem]
      · simp [hmem]
    · intro e he
      have ⟨hw1, hw2⟩ := hf e he
      exact p93_isIsoJet_smul N _ (p93_isIsoJet_monomial N e 1 hw1 hw2)
private theorem p93_chern_iff (a b : ℤ) :
    p93ChernSum a b = p93OpticalChern ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  unfold p93ChernSum p93OpticalChern
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : (2 : ℤ) * (a * b) = 0 := by
      rw [← mul_assoc]
      exact h2
    have hab : a * b = 0 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
    rcases mul_eq_zero.mp hab with rfl | rfl
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private theorem p93_fixed_vector (Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (_ : IsP93HoloCStarRep Phi)
    (hch_ex : ∃ a b : ℤ, HasP93CharWeights Phi a b ∧ p93ChernSum a b = p93OpticalChern) :
    ∃ v0 : Fin 2 → ℂ, v0 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → (Phi z).mulVec v0 = v0 := by
  obtain ⟨a, b, ⟨P, hPu, hP⟩, hch⟩ := hch_ex
  rcases (p93_chern_iff a b).mp hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨P.mulVec ![1, 0], ?_, ?_⟩
    · intro h0
      have h1 := congrArg (P⁻¹).mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact one_ne_zero (congrFun h1 0)
    · intro z hz
      rw [hP z hz, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul P hPu, mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨P.mulVec ![0, 1], ?_, ?_⟩
    · intro h0
      have h1 := congrArg (P⁻¹).mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact one_ne_zero (congrFun h1 1)
    · intro z hz
      rw [hP z hz, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul P hPu, mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext k
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem p93_model_optical (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ) (R : ℝ) :
    IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) (p93OpticalModel A B C) := by
  have hm := p93_model_derivs A B C
  refine ⟨hm.1.mono (Set.subset_univ _), ?_⟩
  intro x _ a b
  rw [hm.2.2 a b x]
  unfold p93SpaceLap
  simp_rw [hm.2.2]
  have hsum : ∑ p : FixedTangent.Index, ∑ q : FixedTangent.Index,
      FixedTangent.metricInverse p q * (2 * C * FixedTangent.metric p q) = 8 * C := by
    calc
      ∑ p, ∑ q, FixedTangent.metricInverse p q * (2 * C * FixedTangent.metric p q) =
          (2 * C) * ∑ p, ∑ q, FixedTangent.metricInverse p q * FixedTangent.metric p q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = 8 * C := by rw [p93_metric_trace_four]; ring
  rw [hsum]
  ring

private theorem p93_optical_rigidity (R : ℝ) (sigma : P93SpacePt → ℂ) (hR : 0 < R)
    (hopt : IsP93FlatOpticalSection (Metric.ball (0 : P93SpacePt) R) sigma)
    (htr : IsP93SmallTransInvariant R sigma) :
    (∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = sigma 0) ∧
    (IsP93WeightOneDilationInvariant R sigma →
      ∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = 0) := by
  obtain ⟨A, B, C, hmod⟩ := p93_integrate_flat_optical R sigma hR hopt
  obtain ⟨delta, hdelta, _, hshift⟩ := htr
  have hconst_small : ∀ t ∈ Metric.ball (0 : P93SpacePt) delta, sigma t = sigma 0 := by
    intro t ht
    have h0d : (0 : P93SpacePt) ∈ Metric.ball (0 : P93SpacePt) delta := by simpa using hdelta
    simpa only [zero_add] using hshift t ht 0 h0d
  have hA : A = sigma 0 := by
    have h0R : (0 : P93SpacePt) ∈ Metric.ball (0 : P93SpacePt) R := by simpa using hR
    simpa [p93OpticalModel] using (hmod 0 h0R).symm
  have hev_const : sigma =ᶠ[nhds (0 : P93SpacePt)] fun _ => sigma 0 :=
    Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (by simpa using hdelta)) hconst_small
  have hev_mod : sigma =ᶠ[nhds (0 : P93SpacePt)] p93OpticalModel A B C :=
    Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (by simpa using hR)) hmod
  have hm := p93_model_derivs A B C
  have hB : ∀ b, B b = 0 := by
    intro b
    have h1 : p93SpaceD b sigma 0 = 0 := by
      simp only [p93SpaceD, hev_const.fderiv_eq, fderiv_const_apply]
      rfl
    have h2 : p93SpaceD b sigma 0 = B b := by
      have hEq : p93SpaceD b sigma 0 = p93SpaceD b (p93OpticalModel A B C) 0 := by
        simp only [p93SpaceD, hev_mod.fderiv_eq]
      rw [hEq, hm.2.1 b 0]
      simp
    exact h2.symm.trans h1
  have hC : C = 0 := by
    have hev_D1 : p93SpaceD (0, 0) sigma =ᶠ[nhds (0 : P93SpacePt)] fun _ => (0 : ℂ) := by
      filter_upwards [hev_const.eventuallyEq_nhds] with y hy
      simp only [p93SpaceD, hy.fderiv_eq, fderiv_const_apply]
      rfl
    have hev_D1m : p93SpaceD (0, 0) sigma =ᶠ[nhds (0 : P93SpacePt)]
        p93SpaceD (0, 0) (p93OpticalModel A B C) := by
      filter_upwards [hev_mod.eventuallyEq_nhds] with y hy
      simp only [p93SpaceD, hy.fderiv_eq]
    have h1 : p93SpaceD (1, 1) (p93SpaceD (0, 0) sigma) 0 = 0 := by
      simp only [p93SpaceD, hev_D1.fderiv_eq, fderiv_const_apply]
      rfl
    have h2 : p93SpaceD (1, 1) (p93SpaceD (0, 0) sigma) 0 = 2 * C := by
      have hEq : p93SpaceD (1, 1) (p93SpaceD (0, 0) sigma) 0 =
          p93SpaceD (1, 1) (p93SpaceD (0, 0) (p93OpticalModel A B C)) 0 := by
        simp only [p93SpaceD, hev_D1m.fderiv_eq]
      rw [hEq, hm.2.2 (1, 1) (0, 0) 0]
      simp [FixedTangent.metric, FixedTangent.epsilonLower]
    have h2C : 2 * C = 0 := h2.symm.trans h1
    exact (mul_eq_zero.mp h2C).resolve_left (by norm_num)
  have hconst : ∀ x ∈ Metric.ball (0 : P93SpacePt) R, sigma x = sigma 0 := by
    intro x hx
    rw [hmod x hx]
    simp [p93OpticalModel, hA, hB, hC]
  refine ⟨hconst, ?_⟩
  rintro ⟨eps, heps, hdil⟩ x hx
  let s : ℝ := min (eps / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
  have hs_eps : s < eps := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let r : ℂ := 1 + (s : ℂ)
  have hr_ne0 : r ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + s := by linarith
    have hr' : r = ((1 + s : ℝ) : ℂ) := by simp [r]
    rw [hr']
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hr_ne1 : r ≠ 1 := by
    intro h1
    have hs0 : (s : ℂ) = 0 := by linear_combination h1
    exact ne_of_gt hs_pos (Complex.ofReal_eq_zero.mp hs0)
  have hr_norm : ‖r - 1‖ < eps := by
    have hsub : r - 1 = (s : ℂ) := by dsimp only [r]; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)]
    exact hs_eps
  have h0_half : (0 : P93SpacePt) ∈ Metric.ball (0 : P93SpacePt) (R / 2) := by
    simpa using half_pos hR
  have h0_R : r • (0 : P93SpacePt) ∈ Metric.ball (0 : P93SpacePt) R := by
    simpa using hR
  have hfix0 := hdil r hr_ne0 hr_norm 0 h0_half h0_R
  rw [smul_zero] at hfix0
  have hmul0 := congrArg (r * ·) hfix0
  rw [← mul_assoc, mul_inv_cancel₀ hr_ne0, one_mul] at hmul0
  have hs0 : (r - 1) * sigma 0 = 0 := by linear_combination -hmul0
  have hsig0 : sigma 0 = 0 := (mul_eq_zero.mp hs0).resolve_left (sub_ne_zero.mpr hr_ne1)
  rw [hconst x hx, hsig0]

/-! ### Section 7: Group-level `Sp_4(ℂ)` connectedness, unipotent triviality, and `ℂ^*` factorization -/

private theorem p93_one_param_trivial (psi : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (h0 : psi 0 = 1)
    (hadd : ∀ s t : ℂ, psi (s + t) = psi s * psi t)
    (hdiff : ∀ i j : Fin 2, Differentiable ℂ (fun t => psi t i j))
    (hd0 : ∀ i j : Fin 2, deriv (fun t => psi t i j) 0 = 0) :
    ∀ t : ℂ, psi t = 1 := by
  intro t
  ext i j
  have hderiv : ∀ z : ℂ, HasDerivAt (fun s => psi s i j) 0 z := by
    intro z
    have hshift : (fun w => psi (w + z) i j) = fun w => ∑ k : Fin 2, psi w i k * psi z k j := by
      funext w
      rw [hadd w z, Matrix.mul_apply]
    have hdz0 : HasDerivAt (fun w => psi (w + z) i j) 0 0 := by
      rw [hshift]
      have hsum : HasDerivAt (fun w => ∑ k : Fin 2, psi w i k * psi z k j)
          (∑ k : Fin 2, deriv (fun w => psi w i k) 0 * psi z k j) 0 :=
        HasDerivAt.fun_sum fun k _ => (hdiff i k 0).hasDerivAt.mul_const (psi z k j)
      exact hsum.congr_deriv (Finset.sum_eq_zero fun k _ => by rw [hd0 i k, zero_mul])
    let subZ : ℂ → ℂ := fun s => s - z
    have hsz : subZ z = 0 := sub_self z
    have hdz0' : HasDerivAt (fun w => psi (w + z) i j) 0 (subZ z) := hsz.symm ▸ hdz0
    have hsub : HasDerivAt subZ 1 z := (hasDerivAt_id' z).sub_const z
    have hcomp : HasDerivAt ((fun w => psi (w + z) i j) ∘ subZ) (0 * 1) z :=
      hdz0'.comp z hsub
    have heq : ((fun w => psi (w + z) i j) ∘ subZ) = fun s => psi s i j := by
      funext s
      simp [subZ]
    rw [heq] at hcomp
    exact hcomp.congr_deriv (mul_one 0)
  have hconst := is_const_of_deriv_eq_zero (fun z => (hderiv z).differentiableAt)
    (fun z => (hderiv z).deriv) t 0
  rw [hconst, h0]

private theorem p93_omega_expand (u v : Fin 4 → ℂ) :
    p93Omega u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 := by
  unfold p93Omega
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, p93J]
  ring

private theorem p93_omega_sp4 {g : Matrix (Fin 4) (Fin 4) ℂ} (hg : IsP93Sp4Group g)
    (u v : Fin 4 → ℂ) : p93Omega (g.mulVec u) (g.mulVec v) = p93Omega u v := by
  unfold p93Omega
  rw [← Matrix.vecMul_transpose g u, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

private theorem p93_transvGen_lie (u : Fin 4 → ℂ) : IsP93Sp4Lie (p93TransvGen u) := by
  let w : Fin 4 → ℂ := fun j => ∑ k : Fin 4, u k * p93J k j
  have hw_neg : ∀ i : Fin 4, ∑ a : Fin 4, p93J i a * u a = -w i := by
    intro i
    dsimp only [w]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hJa : p93J i a = -p93J a i := by
      have h := congrFun (congrFun p93_J_trans a) i
      simpa using h
    rw [hJa]
    ring
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ a : Fin 4, (p93TransvGen u).transpose i a * p93J a j = w i * w j := by
    change ∑ a : Fin 4, (u a * w i) * p93J a j = w i * ∑ a : Fin 4, u a * p93J a j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h2 : ∑ a : Fin 4, p93J i a * p93TransvGen u a j = -w i * w j := by
    change ∑ a : Fin 4, p93J i a * (u a * w j) = -w i * w j
    calc
      ∑ a : Fin 4, p93J i a * (u a * w j) = (∑ a : Fin 4, p93J i a * u a) * w j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = -w i * w j := by rw [hw_neg i]
  rw [h1, h2]
  ring

private theorem p93_transvGen_sq (u : Fin 4 → ℂ) : p93TransvGen u * p93TransvGen u = 0 := by
  let w : Fin 4 → ℂ := fun j => ∑ k : Fin 4, u k * p93J k j
  have hwu : ∑ a : Fin 4, w a * u a = 0 := by
    have hneg : ∑ a : Fin 4, w a * u a = -(∑ a : Fin 4, w a * u a) := by
      calc
        ∑ a : Fin 4, w a * u a = ∑ a : Fin 4, ∑ k : Fin 4, u k * p93J k a * u a := by
          apply Finset.sum_congr rfl
          intro a _
          dsimp only [w]
          rw [Finset.sum_mul]
        _ = ∑ k : Fin 4, ∑ a : Fin 4, u k * p93J k a * u a := Finset.sum_comm
        _ = -(∑ k : Fin 4, ∑ a : Fin 4, u a * p93J a k * u k) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          have hJ : p93J k a = -p93J a k := by
            have h := congrFun (congrFun p93_J_trans a) k
            simpa using h
          rw [hJ]
          ring
        _ = -(∑ a : Fin 4, w a * u a) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [w]
          rw [Finset.sum_mul]
    linear_combination (1 / 2 : ℂ) * hneg
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hfact : ∀ d : ℂ, ∑ a : Fin 4, (u i * w a) * (u a * d) =
      u i * (∑ a : Fin 4, w a * u a) * d := fun d => by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  change ∑ a : Fin 4, (u i * w a) * (u a * w j) = 0
  rw [hfact (w j), hwu, mul_zero, zero_mul]

private theorem p93_one_add_smul_sp4 {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsP93Sp4Lie M) (hM2 : M * M = 0) (t : ℂ) :
    IsP93Sp4Group (1 + t • M) := by
  have hMJ : M.transpose * p93J = -(p93J * M) := eq_neg_of_add_eq_zero_left hM
  unfold IsP93Sp4Group
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, add_mul, one_mul,
    smul_mul_assoc, hMJ, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
    neg_mul, Matrix.mul_assoc, hM2, mul_zero, neg_zero, smul_zero, add_zero, smul_neg,
    add_assoc, neg_add_cancel, add_zero]

private theorem p93_one_add_smul_mul {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM2 : M * M = 0) (s t : ℂ) :
    (1 + s • M) * (1 + t • M) = 1 + (s + t) • M := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hM2,
    smul_zero, add_zero, add_assoc, ← add_smul, add_comm t s]

private theorem p93_transvection_mulVec (u v : Fin 4 → ℂ) (t : ℂ) :
    (p93Transvection u t).mulVec v = v + (t * p93Omega u v) • u := by
  funext i
  unfold p93Transvection
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [mul_assoc]
  congr 1
  show ∑ j : Fin 4, (u i * ∑ k : Fin 4, u k * p93J k j) * v j = p93Omega u v * u i
  unfold p93Omega
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ j : Fin 4, (u i * ∑ k : Fin 4, u k * p93J k j) * v j =
        ∑ j : Fin 4, ∑ k : Fin 4, u i * (u k * (p93J k j * v j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k : Fin 4, ∑ j : Fin 4, u i * (u k * (p93J k j * v j)) := Finset.sum_comm
    _ = (∑ k : Fin 4, u k * ∑ j : Fin 4, p93J k j * v j) * u i := by
      have hpull : ∀ (f : Fin 4 → ℂ) (a b : ℂ),
          ∑ j : Fin 4, a * (b * f j) = (b * ∑ j : Fin 4, f j) * a := fun f a b => by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      exact hpull (fun j => p93J k j * v j) (u i) (u k)

private theorem p93_sp4_transvection_ind (P : Matrix (Fin 4) (Fin 4) ℂ → Prop)
    (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b))
    (htr : ∀ u t, P (p93Transvection u t)) :
    ∀ g, IsP93Sp4Group g → P g := by
  let e0 : Fin 4 → ℂ := Pi.single 0 1
  let e1 : Fin 4 → ℂ := Pi.single 1 1
  let e2 : Fin 4 → ℂ := Pi.single 2 1
  let e3 : Fin 4 → ℂ := Pi.single 3 1
  have htr_sp4 : ∀ u t, IsP93Sp4Group (p93Transvection u t) := fun u t =>
    p93_one_add_smul_sp4 (p93_transvGen_lie u) (p93_transvGen_sq u) t
  have hstep : ∀ (u : Fin 4 → ℂ) (t : ℂ) (h : Matrix (Fin 4) (Fin 4) ℂ),
      P (p93Transvection u t * h) → P h := by
    intro u t h hp
    have hinv : p93Transvection u (-t) * p93Transvection u t = 1 := by
      unfold p93Transvection
      rw [p93_one_add_smul_mul (p93_transvGen_sq u), neg_add_cancel, zero_smul, add_zero]
    rw [← one_mul h, ← hinv, Matrix.mul_assoc]
    exact hmul _ _ (htr u (-t)) hp
  have hMove : ∀ (a b : Fin 4 → ℂ), p93Omega b a ≠ 0 →
      (p93Transvection (b - a) (p93Omega b a)⁻¹).mulVec a = b := by
    intro a b hab
    have hom : p93Omega (b - a) a = p93Omega b a := by
      simp only [p93_omega_expand, Pi.sub_apply]
      ring
    rw [p93_transvection_mulVec, hom, inv_mul_cancel₀ hab, one_smul, add_sub_cancel]
  have hFix : ∀ (u v : Fin 4 → ℂ) (t : ℂ), p93Omega u v = 0 →
      (p93Transvection u t).mulVec v = v := by
    intro u v t h0
    rw [p93_transvection_mulVec, h0, mul_zero, zero_smul, add_zero]
  have hS4 : ∀ g, IsP93Sp4Group g → g.mulVec e0 = e0 → g.mulVec e2 = e2 →
      g.mulVec e1 = e1 → P g := by
    intro g hg he0 he2 he1
    let v : Fin 4 → ℂ := g.mulVec e3
    have hv2 : v 2 = 0 := by
      have h := p93_omega_sp4 hg e0 e3
      rw [he0] at h
      simpa [p93_omega_expand, e0, e3, v] using h
    have hv0 : v 0 = 0 := by
      have h := p93_omega_sp4 hg e2 e3
      rw [he2] at h
      have h' : -v 0 = 0 := by simpa [p93_omega_expand, e2, e3, v] using h
      exact neg_eq_zero.mp h'
    have hv3 : v 3 = 1 := by
      have h := p93_omega_sp4 hg e1 e3
      rw [he1] at h
      simpa [p93_omega_expand, e1, e3, v] using h
    apply hstep e1 (-v 1) g
    have hg1 : p93Transvection e1 (-v 1) * g = 1 := by
      have hf0 : (p93Transvection e1 (-v 1) * g).mulVec e0 = e0 := by
        rw [← Matrix.mulVec_mulVec, he0]
        exact hFix e1 e0 (-v 1) (by simp [p93_omega_expand, e1, e0])
      have hf1 : (p93Transvection e1 (-v 1) * g).mulVec e1 = e1 := by
        rw [← Matrix.mulVec_mulVec, he1]
        exact hFix e1 e1 (-v 1) (by simp [p93_omega_expand, e1])
      have hf2 : (p93Transvection e1 (-v 1) * g).mulVec e2 = e2 := by
        rw [← Matrix.mulVec_mulVec, he2]
        exact hFix e1 e2 (-v 1) (by simp [p93_omega_expand, e1, e2])
      have hf3 : (p93Transvection e1 (-v 1) * g).mulVec e3 = e3 := by
        rw [← Matrix.mulVec_mulVec]
        change (p93Transvection e1 (-v 1)).mulVec v = e3
        rw [p93_transvection_mulVec]
        have hom : p93Omega e1 v = 1 := by simp [p93_omega_expand, e1, hv3]
        rw [hom, mul_one]
        funext i
        fin_cases i <;> simp [e1, e3, hv0, hv2, hv3]
      have hcol : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 4),
          M.mulVec (Pi.single k 1) = Pi.single k 1 →
          ∀ i, M i k = (1 : Matrix (Fin 4) (Fin 4) ℂ) i k := by
        intro M k hk i
        have hi := congrFun hk i
        have hmul : M.mulVec (Pi.single k (1 : ℂ)) i = M i k := by
          unfold Matrix.mulVec dotProduct
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hmul] at hi
        rw [hi, Matrix.one_apply, Pi.single_apply]
      ext i j
      fin_cases j
      · exact hcol _ 0 hf0 i
      · exact hcol _ 1 hf1 i
      · exact hcol _ 2 hf2 i
      · exact hcol _ 3 hf3 i
    rw [hg1]
    exact h1
  have hS3 : ∀ g, IsP93Sp4Group g → g.mulVec e0 = e0 → g.mulVec e2 = e2 → P g := by
    intro g hg he0 he2
    let v : Fin 4 → ℂ := g.mulVec e1
    have hv2 : v 2 = 0 := by
      have h := p93_omega_sp4 hg e0 e1
      rw [he0] at h
      simpa [p93_omega_expand, e0, e1, v] using h
    have hv0 : v 0 = 0 := by
      have h := p93_omega_sp4 hg e2 e1
      rw [he2] at h
      have h' : -v 0 = 0 := by simpa [p93_omega_expand, e2, e1, v] using h
      exact neg_eq_zero.mp h'
    by_cases hv3 : v 3 ≠ 0
    · have hom : p93Omega e1 v ≠ 0 := by simpa [p93_omega_expand, e1] using hv3
      apply hstep (e1 - v) (p93Omega e1 v)⁻¹ g
      refine hS4 _ (p93_sp4Group_mul (htr_sp4 _ _) hg) ?_ ?_ ?_
      · rw [← Matrix.mulVec_mulVec, he0]
        exact hFix (e1 - v) e0 _ (by simp [p93_omega_expand, e1, e0, hv2])
      · rw [← Matrix.mulVec_mulVec, he2]
        exact hFix (e1 - v) e2 _ (by simp [p93_omega_expand, e1, e2, hv0])
      · rw [← Matrix.mulVec_mulVec]
        exact hMove v e1 hom
    · have hv3' : v 3 = 0 := not_not.mp hv3
      have hv1 : v 1 ≠ 0 := by
        intro hv1'
        have hvz : v = 0 := by
          funext i
          fin_cases i <;> simp [hv0, hv1', hv2, hv3']
        have h := p93_omega_sp4 hg e1 e3
        change p93Omega v (g.mulVec e3) = p93Omega e1 e3 at h
        rw [hvz] at h
        simp [p93_omega_expand, e1, e3] at h
      have hom1 : p93Omega e3 v ≠ 0 := by
        have h : p93Omega e3 v = -v 1 := by simp [p93_omega_expand, e3]
        rw [h]
        exact neg_ne_zero.mpr hv1
      have hom2 : p93Omega e1 e3 ≠ 0 := by simp [p93_omega_expand, e1, e3]
      apply hstep (e3 - v) (p93Omega e3 v)⁻¹ g
      apply hstep (e1 - e3) (p93Omega e1 e3)⁻¹ _
      have hg' : IsP93Sp4Group (p93Transvection (e1 - e3) (p93Omega e1 e3)⁻¹ *
          (p93Transvection (e3 - v) (p93Omega e3 v)⁻¹ * g)) :=
        p93_sp4Group_mul (htr_sp4 _ _) (p93_sp4Group_mul (htr_sp4 _ _) hg)
      refine hS4 _ hg' ?_ ?_ ?_
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he0,
          hFix (e3 - v) e0 _ (by simp [p93_omega_expand, e3, e0, hv2]),
          hFix (e1 - e3) e0 _ (by simp [p93_omega_expand, e1, e3, e0])]
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he2,
          hFix (e3 - v) e2 _ (by simp [p93_omega_expand, e3, e2, hv0]),
          hFix (e1 - e3) e2 _ (by simp [p93_omega_expand, e1, e3, e2])]
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change (p93Transvection (e1 - e3) (p93Omega e1 e3)⁻¹).mulVec
          ((p93Transvection (e3 - v) (p93Omega e3 v)⁻¹).mulVec v) = e1
        rw [hMove v e3 hom1, hMove e3 e1 hom2]
  have hS2 : ∀ g, IsP93Sp4Group g → g.mulVec e0 = e0 → P g := by
    intro g hg he0
    let v : Fin 4 → ℂ := g.mulVec e2
    have hv2 : v 2 = 1 := by
      have h := p93_omega_sp4 hg e0 e2
      rw [he0] at h
      simpa [p93_omega_expand, e0, e2, v] using h
    by_cases hv0 : v 0 ≠ 0
    · have hom : p93Omega e2 v ≠ 0 := by
        have h : p93Omega e2 v = -v 0 := by simp [p93_omega_expand, e2]
        rw [h]
        exact neg_ne_zero.mpr hv0
      apply hstep (e2 - v) (p93Omega e2 v)⁻¹ g
      refine hS3 _ (p93_sp4Group_mul (htr_sp4 _ _) hg) ?_ ?_
      · rw [← Matrix.mulVec_mulVec, he0]
        exact hFix (e2 - v) e0 _ (by simp [p93_omega_expand, e2, e0, hv2])
      · rw [← Matrix.mulVec_mulVec]
        exact hMove v e2 hom
    · have hv0' : v 0 = 0 := not_not.mp hv0
      let z : Fin 4 → ℂ := e0 + e2
      have hom1 : p93Omega z v ≠ 0 := by
        have h : p93Omega z v = 1 := by simp [p93_omega_expand, z, e0, e2, hv2, hv0']
        rw [h]
        exact one_ne_zero
      have hom2 : p93Omega e2 z ≠ 0 := by
        have h : p93Omega e2 z = -1 := by simp [p93_omega_expand, e2, z, e0]
        rw [h]
        norm_num
      apply hstep (z - v) (p93Omega z v)⁻¹ g
      apply hstep (e2 - z) (p93Omega e2 z)⁻¹ _
      have hg' : IsP93Sp4Group (p93Transvection (e2 - z) (p93Omega e2 z)⁻¹ *
          (p93Transvection (z - v) (p93Omega z v)⁻¹ * g)) :=
        p93_sp4Group_mul (htr_sp4 _ _) (p93_sp4Group_mul (htr_sp4 _ _) hg)
      refine hS3 _ hg' ?_ ?_
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he0,
          hFix (z - v) e0 _ (by simp [p93_omega_expand, z, e0, e2, hv2]),
          hFix (e2 - z) e0 _ (by simp [p93_omega_expand, e2, z, e0])]
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change (p93Transvection (e2 - z) (p93Omega e2 z)⁻¹).mulVec
          ((p93Transvection (z - v) (p93Omega z v)⁻¹).mulVec v) = e2
        rw [hMove v z hom1, hMove z e2 hom2]
  intro g hg
  let v : Fin 4 → ℂ := g.mulVec e0
  have hvne : v ≠ 0 := by
    intro hvz
    have h := p93_omega_sp4 hg e0 e2
    change p93Omega v (g.mulVec e2) = p93Omega e0 e2 at h
    rw [hvz] at h
    simp [p93_omega_expand, e0, e2] at h
  by_cases hv2 : v 2 ≠ 0
  · have hom : p93Omega e0 v ≠ 0 := by simpa [p93_omega_expand, e0] using hv2
    apply hstep (e0 - v) (p93Omega e0 v)⁻¹ g
    refine hS2 _ (p93_sp4Group_mul (htr_sp4 _ _) hg) ?_
    rw [← Matrix.mulVec_mulVec]
    exact hMove v e0 hom
  · have hv2' : v 2 = 0 := not_not.mp hv2
    have htwo : ∀ z : Fin 4 → ℂ, p93Omega z v ≠ 0 → p93Omega e0 z ≠ 0 → P g := by
      intro z hom1 hom2
      apply hstep (z - v) (p93Omega z v)⁻¹ g
      apply hstep (e0 - z) (p93Omega e0 z)⁻¹ _
      have hg' : IsP93Sp4Group (p93Transvection (e0 - z) (p93Omega e0 z)⁻¹ *
          (p93Transvection (z - v) (p93Omega z v)⁻¹ * g)) :=
        p93_sp4Group_mul (htr_sp4 _ _) (p93_sp4Group_mul (htr_sp4 _ _) hg)
      refine hS2 _ hg' ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (p93Transvection (e0 - z) (p93Omega e0 z)⁻¹).mulVec
        ((p93Transvection (z - v) (p93Omega z v)⁻¹).mulVec v) = e0
      rw [hMove v z hom1, hMove z e0 hom2]
    by_cases hv0 : v 0 ≠ 0
    · exact htwo e2 (by simp [p93_omega_expand, e2, hv0]) (by simp [p93_omega_expand, e0, e2])
    · have hv0' : v 0 = 0 := not_not.mp hv0
      by_cases hv1 : v 1 ≠ 0
      · exact htwo (e2 + e3)
          (by simp [p93_omega_expand, e2, e3, hv0', hv1])
          (by simp [p93_omega_expand, e0, e2, e3])
      · have hv1' : v 1 = 0 := not_not.mp hv1
        have hv3 : v 3 ≠ 0 := by
          intro hv3'
          apply hvne
          funext i
          fin_cases i <;> simp [hv0', hv1', hv2', hv3']
        exact htwo (e1 + e2)
          (by simp [p93_omega_expand, e1, e2, hv0', hv3])
          (by simp [p93_omega_expand, e0, e1, e2])

private theorem p93_sp4_group_trivial
    (PiSp rhoSp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hrho : IsP93Sp4LieHom rhoSp) (hPi : IsP93HoloSp4Rep PiSp rhoSp) :
    ∀ g, IsP93Sp4Group g → PiSp g = 1 := by
  have hall : ∀ g, IsP93Sp4Group g → IsP93Sp4Group g ∧ PiSp g = 1 := by
    refine p93_sp4_transvection_ind (fun g => IsP93Sp4Group g ∧ PiSp g = 1) ?_ ?_ ?_
    · exact ⟨by simp [IsP93Sp4Group], hPi.1⟩
    · intro a b ha hb
      exact ⟨p93_sp4Group_mul ha.1 hb.1, by rw [hPi.2.1 _ _ ha.1 hb.1, ha.2, hb.2, mul_one]⟩
    · intro u t
      have hM : IsP93Sp4Lie (p93TransvGen u) := p93_transvGen_lie u
      have hM2 : p93TransvGen u * p93TransvGen u = 0 := p93_transvGen_sq u
      refine ⟨p93_one_add_smul_sp4 hM hM2 t, ?_⟩
      have htriv := p93_one_param_trivial (fun s => PiSp (1 + s • p93TransvGen u))
        (by simp [hPi.1])
        (fun s w => by
          rw [← p93_one_add_smul_mul hM2 s w,
            hPi.2.1 _ _ (p93_one_add_smul_sp4 hM hM2 s) (p93_one_add_smul_sp4 hM hM2 w)])
        (hPi.2.2 _ hM hM2).1
        (fun i j => by
          rw [(hPi.2.2 _ hM hM2).2 i j, p93_sp4_hom_eq_zero rhoSp hrho _ hM]
          rfl)
      exact htriv t
  exact fun g hg => (hall g hg).2

private theorem p93_sp4ToQuad_lieHom (N : ℕ) (hN : 2 ≤ N)
    (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ) (hrho : IsP93ContactJetLieHom N rho) :
    IsP93Sp4LieHom (fun X => rho (p93Sp4ToQuad X)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _
    dsimp only
    rw [p93_sp4ToQuad_add, hrho.1 _ _ (p93_sp4ToQuad_isIsoJet N hN X)
      (p93_sp4ToQuad_isIsoJet N hN Y)]
  · intro c X _
    dsimp only
    rw [p93_sp4ToQuad_smul, hrho.2.1 c _ (p93_sp4ToQuad_isIsoJet N hN X)]
  · intro X Y hX hY
    dsimp only
    have hjb : p93JetBracket N (p93Sp4ToQuad X) (p93Sp4ToQuad Y) =
        p93Sp4ToQuad (p93MatBracket X Y) := by
      unfold p93JetBracket
      rw [p93_sp4ToQuad_bracket X Y hX hY,
        p93_jetTrunc_of_isIsoJet N _ (p93_sp4ToQuad_isIsoJet N hN _)]
    rw [← hjb, hrho.2.2 _ _ (p93_sp4ToQuad_isIsoJet N hN X)
      (p93_sp4ToQuad_isIsoJet N hN Y)]

private theorem p93_group_factorization (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (hN : 2 ≤ N) (hrep : IsP93ContactJetGroupRep N rho Pi) :
    (∀ g, IsP93Sp4Group g → Pi 1 g [] = 1) ∧
    (∀ L, (∀ f ∈ L, IsP93UnipJet N f) → Pi 1 1 L = 1) ∧
    ∃ Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      IsP93HoloCStarRep Phi ∧
      (∀ lam g L, lam ≠ 0 → IsP93Sp4Group g → (∀ f ∈ L, IsP93UnipJet N f) →
        Pi lam g L = Phi lam) ∧
      ∃ a b : ℤ, HasP93CharWeights Phi a b := by
  have hLie := p93_contact_jet_factor N rho hN hrep.1
  have hSp : ∀ g, IsP93Sp4Group g → Pi 1 g [] = 1 :=
    p93_sp4_group_trivial (fun g => Pi 1 g []) (fun X => rho (p93Sp4ToQuad X))
      (p93_sp4ToQuad_lieHom N hN rho hrep.1) hrep.2.2.2.2.1
  have hUnip_single : ∀ f, IsP93UnipJet N f → Pi 1 1 [f] = 1 := by
    intro f hf
    have hf_iso : IsP93IsoJet N f := fun e he => ⟨by have := (hf e he).1; omega, (hf e he).2⟩
    have hf_coeff0 : f.coeff (Finsupp.single 0 1) = 0 := by
      by_contra hne
      have hmem : Finsupp.single (0 : Fin 5) 1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have h3 : 3 ≤ p93ContactWeight (Finsupp.single (0 : Fin 5) 1) := (hf _ hmem).1
      have h2 : p93ContactWeight (Finsupp.single (0 : Fin 5) 1) = 2 := by simp [p93ContactWeight]
      omega
    have hrf : rho f = 0 := by
      rw [hLie.2.2.2 f hf_iso, hf_coeff0, zero_smul]
    have hU := hrep.2.2.2.2.2.2.2 f hf
    have htriv := p93_one_param_trivial (fun t => Pi 1 1 [t • f])
      hU.1 hU.2.1 hU.2.2.1 (fun i j => by rw [hU.2.2.2 i j, hrf]; rfl)
    simpa only [one_smul] using htriv 1
  have hUnip : ∀ L, (∀ f ∈ L, IsP93UnipJet N f) → Pi 1 1 L = 1 := by
    intro L
    induction L with
    | nil =>
      intro _
      exact hrep.2.2.2.2.2.1
    | cons f L' ih =>
      intro hL
      have hf : IsP93UnipJet N f := hL f (List.mem_cons_self)
      have hL' : ∀ g ∈ L', IsP93UnipJet N g := fun g hg => hL g (List.mem_cons_of_mem f hg)
      have hcat : f :: L' = [f] ++ L' := rfl
      rw [hcat, hrep.2.2.2.2.2.2.1 [f] L' (by simpa using hf) hL',
        hUnip_single f hf, ih hL', one_mul]
  refine ⟨hSp, hUnip, fun lam => Pi lam 1 [], hrep.2.2.1, ?_,
    p93_holo_cstar_weights (fun lam => Pi lam 1 []) hrep.2.2.1⟩
  intro lam g L hlam hg hL
  rw [hrep.2.1 lam g L hlam hg hL, hSp g hg, hUnip L hL, mul_one, mul_one]

private theorem p93_full_invariant_vec (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (hN : 2 ≤ N) (hrep : IsP93ContactJetGroupRep N rho Pi)
    (hch : ∀ a b : ℤ, HasP93CharWeights (fun lam => Pi lam 1 []) a b →
      p93ChernSum a b = p93OpticalChern) :
    ∃ v0 : Fin 2 → ℂ, v0 ≠ 0 ∧ IsP93ContactJetInvariantVec N rho Pi v0 := by
  obtain ⟨hSp, hU, _, _, _, _⟩ := p93_group_factorization N rho Pi hN hrep
  obtain ⟨a, b, hw⟩ := p93_holo_cstar_weights (fun lam => Pi lam 1 []) hrep.2.2.1
  obtain ⟨v0, hv0_ne, hv0_fix⟩ :=
    p93_fixed_vector (fun lam => Pi lam 1 []) hrep.2.2.1 ⟨a, b, hw, hch a b hw⟩
  refine ⟨v0, hv0_ne, ?_, ?_⟩
  · intro lam g L hlam hg hL
    rw [hrep.2.1 lam g L hlam hg hL, hSp g hg, hU L hL, mul_one, mul_one, hv0_fix lam hlam]
  · have hX0 : (rho (MvPolynomial.X 0)).mulVec v0 = 0 := by
      funext i
      have hconst : (fun t : ℂ => ∑ j : Fin 2, Pi (Complex.exp t) 1 [] i j * v0 j) =
          fun _ => v0 i := by
        funext t
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (hv0_fix (Complex.exp t) (Complex.exp_ne_zero t)) i
      have hdiff_exp : ∀ j : Fin 2,
          DifferentiableAt ℂ (fun t : ℂ => Pi (Complex.exp t) 1 [] i j) 0 := fun j =>
        (hrep.2.2.1.1 i j (Complex.exp 0) (Complex.exp_ne_zero 0)).differentiableAt
          (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero 0))
          |>.comp 0 Complex.differentiableAt_exp
      have hsum0 : HasDerivAt (fun t : ℂ => ∑ j : Fin 2, Pi (Complex.exp t) 1 [] i j * v0 j)
          (∑ j : Fin 2, deriv (fun t : ℂ => Pi (Complex.exp t) 1 [] i j) 0 * v0 j) 0 :=
        HasDerivAt.fun_sum fun j _ => (hdiff_exp j).hasDerivAt.mul_const (v0 j)
      have hsum : HasDerivAt (fun t : ℂ => ∑ j : Fin 2, Pi (Complex.exp t) 1 [] i j * v0 j)
          (∑ j : Fin 2, rho (MvPolynomial.X 0) i j * v0 j) 0 :=
        hsum0.congr_deriv (Finset.sum_congr rfl fun j _ => by rw [hrep.2.2.2.1 i j])
      have hzero_d : HasDerivAt (fun t : ℂ => ∑ j : Fin 2, Pi (Complex.exp t) 1 [] i j * v0 j)
          0 0 :=
        hconst.symm ▸ hasDerivAt_const (0 : ℂ) (v0 i)
      exact hsum.unique hzero_d
    intro f hf
    rw [(p93_contact_jet_factor N rho hN hrep.1).2.2.2 f hf, Matrix.smul_mulVec, hX0, smul_zero]

/-! ### Main Theorem -/

theorem S_9_3_contact_local_optical_obstruction_v1_v1 :
    T_9_3_contact_local_optical_obstruction_v1 := by
  unfold T_9_3_contact_local_optical_obstruction_v1
  refine ⟨⟨p93_sp4_hom_eq_zero, p93_sp4_group_trivial⟩, p93_sp4_transitive, ?_,
    ⟨p93_contact_jet_factor, p93_group_factorization⟩,
    ⟨p93_holo_cstar_weights, p93_chern_iff, p93_fixed_vector, p93_full_invariant_vec⟩,
    ⟨p93_integrate_flat_optical, p93_model_optical, p93_optical_rigidity⟩, ?_⟩
  · refine ⟨p93_horiz_bracket_identity, ?_⟩
    simp [p93PoissonH, MvPolynomial.pderiv_X]
  · rintro ⟨N, R, rho, Pi, ident, hN, hR, hrep, hch, hmap, hinj⟩
    obtain ⟨v0, hv0_ne, hv0_inv⟩ := p93_full_invariant_vec N rho Pi hN hrep hch
    obtain ⟨hopt, htr, hdil⟩ := hmap v0 hv0_inv
    obtain ⟨x, hxR, hxne⟩ := hinj v0 hv0_ne hv0_inv
    exact hxne ((p93_optical_rigidity R (ident v0) hR hopt htr).2 hdil x hxR)

end ProjectiveTwistorEinsteinGerms.Cards
