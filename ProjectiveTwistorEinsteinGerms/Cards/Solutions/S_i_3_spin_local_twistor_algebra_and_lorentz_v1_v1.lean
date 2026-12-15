module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition I.3 (Part A) (`S_i_3_spin_local_twistor_algebra_and_lorentz_v1_v1`)

Self-contained proof (zero `T_*` theorem hypotheses) of the rank-four local-twistor exterior-square
connection and Pfaffian isomorphism (including `ActualSpinConnection` decomposition), selected
infinity tensors and `c ≠ 0` / `c = 0` / `JetAlgebra 1` degeneration, comparison spinor dictionary
`ε_P` and primary transport, faithful `FullSpinGroup.Spin` naturality, and Lorentz slice
null-momentum / `U(1)` / `S²` / `PhysicalFrame` fibers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix TensorProduct

/-! ### Private Matrix and Block Helpers -/

private theorem i3a_block4_mul {R : Type} [CommRing R]
    (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 2) (Fin 2) R) :
    i3Block4 A1 B1 C1 D1 * i3Block4 A2 B2 C2 D2 =
      i3Block4 (A1 * A2 + B1 * C2) (A1 * B2 + B1 * D2)
               (C1 * A2 + D1 * C2) (C1 * B2 + D1 * D2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private theorem i3a_block4_transpose {R : Type}
    (A B C D : Matrix (Fin 2) (Fin 2) R) :
    (i3Block4 A B C D).transpose = i3Block4 A.transpose C.transpose B.transpose D.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem i3a_block4_one {R : Type} [CommRing R] :
    i3Block4 (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem i3a_block4_smul {R : Type} [CommRing R] (c : R)
    (A B C D : Matrix (Fin 2) (Fin 2) R) :
    c • i3Block4 A B C D = i3Block4 (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem i3a_block4_add {R : Type} [CommRing R]
    (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 2) (Fin 2) R) :
    i3Block4 A1 B1 C1 D1 + i3Block4 A2 B2 C2 D2 =
      i3Block4 (A1 + A2) (B1 + B2) (C1 + C2) (D1 + D2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem i3a_block4_sub {R : Type} [CommRing R]
    (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 2) (Fin 2) R) :
    i3Block4 A1 B1 C1 D1 - i3Block4 A2 B2 C2 D2 =
      i3Block4 (A1 - A2) (B1 - B2) (C1 - C2) (D1 - D2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem i3a_block4_diag_det {R : Type} [CommRing R]
    (A D : Matrix (Fin 2) (Fin 2) R) :
    (i3Block4 A 0 0 D).det = A.det * D.det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove, i3Block4]
  ring

private theorem i3a_sympJOver_mul_self (R : Type) [CommRing R] :
    i3SympJOver R * i3SympJOver R = -(1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]

private theorem i3a_sympJOver_det (R : Type) [CommRing R] :
    (i3SympJOver R).det = 1 := by
  simp [i3SympJOver, Matrix.det_fin_two]

private theorem i3a_sympJ_transpose : i3SympJ.transpose = -i3SympJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [i3SympJ, i3SympJOver]

/-! ### Part 1: Exterior-Square Isomorphism, Connection, and Pfaffian -/

private theorem i3a_part1_adj_metric (M : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Adjugate2 M = Matrix.adjugate M ∧
    i3MatPair M M = 2 * M.det ∧
    (i3Adjugate2 M).transpose * i3SympJ = i3SympJ * M ∧
    i3SympJ * M + M.transpose * i3SympJ = M.trace • i3SympJ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [i3Adjugate2, Matrix.adjugate_fin_two]
  · simp [i3MatPair, i3Adjugate2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3Adjugate2, i3SympJ, i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3SympJ, i3SympJOver, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private theorem i3a_matPair_solder (v w : Point) :
    i3MatPair (i3SolderMat v) (i3SolderMat w) = metricPair FixedTangent.metric v w := by
  simp only [i3MatPair, i3SolderMat, i3Adjugate2, metricPair, Matrix.mulVec, dotProduct,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    FixedTangent.metric, epsilonLower]
  norm_num

private theorem i3a_extSq_basic (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    (i3ExteriorSquareMap σ μ ρ).transpose = -i3ExteriorSquareMap σ μ ρ ∧
    i3Pfaffian4 (i3ExteriorSquareMap σ μ ρ) = σ * ρ + μ.det ∧
    2 * i3Pfaffian4 (i3ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + i3MatPair μ μ := by
  have hskew : (i3ExteriorSquareMap σ μ ρ).transpose = -i3ExteriorSquareMap σ μ ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareMap, i3ExteriorSquareMapOver, i3Block4, i3SympJOver,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hpf : i3Pfaffian4 (i3ExteriorSquareMap σ μ ρ) = σ * ρ + μ.det := by
    simp only [i3Pfaffian4, i3Pfaffian4Over, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
      i3Block4, i3SympJOver, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul, Matrix.det_fin_two,
      Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
    linear_combination (μ 1 0 * μ 0 1 - μ 1 1 * μ 0 0) * Complex.I_sq
  refine ⟨hskew, hpf, ?_⟩
  rw [hpf, (i3a_part1_adj_metric μ).2.1]
  ring

private theorem i3a_extSq_trForm (u : Fin 6 → ℂ) :
    2 * i3Pfaffian4 (i3ExteriorSquareOfTractor u) = trForm u u := by
  unfold i3ExteriorSquareOfTractor trForm
  rw [(i3a_extSq_basic (u 0) (u 5) (i3SolderMat (trMu u))).2.2, i3a_matPair_solder]
  ring

private theorem i3a_extSq_inverse (K : Matrix (Fin 4) (Fin 4) ℂ) (hK : K.transpose = -K) :
    let topRight : Matrix (Fin 2) (Fin 2) ℂ := !![K 0 2, K 0 3; K 1 2, K 1 3]
    K = i3ExteriorSquareMap (K 2 3) ((-Complex.I) • (i3SympJ * topRight)) (K 0 1) := by
  have hent : ∀ i j : Fin 4, K j i = -K i j := fun i j =>
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hK
  have hdiag : ∀ i : Fin 4, K i i = 0 := fun i => by
    have h := hent i i
    linear_combination (1 / 2 : ℂ) * h
  have h10 : K 1 0 = -K 0 1 := hent 0 1
  have h32 : K 3 2 = -K 2 3 := hent 2 3
  have h20 : K 2 0 = -K 0 2 := hent 0 2
  have h21 : K 2 1 = -K 1 2 := hent 1 2
  have h30 : K 3 0 = -K 0 3 := hent 0 3
  have h31 : K 3 1 = -K 1 3 := hent 1 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3ExteriorSquareMap, i3ExteriorSquareMapOver, i3Block4, i3SympJ, i3SympJOver,
      Matrix.mul_apply, Fin.sum_univ_two,
      hdiag, h10, h32, h20, h21, h30, h31] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem i3a_covExtDeriv_exact
    (c σ dσ ρ dρ : ℂ) (U V θ μ dμ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : SpinConnectionAlgebra.TraceFree U) (hV : SpinConnectionAlgebra.TraceFree V) :
    i3CovExtDeriv (i3FullLTConn c U V θ) (i3ExteriorSquareMap dσ dμ dρ)
        (i3ExteriorSquareMap σ μ ρ) =
      i3ExteriorSquareMap (dσ - i3MatPair θ μ)
        (dμ + U * μ + μ * V.transpose + (c * σ + ρ) • θ)
        (dρ - c * i3MatPair θ μ) := by
  have hU11 : U 1 1 = -U 0 0 := by
    have htU : U 0 0 + U 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hU
    linear_combination htU
  have hV11 : V 1 1 = -V 0 0 := by
    have htV : V 0 0 + V 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hV
    linear_combination htV
  have hΓ : i3FullLTConn c U V θ =
      i3Block4 U (Complex.I • θ) ((Complex.I * c) • i3Adjugate2 θ) (-V.transpose) := by
    unfold i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
    rw [i3a_block4_add]
    simp
  unfold i3CovExtDeriv
  rw [hΓ]
  simp only [i3ExteriorSquareMap, i3ExteriorSquareMapOver, Algebra.algebraMap_self,
    RingHom.id_apply, i3a_block4_transpose, i3a_block4_mul, i3a_block4_sub]
  congr 1
  · ext a b
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
      ring
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hU11]
      linear_combination c * (θ 0 0 * μ 1 1 - θ 0 1 * μ 1 0 - θ 1 0 * μ 0 1 + θ 1 1 * μ 0 0) * Complex.I_sq
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hU11]
      linear_combination -c * (θ 0 0 * μ 1 1 - θ 0 1 * μ 1 0 - θ 1 0 * μ 0 1 + θ 1 1 * μ 0 0) * Complex.I_sq
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
      ring
  · ext a b
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    (simp only [i3SympJOver, i3Adjugate2,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hU11];
     ring)
  · ext a b
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    (simp only [i3SympJOver, i3Adjugate2,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hU11];
     ring)
  · ext a b
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
      ring
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hV11]
      linear_combination (θ 0 0 * μ 1 1 - θ 0 1 * μ 1 0 - θ 1 0 * μ 0 1 + θ 1 1 * μ 0 0) * Complex.I_sq
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul, hV11]
      linear_combination -(θ 0 0 * μ 1 1 - θ 0 1 * μ 1 0 - θ 1 0 * μ 0 1 + θ 1 1 * μ 0 0) * Complex.I_sq
    · simp only [i3SympJOver, i3Adjugate2, i3MatPair, Matrix.trace, Matrix.diag,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
      ring

private theorem i3a_tensorSum_solder (U V : SpinConnectionAlgebra.SpinMatrix) (μ : Point) :
    i3SolderMat ((SpinConnectionAlgebra.tensorSum U V).mulVec μ) =
      U * i3SolderMat μ + i3SolderMat μ * V.transpose := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [i3SolderMat, SpinConnectionAlgebra.tensorSum, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-! ### Part 2: Selected Infinity Tensors, Rank Dichotomy, and `JetAlgebra` Preservation -/

private theorem i3a_infinityOver_laws (R : Type) [CommRing R] [Algebra ℂ R] (c : R) :
    i3ExteriorSquareMapOver (1 : R) 0 (-c) = i3InfinityCovOver R c ∧
    i3InfinityCovOver R c * i3InfinityContraOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
    i3InfinityContraOver R c * i3InfinityCovOver R c = c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
    2 * i3Pfaffian4Over (i3InfinityCovOver R c) = -2 * c ∧
    (i3InfinityCovOver R c).det = c ^ 2 ∧
    (i3InfinityContraOver R c).det = c ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareMapOver, i3InfinityCovOver, i3Block4, i3SympJOver]
  · rw [i3InfinityCovOver, i3InfinityContraOver, i3a_block4_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, i3a_sympJOver_mul_self, smul_neg, neg_neg]
    rw [← i3a_block4_one, i3a_block4_smul, smul_zero]
  · rw [i3InfinityCovOver, i3InfinityContraOver, i3a_block4_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, i3a_sympJOver_mul_self, smul_neg, neg_neg]
    rw [← i3a_block4_one, i3a_block4_smul, smul_zero]
  · simp [i3Pfaffian4Over, i3InfinityCovOver, i3Block4, i3SympJOver]
  · rw [i3InfinityCovOver, i3a_block4_diag_det, Matrix.det_smul, Fintype.card_fin,
      i3a_sympJOver_det]
    ring
  · rw [i3InfinityContraOver, i3a_block4_diag_det, Matrix.det_smul, Fintype.card_fin,
      i3a_sympJOver_det]
    ring

private theorem i3a_infinity_laws (c : ℂ) :
    i3ExteriorSquareMap 1 0 (-c) = i3InfinityCov c ∧
    i3InfinityCov c * i3InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    i3InfinityContra c * i3InfinityCov c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    2 * i3Pfaffian4 (i3InfinityCov c) = -2 * c ∧
    (i3InfinityCov c).det = c ^ 2 ∧
    (i3InfinityContra c).det = c ^ 2 :=
  i3a_infinityOver_laws ℂ c

private theorem i3a_volumeDual_blockDiag (a b : ℂ) :
    i3VolumeDual4 (i3Block4 (a • i3SympJ) 0 0 (b • i3SympJ)) =
      i3Block4 (b • i3SympJ) 0 0 (a • i3SympJ) := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    simp [i3VolumeDual4, i3LeviCivita4, i3Block4, i3SympJ, i3SympJOver, Fin.sum_univ_four] <;>
    ring

private theorem i3a_ker_cov0 :
    LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)) =
      Submodule.span ℂ {![(1 : ℂ), 0, 0, 0], ![(0 : ℂ), 1, 0, 0]} := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro hv
    have hv2 : v 3 = 0 := by
      have h := congrFun hv 2
      simpa [i3InfinityCov, i3InfinityCovOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using h
    have hv3 : v 2 = 0 := by
      have h := congrFun hv 3
      simpa [i3InfinityCov, i3InfinityCovOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using h
    have heq : v = v 0 • ![(1 : ℂ), 0, 0, 0] + v 1 • ![(0 : ℂ), 1, 0, 0] := by
      ext i; fin_cases i <;> simp [hv2, hv3]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    ext i
    fin_cases i <;>
      simp [i3InfinityCov, i3InfinityCovOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]

private theorem i3a_range_cov0 :
    LinearMap.range (Matrix.toLin' (i3InfinityCov 0)) =
      Submodule.span ℂ {![(0 : ℂ), 0, 1, 0], ![(0 : ℂ), 0, 0, 1]} := by
  ext v
  simp only [LinearMap.mem_range, Matrix.toLin'_apply]
  constructor
  · rintro ⟨w, rfl⟩
    have heq : (i3InfinityCov 0).mulVec w =
        w 3 • ![(0 : ℂ), 0, 1, 0] + (-w 2) • ![(0 : ℂ), 0, 0, 1] := by
      ext i; fin_cases i <;>
        simp [i3InfinityCov, i3InfinityCovOver, i3Block4, i3SympJOver, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    refine ⟨![0, 0, -b, a], ?_⟩
    ext i; fin_cases i <;>
      simp [i3InfinityCov, i3InfinityCovOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]

private theorem i3a_ker_contra0 :
    LinearMap.ker (Matrix.toLin' (i3InfinityContra 0)) =
      Submodule.span ℂ {![(0 : ℂ), 0, 1, 0], ![(0 : ℂ), 0, 0, 1]} := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro hv
    have hv0 : v 1 = 0 := by
      have h := congrFun hv 0
      simpa [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using h
    have hv1 : v 0 = 0 := by
      have h := congrFun hv 1
      simpa [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] using h
    have heq : v = v 2 • ![(0 : ℂ), 0, 1, 0] + v 3 • ![(0 : ℂ), 0, 0, 1] := by
      ext i; fin_cases i <;> simp [hv0, hv1]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    ext i
    fin_cases i <;>
      simp [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]

private theorem i3a_range_contra0 :
    LinearMap.range (Matrix.toLin' (i3InfinityContra 0)) =
      Submodule.span ℂ {![(1 : ℂ), 0, 0, 0], ![(0 : ℂ), 1, 0, 0]} := by
  ext v
  simp only [LinearMap.mem_range, Matrix.toLin'_apply]
  constructor
  · rintro ⟨w, rfl⟩
    have heq : (i3InfinityContra 0).mulVec w =
        w 1 • ![(1 : ℂ), 0, 0, 0] + (-w 0) • ![(0 : ℂ), 1, 0, 0] := by
      ext i; fin_cases i <;>
        simp [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    refine ⟨![-b, a, 0, 0], ?_⟩
    ext i; fin_cases i <;>
      simp [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four]

private theorem i3a_rank2_degen :
    LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.range (Matrix.toLin' (i3InfinityContra 0)) ∧
    LinearMap.range (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.ker (Matrix.toLin' (i3InfinityContra 0)) ∧
    IsCompl (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)))
      (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) ∧
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityContra 0))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityContra 0))) = 2 := by
  have hk : LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.range (Matrix.toLin' (i3InfinityContra 0)) := by
    rw [i3a_ker_cov0, i3a_range_contra0]
  have hr : LinearMap.range (Matrix.toLin' (i3InfinityCov 0)) =
      LinearMap.ker (Matrix.toLin' (i3InfinityContra 0)) := by
    rw [i3a_range_cov0, i3a_ker_contra0]
  have hcompl : IsCompl (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0)))
      (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, i3a_ker_cov0, i3a_range_cov0]
    constructor
    · rw [eq_bot_iff]
      intro v ⟨hv1, hv2⟩
      simp only [SetLike.mem_coe, Submodule.mem_span_pair] at hv1 hv2
      obtain ⟨a, b, hab⟩ := hv1
      obtain ⟨c, d, hcd⟩ := hv2
      have h0 := congrFun (hab.trans hcd.symm) 0
      have h1 := congrFun (hab.trans hcd.symm) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      subst hab
      ext i; fin_cases i <;> simp [h0, h1]
    · rw [eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨v 0 • ![(1 : ℂ), 0, 0, 0] + v 1 • ![(0 : ℂ), 1, 0, 0], ?_,
        v 2 • ![(0 : ℂ), 0, 1, 0] + v 3 • ![(0 : ℂ), 0, 0, 1], ?_, ?_⟩
      · rw [Submodule.mem_span_pair]; exact ⟨v 0, v 1, rfl⟩
      · rw [Submodule.mem_span_pair]; exact ⟨v 2, v 3, rfl⟩
      · ext i; fin_cases i <;> simp
  let eTop : ↥(LinearMap.ker (Matrix.toLin' (i3InfinityCov 0))) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v.1 0, v.1 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      invFun := fun w => ⟨![w 0, w 1, 0, 0], by
        rw [i3a_ker_cov0, Submodule.mem_span_pair]
        exact ⟨w 0, w 1, by ext i; fin_cases i <;> simp⟩⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hv : v.1 ∈ Submodule.span ℂ ({![(1 : ℂ), 0, 0, 0], ![0, 1, 0, 0]} : Set (Fin 4 → ℂ)) :=
          i3a_ker_cov0 ▸ v.2
        rw [Submodule.mem_span_pair] at hv
        obtain ⟨a, b, hab⟩ := hv
        ext i; fin_cases i <;> simp [← hab]
      right_inv := fun w => by ext i; fin_cases i <;> simp }
  let eBot : ↥(LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v => ![v.1 2, v.1 3]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      invFun := fun w => ⟨![0, 0, w 0, w 1], by
        rw [i3a_range_cov0, Submodule.mem_span_pair]
        exact ⟨w 0, w 1, by ext i; fin_cases i <;> simp⟩⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hv : v.1 ∈ Submodule.span ℂ ({![(0 : ℂ), 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → ℂ)) :=
          i3a_range_cov0 ▸ v.2
        rw [Submodule.mem_span_pair] at hv
        obtain ⟨a, b, hab⟩ := hv
        ext i; fin_cases i <;> simp [← hab]
      right_inv := fun w => by ext i; fin_cases i <;> simp }
  have hfk : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov 0))) = 2 := by
    rw [eTop.finrank_eq, Module.finrank_fin_fun]
  have hfr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov 0))) = 2 := by
    rw [eBot.finrank_eq, Module.finrank_fin_fun]
  refine ⟨hk, hr, hcompl, hfr, hfk, ?_, ?_⟩
  · rw [← hk]; exact hfk
  · rw [← hr]; exact hfr

private theorem i3a_jet1_witness (Λ : ℂ) (hΛ : Λ ≠ 0) :
    let c : Amplitude.JetAlgebra 1 := (Λ / 6 : ℂ) • Amplitude.parameter 1
    let K := i3InfinityCovOver (Amplitude.JetAlgebra 1) c
    c ≠ 0 ∧ c ^ 2 = 0 ∧ K.det = 0 ∧
    2 * i3Pfaffian4Over K = (-Λ / 3 : ℂ) • Amplitude.parameter 1 ∧
    (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 ∧
    (K.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)).det = -c ∧
    ∀ r s : Fin 3 → Fin 4, (K.submatrix r s).det ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra 1)) := by
  intro c K
  have hp_ne : Amplitude.parameter 1 ≠ 0 := by
    simpa [Amplitude.highestGenerator] using Amplitude.highestGenerator_ne_zero 0
  have hp_sq : Amplitude.parameter 1 ^ 2 = 0 := Amplitude.parameter_pow_succ 1
  have hc_ne : c ≠ 0 := by
    intro h
    have hdiv : (Λ / 6 : ℂ) ≠ 0 := div_ne_zero hΛ (by norm_num)
    have h1 := congrArg ((Λ / 6 : ℂ)⁻¹ • ·) h
    simp only [c, smul_smul, inv_mul_cancel₀ hdiv, one_smul, smul_zero] at h1
    exact hp_ne h1
  have hc_sq : c ^ 2 = 0 := by
    change ((Λ / 6 : ℂ) • Amplitude.parameter 1) ^ 2 = 0
    rw [smul_pow, hp_sq, smul_zero]
  have hlaws := i3a_infinityOver_laws (Amplitude.JetAlgebra 1) c
  have hdet0 : K.det = 0 := by rw [hlaws.2.2.2.2.1, hc_sq]
  have hpf : 2 * i3Pfaffian4Over K = (-Λ / 3 : ℂ) • Amplitude.parameter 1 := by
    rw [hlaws.2.2.2.1]
    change (-2 : Amplitude.JetAlgebra 1) * ((Λ / 6 : ℂ) • Amplitude.parameter 1) =
      (-Λ / 3 : ℂ) • Amplitude.parameter 1
    rw [show (-2 : Amplitude.JetAlgebra 1) = algebraMap ℂ (Amplitude.JetAlgebra 1) (-2 : ℂ) by
          rw [map_neg, map_ofNat],
      ← Algebra.smul_def, smul_smul]
    congr 1; ring
  have h2x2 : (K.submatrix (![2, 3] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [K, i3InfinityCovOver, i3Block4, i3SympJOver]
  have h3x3 : (K.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)).det = -c := by
    rw [Matrix.det_fin_three]
    simp [K, i3InfinityCovOver, i3Block4, i3SympJOver]
  have hrow_mem : ∀ (i : Fin 4), (i = 0 ∨ i = 1) → ∀ j : Fin 4,
      K i j ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra 1)) := by
    intro i hi j
    rcases hi with rfl | rfl <;> fin_cases j <;>
      simp [K, i3InfinityCovOver, i3Block4, i3SympJOver]
  have hall3 : ∀ r s : Fin 3 → Fin 4,
      (K.submatrix r s).det ∈ Ideal.span ({c} : Set (Amplitude.JetAlgebra 1)) := by
    intro r s
    let I := Ideal.span ({c} : Set (Amplitude.JetAlgebra 1))
    by_cases h0 : r 0 = 0 ∨ r 0 = 1
    · obtain ⟨d0, hd0⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 0) h0 (s 0))
      obtain ⟨d1, hd1⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 0) h0 (s 1))
      obtain ⟨d2, hd2⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 0) h0 (s 2))
      rw [Ideal.mem_span_singleton]
      refine ⟨d0 * K (r 1) (s 1) * K (r 2) (s 2) - d0 * K (r 1) (s 2) * K (r 2) (s 1) -
        d1 * K (r 1) (s 0) * K (r 2) (s 2) + d1 * K (r 1) (s 2) * K (r 2) (s 0) +
        d2 * K (r 1) (s 0) * K (r 2) (s 1) - d2 * K (r 1) (s 1) * K (r 2) (s 0), ?_⟩
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hd0, hd1, hd2]
      ring
    · by_cases h1 : r 1 = 0 ∨ r 1 = 1
      · obtain ⟨d0, hd0⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 1) h1 (s 0))
        obtain ⟨d1, hd1⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 1) h1 (s 1))
        obtain ⟨d2, hd2⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 1) h1 (s 2))
        rw [Ideal.mem_span_singleton]
        refine ⟨K (r 0) (s 0) * d1 * K (r 2) (s 2) - K (r 0) (s 0) * d2 * K (r 2) (s 1) -
          K (r 0) (s 1) * d0 * K (r 2) (s 2) + K (r 0) (s 1) * d2 * K (r 2) (s 0) +
          K (r 0) (s 2) * d0 * K (r 2) (s 1) - K (r 0) (s 2) * d1 * K (r 2) (s 0), ?_⟩
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hd0, hd1, hd2]
        ring
      · by_cases h2 : r 2 = 0 ∨ r 2 = 1
        · obtain ⟨d0, hd0⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 2) h2 (s 0))
          obtain ⟨d1, hd1⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 2) h2 (s 1))
          obtain ⟨d2, hd2⟩ := Ideal.mem_span_singleton.mp (hrow_mem (r 2) h2 (s 2))
          rw [Ideal.mem_span_singleton]
          refine ⟨K (r 0) (s 0) * K (r 1) (s 1) * d2 - K (r 0) (s 0) * K (r 1) (s 2) * d1 -
            K (r 0) (s 1) * K (r 1) (s 0) * d2 + K (r 0) (s 1) * K (r 1) (s 2) * d0 +
            K (r 0) (s 2) * K (r 1) (s 0) * d1 - K (r 0) (s 2) * K (r 1) (s 1) * d0, ?_⟩
          simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hd0, hd1, hd2]
          ring
        · have hdup : r 0 = r 1 ∨ r 0 = r 2 ∨ r 1 = r 2 := by
            have hr0 : r 0 = 2 ∨ r 0 = 3 := by
              generalize hx : r 0 = x at h0 ⊢; fin_cases x <;> simp_all
            have hr1 : r 1 = 2 ∨ r 1 = 3 := by
              generalize hx : r 1 = x at h1 ⊢; fin_cases x <;> simp_all
            have hr2 : r 2 = 2 ∨ r 2 = 3 := by
              generalize hx : r 2 = x at h2 ⊢; fin_cases x <;> simp_all
            rcases hr0 with h0' | h0' <;> rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;>
              simp [h0', h1', h2']
          have hzero : (K.submatrix r s).det = 0 := by
            rw [Matrix.det_fin_three]
            rcases hdup with heq | heq | heq <;> simp only [Matrix.submatrix_apply, heq] <;> ring
          rw [hzero]
          exact I.zero_mem
  exact ⟨hc_ne, hc_sq, hdet0, hpf, h2x2, h3x3, hall3⟩

/-! ### Part 3: External Spinor Dictionary and Primary Transport -/

private theorem i3a_part3_ext_dict :
    (∀ u : Fin 2 → ℂ, i3ExtLower (i3ExtRaise u) = u ∧ i3ExtRaise (i3ExtLower u) = u) ∧
    (∀ A C : Fin 2,
      (∑ B : Fin 2, i3ExtEpsLower A B * i3ExtEpsUpper C B) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) A C ∧
      (∑ B : Fin 2, i3ExtEpsLower A B * i3ExtEpsUpper B C) =
        -(1 : Matrix (Fin 2) (Fin 2) ℂ) A C) ∧
    (i3ExtEpsLower = Matrix.of FixedTangent.epsilonLower ∧
     i3ExtEpsUpper = -Matrix.of FixedTangent.epsilonUpper ∧
     i3ExtEpsUpper ≠ Matrix.of FixedTangent.epsilonUpper) ∧
    (i3ExtBasisMap.det = 1 ∧
     ∀ Λ : ℂ,
      let c := Λ / 6
      let lamP := i3ExtLambdaP Λ
      i3ExtInfinityCov lamP = i3InfinityCov c ∧
      i3ExtInfinityContra lamP = i3InfinityContra c ∧
      i3VolumeDual4 (i3ExtInfinityCov lamP) = i3ExtInfinityContra lamP ∧
      i3VolumeDual4 (i3ExtInfinityContra lamP) = i3ExtInfinityCov lamP ∧
      i3ExtInfinityCov lamP * i3ExtInfinityContra lamP = (-lamP) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (∀ lamP a b d : ℂ, lamP ≠ 0 →
      let Kcov := i3Block4 ((lamP * a) • i3SympJ) 0 0 i3SympJ
      let Kcontra := i3Block4 (b • i3SympJ) 0 0 ((lamP * d) • i3SympJ)
      i3VolumeDual4 Kcov = Kcontra →
      Kcov * Kcontra = (-lamP) • (1 : Matrix (Fin 4) (Fin 4) ℂ) →
      a = 1 ∧ b = 1 ∧ d = 1) ∧
    (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (B' B : Fin 2),
      (∑ A : Fin 2, ∑ A' : Fin 2, t A A' * i3ExtSchoutenSpinor c A A' B B') =
        c * i3Adjugate2 t B' B) ∧
    (∀ (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (ω π : Fin 2 → ℂ),
      i3ExtTransportRHS c t ω π = -(i3SpinConnBlock c t).mulVec (i3TwistorCol ω π)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor <;> (ext i; fin_cases i <;>
      simp [i3ExtLower, i3ExtRaise, i3ExtEpsLower, i3ExtEpsUpper, i3SympJ, i3SympJOver,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · intro A C
    constructor <;> (fin_cases A <;> fin_cases C <;>
      simp [i3ExtEpsLower, i3ExtEpsUpper, i3SympJ, i3SympJOver, Fin.sum_univ_two])
  · refine ⟨?_, ?_, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [i3ExtEpsLower, i3SympJ, i3SympJOver, FixedTangent.epsilonLower]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [i3ExtEpsUpper, i3SympJ, i3SympJOver, FixedTangent.epsilonUpper, FixedTangent.epsilonLower]
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      norm_num [i3ExtEpsUpper, i3SympJ, i3SympJOver, FixedTangent.epsilonUpper,
        FixedTangent.epsilonLower] at h01
  · refine ⟨by simp [i3ExtBasisMap], ?_⟩
    intro Λ
    have hlam : i3ExtLambdaP Λ = -(Λ / 6) := by unfold i3ExtLambdaP; ring
    have hcov : i3ExtInfinityCov (i3ExtLambdaP Λ) = i3InfinityCov (Λ / 6) := by
      simp [i3ExtInfinityCov, i3InfinityCov, i3InfinityCovOver, i3ExtEpsLower, i3ExtEpsUpper,
        i3SympJ, hlam]
    have hcon : i3ExtInfinityContra (i3ExtLambdaP Λ) = i3InfinityContra (Λ / 6) := by
      simp [i3ExtInfinityContra, i3InfinityContra, i3InfinityContraOver, i3ExtEpsLower,
        i3ExtEpsUpper, i3SympJ, hlam]
    have hdual1 : i3VolumeDual4 (i3ExtInfinityCov (i3ExtLambdaP Λ)) =
        i3ExtInfinityContra (i3ExtLambdaP Λ) := by
      rw [hcov, hcon]
      simpa [i3InfinityCov, i3InfinityCovOver, i3InfinityContra, i3InfinityContraOver, i3SympJ] using
        i3a_volumeDual_blockDiag (-(Λ / 6)) 1
    have hdual2 : i3VolumeDual4 (i3ExtInfinityContra (i3ExtLambdaP Λ)) =
        i3ExtInfinityCov (i3ExtLambdaP Λ) := by
      rw [hcov, hcon]
      simpa [i3InfinityCov, i3InfinityCovOver, i3InfinityContra, i3InfinityContraOver, i3SympJ] using
        i3a_volumeDual_blockDiag 1 (-(Λ / 6))
    have hprod : i3ExtInfinityCov (i3ExtLambdaP Λ) * i3ExtInfinityContra (i3ExtLambdaP Λ) =
        (-i3ExtLambdaP Λ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [hcov, hcon, (i3a_infinity_laws (Λ / 6)).2.1, hlam, neg_neg]
    exact ⟨hcov, hcon, hdual1, hdual2, hprod⟩
  · intro lamP a b d hlam Kcov Kcontra hdual hprod
    have hKcov : Kcov = i3Block4 ((lamP * a) • i3SympJ) 0 0 ((1 : ℂ) • i3SympJ) := by
      simp [Kcov]
    have hdual' : i3Block4 ((1 : ℂ) • i3SympJ) 0 0 ((lamP * a) • i3SympJ) =
        i3Block4 (b • i3SympJ) 0 0 ((lamP * d) • i3SympJ) :=
      (i3a_volumeDual_blockDiag (lamP * a) 1).symm.trans (hKcov ▸ hdual)
    have hb : b = 1 := by
      have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) hdual'
      simpa [i3Block4, i3SympJ, i3SympJOver] using h01.symm
    have hda : lamP * a = lamP * d := by
      have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 3) hdual'
      simpa [i3Block4, i3SympJ, i3SympJOver] using h23
    have hprod' : i3Block4 ((lamP * a) • i3SympJ) 0 0 i3SympJ *
        i3Block4 (b • i3SympJ) 0 0 ((lamP * d) • i3SympJ) =
          (-lamP) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := hprod
    rw [i3a_block4_mul] at hprod'
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) hprod'
    simp only [mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul, i3SympJ,
      i3a_sympJOver_mul_self, smul_neg, Matrix.neg_apply, i3Block4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val', Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul] at h00
    have ha : a = 1 := by
      apply mul_left_cancel₀ hlam
      rw [hb] at h00
      linear_combination -h00
    have hd : d = 1 := by
      apply mul_left_cancel₀ hlam
      rw [← hda, ha]
    exact ⟨ha, hb, hd⟩
  · intro c t B' B
    fin_cases B' <;> fin_cases B <;>
      simp [i3ExtSchoutenSpinor, i3ExtEpsLower, i3SympJ, i3SympJOver, i3Adjugate2,
        Fin.sum_univ_two] <;> ring
  · intro c t ω π
    ext i
    fin_cases i <;>
      simp [i3ExtTransportRHS, i3ExtSchoutenSpinor, i3ExtEpsLower, i3SympJ, i3SympJOver,
        i3SpinConnBlock, i3SpinConnBlockOver, i3Adjugate2, i3Block4, i3TwistorCol,
        Fin.sum_univ_two] <;> ring

/-! ### Part 4: Full-Spin Naturality on Rank-Four Local Twistors -/

private theorem i3a_sl2_inv_adj (A : FullSpinGroup.Factor) :
    (A⁻¹ : FullSpinGroup.Factor).val = i3Adjugate2 A.val := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  exact (i3a_part1_adj_metric A.val).1.symm

private theorem i3a_part4_fullSpin :
    i3FullSpinMatrix 1 = 1 ∧
    (∀ g h : FullSpinGroup.Spin,
      i3FullSpinMatrix (g * h) = i3FullSpinMatrix g * i3FullSpinMatrix h) ∧
    (∀ g : FullSpinGroup.Spin,
      i3FullSpinMatrix g * i3FullSpinMatrix g⁻¹ = 1 ∧
      i3FullSpinMatrix g⁻¹ * i3FullSpinMatrix g = 1 ∧
      (i3FullSpinMatrix g).det = 1) ∧
    Function.Injective i3FullSpinMatrix ∧
    (∀ (g : FullSpinGroup.Spin) (v : Point),
      i3SolderMat (FullSpinGroup.vectorAction g v) = g.1.val * i3SolderMat v * g.2.val.transpose) ∧
    (∀ (g : FullSpinGroup.Spin) (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
      i3FullSpinMatrix g * i3SpinConnBlock c θ * i3FullSpinMatrix g⁻¹ =
        i3SpinConnBlock c (g.1.val * θ * g.2.val.transpose)) ∧
    (∀ (g : FullSpinGroup.Spin) (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix g⁻¹ =
        i3ExteriorSquareMap σ (g.1.val * μ * g.2.val.transpose) ρ) ∧
    (∀ (g : FullSpinGroup.Spin) (c : ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov c * i3FullSpinMatrix g⁻¹ = i3InfinityCov c ∧
      i3FullSpinMatrix g * i3InfinityContra c * (i3FullSpinMatrix g).transpose = i3InfinityContra c) ∧
    i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    i3FullSpinMatrix FullSpinGroup.central ≠ 1 ∧
    (∀ v : Point, FullSpinGroup.vectorAction FullSpinGroup.central v = v) ∧
    (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix FullSpinGroup.central⁻¹).transpose *
        i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix FullSpinGroup.central⁻¹ =
          i3ExteriorSquareMap σ μ ρ) := by
  have hone : i3FullSpinMatrix 1 = 1 := by
    simp [i3FullSpinMatrix, i3a_block4_one]
  have hmul : ∀ g h : FullSpinGroup.Spin,
      i3FullSpinMatrix (g * h) = i3FullSpinMatrix g * i3FullSpinMatrix h := by
    intro g h
    simp only [i3FullSpinMatrix, Prod.fst_mul, Prod.snd_mul, mul_inv_rev,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, i3a_block4_mul,
      mul_zero, zero_mul, add_zero, zero_add]
  have hinv_det : ∀ g : FullSpinGroup.Spin,
      i3FullSpinMatrix g * i3FullSpinMatrix g⁻¹ = 1 ∧
      i3FullSpinMatrix g⁻¹ * i3FullSpinMatrix g = 1 ∧
      (i3FullSpinMatrix g).det = 1 := by
    intro g
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmul, mul_inv_cancel, hone]
    · rw [← hmul, inv_mul_cancel, hone]
    · rw [i3FullSpinMatrix, i3a_block4_diag_det, Matrix.det_transpose, g.1.det_coe, g.2⁻¹.det_coe,
        one_mul]
  have hinj : Function.Injective i3FullSpinMatrix := by
    intro g h hgh
    apply Prod.ext
    · apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 0 0) hgh
      · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 0 1) hgh
      · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 1 0) hgh
      · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 1 1) hgh
    · have h2inv : g.2⁻¹ = h.2⁻¹ := by
        apply Matrix.SpecialLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j
        · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 2 2) hgh
        · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 3 2) hgh
        · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 2 3) hgh
        · simpa [i3FullSpinMatrix, i3Block4] using congrArg (fun M => M 3 3) hgh
      exact inv_injective h2inv
  have hsolder : ∀ (g : FullSpinGroup.Spin) (v : Point),
      i3SolderMat (FullSpinGroup.vectorAction g v) = g.1.val * i3SolderMat v * g.2.val.transpose := by
    intro g v
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [i3SolderMat, FullSpinGroup.vectorAction_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  have hconn : ∀ (g : FullSpinGroup.Spin) (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
      i3FullSpinMatrix g * i3SpinConnBlock c θ * i3FullSpinMatrix g⁻¹ =
        i3SpinConnBlock c (g.1.val * θ * g.2.val.transpose) := by
    intro g c θ
    have hAinv := i3a_sl2_inv_adj g.1
    have hBinv := i3a_sl2_inv_adj g.2
    simp only [i3FullSpinMatrix, Prod.fst_inv, Prod.snd_inv, inv_inv, hAinv, hBinv,
      i3SpinConnBlock, i3SpinConnBlockOver, Algebra.algebraMap_self, RingHom.id_apply]
    rw [i3a_block4_mul, i3a_block4_mul]
    congr 1
    · simp
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, smul_eq_mul]
    · ext a b
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      (simp only [i3Adjugate2, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul];
       ring)
    · simp
  have hext : ∀ (g : FullSpinGroup.Spin) (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix g⁻¹ =
        i3ExteriorSquareMap σ (g.1.val * μ * g.2.val.transpose) ρ := by
    intro g σ ρ μ
    have hAinv := i3a_sl2_inv_adj g.1
    have hdA := FullSpinGroup.determinant_one g.1
    have hdB := FullSpinGroup.determinant_one g.2
    simp only [i3FullSpinMatrix, Prod.fst_inv, Prod.snd_inv, inv_inv, hAinv, i3a_block4_transpose,
      Matrix.transpose_zero, Matrix.transpose_transpose,
      i3ExteriorSquareMap, i3ExteriorSquareMapOver, Algebra.algebraMap_self, RingHom.id_apply]
    rw [i3a_block4_mul, i3a_block4_mul]
    congr 1
    · ext a b
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        ring
      · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        linear_combination ρ * hdA
      · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        linear_combination -ρ * hdA
      · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        ring
    · ext a b
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      (simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
          add_zero, zero_add, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul];
       ring)
    · ext a b
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      (simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
          add_zero, zero_add, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul];
       ring)
    · ext a b
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        ring
      · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        linear_combination σ * hdB
      · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        linear_combination -σ * hdB
      · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add,
          Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
        ring
  have hinf : ∀ (g : FullSpinGroup.Spin) (c : ℂ),
      (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov c * i3FullSpinMatrix g⁻¹ = i3InfinityCov c ∧
      i3FullSpinMatrix g * i3InfinityContra c * (i3FullSpinMatrix g).transpose = i3InfinityContra c := by
    intro g c
    constructor
    · rw [← (i3a_infinity_laws c).1]
      simpa using hext g 1 (-c) 0
    · have hBinv := i3a_sl2_inv_adj g.2
      have hdA := FullSpinGroup.determinant_one g.1
      have hdB := FullSpinGroup.determinant_one g.2
      simp only [i3FullSpinMatrix, hBinv, i3a_block4_transpose, Matrix.transpose_zero,
        Matrix.transpose_transpose, i3InfinityContra, i3InfinityContraOver]
      rw [i3a_block4_mul, i3a_block4_mul]
      congr 1
      · ext a b
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, add_zero,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two]
          ring
        · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, add_zero,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two]
          linear_combination hdA
        · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, add_zero,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two]
          linear_combination -hdA
        · simp only [i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, add_zero,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two]
          ring
      · simp
      · simp
      · ext a b
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, zero_add,
            Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
          ring
        · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, zero_add,
            Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
          linear_combination -c * hdB
        · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, zero_add,
            Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
          linear_combination c * hdB
        · simp only [i3Adjugate2, i3SympJOver, Matrix.zero_mul, Matrix.mul_zero, zero_add,
            Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, smul_eq_mul]
          ring
  have hcent : i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hmi_inv : FullSpinGroup.minusIdentity⁻¹ = FullSpinGroup.minusIdentity := by
      apply inv_eq_of_mul_eq_one_left
      apply Subtype.ext
      change ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1)) = 1
      simp
    unfold i3FullSpinMatrix FullSpinGroup.central
    rw [hmi_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [FullSpinGroup.minusIdentity, i3Block4]
  have hcent_ne : i3FullSpinMatrix FullSpinGroup.central ≠ 1 := by
    intro h
    rw [hcent] at h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
    norm_num at h00
  have hcent_vec : ∀ v : Point, FullSpinGroup.vectorAction FullSpinGroup.central v = v := by
    intro v
    rw [FullSpinGroup.vectorAction_central]
    rfl
  have hcent_ext : ∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      (i3FullSpinMatrix FullSpinGroup.central⁻¹).transpose *
        i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix FullSpinGroup.central⁻¹ =
          i3ExteriorSquareMap σ μ ρ := by
    intro σ ρ μ
    rw [hext]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FullSpinGroup.central, FullSpinGroup.minusIdentity, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hone, hmul, hinv_det, hinj, hsolder, hconn, hext, hinf, hcent, hcent_ne,
    hcent_vec, hcent_ext⟩

/-! ### Part 5: Lorentz Slice Primed Spinor Momentum and Celestial Sphere `S²` -/

private theorem i3a_lorentz_forward (π : Fin 2 → ℂ) :
    (i3LorentzNullMom π).conjTranspose = i3LorentzNullMom π ∧
    (i3LorentzNullMom π).det = 0 ∧
    (0 < i3LorentzTrace (i3LorentzNullMom π) ↔ π ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    simp [i3LorentzNullMom, mul_comm]
  · simp [i3LorentzNullMom, Matrix.det_fin_two]
    ring
  · have htr : i3LorentzTrace (i3LorentzNullMom π) =
        Complex.normSq (π 0) + Complex.normSq (π 1) := by
      simp [i3LorentzTrace, i3LorentzNullMom, Complex.normSq_apply]
    rw [htr]
    constructor
    · intro hpos hzero
      subst hzero
      simp at hpos
    · intro hne
      have h0 : 0 ≤ Complex.normSq (π 0) := Complex.normSq_nonneg _
      have h1 : 0 ≤ Complex.normSq (π 1) := Complex.normSq_nonneg _
      by_contra hle
      push Not at hle
      have hz0 : π 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have hz1 : π 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      apply hne
      ext i; fin_cases i <;> assumption

private theorem i3a_posNull_entries (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : i3IsPosNullMom P) :
    (P 0 0).im = 0 ∧ (P 1 1).im = 0 ∧ P 1 0 = star (P 0 1) ∧
    (P 0 0).re * (P 1 1).re = (P 0 1).re ^ 2 + (P 0 1).im ^ 2 ∧
    0 ≤ (P 0 0).re ∧ 0 ≤ (P 1 1).re ∧ 0 < (P 0 0).re + (P 1 1).re := by
  rcases hP with ⟨hH, hdet, htr⟩
  have h00 : star (P 0 0) = P 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hH
  have h11 : star (P 1 1) = P 1 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hH
  have h10 : star (P 0 1) = P 1 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hH
  have him0 : (P 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp at this
    linarith
  have him1 : (P 1 1).im = 0 := by
    have := congrArg Complex.im h11
    simp at this
    linarith
  have hdet_re : (P 0 0).re * (P 1 1).re = (P 0 1).re ^ 2 + (P 0 1).im ^ 2 := by
    rw [Matrix.det_fin_two, ← h10] at hdet
    have hre := congrArg Complex.re hdet
    simp [him0, him1] at hre
    nlinarith
  have hsum : 0 < (P 0 0).re + (P 1 1).re := by
    simpa [i3LorentzTrace] using htr
  have hprod : 0 ≤ (P 0 0).re * (P 1 1).re := by nlinarith
  have hge0 : 0 ≤ (P 0 0).re := by nlinarith
  have hge1 : 0 ≤ (P 1 1).re := by nlinarith
  exact ⟨him0, him1, h10.symm, hdet_re, hge0, hge1, hsum⟩

private theorem i3a_lorentz_iff_exists (P : Matrix (Fin 2) (Fin 2) ℂ) :
    i3IsPosNullMom P ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P := by
  constructor
  · intro hP
    obtain ⟨him0, him1, h10, hdet_re, hge0, hge1, hsum⟩ := i3a_posNull_entries P hP
    by_cases hp0 : 0 < (P 0 0).re
    · let r0 : ℝ := Real.sqrt (P 0 0).re
      have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hp0
      have hr0_sq : r0 ^ 2 = (P 0 0).re := Real.sq_sqrt hge0
      have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0_pos.ne'
      let π : Fin 2 → ℂ := ![(r0 : ℂ), P 0 1 / (r0 : ℂ)]
      refine ⟨π, ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        exact hr0_ne (by simpa [π] using this)
      · ext a b
        match a, b with
        | 0, 0 =>
          apply Complex.ext <;> simp [π, i3LorentzNullMom, him0]
          linarith [hr0_sq]
        | 0, 1 =>
          simp [π, i3LorentzNullMom, mul_div_cancel₀ _ hr0_ne]
        | 1, 0 =>
          simp [π, i3LorentzNullMom, h10, div_mul_cancel₀ _ hr0_ne]
        | 1, 1 =>
          have hnum : (starRingEnd ℂ) (P 0 1) * P 0 1 =
              (((P 0 1).re ^ 2 + (P 0 1).im ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_apply]
            push_cast; ring
          have h11_eq : (starRingEnd ℂ) (P 0 1 / (r0 : ℂ)) * (P 0 1 / (r0 : ℂ)) =
              ((P 1 1).re : ℂ) := by
            rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul, ← sq,
              hr0_sq, hnum, ← hdet_re, Complex.ofReal_mul,
              mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp0.ne')]
          have hP11 : P 1 1 = ((P 1 1).re : ℂ) := by
            apply Complex.ext <;> simp [him1]
          rw [hP11]
          simpa [π, i3LorentzNullMom] using h11_eq
    · have hp1 : 0 < (P 1 1).re := by linarith
      let r1 : ℝ := Real.sqrt (P 1 1).re
      have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr hp1
      have hr1_sq : r1 ^ 2 = (P 1 1).re := Real.sq_sqrt hge1
      have hr1_ne : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1_pos.ne'
      let π : Fin 2 → ℂ := ![P 1 0 / (r1 : ℂ), (r1 : ℂ)]
      refine ⟨π, ?_, ?_⟩
      · intro h0
        have := congrFun h0 1
        exact hr1_ne (by simpa [π] using this)
      · ext a b
        match a, b with
        | 0, 0 =>
          have hnum : (starRingEnd ℂ) (P 1 0) * P 1 0 =
              (((P 0 1).re ^ 2 + (P 0 1).im ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, h10, Complex.star_def, Complex.normSq_conj,
              Complex.normSq_apply]
            push_cast; ring
          have h00_eq : (starRingEnd ℂ) (P 1 0 / (r1 : ℂ)) * (P 1 0 / (r1 : ℂ)) =
              ((P 0 0).re : ℂ) := by
            rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul, ← sq,
              hr1_sq, hnum, ← hdet_re, Complex.ofReal_mul,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp1.ne')]
          have hP00 : P 0 0 = ((P 0 0).re : ℂ) := by
            apply Complex.ext <;> simp [him0]
          rw [hP00]
          simpa [π, i3LorentzNullMom] using h00_eq
        | 0, 1 =>
          simp [π, i3LorentzNullMom, h10, div_mul_cancel₀ _ hr1_ne]
        | 1, 0 =>
          simp [π, i3LorentzNullMom, mul_div_cancel₀ _ hr1_ne]
        | 1, 1 =>
          apply Complex.ext <;> simp [π, i3LorentzNullMom, him1]
          linarith [hr1_sq]
  · rintro ⟨π, hne, rfl⟩
    obtain ⟨hH, hdet, htr⟩ := i3a_lorentz_forward π
    exact ⟨hH, hdet, htr.mpr hne⟩

private theorem i3a_lorentz_phase_unique (π π' : Fin 2 → ℂ) (hπ : π ≠ 0) :
    i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π := by
  constructor
  · intro heq
    have hexj : ∃ j : Fin 2, π j ≠ 0 := by
      by_contra h
      push Not at h
      exact hπ (funext h)
    obtain ⟨j, hj⟩ := hexj
    let ζ : ℂ := π' j / π j
    have hjj : star (π' j) * π' j = star (π j) * π j :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j j) heq
    have hns : Complex.normSq (π' j) = Complex.normSq (π j) := by
      have := congrArg Complex.re hjj
      simpa [Complex.normSq_apply] using this
    have hnorm : ‖ζ‖ = 1 := by
      have hn : ‖π' j‖ = ‖π j‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (π' j)), ← Real.sqrt_sq (norm_nonneg (π j)),
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns]
      simp [ζ, hn, norm_ne_zero_iff.mpr hj]
    have hζstar : star ζ * ζ = 1 := by
      have h1 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
      apply Complex.ext <;> simp [Complex.normSq_apply] at h1 ⊢ <;> linarith
    refine ⟨ζ, hnorm, ?_⟩
    ext k
    have hjk : star (π' j) * π' k = star (π j) * π k :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j k) heq
    have hpj' : π' j = ζ * π j := (div_mul_cancel₀ _ hj).symm
    have hsj_ne : star (π j) ≠ 0 := by
      intro h; apply hj; simpa using congrArg star h
    rw [hpj', star_mul', mul_assoc] at hjk
    have hstep := congrArg (fun z => ζ * z) hjk
    have hcancel : ζ * (star ζ * (star (π j) * π' k)) = star (π j) * π' k := by
      calc ζ * (star ζ * (star (π j) * π' k))
          = (star ζ * ζ) * (star (π j) * π' k) := by ring
        _ = star (π j) * π' k := by rw [hζstar, one_mul]
    rw [hcancel] at hstep
    have hmul_eq : star (π j) * π' k = star (π j) * (ζ * π k) := by
      calc star (π j) * π' k = ζ * (star (π j) * π k) := hstep
        _ = star (π j) * (ζ * π k) := by ring
    exact mul_left_cancel₀ hsj_ne hmul_eq
  · rintro ⟨ζ, hnorm, rfl⟩
    have hζstar : star ζ * ζ = 1 := by
      have h1 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
      apply Complex.ext <;> simp [Complex.normSq_apply] at h1 ⊢ <;> linarith
    ext a b
    simp only [i3LorentzNullMom, Pi.smul_apply, smul_eq_mul, star_mul']
    calc star ζ * star (π a) * (ζ * π b)
        = (star ζ * ζ) * (star (π a) * π b) := by ring
      _ = star (π a) * π b := by rw [hζstar, one_mul]

private theorem i3a_celestial_props :
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P →
      i3IsUnitSphere3 (i3CelestialVec P) ∧
      P = ((i3LorentzTrace P : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P)) ∧
    (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n →
      i3IsPosNullMom (i3MomOfCelestial n) ∧
      i3LorentzTrace (i3MomOfCelestial n) = 1 ∧
      i3CelestialVec (i3MomOfCelestial n) = n) := by
  constructor
  · intro P hP
    obtain ⟨him0, him1, h10, hdet_re, _, _, hsum⟩ := i3a_posNull_entries P hP
    have hh : i3LorentzTrace P = (P 0 0).re + (P 1 1).re := by simp [i3LorentzTrace]
    have hh_ne : i3LorentzTrace P ≠ 0 := (hh.symm ▸ hsum).ne'
    have hsph : i3IsUnitSphere3 (i3CelestialVec P) := by
      change (2 * (P 0 1).re / i3LorentzTrace P) ^ 2 +
        (2 * (P 0 1).im / i3LorentzTrace P) ^ 2 +
        (((P 0 0).re - (P 1 1).re) / i3LorentzTrace P) ^ 2 = 1
      field_simp [hh_ne]
      rw [hh]
      nlinarith
    have hrec : P = ((i3LorentzTrace P : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P) := by
      ext a b
      match a, b with
      | 0, 0 =>
        apply Complex.ext
        · simp [i3MomOfCelestial, i3CelestialVec]
          field_simp [hh_ne]
          rw [hh]; ring
        · simp [i3MomOfCelestial, him0]
      | 0, 1 =>
        apply Complex.ext
        · simp [i3MomOfCelestial, i3CelestialVec]
          field_simp [hh_ne]
        · simp [i3MomOfCelestial, i3CelestialVec]
          field_simp [hh_ne]
      | 1, 0 =>
        apply Complex.ext
        · simp [i3MomOfCelestial, i3CelestialVec, h10]
          field_simp [hh_ne]
        · simp [i3MomOfCelestial, i3CelestialVec, h10]
          field_simp [hh_ne]
      | 1, 1 =>
        apply Complex.ext
        · simp [i3MomOfCelestial, i3CelestialVec]
          field_simp [hh_ne]
          rw [hh]; ring
        · simp [i3MomOfCelestial, him1]
    exact ⟨hsph, hrec⟩
  · intro n hn
    have hH : (i3MomOfCelestial n).conjTranspose = i3MomOfCelestial n := by
      ext a b
      match a, b with
      | 0, 0 => apply Complex.ext <;> simp [i3MomOfCelestial]
      | 0, 1 => apply Complex.ext <;> simp [i3MomOfCelestial]
      | 1, 0 => apply Complex.ext <;> simp [i3MomOfCelestial]
      | 1, 1 => apply Complex.ext <;> simp [i3MomOfCelestial]
    have hdet : (i3MomOfCelestial n).det = 0 := by
      rw [Matrix.det_fin_two]
      have hnC : ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) = 1 := by
        exact_mod_cast hn
      simp only [i3MomOfCelestial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      linear_combination -(1 / 4 : ℂ) * hnC + (1 / 4 : ℂ) * (n 1 : ℂ) ^ 2 * Complex.I_sq
    have htr : i3LorentzTrace (i3MomOfCelestial n) = 1 := by
      simp [i3LorentzTrace, i3MomOfCelestial]
      ring
    have hcel : i3CelestialVec (i3MomOfCelestial n) = n := by
      ext i
      match i with
      | 0 =>
        change 2 * (i3MomOfCelestial n 0 1).re / i3LorentzTrace (i3MomOfCelestial n) = n 0
        rw [htr]; simp [i3MomOfCelestial]; ring
      | 1 =>
        change 2 * (i3MomOfCelestial n 0 1).im / i3LorentzTrace (i3MomOfCelestial n) = n 1
        rw [htr]; simp [i3MomOfCelestial]; ring
      | 2 =>
        change ((i3MomOfCelestial n 0 0).re - (i3MomOfCelestial n 1 1).re) /
          i3LorentzTrace (i3MomOfCelestial n) = n 2
        rw [htr]; simp [i3MomOfCelestial]; ring
    exact ⟨⟨hH, hdet, by linarith⟩, htr, hcel⟩

private theorem i3a_part5_lorentz :
    (∀ π : Fin 2 → ℂ,
      (i3LorentzNullMom π).conjTranspose = i3LorentzNullMom π ∧
      (i3LorentzNullMom π).det = 0 ∧
      (0 < i3LorentzTrace (i3LorentzNullMom π) ↔ π ≠ 0)) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      i3IsPosNullMom P ↔ ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ i3LorentzNullMom π = P) ∧
    (∀ π π' : Fin 2 → ℂ, π ≠ 0 →
      (i3LorentzNullMom π' = i3LorentzNullMom π ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ π' = ζ • π)) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P →
      i3IsUnitSphere3 (i3CelestialVec P) ∧
      P = ((i3LorentzTrace P : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P)) ∧
    (∀ n : Fin 3 → ℝ, i3IsUnitSphere3 n →
      i3IsPosNullMom (i3MomOfCelestial n) ∧
      i3LorentzTrace (i3MomOfCelestial n) = 1 ∧
      i3CelestialVec (i3MomOfCelestial n) = n) ∧
    (∀ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P₁ → i3IsPosNullMom P₂ →
      (i3CelestialVec P₁ = i3CelestialVec P₂ ↔ ∃ r : ℝ, 0 < r ∧ P₂ = (r : ℂ) • P₁)) ∧
    (∀ π₁ π₂ : Fin 2 → ℂ, π₁ ≠ 0 → π₂ ≠ 0 →
      (i3CelestialVec (i3LorentzNullMom π₁) = i3CelestialVec (i3LorentzNullMom π₂) ↔
        ∃ c : ℂ, c ≠ 0 ∧ π₂ = c • π₁)) ∧
    (∀ π : Fin 2 → ℂ,
      i3PointOfMat (i3LorentzNullMom π) ∈ LorentzWavePair.hermitianSubspace ∧
      FullSpinLorentz.tensorConjugation ((fun a => star (π a)) ⊗ₜ[ℂ] π) =
        (fun a => star (π a)) ⊗ₜ[ℂ] π) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P →
      let h := i3LorentzTrace P
      let n := i3CelestialVec P
      PhysicalFrame.pointToCoordinates (i3PointOfMat P) =
        ![(h : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 0 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 1 : ℝ) : ℂ) * PhysicalFrame.halfRoot,
          ((h * n 2 : ℝ) : ℂ) * PhysicalFrame.halfRoot]) ∧
    (∀ (A : FullSpinGroup.Factor) (π : Fin 2 → ℂ),
      i3SolderMat (FullSpinGroup.vectorAction (FullSpinLorentz.lorentz A)
        (i3PointOfMat (i3LorentzNullMom π))) =
      i3LorentzNullMom (FullSpinGroup.spinorAction (FullSpinLorentz.conjugateFactor A) π)) ∧
    (IsRealLorentzSpin FullSpinGroup.central ∧
      ∀ π : Fin 2 → ℂ, π ≠ 0 →
        (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) = -i3TwistorCol 0 π ∧
        (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) ≠ i3TwistorCol 0 π ∧
        i3LorentzNullMom (-π) = i3LorentzNullMom π) := by
  have hcel_scale : ∀ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ, i3IsPosNullMom P₁ → i3IsPosNullMom P₂ →
      (i3CelestialVec P₁ = i3CelestialVec P₂ ↔ ∃ r : ℝ, 0 < r ∧ P₂ = (r : ℂ) • P₁) := by
    intro P₁ P₂ h1 h2
    constructor
    · intro heq
      have hr1 := (i3a_celestial_props.1 P₁ h1).2
      have hr2 := (i3a_celestial_props.1 P₂ h2).2
      have htr1 : 0 < i3LorentzTrace P₁ := h1.2.2
      have htr2 : 0 < i3LorentzTrace P₂ := h2.2.2
      refine ⟨i3LorentzTrace P₂ / i3LorentzTrace P₁, div_pos htr2 htr1, ?_⟩
      calc P₂ = ((i3LorentzTrace P₂ : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P₂) := hr2
        _ = ((i3LorentzTrace P₂ : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P₁) := by rw [heq]
        _ = ((i3LorentzTrace P₂ / i3LorentzTrace P₁ : ℝ) : ℂ) •
              (((i3LorentzTrace P₁ : ℝ) : ℂ) • i3MomOfCelestial (i3CelestialVec P₁)) := by
              rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ htr1.ne']
        _ = ((i3LorentzTrace P₂ / i3LorentzTrace P₁ : ℝ) : ℂ) • P₁ := by rw [← hr1]
    · rintro ⟨r, hr, rfl⟩
      have htr : i3LorentzTrace ((r : ℂ) • P₁) = r * i3LorentzTrace P₁ := by
        simp [i3LorentzTrace, Complex.mul_re]
        ring
      have h1ne : i3LorentzTrace P₁ ≠ 0 := h1.2.2.ne'
      ext i
      match i with
      | 0 =>
        change 2 * (P₁ 0 1).re / i3LorentzTrace P₁ =
          2 * (((r : ℂ) • P₁) 0 1).re / i3LorentzTrace ((r : ℂ) • P₁)
        rw [htr]
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hr.ne', h1ne]
      | 1 =>
        change 2 * (P₁ 0 1).im / i3LorentzTrace P₁ =
          2 * (((r : ℂ) • P₁) 0 1).im / i3LorentzTrace ((r : ℂ) • P₁)
        rw [htr]
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hr.ne', h1ne]
      | 2 =>
        change ((P₁ 0 0).re - (P₁ 1 1).re) / i3LorentzTrace P₁ =
          ((((r : ℂ) • P₁) 0 0).re - (((r : ℂ) • P₁) 1 1).re) / i3LorentzTrace ((r : ℂ) • P₁)
        rw [htr]
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hr.ne', h1ne]
  have hcel_spinor : ∀ π₁ π₂ : Fin 2 → ℂ, π₁ ≠ 0 → π₂ ≠ 0 →
      (i3CelestialVec (i3LorentzNullMom π₁) = i3CelestialVec (i3LorentzNullMom π₂) ↔
        ∃ c : ℂ, c ≠ 0 ∧ π₂ = c • π₁) := by
    intro π₁ π₂ h1 h2
    have hm1 : i3IsPosNullMom (i3LorentzNullMom π₁) :=
      (i3a_lorentz_iff_exists _).mpr ⟨π₁, h1, rfl⟩
    have hm2 : i3IsPosNullMom (i3LorentzNullMom π₂) :=
      (i3a_lorentz_iff_exists _).mpr ⟨π₂, h2, rfl⟩
    rw [hcel_scale _ _ hm1 hm2]
    constructor
    · rintro ⟨r, hr, hP⟩
      let s : ℝ := Real.sqrt r
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hr
      have hs_sq : ((s : ℂ) * (s : ℂ)) = (r : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hr.le]
      have hEq : i3LorentzNullMom π₂ = i3LorentzNullMom ((s : ℂ) • π₁) := by
        rw [hP]
        ext a b
        simp only [i3LorentzNullMom, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        calc (r : ℂ) * ((starRingEnd ℂ) (π₁ a) * π₁ b)
            = ((s : ℂ) * (s : ℂ)) * ((starRingEnd ℂ) (π₁ a) * π₁ b) := by rw [hs_sq]
          _ = (s : ℂ) * (starRingEnd ℂ) (π₁ a) * ((s : ℂ) * π₁ b) := by ring
      have hne_s : (s : ℂ) • π₁ ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') h1
      obtain ⟨ζ, hζ, hπ2⟩ := (i3a_lorentz_phase_unique _ π₂ hne_s).mp hEq
      refine ⟨ζ * (s : ℂ), mul_ne_zero (by intro h; simp [h] at hζ)
        (Complex.ofReal_ne_zero.mpr hs_pos.ne'), ?_⟩
      rw [hπ2, smul_smul]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨Complex.normSq c, Complex.normSq_pos.mpr hc, ?_⟩
      have hcs : star c * c = (Complex.normSq c : ℂ) := by
        apply Complex.ext
        · simp [Complex.normSq_apply]
        · simp; ring
      ext a b
      simp only [i3LorentzNullMom, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul']
      calc star c * star (π₁ a) * (c * π₁ b)
          = (star c * c) * (star (π₁ a) * π₁ b) := by ring
        _ = (Complex.normSq c : ℂ) * (star (π₁ a) * π₁ b) := by rw [hcs]
  refine ⟨i3a_lorentz_forward, i3a_lorentz_iff_exists, i3a_lorentz_phase_unique,
    i3a_celestial_props.1, i3a_celestial_props.2, hcel_scale, hcel_spinor, ?_, ?_, ?_, ?_⟩
  · intro π
    constructor
    · rw [LorentzWavePair.mem_hermitianSubspace]
      funext a
      simp [LorentzWavePair.sigma, i3PointOfMat, i3LorentzNullMom, mul_comm]
    · rw [FullSpinLorentz.tensorConjugation_tmul]
      congr 1
      funext a
      simp
  · intro P hP
    obtain ⟨him0, him1, h10, _, _, _, hsum⟩ := i3a_posNull_entries P hP
    have hh : i3LorentzTrace P = (P 0 0).re + (P 1 1).re := by simp [i3LorentzTrace]
    have hh_ne : i3LorentzTrace P ≠ 0 := (hh.symm ▸ hsum).ne'
    ext j
    match j with
    | 0 =>
      change PhysicalFrame.halfRoot * (P 0 0 + P 1 1) =
        (i3LorentzTrace P : ℂ) * PhysicalFrame.halfRoot
      rw [mul_comm PhysicalFrame.halfRoot]
      congr 1
      apply Complex.ext <;> simp [hh, him0, him1]
    | 1 =>
      change PhysicalFrame.halfRoot * (P 0 1 + P 1 0) =
        ((i3LorentzTrace P * (2 * (P 0 1).re / i3LorentzTrace P) : ℝ) : ℂ) * PhysicalFrame.halfRoot
      rw [mul_comm PhysicalFrame.halfRoot, mul_div_cancel₀ _ hh_ne]
      congr 1
      apply Complex.ext
      · simp [h10]; ring
      · simp [h10]
    | 2 =>
      change -Complex.I * PhysicalFrame.halfRoot * (P 0 1 - P 1 0) =
        ((i3LorentzTrace P * (2 * (P 0 1).im / i3LorentzTrace P) : ℝ) : ℂ) * PhysicalFrame.halfRoot
      rw [mul_div_cancel₀ _ hh_ne]
      have hdiff : P 0 1 - P 1 0 = (2 * (P 0 1).im : ℝ) * Complex.I := by
        apply Complex.ext
        · simp [h10]
        · simp [h10]; ring
      rw [hdiff]
      push_cast
      linear_combination -(2 * ((P 0 1).im : ℂ)) * PhysicalFrame.halfRoot * Complex.I_sq
    | 3 =>
      change PhysicalFrame.halfRoot * (P 0 0 - P 1 1) =
        ((i3LorentzTrace P * (((P 0 0).re - (P 1 1).re) / i3LorentzTrace P) : ℝ) : ℂ) *
          PhysicalFrame.halfRoot
      rw [mul_comm PhysicalFrame.halfRoot, mul_div_cancel₀ _ hh_ne]
      congr 1
      apply Complex.ext <;> simp [him0, him1]
  · intro A π
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [i3SolderMat, i3PointOfMat, i3LorentzNullMom, FullSpinGroup.vectorAction_apply,
        FullSpinLorentz.lorentz, FullSpinLorentz.conjugateFactor_apply,
        FullSpinGroup.spinorAction_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  · refine ⟨by
      change FullSpinGroup.minusIdentity = FullSpinLorentz.conjugateFactor FullSpinGroup.minusIdentity
      exact FullSpinLorentz.conjugateFactor_minusIdentity.symm, ?_⟩
    intro π hπ
    have hact : (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) =
        -i3TwistorCol 0 π := by
      rw [i3a_part4_fullSpin.2.2.2.2.2.2.2.2.1, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hne : (i3FullSpinMatrix FullSpinGroup.central).mulVec (i3TwistorCol 0 π) ≠
        i3TwistorCol 0 π := by
      rw [hact]
      intro h
      apply hπ
      ext i
      match i with
      | 0 =>
        have h2 := congrFun h 2
        simp [i3TwistorCol] at h2
        change π 0 = 0
        linear_combination -(1 / 2 : ℂ) * h2
      | 1 =>
        have h3 := congrFun h 3
        simp [i3TwistorCol] at h3
        change π 1 = 0
        linear_combination -(1 / 2 : ℂ) * h3
    have hmom : i3LorentzNullMom (-π) = i3LorentzNullMom π := by
      ext a b; simp [i3LorentzNullMom]
    exact ⟨hact, hne, hmom⟩

/-! ### Main Theorem -/

theorem S_i_3_spin_local_twistor_algebra_and_lorentz_v1_v1 :
    T_i_3_spin_local_twistor_algebra_and_lorentz_v1 := by
  refine ⟨?_, ?_, i3a_part3_ext_dict, i3a_part4_fullSpin, i3a_part5_lorentz⟩
  · refine ⟨i3a_part1_adj_metric, i3a_matPair_solder, i3a_extSq_basic, i3a_extSq_trForm,
      i3a_extSq_inverse, i3a_covExtDeriv_exact, ?_⟩
    intro g inverse x hx hM hg hi a
    obtain ⟨hU, hV, hdecomp, _, _⟩ := ActualSpinConnection.actual_decomposition g inverse x hx hM hg hi a
    have hmul : ∀ μ : Point,
        i3SolderMat ((MetricFrameConnection.frameConnection g inverse x a).mulVec μ) =
          ActualSpinConnection.unprimed g inverse x a * i3SolderMat μ +
            i3SolderMat μ * (ActualSpinConnection.primed g inverse x a).transpose := by
      intro μ
      rw [hdecomp, i3a_tensorSum_solder]
    refine ⟨hU, hV, hmul, ?_, ?_⟩
    · intro c σ dσ ρ dρ v μ dμ
      rw [i3a_covExtDeriv_exact c σ dσ ρ dρ _ _ _ _ _ hU hV, i3a_matPair_solder]
      congr 1
      ext p q
      have hmq := congrFun (congrFun (hmul μ) p) q
      simp only [i3SolderMat, Matrix.add_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmq ⊢
      linear_combination -hmq
    · intro Λ θ
      have htr : i3ExteriorSquareOfTractor (trI Λ) = i3InfinityCov (Λ / 6) := by
        have hmu0 : i3SolderMat (trMu (trI Λ)) = 0 := by
          ext p q; fin_cases p <;> fin_cases q <;> simp [i3SolderMat, trMu, trI, trVec, trIdx]
        have h0 : trI Λ 0 = 1 := by simp [trI, trVec]
        have h5 : trI Λ 5 = -Λ / 6 := by simp [trI, trVec]
        unfold i3ExteriorSquareOfTractor
        rw [h0, hmu0, h5, show -Λ / 6 = -(Λ / 6) by ring]
        exact (i3a_infinity_laws (Λ / 6)).1
      have hpar : i3CovExtDeriv (i3FullLTConn (Λ / 6) (ActualSpinConnection.unprimed g inverse x a)
          (ActualSpinConnection.primed g inverse x a) θ) 0 (i3InfinityCov (Λ / 6)) = 0 := by
        have h0map : (0 : Matrix (Fin 4) (Fin 4) ℂ) = i3ExteriorSquareMap 0 0 0 := by
          ext p q; fin_cases p <;> fin_cases q <;>
            simp [i3ExteriorSquareMap, i3ExteriorSquareMapOver, i3Block4, i3SympJOver]
        rw [h0map, ← (i3a_infinity_laws (Λ / 6)).1,
          i3a_covExtDeriv_exact (Λ / 6) 1 0 (-(Λ / 6)) 0 _ _ θ 0 0 hU hV]
        have hpair0 : i3MatPair θ 0 = 0 := by
          simp [i3MatPair, i3Adjugate2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hpair0]
        simp only [sub_zero, mul_zero, Matrix.zero_mul, add_zero,
          mul_one, add_neg_cancel, zero_smul]
      exact ⟨htr, hpar⟩
  · refine ⟨?_, ?_, i3a_rank2_degen, i3a_infinityOver_laws, i3a_jet1_witness⟩
    · intro c
      have hlaws := i3a_infinity_laws c
      have hsk1 : (i3InfinityCov c).transpose = -i3InfinityCov c := by
        rw [← hlaws.1]; exact (i3a_extSq_basic 1 (-c) 0).1
      have hsk2 : (i3InfinityContra c).transpose = -i3InfinityContra c := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [i3InfinityContra, i3InfinityContraOver, i3Block4, i3SympJOver]
      have hd1 : i3VolumeDual4 (i3InfinityCov c) = i3InfinityContra c := by
        simpa [i3InfinityCov, i3InfinityCovOver, i3InfinityContra, i3InfinityContraOver, i3SympJ]
          using i3a_volumeDual_blockDiag (-c) 1
      have hd2 : i3VolumeDual4 (i3InfinityContra c) = i3InfinityCov c := by
        simpa [i3InfinityCov, i3InfinityCovOver, i3InfinityContra, i3InfinityContraOver, i3SympJ]
          using i3a_volumeDual_blockDiag 1 (-c)
      have hunit : c ≠ 0 ↔ IsUnit (i3InfinityCov c).det := by
        rw [hlaws.2.2.2.2.1, isUnit_iff_ne_zero]
        exact ⟨fun hc => pow_ne_zero 2 hc, fun h hc => h (by simp [hc])⟩
      have hkr : c ≠ 0 →
          LinearMap.ker (Matrix.toLin' (i3InfinityCov c)) = ⊥ ∧
          LinearMap.range (Matrix.toLin' (i3InfinityCov c)) = ⊤ ∧
          LinearMap.ker (Matrix.toLin' (i3InfinityContra c)) = ⊥ ∧
          LinearMap.range (Matrix.toLin' (i3InfinityContra c)) = ⊤ := by
        intro hc
        have hlinv : (c⁻¹ • i3InfinityContra c) * i3InfinityCov c = 1 := by
          rw [Matrix.smul_mul, hlaws.2.2.1, smul_smul, inv_mul_cancel₀ hc, one_smul]
        have hrinv : i3InfinityCov c * (c⁻¹ • i3InfinityContra c) = 1 := by
          rw [Matrix.mul_smul, hlaws.2.1, smul_smul, inv_mul_cancel₀ hc, one_smul]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Submodule.eq_bot_iff]
          intro v hv
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
          calc v = ((c⁻¹ • i3InfinityContra c) * i3InfinityCov c).mulVec v := by
                rw [hlinv, Matrix.one_mulVec]
            _ = (c⁻¹ • i3InfinityContra c).mulVec ((i3InfinityCov c).mulVec v) := by
                rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [hv, Matrix.mulVec_zero]
        · rw [Submodule.eq_top_iff']
          intro v
          exact ⟨(c⁻¹ • i3InfinityContra c).mulVec v, by
            simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hrinv]⟩
        · rw [Submodule.eq_bot_iff]
          intro v hv
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
          calc v = (i3InfinityCov c * (c⁻¹ • i3InfinityContra c)).mulVec v := by
                rw [hrinv, Matrix.one_mulVec]
            _ = (i3InfinityCov c).mulVec ((c⁻¹ • i3InfinityContra c).mulVec v) := by
                rw [Matrix.mulVec_mulVec]
            _ = (i3InfinityCov c).mulVec (c⁻¹ • (i3InfinityContra c).mulVec v) := by
                rw [Matrix.smul_mulVec]
            _ = 0 := by rw [hv, smul_zero, Matrix.mulVec_zero]
        · rw [Submodule.eq_top_iff']
          intro v
          refine ⟨c⁻¹ • (i3InfinityCov c).mulVec v, ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_smul, ← Matrix.smul_mulVec,
            Matrix.mulVec_mulVec, hlinv, Matrix.one_mulVec]
      exact ⟨hlaws.1, hsk1, hsk2, hlaws.2.1, hlaws.2.2.1, hlaws.2.2.2.1,
        hlaws.2.2.2.2.1, hlaws.2.2.2.2.2, hd1, hd2, hunit, hkr⟩
    · intro Λ
      rw [(i3a_infinity_laws (Λ / 6)).2.2.2.1]
      ring

end ProjectiveTwistorEinsteinGerms.Cards

end
