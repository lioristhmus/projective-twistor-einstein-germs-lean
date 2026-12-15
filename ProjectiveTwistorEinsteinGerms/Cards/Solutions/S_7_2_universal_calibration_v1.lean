module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_universal_calibration
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open SpinConnectionAlgebra
open scoped BigOperators Matrix Topology

/-! ### Part 1: Basic frame, spinor, 5×5 calibration determinant, and matrix helpers -/

private abbrev cProj2 (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
private abbrev cProjIdx (i : Index) : Point →L[ℂ] ℂ := ContinuousLinearMap.proj i

private theorem c_fin2_eq (i : SpinIndex) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

private theorem c_one_ne_zero : (1 : SpinIndex) ≠ 0 := by decide

private theorem c_bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem c_diff_id (z : ℂ) : DifferentiableAt ℂ (fun ζ : ℂ => ζ) z :=
  differentiableAt_id

private theorem c_metric_mul_self : metric * metric = 1 := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]

private theorem c_frame_det_ne_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hO : (E x)ᵀ * h x * E x = metric) : (E x).det ≠ 0 := by
  have hmd : metric.det ≠ 0 := by
    intro hm0
    have h1 := congrArg Matrix.det c_metric_mul_self
    rw [Matrix.det_mul, Matrix.det_one, hm0, mul_zero] at h1
    exact zero_ne_one h1
  intro he0
  have h1 := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, he0, zero_mul, mul_zero] at h1
  exact hmd h1.symm

private def cToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem c_continuous_toLp2_norm :
    Continuous (fun x : Point => ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖) :=
  continuous_norm.comp cToLp2CLM.continuous

private theorem c_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem c_norm_alphaFree_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem c_freeBall (r : ℝ) (x : Point)
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (b : Bool) :
    alphaFree b x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
  rw [mem_ball_zero_iff]
  have h1 := (c_norm_alphaFree_le b x).trans (c_norm_le_norm_toLp2 x)
  linarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ Index)]

private def cAlphaFreeCLM (a : Bool) : Point →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun A =>
    cProjIdx (if a then (A, (0 : SpinIndex)) else (A, (1 : SpinIndex)))

private theorem cAlphaFreeCLM_apply (a : Bool) (x : Point) :
    cAlphaFreeCLM a x = alphaFree a x := by
  ext A
  cases a <;> rfl

private theorem c_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h1 := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ f').prod
      (ContinuousLinearMap.toSpanSingleton ℂ g')) (1 : ℂ) = (f', g') := by
    apply Prod.ext <;> simp
  simpa only [h2] using h1.hasDerivAt

private theorem c_alphaPiUp_eq (a : Bool) (ζ : ℂ) (A' : SpinIndex) :
    alphaPiUp a ζ A' =
      if a then (if A' = 0 then -1 else ζ) else (if A' = 0 then -ζ else 1) := by
  cases a <;> rcases c_fin2_eq A' with rfl | rfl <;>
    norm_num [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]

private theorem c_alphaSpinQuad_eq (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;>
    simp [alphaSpinQuad, alphaPiLow, c_alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem c_alphaSpinQuad_add (B₁ B₂ : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  cases a <;> simp [c_alphaSpinQuad_eq] <;> ring

private theorem c_alphaSpinQuad_smul (c : ℂ) (B : SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  cases a <;> simp [c_alphaSpinQuad_eq] <;> ring

private theorem c_alphaSpinQuad_swap (B : SpinMatrix) (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) :
    alphaSpinQuad B (!a) ζ⁻¹ = (ζ ^ 2)⁻¹ * alphaSpinQuad B a ζ := by
  cases a <;> simp only [c_alphaSpinQuad_eq, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> field_simp [hζ] <;> ring

private theorem c_alphaHorizLift_add (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (v₁ v₂ : Point) :
    alphaHorizLift h E a p (v₁ + v₂) =
      alphaHorizLift h E a p v₁ + alphaHorizLift h E a p v₂ := by
  have hB : primedSpinConnDir h E p.1 (v₁ + v₂) =
      primedSpinConnDir h E p.1 v₁ + primedSpinConnDir h E p.1 v₂ := by
    simp only [primedSpinConnDir, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  apply Prod.ext
  · rfl
  · change (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 (v₁ + v₂)) a p.2 =
      (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 v₁) a p.2 +
      (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 v₂) a p.2
    rw [hB, c_alphaSpinQuad_add]
    ring

private theorem c_alphaHorizLift_smul (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (c : ℂ) (v : Point) :
    alphaHorizLift h E a p (c • v) = c • alphaHorizLift h E a p v := by
  have hB : primedSpinConnDir h E p.1 (c • v) = c • primedSpinConnDir h E p.1 v := by
    simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  apply Prod.ext
  · rfl
  · change (if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 (c • v)) a p.2 =
      c * ((if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E p.1 v) a p.2)
    rw [hB, c_alphaSpinQuad_smul]
    ring

private theorem c_alphaHorizLift_sub (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (v₁ v₂ : Point) :
    alphaHorizLift h E a p (v₁ - v₂) =
      alphaHorizLift h E a p v₁ - alphaHorizLift h E a p v₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v₂, c_alphaHorizLift_add, c_alphaHorizLift_smul,
    neg_one_smul, ← sub_eq_add_neg]

private def cSwapDerivCLM (ζ : ℂ) : (Point × ℂ) →L[ℂ] (Point × ℂ) :=
  (ContinuousLinearMap.id ℂ Point).prodMap (-((ζ ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ)

private theorem c_hasFDerivAt_alphaChartSwap (p : Point × ℂ) (hζ : p.2 ≠ 0) :
    HasFDerivAt alphaChartSwap (cSwapDerivCLM p.2) p := by
  have h1 : HasFDerivAt (fun q : Point × ℂ => q.1) (ContinuousLinearMap.fst ℂ Point ℂ) p :=
    (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
      ((-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ) p := by
    have hi := (hasDerivAt_inv hζ).hasFDerivAt.comp p (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have hL : (-((p.2 ^ 2)⁻¹)) • ContinuousLinearMap.snd ℂ Point ℂ =
        (ContinuousLinearMap.toSpanSingleton ℂ (-((p.2 ^ 2)⁻¹))).comp
          (ContinuousLinearMap.snd ℂ Point ℂ) := by
      apply ContinuousLinearMap.ext; intro w
      change -((p.2 ^ 2)⁻¹) * w.2 = w.2 * -((p.2 ^ 2)⁻¹)
      ring
    rwa [hL]
  exact h1.prodMk h2

private theorem c_alphaHorizLift_swap (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (x v : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    cSwapDerivCLM ζ (alphaHorizLift h E a (x, ζ) v) = alphaHorizLift h E (!a) (x, ζ⁻¹) v := by
  apply Prod.ext
  · rfl
  · change -((ζ ^ 2)⁻¹) * ((if a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E x v) a ζ) =
      (if !a then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E x v) (!a) ζ⁻¹
    rw [c_alphaSpinQuad_swap _ a ζ hζ]
    cases a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring

private theorem c_alphaDual_overlap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaDualSpinor a A' - ζ⁻¹ * alphaDualSpinor (!a) A' =
      ((if a then (1 : ℂ) else -1) * ζ⁻¹) * alphaPiUp a ζ A' := by
  cases a <;> rcases c_fin2_eq A' with rfl | rfl <;>
    simp only [alphaDualSpinor, c_alphaPiUp_eq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, c_one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> field_simp [hζ] <;> ring

private theorem c_p1LinearCoeff_swap (a : Bool) (ζ : ℂ) (hζ : ζ ≠ 0) (A' : SpinIndex) :
    p1LinearCoeff (!a) ζ⁻¹ A' = ζ⁻¹ * p1LinearCoeff a ζ A' := by
  cases a <;> rcases c_fin2_eq A' with rfl | rfl <;>
    simp only [p1LinearCoeff, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      c_one_ne_zero] <;> field_simp [hζ]

private theorem c_marking_spinor_decomp (v : MPt) (a : Bool) (ζ : ℂ) :
    v =
      (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') •
        alphaPureSpinVec A (alphaDualSpinor a)) +
      (∑ A : SpinIndex, (if a then -v (A, 0) else v (A, 1)) •
        alphaPureSpinVec A (alphaPiUp a ζ)) := by
  funext ⟨B, B'⟩
  cases a <;> rcases c_fin2_eq B with rfl | rfl <;> rcases c_fin2_eq B' with rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      p1LinearCoeff, alphaPureSpinVec, alphaDualSpinor, c_alphaPiUp_eq,
      Bool.false_eq_true, ↓reduceIte, c_one_ne_zero, Fin.zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private def cFin4EquivIndex : Fin 4 ≃ Index where
  toFun
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 1)
    | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (1, 1)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => 0
    | (⟨0, _⟩, ⟨1, _⟩) => 1
    | (⟨1, _⟩, ⟨0, _⟩) => 2
    | (⟨1, _⟩, ⟨1, _⟩) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv idx := by rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl

private theorem c_alphaThreeForm_calibration (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (x : Point) (ζ : ℂ) (hdetE : (E x).det ≠ 0) :
    alphaThreeForm h E a (x, ζ)
      ((0 : Point), if a then (1 : ℂ) else -1)
      (alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec 0 (alphaDualSpinor a))))
      (alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec 1 (alphaDualSpinor a)))) = 1 := by
  unfold alphaThreeForm
  let s : ℂ := if a then 1 else -1
  let W₀ : Point × ℂ := (0, s)
  let W₁ : Point × ℂ := alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec 0 (alphaDualSpinor a)))
  let W₂ : Point × ℂ := alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec 1 (alphaDualSpinor a)))
  let M₅ : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
    alphaVec5 (alphaField h E a 0 (x, ζ)),
    alphaVec5 (alphaField h E a 1 (x, ζ)),
    alphaVec5 W₀, alphaVec5 W₁, alphaVec5 W₂]
  have hDet5 : M₅.det = s * (M₅.submatrix (Fin.succAbove 2) (Fin.succAbove 4)).det := by
    rw [Matrix.det_succ_row M₅ 2, Fin.sum_univ_five]
    have hm0 : M₅ 2 0 = 0 := rfl
    have hm1 : M₅ 2 1 = 0 := rfl
    have hm2 : M₅ 2 2 = 0 := rfl
    have hm3 : M₅ 2 3 = 0 := rfl
    have hm4 : M₅ 2 4 = s := rfl
    rw [hm0, hm1, hm2, hm3, hm4]
    norm_num
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![
    fun j => alphaPureSpinVec 0 (alphaPiUp a ζ) (cFin4EquivIndex j),
    fun j => alphaPureSpinVec 1 (alphaPiUp a ζ) (cFin4EquivIndex j),
    fun j => alphaPureSpinVec 0 (alphaDualSpinor a) (cFin4EquivIndex j),
    fun j => alphaPureSpinVec 1 (alphaDualSpinor a) (cFin4EquivIndex j)]
  let E₄ : Matrix (Fin 4) (Fin 4) ℂ := (E x).submatrix cFin4EquivIndex cFin4EquivIndex
  have hSubEq : M₅.submatrix (Fin.succAbove 2) (Fin.succAbove 4) = P * E₄ᵀ := by
    ext i j
    have hmul (v : Point) : ((E x).mulVec v) (cFin4EquivIndex j) =
        ∑ k : Fin 4, v (cFin4EquivIndex k) * E₄ᵀ k j := by
      simp only [Matrix.mulVec, dotProduct, E₄, Matrix.transpose_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp cFin4EquivIndex]
      apply Finset.sum_congr rfl; intro k _; ring
    fin_cases i
    · change alphaVec5 (alphaField h E a 0 (x, ζ)) (Fin.succAbove 4 j) =
        ∑ k : Fin 4, P 0 k * E₄ᵀ k j
      have hv : alphaVec5 (alphaField h E a 0 (x, ζ)) (Fin.succAbove 4 j) =
          ((E x).mulVec (alphaPureSpinVec 0 (alphaPiUp a ζ))) (cFin4EquivIndex j) := by
        fin_cases j <;> rfl
      rw [hv, hmul]; rfl
    · change alphaVec5 (alphaField h E a 1 (x, ζ)) (Fin.succAbove 4 j) =
        ∑ k : Fin 4, P 1 k * E₄ᵀ k j
      have hv : alphaVec5 (alphaField h E a 1 (x, ζ)) (Fin.succAbove 4 j) =
          ((E x).mulVec (alphaPureSpinVec 1 (alphaPiUp a ζ))) (cFin4EquivIndex j) := by
        fin_cases j <;> rfl
      rw [hv, hmul]; rfl
    · change alphaVec5 W₁ (Fin.succAbove 4 j) = ∑ k : Fin 4, P 2 k * E₄ᵀ k j
      have hv : alphaVec5 W₁ (Fin.succAbove 4 j) =
          ((E x).mulVec (alphaPureSpinVec 0 (alphaDualSpinor a))) (cFin4EquivIndex j) := by
        fin_cases j <;> rfl
      rw [hv, hmul]; rfl
    · change alphaVec5 W₂ (Fin.succAbove 4 j) = ∑ k : Fin 4, P 3 k * E₄ᵀ k j
      have hv : alphaVec5 W₂ (Fin.succAbove 4 j) =
          ((E x).mulVec (alphaPureSpinVec 1 (alphaDualSpinor a))) (cFin4EquivIndex j) := by
        fin_cases j <;> rfl
      rw [hv, hmul]; rfl
  have hDetP : P.det = -1 := by
    cases a
    · have hP : P = Matrix.of ![![-ζ, 1, 0, 0], ![0, 0, -ζ, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, cFin4EquivIndex, alphaPureSpinVec, c_alphaPiUp_eq, alphaDualSpinor]
      rw [hP, Matrix.det_succ_row _ 3]
      norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    · have hP : P = Matrix.of ![![-1, ζ, 0, 0], ![0, 0, -1, ζ], ![0, 1, 0, 0], ![0, 0, 0, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, cFin4EquivIndex, alphaPureSpinVec, c_alphaPiUp_eq, alphaDualSpinor]
      rw [hP, Matrix.det_succ_row _ 3]
      norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have hDetE4 : E₄.det = (E x).det := by
    have hre : E₄ = Matrix.reindex cFin4EquivIndex.symm cFin4EquivIndex.symm (E x) := by
      ext i j; simp [E₄, Matrix.reindex_apply]
    rw [hre, Matrix.det_reindex_self]
  change (if a then (-1 : ℂ) else 1) * ((E x)⁻¹).det * M₅.det = 1
  rw [hDet5, hSubEq, Matrix.det_mul, Matrix.det_transpose, hDetP, hDetE4,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  cases a
  · simp only [s, Bool.false_eq_true, ↓reduceIte]; field_simp [hdetE]
  · simp only [s, ↓reduceIte]; field_simp [hdetE]

private theorem c_linearIndependent_of_det_ne_zero {v₀ v₁ v₂ : Fin 3 → ℂ}
    (hdet : (Matrix.of ![v₀, v₁, v₂]).det ≠ 0) :
    LinearIndependent ℂ ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : g ᵥ* Matrix.of ![v₀, v₁, v₂] = 0 := by
    ext j
    have hj := congrFun hg j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hj ⊢
    exact hj
  have hinv := congrArg (fun w => w ᵥ* (Matrix.of ![v₀, v₁, v₂])⁻¹) hmul
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
  intro i
  exact congrFun hinv i

private theorem c_mat_trans_det (f : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (y w₀ w₁ w₂ : Fin 3 → ℂ) :
    (Matrix.of ![fderiv ℂ f y w₀, fderiv ℂ f y w₁, fderiv ℂ f y w₂]).det =
      (Matrix.of ![w₀, w₁, w₂]).det * (transJac f y).det := by
  have hM : Matrix.of ![fderiv ℂ f y w₀, fderiv ℂ f y w₁, fderiv ℂ f y w₂] =
      Matrix.of ![w₀, w₁, w₂] * (transJac f y)ᵀ := by
    ext r c
    have hm (w : Fin 3 → ℂ) : fderiv ℂ f y w c = ∑ k : Fin 3, w k * transJac f y c k := by
      have h1 : (transJac f y).mulVec w c = fderiv ℂ f y w c :=
        congrFun (LinearMap.toMatrix'_mulVec (fderiv ℂ f y).toLinearMap w) c
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro k _; ring
    fin_cases r <;> simp [Matrix.mul_apply, Matrix.transpose_apply, hm]
  rw [hM, Matrix.det_mul, Matrix.det_transpose]

/-! ### Part 2: Atlas coordinate, transition, quotient derivative, and sky-line helpers -/

private theorem c_atlasSame_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} {j : ι}
    (hsame : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 j p.2 hsame.1 (by rwa [hsame.2])
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsame.2, hcoc.2]⟩

private theorem c_atlasInChart_transition {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rwa [hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]
  have hcoc := hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h2
  refine ⟨hcoc.1, ?_⟩
  unfold atlasCoord
  rw [← hcoc.2, hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]

private theorem c_fderiv_phi_comp {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    (i j l : ι) {y : Fin n → ℂ} (hij : y ∈ O i j) (hjl : φ i j y ∈ O j l) :
    (fderiv ℂ (φ j l) (φ i j y)).comp (fderiv ℂ (φ i j) y) = fderiv ℂ (φ i l) y := by
  have hd1 := (hAtlas.2.2.2.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hij)
  have hd2 := (hAtlas.2.2.2.1 j l).differentiableAt ((hAtlas.2.1 j l).1.mem_nhds hjl)
  have hOpen : ∀ᶠ y' in 𝓝 y, y' ∈ O i j ∧ φ i j y' ∈ O j l :=
    Filter.inter_mem ((hAtlas.2.1 i j).1.mem_nhds hij)
      (hd1.continuousAt ((hAtlas.2.1 j l).1.mem_nhds hjl))
  have hEq : φ i l =ᶠ[𝓝 y] (fun y' => φ j l (φ i j y')) := by
    filter_upwards [hOpen] with y' hy'
    exact (hAtlas.2.2.2.2.2.2.1 i j l y' hy'.1 hy'.2).2.symm
  have hil : y ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l y hij hjl).1
  have hd3 := (hAtlas.2.2.2.1 i l).differentiableAt ((hAtlas.2.1 i l).1.mem_nhds hil)
  exact ((hd2.hasFDerivAt.comp y hd1.hasFDerivAt).congr_of_eventuallyEq hEq).unique hd3.hasFDerivAt

private theorem c_deriv_atlasCoord_chart_change {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    (σ : ℂ → ι × (Fin n → ℂ)) (t₀ : ℂ) (i j : ι)
    (hHol : IsAtlasHolAt O φ σ t₀ i) (hj : AtlasInChart O (σ t₀) j) :
    deriv (fun t => atlasCoord φ (σ t) j) t₀ =
      fderiv ℂ (φ i j) (atlasCoord φ (σ t₀) i) (deriv (fun t => atlasCoord φ (σ t) i) t₀) := by
  have hi : AtlasInChart O (σ t₀) i := hHol.1.self_of_nhds
  have htr := c_atlasInChart_transition hAtlas hi hj
  have hdφ := (hAtlas.2.2.2.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds htr.1)
  have hOpen : ∀ᶠ t in 𝓝 t₀, AtlasInChart O (σ t) i ∧ atlasCoord φ (σ t) i ∈ O i j :=
    Filter.inter_mem hHol.1 (hHol.2.continuousAt ((hAtlas.2.1 i j).1.mem_nhds htr.1))
  have hEq : (fun t => atlasCoord φ (σ t) j) =ᶠ[𝓝 t₀] (fun t => φ i j (atlasCoord φ (σ t) i)) := by
    filter_upwards [hOpen] with t ht
    have hcoc := hAtlas.2.2.2.2.2.2.1 (σ t).1 i j (σ t).2 ht.1 ht.2
    exact hcoc.2.symm
  have hdComp := hdφ.hasFDerivAt.comp_hasDerivAt t₀ hHol.2.hasDerivAt
  exact (hEq.deriv_eq).trans hdComp.deriv

private theorem c_lam_ne_zero {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {lam : ι → ι → (Fin n → ℂ) → ℂ}
    (hAtlas : IsHoloAtlas n U O φ) (hLamBundle : IsHoloLineBundle U O φ lam)
    (i j : ι) (y : Fin n → ℂ) (hy : y ∈ O i j) : lam i j y ≠ 0 := by
  intro h0
  have h1 := hLamBundle.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hLamBundle.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h1
  exact zero_ne_one h1

private theorem c_phi_analyticOnNhd
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ) (i j : Bool) :
    AnalyticOnNhd ℂ (φ i j) (O i j) := by
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, hΓAll, hOverlap, _, _, _, _, _⟩ := hQuot
  intro y hy
  by_cases hij : i = j
  · subst hij
    have hyU : y ∈ U i := (hAtlas.2.1 i i).2 hy
    have hEq : φ i i =ᶠ[𝓝 y] id := by
      filter_upwards [(hAtlas.1 i).mem_nhds hyU] with z hz
      exact (hAtlas.2.2.1 i).2 z hz
    exact analyticAt_id.congr hEq.symm
  · have hj : j = !i := c_bool_eq_not_of_ne hij
    subst hj
    obtain ⟨p₀, hp₀r, hp₀2, hp₀ne, hp₀inv, hp₀H, _⟩ := (hOverlap i y hy).2
    let lam₀ := alphaFree i p₀.1
    have hlam₀B : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r) := c_freeBall r p₀.1 hp₀r i
    have hΓp₀ : Γ i lam₀ y = p₀ := by rw [← hp₀H]; exact (hHSpec i).2.2.2.1 p₀ hp₀r hp₀2
    have hyU : y ∈ U i := (hAtlas.2.1 i (!i)).2 hy
    let G_i : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Point × ℂ := fun q => Γ i q.1 q.2
    have hAnΓ : AnalyticAt ℂ (fun z => Γ i lam₀ z) y :=
      ((hΓAll i).1 (lam₀, y) ⟨hlam₀B, hyU⟩).comp (g := G_i) (analyticAt_const.prod analyticAt_id)
    have hAnSwap : AnalyticAt ℂ alphaChartSwap (Γ i lam₀ y) := by
      rw [hΓp₀]
      exact analyticAt_fst.prod (analyticAt_snd.inv hp₀ne)
    have hAnSwapΓ : AnalyticAt ℂ (fun z => alphaChartSwap (Γ i lam₀ z)) y :=
      hAnSwap.comp (f := fun z => Γ i lam₀ z) (x := y) hAnΓ
    have hp₀sw : alphaChartSwap p₀ ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr ((c_norm_le_norm_toLp2 p₀.1).trans_lt (hp₀r.trans hr_rH)), hp₀inv⟩
    have hAnH : AnalyticAt ℂ (H (!i)) (alphaChartSwap (Γ i lam₀ y)) := by
      rw [hΓp₀]
      exact (hHSpec (!i)).1 (alphaChartSwap p₀) hp₀sw
    have hAnComp : AnalyticAt ℂ (fun z => H (!i) (alphaChartSwap (Γ i lam₀ z))) y :=
      hAnH.comp (f := fun z => alphaChartSwap (Γ i lam₀ z)) (x := y) hAnSwapΓ
    have hNearR : ∀ᶠ z in 𝓝 y, ‖(WithLp.toLp 2 (Γ i lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r :=
      ((c_continuous_toLp2_norm.comp continuous_fst).continuousAt.comp
        (f := fun z => Γ i lam₀ z) hAnΓ.continuousAt)
        (isOpen_Iio.mem_nhds (by show ‖(WithLp.toLp 2 (Γ i lam₀ y).1 : EuclideanSpace ℂ Index)‖ < r; rw [hΓp₀]; exact hp₀r))
    have hEq : (fun z => H (!i) (alphaChartSwap (Γ i lam₀ z))) =ᶠ[𝓝 y] φ i (!i) := by
      filter_upwards [(hAtlas.2.1 i (!i)).1.mem_nhds hy, hNearR] with z hz hzr
      exact ((hOverlap i z hz).1 lam₀ hlam₀B hzr).2.2
    exact hAnComp.congr hEq

private theorem c_ell_out
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (y : Point) (hy : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hgt : 3 / 4 < ‖ζ‖) :
    ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 ∧ H (!a) (y, ζ⁻¹) ∈ U (!a) ∧
      AtlasInChart O (ℓ y a ζ) (!a) ∧ atlasCoord φ (ℓ y a ζ) (!a) = H (!a) (y, ζ⁻¹) := by
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, hLineProps, _, _⟩ := hQuot
  have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖ζ⁻¹‖ < 4 / 3 := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]; linarith
  have hin := hEllIn y (!a) ζ⁻¹ hy hinv
  have hsame : AtlasSame O φ (ℓ y a ζ) (ℓ y (!a) ζ⁻¹) :=
    ((hLineProps y hy).1 a ζ (!a) ζ⁻¹).mp (Or.inr ⟨by cases a <;> decide, hne, rfl⟩)
  have hch := c_atlasSame_inChart hAtlas hsame hin.2.1
  exact ⟨hne, hinv, hin.1, hch.1, hch.2.trans hin.2.2⟩

private theorem c_ell_ann
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (y : Point) (hy : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖) :
    ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 ∧ H a (y, ζ) ∈ O a (!a) ∧
      φ a (!a) (H a (y, ζ)) = H (!a) (y, ζ⁻¹) := by
  have hout := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot y hy a ζ hgt
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hin := hEllIn y a ζ hy hlt
  have htr := c_atlasInChart_transition hAtlas hin.2.1 hout.2.2.2.1
  rw [hin.2.2, hout.2.2.2.2] at htr
  exact ⟨hout.1, hout.2.1, htr.1, htr.2⟩

private theorem c_inChart_lt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (i : Bool) (hlt : ‖ζ‖ < 4 / 3) (hi : AtlasInChart O (ℓ x a ζ) i) :
    H a (x, ζ) ∈ O a i ∧ atlasCoord φ (ℓ x a ζ) i = φ a i (H a (x, ζ)) := by
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hin := hEllIn x a ζ hx hlt
  have htr := c_atlasInChart_transition hAtlas hin.2.1 hi
  rw [hin.2.2] at htr
  exact ⟨htr.1, htr.2.symm⟩

private theorem c_inChart_gt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (i : Bool) (hgt : 3 / 4 < ‖ζ‖) (hi : AtlasInChart O (ℓ x a ζ) i) :
    H (!a) (x, ζ⁻¹) ∈ O (!a) i ∧ atlasCoord φ (ℓ x a ζ) i = φ (!a) i (H (!a) (x, ζ⁻¹)) := by
  have hout := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hgt
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, _, _, _, _⟩ := hQuot
  have htr := c_atlasInChart_transition hAtlas hout.2.2.2.1 hi
  rw [hout.2.2.2.2] at htr
  exact ⟨htr.1, htr.2.symm⟩

private theorem c_alphaField_ker
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (b : Bool) (η : ℂ) (hη : ‖η‖ < 4 / 3) (A : SpinIndex) :
    fderiv ℂ (H b) (x, η) (alphaField h E b A (x, η)) = 0 := by
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, hΓAll, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hη2 : η ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
  have hηH : (x, η) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 := ⟨hxrH, hη2⟩
  have hzU : H b (x, η) ∈ U b := (hEllIn x b η hx hη).1
  have hlamB : alphaFree b x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := c_freeBall r x hx b
  have hΓeq : Γ b (alphaFree b x) (H b (x, η)) = (x, η) :=
    (hHSpec b).2.2.2.1 (x, η) hx hη2
  have hFreeEq : id =ᶠ[𝓝 (alphaFree b x)] (fun mu : Fin 2 → ℂ => alphaFree b (Γ b mu (H b (x, η))).1) := by
    filter_upwards [isOpen_ball.mem_nhds hlamB] with mu hmu
    exact ((hΓAll b).2.2.1 (H b (x, η)) hzU mu hmu).2.2.1.symm
  have hdΓ := ((hΓAll b).2.2.1 (H b (x, η)) hzU (alphaFree b x) hlamB).2.2.2
  rw [hΓeq] at hdΓ
  have hdFree : HasFDerivAt (fun mu : Fin 2 → ℂ => alphaFree b (Γ b mu (H b (x, η))).1)
      (((cAlphaFreeCLM b).comp (ContinuousLinearMap.fst ℂ Point ℂ)).comp
        ((cProj2 0).smulRight (alphaFieldNorm h E b 0 (x, η)) +
         (cProj2 1).smulRight (alphaFieldNorm h E b 1 (x, η)))) (alphaFree b x) := by
    have h1 := ((cAlphaFreeCLM b).comp (ContinuousLinearMap.fst ℂ Point ℂ)).hasFDerivAt.comp
      (alphaFree b x) hdΓ
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      cAlphaFreeCLM_apply] using h1
  have hid := (hdFree.congr_of_eventuallyEq hFreeEq).unique
    (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).hasFDerivAt
  have hMprod : alphaFreeMinor E b (x, η) * (alphaFreeMinor E b (x, η))⁻¹ = 1 := by
    ext B C
    have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) => L (Pi.single C 1) B) hid
    have hEval : alphaFree b (alphaFieldNorm h E b C (x, η)).1 B = (1 : Matrix SpinIndex SpinIndex ℂ) B C := by
      rcases c_fin2_eq C with rfl | rfl <;> rcases c_fin2_eq B with rfl | rfl <;>
        simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.id_apply,
          cAlphaFreeCLM_apply, Pi.single_apply, Fin.zero_ne_one, c_one_ne_zero, ↓reduceIte,
          one_smul, zero_smul, add_zero, zero_add, Matrix.one_apply] at hv ⊢ <;>
        exact hv
    rw [← hEval, Matrix.mul_apply, Fin.sum_univ_two]
    unfold alphaFieldNorm alphaFreeMinor
    cases b <;>
      simp only [alphaFree, alphaU, alphaV, alphaField, alphaHorizLift, Fin.sum_univ_two,
        Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;> ring
  have hdetM : (alphaFreeMinor E b (x, η)).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMprod
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMinv : (alphaFreeMinor E b (x, η))⁻¹ * alphaFreeMinor E b (x, η) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM)
  have hSpan : alphaField h E b A (x, η) =
      ∑ C : SpinIndex, (alphaFreeMinor E b (x, η) C A) • alphaFieldNorm h E b C (x, η) := by
    have h1 (D : SpinIndex) : ∑ C : SpinIndex, alphaFreeMinor E b (x, η) C A *
        (alphaFreeMinor E b (x, η))⁻¹ D C = if D = A then 1 else 0 := by
      have hm := congrArg (fun M : Matrix SpinIndex SpinIndex ℂ => M D A) hMinv
      simpa only [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hm
    simp_rw [alphaFieldNorm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 : (∑ D : SpinIndex, ∑ C : SpinIndex,
        (alphaFreeMinor E b (x, η) C A * (alphaFreeMinor E b (x, η))⁻¹ D C) •
          alphaField h E b D (x, η)) =
        ∑ D : SpinIndex, (if D = A then (1 : ℂ) else 0) • alphaField h E b D (x, η) := by
      apply Finset.sum_congr rfl; intro D _
      rw [← Finset.sum_smul, h1 D]
    rw [h2, Finset.sum_eq_single A]
    · simp
    · intro D _ hDA; simp [hDA]
    · intro hh; exact False.elim (hh (Finset.mem_univ A))
  rw [hSpan, map_sum]
  apply Finset.sum_eq_zero; intro C _
  rw [map_smul, (hHSpec b).2.2.1 (x, η) hηH C, smul_zero]

private theorem c_H_swap_fderiv
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖) (W : Point × ℂ) :
    fderiv ℂ (φ a (!a)) (H a (x, ζ)) (fderiv ℂ (H a) (x, ζ) W) =
      fderiv ℂ (H (!a)) (x, ζ⁻¹) (cSwapDerivCLM ζ W) := by
  obtain ⟨hne, hinv, hO, _⟩ := c_ell_ann h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt hgt
  have hAnnAll := c_ell_ann h E R₀ r U O φ Ψ H Γ ℓ hQuot
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, _, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpenP : IsOpen {q : Point × ℂ | ‖(WithLp.toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r ∧
      3 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 4 / 3} :=
    (isOpen_lt (c_continuous_toLp2_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hMemP : (x, ζ) ∈ {q : Point × ℂ | ‖(WithLp.toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r ∧
      3 / 4 < ‖q.2‖ ∧ ‖q.2‖ < 4 / 3} := ⟨hx, hgt, hlt⟩
  have hEq : (fun q => H (!a) (alphaChartSwap q)) =ᶠ[𝓝 (x, ζ)] (fun q => φ a (!a) (H a q)) := by
    filter_upwards [hOpenP.mem_nhds hMemP] with q hq
    exact (hAnnAll q.1 hq.1 a q.2 hq.2.2 hq.2.1).2.2.2.symm
  have hdφ := (hAtlas.2.2.2.1 a (!a)).differentiableAt ((hAtlas.2.1 a (!a)).1.mem_nhds hO)
  have hdHa := ((hHSpec a).1 (x, ζ) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt
  have hdHb := ((hHSpec (!a)).1 (x, ζ⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt
  have hdL := hdφ.hasFDerivAt.comp (x, ζ) hdHa.hasFDerivAt
  have hdR := hdHb.hasFDerivAt.comp (x, ζ) (c_hasFDerivAt_alphaChartSwap (x, ζ) hne)
  exact congrArg (fun L : (Point × ℂ) →L[ℂ] (Fin 3 → ℂ) => L W)
    ((hdL.congr_of_eventuallyEq hEq).unique hdR)

private theorem c_hol_curve_lt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) :
    IsAtlasHolAt O φ (ℓ x a) ζ a ∧
      curveVel φ (ℓ x) a ζ a = fderiv ℂ (H a) (x, ζ) (0, 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpen : IsOpen {η : ℂ | ‖η‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
  have hEq : (fun η => atlasCoord φ (ℓ x a η) a) =ᶠ[𝓝 ζ] (fun η => H a (x, η)) := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.2
  have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) a := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.1
  have hdH := ((hHSpec a).1 (x, ζ) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
  have hd := hdH.comp_hasDerivAt ζ (c_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
  refine ⟨⟨hIn, hd.differentiableAt.congr_of_eventuallyEq hEq⟩, ?_⟩
  unfold curveVel
  exact hEq.deriv_eq.trans hd.deriv

private theorem c_hol_curve_gt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hgt : 3 / 4 < ‖ζ‖) :
    IsAtlasHolAt O φ (ℓ x a) ζ (!a) ∧
      curveVel φ (ℓ x) a ζ (!a) = (-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1) := by
  have hOut := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a
  obtain ⟨hne, hinv, _, _, _⟩ := hOut ζ hgt
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, _, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpen : IsOpen {η : ℂ | 3 / 4 < ‖η‖} := isOpen_lt continuous_const continuous_norm
  have hEq : (fun η => atlasCoord φ (ℓ x a η) (!a)) =ᶠ[𝓝 ζ] (fun η => H (!a) (x, η⁻¹)) := by
    filter_upwards [hOpen.mem_nhds hgt] with η hη
    exact (hOut η hη).2.2.2.2
  have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) (!a) := by
    filter_upwards [hOpen.mem_nhds hgt] with η hη
    exact (hOut η hη).2.2.2.1
  have hdH := ((hHSpec (!a)).1 (x, ζ⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
  have hd := hdH.comp_hasDerivAt ζ (c_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_inv hne))
  have hsm : ((0 : Point), -((ζ ^ 2)⁻¹)) = (-((ζ ^ 2)⁻¹)) • ((0 : Point), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  rw [hsm, map_smul] at hd
  refine ⟨⟨hIn, hd.differentiableAt.congr_of_eventuallyEq hEq⟩, ?_⟩
  unfold curveVel
  exact hEq.deriv_eq.trans hd.deriv

/-! ### Part 3: Fiber calibration `cKCal`, marking `cUMark`, root calibration, and Kodaira marking -/

private def cKBase (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (x : Point) (b : Bool) (η : ℂ) : ℂ :=
  (tFactor b (alphaFree b x) (H b (x, η)))⁻¹

private def cKCal (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (x : Point) (a : Bool) (ζ : ℂ) (i : Bool) : ℂ :=
  if ‖ζ‖ ≤ 1 then
    (lam a i (H a (x, ζ)))⁻¹ * cKBase tFactor H x a ζ
  else
    (lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * cKBase tFactor H x (!a) ζ⁻¹)

private def cUVec (h : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (A : SpinIndex) (b : Bool) (η : ℂ) : Point × ℂ :=
  alphaHorizLift h E b (x, η) ((E x).mulVec (alphaPureSpinVec A (alphaDualSpinor b)))

private def cUBase (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (x : Point)
    (A : SpinIndex) (b : Bool) (η : ℂ) : Fin 3 → ℂ :=
  fderiv ℂ (H b) (x, η) (cUVec h E x A b η)

private def cUMark (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (x : Point)
    (A : SpinIndex) (a : Bool) (ζ : ℂ) (i : Bool) : Fin 3 → ℂ :=
  if ‖ζ‖ ≤ 1 then
    fderiv ℂ (φ a i) (H a (x, ζ)) (cUBase h E H x A a ζ)
  else
    fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹)

private theorem c_kCal_formulas
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFBase : ∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamBundle : IsHoloLineBundle U O φ lam)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) :
    (∀ a ζ i, ‖ζ‖ < 4 / 3 → AtlasInChart O (ℓ x a ζ) i →
      cKCal lam tFactor H x a ζ i = (lam a i (H a (x, ζ)))⁻¹ * cKBase tFactor H x a ζ) ∧
    (∀ a ζ i, 3 / 4 < ‖ζ‖ → AtlasInChart O (ℓ x a ζ) i →
      cKCal lam tFactor H x a ζ i = (lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * cKBase tFactor H x (!a) ζ⁻¹)) := by
  have hkAnn (a : Bool) (ζ : ℂ) (i : Bool) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖)
      (hi : AtlasInChart O (ℓ x a ζ) i) :
      (lam a i (H a (x, ζ)))⁻¹ * cKBase tFactor H x a ζ =
        (lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * cKBase tFactor H x (!a) ζ⁻¹) := by
    obtain ⟨hne, _, hO, hφeq⟩ := c_ell_ann h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt hgt
    have hi1 := (c_inChart_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ i hlt hi).1
    have hi2 := (c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ i hgt hi).1
    have hout := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hgt
    obtain ⟨_, _, hAtlas, _, _, _, ⟨_, _, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
    have hΓeq : Γ a (alphaFree a x) (H a (x, ζ)) = (x, ζ) :=
      (hHSpec a).2.2.2.1 (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith))
    have hL := hLamSlice a (H a (x, ζ)) hO (alphaFree a x) (c_freeBall r x hx a) (by rw [hΓeq]; exact hx)
    rw [hΓeq, hφeq] at hL
    have hcoc := hLamBundle.2.2 a (!a) i (H a (x, ζ)) hO (by rwa [hφeq])
    rw [hφeq] at hcoc
    have htf1 := (hTFBase a (H a (x, ζ)) (hEllIn x a ζ hx hlt).1).2 (alphaFree a x) (c_freeBall r x hx a)
    have htf2 := (hTFBase (!a) (H (!a) (x, ζ⁻¹)) hout.2.2.1).2 (alphaFree (!a) x) (c_freeBall r x hx (!a))
    have hl1 := c_lam_ne_zero hAtlas hLamBundle a (!a) _ hO
    have hl2 := c_lam_ne_zero hAtlas hLamBundle (!a) i _ hi2
    have hl3 := c_lam_ne_zero hAtlas hLamBundle a i _ hi1
    dsimp only [cKBase]
    rw [← hcoc, hL]
    field_simp [htf1, htf2, hne, hl1, hl2, hl3]
  refine ⟨fun a ζ i hlt hi => ?_, fun a ζ i hgt hi => ?_⟩
  · unfold cKCal; split_ifs with hle
    · rfl
    · exact (hkAnn a ζ i hlt (by linarith) hi).symm
  · unfold cKCal; split_ifs with hle
    · exact hkAnn a ζ i (by linarith) hgt hi
    · rfl

private theorem c_tFactor_differentiableAt
    (r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hUopen : ∀ a, IsOpen (U a))
    (hTFDiff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (a : Bool) (lam₀ : Fin 2 → ℂ) (z : Fin 3 → ℂ)
    (hlam : lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r)) (hz : z ∈ U a) :
    DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2) (lam₀, z) :=
  (hTFDiff a (lam₀, z) ⟨hlam, hz⟩).differentiableAt
    ((isOpen_ball.prod (hUopen a)).mem_nhds ⟨hlam, hz⟩)

private theorem c_kCal_diff
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFDiff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hTFBase : ∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamBundle : IsHoloLineBundle U O φ lam)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) :
    ∀ a i, DifferentiableOn ℂ (fun ζ => cKCal lam tFactor H x a ζ i)
      {ζ | AtlasInChart O (ℓ x a ζ) i} := by
  obtain ⟨hk_lt, hk_gt⟩ := c_kCal_formulas h E R₀ r U O φ Ψ H Γ ℓ tFactor lam hQuot
    hTFBase hLamBundle hLamSlice x hx
  have hInLt := c_inChart_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInGt := c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hOut := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  intro a i ζ₀ hζ₀
  by_cases hlt : ‖ζ₀‖ < 4 / 3
  · have hO := (hInLt a ζ₀ i hlt hζ₀).1
    have hU := (hEllIn x a ζ₀ hx hlt).1
    have hdH : DifferentiableAt ℂ (fun ζ => H a (x, ζ)) ζ₀ :=
      ((hHSpec a).1 (x, ζ₀) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
        (g := H a) ζ₀ ((differentiableAt_const x).prodMk (c_diff_id ζ₀))
    have hOpen : IsOpen {ζ : ℂ | ‖ζ‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
    have hNearIn : ∀ᶠ ζ in 𝓝 ζ₀, ‖ζ‖ < 4 / 3 ∧ H a (x, ζ) ∈ O a i :=
      Filter.inter_mem (hOpen.mem_nhds hlt) (hdH.continuousAt ((hAtlas.2.1 a i).1.mem_nhds hO))
    have hNearEq : (fun ζ => cKCal lam tFactor H x a ζ i) =ᶠ[𝓝 ζ₀]
        (fun ζ => (lam a i (H a (x, ζ)))⁻¹ * cKBase tFactor H x a ζ) := by
      filter_upwards [hNearIn] with ζ hζ
      have hin := hEllIn x a ζ hx hζ.1
      have hmem : atlasCoord φ (ℓ x a ζ) a ∈ O a i := by rw [hin.2.2]; exact hζ.2
      have hInI : AtlasInChart O (ℓ x a ζ) i :=
        (hAtlas.2.2.2.2.2.2.1 (ℓ x a ζ).1 a i (ℓ x a ζ).2 hin.2.1 hmem).1
      exact hk_lt a ζ i hζ.1 hInI
    have hdLam : DifferentiableAt ℂ (fun ζ => lam a i (H a (x, ζ))) ζ₀ :=
      ((hLamBundle.1 a i).differentiableAt ((hAtlas.2.1 a i).1.mem_nhds hO)).comp ζ₀ hdH
    have hdT := c_tFactor_differentiableAt r U tFactor hAtlas.1 hTFDiff a
      (alphaFree a x) (H a (x, ζ₀)) (c_freeBall r x hx a) hU
    have hdTF : DifferentiableAt ℂ (fun ζ => tFactor a (alphaFree a x) (H a (x, ζ))) ζ₀ :=
      hdT.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2) ζ₀
        ((differentiableAt_const (alphaFree a x)).prodMk hdH)
    have htfNe := (hTFBase a (H a (x, ζ₀)) hU).2 (alphaFree a x) (c_freeBall r x hx a)
    exact (((hdLam.inv (c_lam_ne_zero hAtlas hLamBundle a i _ hO)).mul
      (hdTF.inv htfNe)).congr_of_eventuallyEq hNearEq).differentiableWithinAt
  · have hgt : 3 / 4 < ‖ζ₀‖ := by linarith
    obtain ⟨hne, hinv, hU, _, _⟩ := hOut a ζ₀ hgt
    have hO := (hInGt a ζ₀ i hgt hζ₀).1
    have hdH : DifferentiableAt ℂ (fun ζ => H (!a) (x, ζ⁻¹)) ζ₀ :=
      ((hHSpec (!a)).1 (x, ζ₀⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
        (g := H (!a)) ζ₀ ((differentiableAt_const x).prodMk ((c_diff_id ζ₀).inv hne))
    have hOpen : IsOpen {ζ : ℂ | 3 / 4 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
    have hNearIn : ∀ᶠ ζ in 𝓝 ζ₀, 3 / 4 < ‖ζ‖ ∧ H (!a) (x, ζ⁻¹) ∈ O (!a) i :=
      Filter.inter_mem (hOpen.mem_nhds hgt) (hdH.continuousAt ((hAtlas.2.1 (!a) i).1.mem_nhds hO))
    have hNearEq : (fun ζ => cKCal lam tFactor H x a ζ i) =ᶠ[𝓝 ζ₀]
        (fun ζ => (lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * cKBase tFactor H x (!a) ζ⁻¹)) := by
      filter_upwards [hNearIn] with ζ hζ
      have hout := hOut a ζ hζ.1
      have hmem : atlasCoord φ (ℓ x a ζ) (!a) ∈ O (!a) i := by rw [hout.2.2.2.2]; exact hζ.2
      have hInI : AtlasInChart O (ℓ x a ζ) i :=
        (hAtlas.2.2.2.2.2.2.1 (ℓ x a ζ).1 (!a) i (ℓ x a ζ).2 hout.2.2.2.1 hmem).1
      exact hk_gt a ζ i hζ.1 hInI
    have hdLam : DifferentiableAt ℂ (fun ζ => lam (!a) i (H (!a) (x, ζ⁻¹))) ζ₀ :=
      ((hLamBundle.1 (!a) i).differentiableAt ((hAtlas.2.1 (!a) i).1.mem_nhds hO)).comp ζ₀ hdH
    have hdT := c_tFactor_differentiableAt r U tFactor hAtlas.1 hTFDiff (!a)
      (alphaFree (!a) x) (H (!a) (x, ζ₀⁻¹)) (c_freeBall r x hx (!a)) hU
    have hdTF : DifferentiableAt ℂ (fun ζ => tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹))) ζ₀ :=
      hdT.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor (!a) q.1 q.2) ζ₀
        ((differentiableAt_const (alphaFree (!a) x)).prodMk hdH)
    have htfNe := (hTFBase (!a) (H (!a) (x, ζ₀⁻¹)) hU).2 (alphaFree (!a) x) (c_freeBall r x hx (!a))
    exact (((hdLam.inv (c_lam_ne_zero hAtlas hLamBundle (!a) i _ hO)).mul
      ((c_diff_id ζ₀).mul (hdTF.inv htfNe))).congr_of_eventuallyEq hNearEq).differentiableWithinAt

private theorem c_kCal_spec
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFDiff : ∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a))
    (hTFBase : ∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamBundle : IsHoloLineBundle U O φ lam)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (hTauTrans : ∀ i j, ∀ y ∈ O i j, ∀ w,
      τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w)
    (hTauDescent : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
      tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
        τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W))
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) :
    IsLineCentralCalibration O φ lam τ (ℓ x) (cKCal lam tFactor H x) := by
  obtain ⟨hk_lt, hk_gt⟩ := c_kCal_formulas h E R₀ r U O φ Ψ H Γ ℓ tFactor lam hQuot
    hTFBase hLamBundle hLamSlice x hx
  have hInLt := c_inChart_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInGt := c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hOut := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hHolLt := c_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hHolGt := c_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hDiff := c_kCal_diff h E R₀ r U O φ Ψ H Γ ℓ tFactor lam hQuot hTFDiff hTFBase
    hLamBundle hLamSlice x hx
  obtain ⟨_, _, hAtlas, _, _, _, ⟨_, _, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  refine ⟨hDiff, ?_, ?_, ?_, ?_⟩
  · -- Chart transition
    intro a ζ i j hi hj
    by_cases hlt : ‖ζ‖ < 4 / 3
    · rw [hk_lt a ζ i hlt hi, hk_lt a ζ j hlt hj, (hInLt a ζ i hlt hi).2]
      have hcoc := hLamBundle.2.2 a i j (H a (x, ζ)) (hInLt a ζ i hlt hi).1
        (by rw [← (hInLt a ζ i hlt hi).2]; exact (c_atlasInChart_transition hAtlas hi hj).1)
      rw [← hcoc, mul_inv]; ring
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      rw [hk_gt a ζ i hgt hi, hk_gt a ζ j hgt hj, (hInGt a ζ i hgt hi).2]
      have hcoc := hLamBundle.2.2 (!a) i j (H (!a) (x, ζ⁻¹)) (hInGt a ζ i hgt hi).1
        (by rw [← (hInGt a ζ i hgt hi).2]; exact (c_atlasInChart_transition hAtlas hi hj).1)
      rw [← hcoc, mul_inv]; ring
  · -- `ℙ¹` overlap
    intro ζ i hne h1 h2
    by_cases hle : ‖ζ‖ ≤ 1
    · have hlt : ‖ζ‖ < 4 / 3 := by linarith
      have hgt : 3 / 4 < ‖ζ⁻¹‖ := by
        rw [norm_inv]
        have hge1 : 1 ≤ ‖ζ‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr hle
        linarith
      rw [hk_lt false ζ i hlt h1, hk_gt true ζ⁻¹ i hgt h2]
      simp only [Bool.not_true, inv_inv]
      field_simp [hne]
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hlt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; linarith [inv_lt_one_of_one_lt₀ (a := ‖ζ‖) (by linarith)]
      rw [hk_gt false ζ i hgt h1, hk_lt true ζ⁻¹ i hlt h2]
      simp only [Bool.not_false]
      ring
  · -- Nowhere zero
    intro a ζ i hi
    by_cases hlt : ‖ζ‖ < 4 / 3
    · rw [hk_lt a ζ i hlt hi]
      have htf := (hTFBase a (H a (x, ζ)) (hEllIn x a ζ hx hlt).1).2 (alphaFree a x) (c_freeBall r x hx a)
      exact mul_ne_zero (inv_ne_zero (c_lam_ne_zero hAtlas hLamBundle a i _ (hInLt a ζ i hlt hi).1))
        (inv_ne_zero htf)
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      obtain ⟨hne, _, hU, _, _⟩ := hOut a ζ hgt
      rw [hk_gt a ζ i hgt hi]
      have htf := (hTFBase (!a) (H (!a) (x, ζ⁻¹)) hU).2 (alphaFree (!a) x) (c_freeBall r x hx (!a))
      exact mul_ne_zero (inv_ne_zero (c_lam_ne_zero hAtlas hLamBundle (!a) i _ (hInGt a ζ i hgt hi).1))
        (mul_ne_zero hne (inv_ne_zero htf))
  · -- Central calibration `k^2 τ(curveVel) = ±1`
    intro a ζ i hi
    by_cases hlt : ‖ζ‖ < 4 / 3
    · have hin := hEllIn x a ζ hx hlt
      have hO := (hInLt a ζ i hlt hi).1
      have hcr := hHolLt a ζ hlt
      have hvel : curveVel φ (ℓ x) a ζ i = fderiv ℂ (φ a i) (H a (x, ζ)) (fderiv ℂ (H a) (x, ζ) (0, 1)) := by
        have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ a i hcr.1 hi
        rw [hin.2.2] at hc
        change curveVel φ (ℓ x) a ζ i = fderiv ℂ (φ a i) (H a (x, ζ)) (curveVel φ (ℓ x) a ζ a) at hc
        rwa [hcr.2] at hc
      rw [hk_lt a ζ i hlt hi, (hInLt a ζ i hlt hi).2, hvel, hTauTrans a i (H a (x, ζ)) hO]
      have hΓeq : Γ a (alphaFree a x) (H a (x, ζ)) = (x, ζ) :=
        (hHSpec a).2.2.2.1 (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith))
      have hDesc := hTauDescent a (H a (x, ζ)) hin.1 (alphaFree a x) (c_freeBall r x hx a) (0, 1)
      rw [hΓeq] at hDesc
      rw [← hDesc]
      have hTheta : alphaThetaForm h E a (x, ζ) (0, 1) = if a then (1 : ℂ) else -1 := by
        unfold alphaThetaForm primedSpinConnDir
        have hB0 : (∑ m : Index, (0 : Point) m • primedSpinConn h E x m) = 0 := by simp
        rw [hB0]; cases a <;> simp [c_alphaSpinQuad_eq]
      have htf := (hTFBase a (H a (x, ζ)) hin.1).2 (alphaFree a x) (c_freeBall r x hx a)
      have hln := c_lam_ne_zero hAtlas hLamBundle a i _ hO
      dsimp only [cKBase]
      rw [hTheta]
      field_simp [htf, hln]
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      obtain ⟨hne, hinv, hU, _, hCoord⟩ := hOut a ζ hgt
      have hO := (hInGt a ζ i hgt hi).1
      have hcr := hHolGt a ζ hgt
      have hvel : curveVel φ (ℓ x) a ζ i =
          (-((ζ ^ 2)⁻¹)) • fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1)) := by
        have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ (!a) i hcr.1 hi
        rw [hCoord] at hc
        change curveVel φ (ℓ x) a ζ i = fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (curveVel φ (ℓ x) a ζ (!a)) at hc
        rw [hcr.2, map_smul] at hc
        exact hc
      rw [hk_gt a ζ i hgt hi, (hInGt a ζ i hgt hi).2, hvel, map_smul, smul_eq_mul,
        hTauTrans (!a) i (H (!a) (x, ζ⁻¹)) hO]
      have hΓeq : Γ (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)) = (x, ζ⁻¹) :=
        (hHSpec (!a)).2.2.2.1 (x, ζ⁻¹) hx (mem_ball_zero_iff.mpr (by linarith))
      have hDesc := hTauDescent (!a) (H (!a) (x, ζ⁻¹)) hU (alphaFree (!a) x) (c_freeBall r x hx (!a)) (0, 1)
      rw [hΓeq] at hDesc
      rw [← hDesc]
      have hTheta : alphaThetaForm h E (!a) (x, ζ⁻¹) (0, 1) = if !a then (1 : ℂ) else -1 := by
        unfold alphaThetaForm primedSpinConnDir
        have hB0 : (∑ m : Index, (0 : Point) m • primedSpinConn h E x m) = 0 := by simp
        rw [hB0]; cases a <;> simp [c_alphaSpinQuad_eq]
      have htf := (hTFBase (!a) (H (!a) (x, ζ⁻¹)) hU).2 (alphaFree (!a) x) (c_freeBall r x hx (!a))
      have hln := c_lam_ne_zero hAtlas hLamBundle (!a) i _ hO
      dsimp only [cKBase]
      rw [hTheta]
      generalize H (!a) (x, ζ⁻¹) = w at htf hln ⊢
      cases a
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at htf hln ⊢
        field_simp [htf, hln, hne]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htf hln ⊢
        field_simp [htf, hln, hne]

private theorem c_uMark_formulas
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) :
    (∀ A a ζ i, ‖ζ‖ < 4 / 3 → AtlasInChart O (ℓ x a ζ) i →
      cUMark h E φ H x A a ζ i = fderiv ℂ (φ a i) (H a (x, ζ)) (cUBase h E H x A a ζ)) ∧
    (∀ A a ζ i, 3 / 4 < ‖ζ‖ → AtlasInChart O (ℓ x a ζ) i →
      cUMark h E φ H x A a ζ i = fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹)) := by
  have huBaseOverlap (A : SpinIndex) (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖) :
      fderiv ℂ (φ a (!a)) (H a (x, ζ)) (cUBase h E H x A a ζ) = ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹ := by
    have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hVecDiff : cUVec h E x A a ζ -
        ζ⁻¹ • alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec A (alphaDualSpinor (!a)))) =
        ((if a then (1 : ℂ) else -1) * ζ⁻¹) • alphaField h E a A (x, ζ) := by
      have hv : alphaPureSpinVec A (alphaDualSpinor a) - ζ⁻¹ • alphaPureSpinVec A (alphaDualSpinor (!a)) =
          ((if a then (1 : ℂ) else -1) * ζ⁻¹) • (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0) := by
        funext ⟨B, B'⟩
        by_cases hBA : B = A
        · subst hBA
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, alphaPureSpinVec, ↓reduceIte]
          exact c_alphaDual_overlap a ζ hne B'
        · simp [alphaPureSpinVec, hBA]
      unfold cUVec
      rw [← c_alphaHorizLift_smul, ← c_alphaHorizLift_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
        hv, Matrix.mulVec_smul, c_alphaHorizLift_smul]
      rfl
    have hHkill : fderiv ℂ (H a) (x, ζ) (cUVec h E x A a ζ) =
        ζ⁻¹ • fderiv ℂ (H a) (x, ζ)
          (alphaHorizLift h E a (x, ζ) ((E x).mulVec (alphaPureSpinVec A (alphaDualSpinor (!a))))) := by
      have h0 := congrArg (fderiv ℂ (H a) (x, ζ)) hVecDiff
      rw [map_sub, map_smul, map_smul, c_alphaField_ker h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt A,
        smul_zero] at h0
      exact sub_eq_zero.mp h0
    unfold cUBase
    rw [hHkill, map_smul, c_H_swap_fderiv h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt hgt,
      c_alphaHorizLift_swap h E a x _ ζ hne]
    rfl
  have huAnn (A : SpinIndex) (a : Bool) (ζ : ℂ) (i : Bool) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖)
      (hi : AtlasInChart O (ℓ x a ζ) i) :
      fderiv ℂ (φ a i) (H a (x, ζ)) (cUBase h E H x A a ζ) =
        fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹) := by
    obtain ⟨_, _, hO, hφeq⟩ := c_ell_ann h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt hgt
    have hi2 := (c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ i hgt hi).1
    obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, _, _, _, _⟩ := hQuot
    have hcomp := c_fderiv_phi_comp hAtlas a (!a) i hO (by rwa [hφeq])
    have hv := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (cUBase h E H x A a ζ)) hcomp.symm
    rw [ContinuousLinearMap.comp_apply, hφeq, huBaseOverlap A a ζ hlt hgt] at hv
    exact hv
  refine ⟨fun A a ζ i hlt hi => ?_, fun A a ζ i hgt hi => ?_⟩
  · unfold cUMark; split_ifs with hle
    · rfl
    · exact (huAnn A a ζ i hlt (by linarith) hi).symm
  · unfold cUMark; split_ifs with hle
    · exact huAnn A a ζ i (by linarith) hgt hi
    · rfl

private theorem c_uMark_section
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (A : SpinIndex) :
    IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) (-1) (cUMark h E φ H x A) := by
  have hφAn := c_phi_analyticOnNhd h E R₀ r U O φ Ψ H Γ ℓ hQuot
  obtain ⟨hu_lt, hu_gt⟩ := c_uMark_formulas h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInLt := c_inChart_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInGt := c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hOut := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  refine ⟨?_, ?_, ?_⟩
  · -- Differentiability
    intro a i ζ₀ hζ₀
    have huVecDiff (b : Bool) (η₀ : ℂ) : DifferentiableAt ℂ (fun η => cUVec h E x A b η) η₀ := by
      refine (differentiableAt_const _).prodMk ?_
      change DifferentiableAt ℂ (fun η => (cUVec h E x A b η).2) η₀
      let B := primedSpinConnDir h E x ((E x).mulVec (alphaPureSpinVec A (alphaDualSpinor b)))
      have hf : (fun η => (cUVec h E x A b η).2) = fun η =>
          (if b then (-1 : ℂ) else 1) *
            (if b then -B 1 0 + (B 1 1 - B 0 0) * η + B 0 1 * (η * η)
              else B 0 1 + (B 1 1 - B 0 0) * η - B 1 0 * (η * η)) :=
        funext (fun η => by
          change (if b then (-1 : ℂ) else 1) * alphaSpinQuad B b η = _
          rw [c_alphaSpinQuad_eq, pow_two])
      rw [hf]
      cases b
      · exact (((differentiableAt_const _).add ((differentiableAt_const _).mul (c_diff_id η₀))).sub
          ((differentiableAt_const _).mul ((c_diff_id η₀).mul (c_diff_id η₀)))).const_mul _
      · exact (((differentiableAt_const _).add ((differentiableAt_const _).mul (c_diff_id η₀))).add
          ((differentiableAt_const _).mul ((c_diff_id η₀).mul (c_diff_id η₀)))).const_mul _
    have huBaseDiff (b : Bool) (η₀ : ℂ) (hη₀ : ‖η₀‖ < 4 / 3) :
        DifferentiableAt ℂ (fun η => cUBase h E H x A b η) η₀ := by
      have hdFH : DifferentiableAt ℂ (fun η => fderiv ℂ (H b) (x, η)) η₀ :=
        ((hHSpec b).1.fderiv (x, η₀) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
          (g := fderiv ℂ (H b)) η₀ ((differentiableAt_const x).prodMk (c_diff_id η₀))
      exact hdFH.clm_apply (huVecDiff b η₀)
    by_cases hlt : ‖ζ₀‖ < 4 / 3
    · have hO := (hInLt a ζ₀ i hlt hζ₀).1
      have hdH : DifferentiableAt ℂ (fun ζ => H a (x, ζ)) ζ₀ :=
        ((hHSpec a).1 (x, ζ₀) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
          (g := H a) ζ₀ ((differentiableAt_const x).prodMk (c_diff_id ζ₀))
      have hOpen : IsOpen {ζ : ℂ | ‖ζ‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
      have hNearIn : ∀ᶠ ζ in 𝓝 ζ₀, ‖ζ‖ < 4 / 3 ∧ H a (x, ζ) ∈ O a i :=
        Filter.inter_mem (hOpen.mem_nhds hlt) (hdH.continuousAt ((hAtlas.2.1 a i).1.mem_nhds hO))
      have hNearEq : (fun ζ => cUMark h E φ H x A a ζ i) =ᶠ[𝓝 ζ₀]
          (fun ζ => fderiv ℂ (φ a i) (H a (x, ζ)) (cUBase h E H x A a ζ)) := by
        filter_upwards [hNearIn] with ζ hζ
        have hin := hEllIn x a ζ hx hζ.1
        have hmem : atlasCoord φ (ℓ x a ζ) a ∈ O a i := by rw [hin.2.2]; exact hζ.2
        have hInI : AtlasInChart O (ℓ x a ζ) i :=
          (hAtlas.2.2.2.2.2.2.1 (ℓ x a ζ).1 a i (ℓ x a ζ).2 hin.2.1 hmem).1
        exact hu_lt A a ζ i hζ.1 hInI
      have hdDφ : DifferentiableAt ℂ (fun ζ => fderiv ℂ (φ a i) (H a (x, ζ))) ζ₀ :=
        ((hφAn a i).fderiv (H a (x, ζ₀)) hO).differentiableAt.comp (g := fderiv ℂ (φ a i)) ζ₀ hdH
      exact ((hdDφ.clm_apply (huBaseDiff a ζ₀ hlt)).congr_of_eventuallyEq hNearEq).differentiableWithinAt
    · have hgt : 3 / 4 < ‖ζ₀‖ := by linarith
      obtain ⟨hne, hinv, _, _, _⟩ := hOut a ζ₀ hgt
      have hO := (hInGt a ζ₀ i hgt hζ₀).1
      have hdH : DifferentiableAt ℂ (fun ζ => H (!a) (x, ζ⁻¹)) ζ₀ :=
        ((hHSpec (!a)).1 (x, ζ₀⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
          (g := H (!a)) ζ₀ ((differentiableAt_const x).prodMk ((c_diff_id ζ₀).inv hne))
      have hOpen : IsOpen {ζ : ℂ | 3 / 4 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
      have hNearIn : ∀ᶠ ζ in 𝓝 ζ₀, 3 / 4 < ‖ζ‖ ∧ H (!a) (x, ζ⁻¹) ∈ O (!a) i :=
        Filter.inter_mem (hOpen.mem_nhds hgt) (hdH.continuousAt ((hAtlas.2.1 (!a) i).1.mem_nhds hO))
      have hNearEq : (fun ζ => cUMark h E φ H x A a ζ i) =ᶠ[𝓝 ζ₀]
          (fun ζ => fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹)) := by
        filter_upwards [hNearIn] with ζ hζ
        have hout := hOut a ζ hζ.1
        have hmem : atlasCoord φ (ℓ x a ζ) (!a) ∈ O (!a) i := by rw [hout.2.2.2.2]; exact hζ.2
        have hInI : AtlasInChart O (ℓ x a ζ) i :=
          (hAtlas.2.2.2.2.2.2.1 (ℓ x a ζ).1 (!a) i (ℓ x a ζ).2 hout.2.2.2.1 hmem).1
        exact hu_gt A a ζ i hζ.1 hInI
      have hdDφ : DifferentiableAt ℂ (fun ζ => fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹))) ζ₀ :=
        ((hφAn (!a) i).fderiv (H (!a) (x, ζ₀⁻¹)) hO).differentiableAt.comp (g := fderiv ℂ (φ (!a) i)) ζ₀ hdH
      have hdU : DifferentiableAt ℂ (fun ζ => ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹) ζ₀ :=
        ((c_diff_id ζ₀).inv hne).smul ((huBaseDiff (!a) ζ₀⁻¹ hinv).comp ζ₀ ((c_diff_id ζ₀).inv hne))
      exact ((hdDφ.clm_apply hdU).congr_of_eventuallyEq hNearEq).differentiableWithinAt
  · -- Chart transition
    intro a ζ i j hi hj
    dsimp only
    rw [transJac, LinearMap.toMatrix'_mulVec]
    change cUMark h E φ H x A a ζ j = fderiv ℂ (φ i j) (atlasCoord φ (ℓ x a ζ) i) (cUMark h E φ H x A a ζ i)
    by_cases hlt : ‖ζ‖ < 4 / 3
    · rw [hu_lt A a ζ i hlt hi, hu_lt A a ζ j hlt hj, (hInLt a ζ i hlt hi).2]
      have hcomp := c_fderiv_phi_comp hAtlas a i j (hInLt a ζ i hlt hi).1
        (by rw [← (hInLt a ζ i hlt hi).2]; exact (c_atlasInChart_transition hAtlas hi hj).1)
      exact (congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (cUBase h E H x A a ζ)) hcomp).symm
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      rw [hu_gt A a ζ i hgt hi, hu_gt A a ζ j hgt hj, (hInGt a ζ i hgt hi).2]
      have hcomp := c_fderiv_phi_comp hAtlas (!a) i j (hInGt a ζ i hgt hi).1
        (by rw [← (hInGt a ζ i hgt hi).2]; exact (c_atlasInChart_transition hAtlas hi hj).1)
      exact (congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) =>
        L (ζ⁻¹ • cUBase h E H x A (!a) ζ⁻¹)) hcomp).symm
  · -- `ℙ¹` twist
    intro ζ i hne h1 h2
    rw [zpow_neg_one]
    by_cases hle : ‖ζ‖ ≤ 1
    · have hlt : ‖ζ‖ < 4 / 3 := by linarith
      have hgt : 3 / 4 < ‖ζ⁻¹‖ := by
        rw [norm_inv]
        have hge1 : 1 ≤ ‖ζ‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr hle
        linarith
      rw [hu_lt A false ζ i hlt h1, hu_gt A true ζ⁻¹ i hgt h2]
      simp only [Bool.not_true, inv_inv, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hlt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; linarith [inv_lt_one_of_one_lt₀ (a := ‖ζ‖) (by linarith)]
      rw [hu_gt A false ζ i hgt h1, hu_lt A true ζ⁻¹ i hlt h2]
      simp only [Bool.not_false, map_smul]

private theorem c_rootCal_spec
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK : Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (hTFBase : ∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hLamBundle : IsHoloLineBundle U O φ lam)
    (hLamSlice : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
      lam a (!a) z =
        tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
          (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (hAKTrans : ∀ i j, ∀ y ∈ O i j,
      aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y)
    (hAKDescent : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
      tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
        aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
          fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (hdetE : (E x).det ≠ 0)
    (m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ)) (hm0 : m 0 = ℓ x) :
    IsOrdinaryRootCalibration O φ m aK (cKCal lam tFactor H x) (cUMark h E φ H x) := by
  obtain ⟨hk_lt, hk_gt⟩ := c_kCal_formulas h E R₀ r U O φ Ψ H Γ ℓ tFactor lam hQuot
    hTFBase hLamBundle hLamSlice x hx
  obtain ⟨hu_lt, hu_gt⟩ := c_uMark_formulas h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInLt := c_inChart_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hInGt := c_inChart_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hOut := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hHolLt := c_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hHolGt := c_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  obtain ⟨_, _, hAtlas, _, _, _, ⟨_, _, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  intro a ζ i hi
  rw [hm0] at hi ⊢
  by_cases hlt : ‖ζ‖ < 4 / 3
  · have hin := hEllIn x a ζ hx hlt
    have hO := (hInLt a ζ i hlt hi).1
    have hcr := hHolLt a ζ hlt
    have hvel : (if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (φ a i) (H a (x, ζ)) (fderiv ℂ (H a) (x, ζ) (0, if a then (1 : ℂ) else -1)) := by
      have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ a i hcr.1 hi
      rw [hin.2.2] at hc
      change curveVel φ (ℓ x) a ζ i = fderiv ℂ (φ a i) (H a (x, ζ)) (curveVel φ (ℓ x) a ζ a) at hc
      rw [hcr.2] at hc
      have hsm : ((0 : Point), if a then (1 : ℂ) else -1) = (if a then (1 : ℂ) else -1) • ((0 : Point), (1 : ℂ)) := by
        cases a <;> apply Prod.ext <;> simp
      rw [hsm, map_smul, map_smul, hc]
    rw [hk_lt a ζ i hlt hi, hu_lt 0 a ζ i hlt hi, hu_lt 1 a ζ i hlt hi,
      (hInLt a ζ i hlt hi).2, hvel, c_mat_trans_det (φ a i) (H a (x, ζ))]
    have hΓeq : Γ a (alphaFree a x) (H a (x, ζ)) = (x, ζ) :=
      (hHSpec a).2.2.2.1 (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith))
    have hDesc := hAKDescent a (H a (x, ζ)) hin.1 (alphaFree a x) (c_freeBall r x hx a)
      (0, if a then (1 : ℂ) else -1) (cUVec h E x 0 a ζ) (cUVec h E x 1 a ζ)
    rw [hΓeq] at hDesc
    have hTr := hAKTrans a i (H a (x, ζ)) hO
    have h3 := c_alphaThreeForm_calibration h E a x ζ hdetE
    have htf := (hTFBase a (H a (x, ζ)) hin.1).2 (alphaFree a x) (c_freeBall r x hx a)
    have hln := c_lam_ne_zero hAtlas hLamBundle a i _ hO
    dsimp only [cKBase, cUBase]
    calc
      aK i (φ a i (H a (x, ζ))) * ((lam a i (H a (x, ζ)))⁻¹ * (tFactor a (alphaFree a x) (H a (x, ζ)))⁻¹) ^ 4 *
          ((Matrix.of ![fderiv ℂ (H a) (x, ζ) (0, if a then (1 : ℂ) else -1),
            fderiv ℂ (H a) (x, ζ) (cUVec h E x 0 a ζ), fderiv ℂ (H a) (x, ζ) (cUVec h E x 1 a ζ)]).det *
            (transJac (φ a i) (H a (x, ζ))).det)
        = (aK i (φ a i (H a (x, ζ))) * (transJac (φ a i) (H a (x, ζ))).det) *
            ((lam a i (H a (x, ζ)))⁻¹ * (tFactor a (alphaFree a x) (H a (x, ζ)))⁻¹) ^ 4 *
            (Matrix.of ![fderiv ℂ (H a) (x, ζ) (0, if a then (1 : ℂ) else -1),
              fderiv ℂ (H a) (x, ζ) (cUVec h E x 0 a ζ), fderiv ℂ (H a) (x, ζ) (cUVec h E x 1 a ζ)]).det := by ring
      _ = (lam a i (H a (x, ζ)) ^ 4 * ((lam a i (H a (x, ζ)))⁻¹ * (tFactor a (alphaFree a x) (H a (x, ζ)))⁻¹) ^ 4) *
            (aK a (H a (x, ζ)) * (Matrix.of ![fderiv ℂ (H a) (x, ζ) (0, if a then (1 : ℂ) else -1),
              fderiv ℂ (H a) (x, ζ) (cUVec h E x 0 a ζ), fderiv ℂ (H a) (x, ζ) (cUVec h E x 1 a ζ)]).det) := by
            rw [hTr]; ring
      _ = (lam a i (H a (x, ζ)) ^ 4 * ((lam a i (H a (x, ζ)))⁻¹ * (tFactor a (alphaFree a x) (H a (x, ζ)))⁻¹) ^ 4) *
            (tFactor a (alphaFree a x) (H a (x, ζ)) ^ 4 * 1) := by
            rw [← hDesc]; exact congrArg (fun q => _ * (tFactor a (alphaFree a x) (H a (x, ζ)) ^ 4 * q)) h3
      _ = 1 := by field_simp [htf, hln]
  · have hgt : 3 / 4 < ‖ζ‖ := by linarith
    obtain ⟨hne, hinv, hU, _, hCoord⟩ := hOut a ζ hgt
    have hO := (hInGt a ζ i hgt hi).1
    have hcr := hHolGt a ζ hgt
    have hvel : (if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ i =
        fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹))
          (((ζ ^ 2)⁻¹) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1)) := by
      have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ (!a) i hcr.1 hi
      rw [hCoord] at hc
      change curveVel φ (ℓ x) a ζ i = fderiv ℂ (φ (!a) i) (H (!a) (x, ζ⁻¹)) (curveVel φ (ℓ x) a ζ (!a)) at hc
      rw [hcr.2, map_smul] at hc
      have hsm : ((0 : Point), if !a then (1 : ℂ) else -1) =
          (if !a then (1 : ℂ) else -1) • ((0 : Point), (1 : ℂ)) := by
        cases a <;> apply Prod.ext <;> simp
      rw [hsm, map_smul, map_smul, map_smul, smul_smul]
      have hsgn : (ζ ^ 2)⁻¹ * (if !a then (1 : ℂ) else -1) = (if a then (1 : ℂ) else -1) * (-((ζ ^ 2)⁻¹)) := by
        cases a <;> simp
      rw [hsgn, ← smul_smul, ← hc]
    rw [hk_gt a ζ i hgt hi, hu_gt 0 a ζ i hgt hi, hu_gt 1 a ζ i hgt hi,
      (hInGt a ζ i hgt hi).2, hvel, c_mat_trans_det (φ (!a) i) (H (!a) (x, ζ⁻¹))]
    have hScaleDet :
        (Matrix.of ![((ζ ^ 2)⁻¹) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
          ζ⁻¹ • cUBase h E H x 0 (!a) ζ⁻¹, ζ⁻¹ • cUBase h E H x 1 (!a) ζ⁻¹]).det =
        (ζ ^ 4)⁻¹ * (Matrix.of ![fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
          cUBase h E H x 0 (!a) ζ⁻¹, cUBase h E H x 1 (!a) ζ⁻¹]).det := by
      have hM : Matrix.of ![((ζ ^ 2)⁻¹) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
            ζ⁻¹ • cUBase h E H x 0 (!a) ζ⁻¹, ζ⁻¹ • cUBase h E H x 1 (!a) ζ⁻¹] =
          Matrix.diagonal ![(ζ ^ 2)⁻¹, ζ⁻¹, ζ⁻¹] *
            Matrix.of ![fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
              cUBase h E H x 0 (!a) ζ⁻¹, cUBase h E H x 1 (!a) ζ⁻¹] := by
        ext r c
        rw [Matrix.diagonal_mul]
        fin_cases r <;> simp
      rw [hM, Matrix.det_mul, Matrix.det_diagonal]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hne]
    rw [hScaleDet]
    have hΓeq : Γ (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)) = (x, ζ⁻¹) :=
      (hHSpec (!a)).2.2.2.1 (x, ζ⁻¹) hx (mem_ball_zero_iff.mpr (by linarith))
    have hDesc := hAKDescent (!a) (H (!a) (x, ζ⁻¹)) hU (alphaFree (!a) x) (c_freeBall r x hx (!a))
      (0, if !a then (1 : ℂ) else -1) (cUVec h E x 0 (!a) ζ⁻¹) (cUVec h E x 1 (!a) ζ⁻¹)
    rw [hΓeq] at hDesc
    have hTr := hAKTrans (!a) i (H (!a) (x, ζ⁻¹)) hO
    have h3 := c_alphaThreeForm_calibration h E (!a) x ζ⁻¹ hdetE
    have htf := (hTFBase (!a) (H (!a) (x, ζ⁻¹)) hU).2 (alphaFree (!a) x) (c_freeBall r x hx (!a))
    have hln := c_lam_ne_zero hAtlas hLamBundle (!a) i _ hO
    dsimp only [cKBase, cUBase]
    calc
      aK i (φ (!a) i (H (!a) (x, ζ⁻¹))) *
          ((lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)))⁻¹)) ^ 4 *
          ((ζ ^ 4)⁻¹ * (Matrix.of ![fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
            fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 0 (!a) ζ⁻¹),
            fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 1 (!a) ζ⁻¹)]).det *
            (transJac (φ (!a) i) (H (!a) (x, ζ⁻¹))).det)
        = (aK i (φ (!a) i (H (!a) (x, ζ⁻¹))) * (transJac (φ (!a) i) (H (!a) (x, ζ⁻¹))).det) *
            ((lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)))⁻¹)) ^ 4 *
            (ζ ^ 4)⁻¹ *
            (Matrix.of ![fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
              fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 0 (!a) ζ⁻¹),
              fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 1 (!a) ζ⁻¹)]).det := by ring
      _ = (lam (!a) i (H (!a) (x, ζ⁻¹)) ^ 4 *
            ((lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)))⁻¹)) ^ 4 *
            (ζ ^ 4)⁻¹) *
            (aK (!a) (H (!a) (x, ζ⁻¹)) *
              (Matrix.of ![fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, if !a then (1 : ℂ) else -1),
                fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 0 (!a) ζ⁻¹),
                fderiv ℂ (H (!a)) (x, ζ⁻¹) (cUVec h E x 1 (!a) ζ⁻¹)]).det) := by
            rw [hTr]; ring
      _ = (lam (!a) i (H (!a) (x, ζ⁻¹)) ^ 4 *
            ((lam (!a) i (H (!a) (x, ζ⁻¹)))⁻¹ * (ζ * (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)))⁻¹)) ^ 4 *
            (ζ ^ 4)⁻¹) *
            (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)) ^ 4 * 1) := by
            rw [← hDesc]
            exact congrArg (fun q => _ * (tFactor (!a) (alphaFree (!a) x) (H (!a) (x, ζ⁻¹)) ^ 4 * q)) h3
      _ = 1 := by field_simp [htf, hln, hne]

private theorem c_kodaira_marking_spec
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (Ex : MPt →L[ℂ] MPt) (hEx : ∀ v : MPt, Ex v = (E x).mulVec v)
    (m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ)) (hm : ∀ y a ζ, m y a ζ = ℓ (x + Ex y) a ζ) :
    ∀ (v : MPt) a ζ j, AtlasInChart O (m 0 a ζ) j → ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (m (s • v) a ζ) j) 0 -
        ∑ A, (∑ A', v (A, A') * p1LinearCoeff a ζ A') • cUMark h E φ H x A a ζ j =
          t • curveVel φ (m 0) a ζ j := by
  have hm0 : m 0 = ℓ x := by funext a ζ; rw [hm]; simp
  obtain ⟨hu_lt, hu_gt⟩ := c_uMark_formulas h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hKer := c_alphaField_ker h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hOutAll := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot
  have hHolLt := c_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  have hHolGt := c_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx
  obtain ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  intro v a ζ j hj
  have hBaseDecomp (b : Bool) (η : ℂ) (hη : ‖η‖ < 4 / 3) :
      ∃ t : ℂ, fderiv ℂ (H b) (x, η) (Ex v, 0) -
        ∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff b η A') • cUBase h E H x A b η =
          t • fderiv ℂ (H b) (x, η) (0, 1) := by
    let c := (if b then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E x (Ex v)) b η
    refine ⟨-c, ?_⟩
    have hsplit : ((Ex v, (0 : ℂ)) : Point × ℂ) =
        alphaHorizLift h E b (x, η) (Ex v) + (-c) • ((0 : Point), (1 : ℂ)) := by
      apply Prod.ext
      · simp [alphaHorizLift]
      · change (0 : ℂ) = (if b then (-1 : ℂ) else 1) * alphaSpinQuad (primedSpinConnDir h E x (Ex v)) b η + (-c) * 1
        dsimp only [c]; ring
    have hvdec := c_marking_spinor_decomp v b η
    have hExDec : Ex v =
        (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff b η A') •
          Ex (alphaPureSpinVec A (alphaDualSpinor b))) +
        (∑ A : SpinIndex, (if b then -v (A, 0) else v (A, 1)) • alphaSpaceVec E b A (x, η)) := by
      conv_lhs => rw [hvdec, map_add, map_sum, map_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro A _; rw [map_smul]
      · apply Finset.sum_congr rfl; intro A _; rw [map_smul, hEx]; rfl
    have hLiftDec : alphaHorizLift h E b (x, η) (Ex v) =
        (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff b η A') • cUVec h E x A b η) +
        (∑ A : SpinIndex, (if b then -v (A, 0) else v (A, 1)) • alphaField h E b A (x, η)) := by
      rw [hExDec, c_alphaHorizLift_add]
      congr 1
      · conv_lhs => rw [Fin.sum_univ_two]
        conv_rhs => rw [Fin.sum_univ_two]
        rw [c_alphaHorizLift_add, c_alphaHorizLift_smul, c_alphaHorizLift_smul, hEx, hEx]
        rfl
      · conv_lhs => rw [Fin.sum_univ_two]
        conv_rhs => rw [Fin.sum_univ_two]
        rw [c_alphaHorizLift_add, c_alphaHorizLift_smul, c_alphaHorizLift_smul]
        rfl
    have hdV : fderiv ℂ (H b) (x, η) (Ex v, 0) =
        (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff b η A') • cUBase h E H x A b η) +
        (-c) • fderiv ℂ (H b) (x, η) (0, 1) := by
      rw [hsplit, map_add, map_smul, hLiftDec, map_add, map_sum, map_sum]
      have hkill : (∑ A : SpinIndex, fderiv ℂ (H b) (x, η)
          ((if b then -v (A, 0) else v (A, 1)) • alphaField h E b A (x, η))) = 0 := by
        apply Finset.sum_eq_zero; intro A _
        rw [map_smul, hKer b η hη A, smul_zero]
      rw [hkill, add_zero]
      congr 1
      apply Finset.sum_congr rfl; intro A _; rw [map_smul]; rfl
    rw [hdV, add_sub_cancel_left]
  have hOpenS : IsOpen {s : ℂ | ‖(WithLp.toLp 2 (x + s • Ex v) : EuclideanSpace ℂ Index)‖ < r} :=
    isOpen_lt (c_continuous_toLp2_norm.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have h0S : (0 : ℂ) ∈ {s : ℂ | ‖(WithLp.toLp 2 (x + s • Ex v) : EuclideanSpace ℂ Index)‖ < r} := by
    simpa using hx
  have hj' : AtlasInChart O (ℓ x a ζ) j := by rwa [← hm0]
  by_cases hlt : ‖ζ‖ < 4 / 3
  · have hin := hEllIn x a ζ hx hlt
    have hEqS : (fun s : ℂ => atlasCoord φ (m (s • v) a ζ) a) =ᶠ[𝓝 (0 : ℂ)]
        (fun s : ℂ => H a (x + s • Ex v, ζ)) := by
      filter_upwards [hOpenS.mem_nhds h0S] with s hs
      simpa only [hm, map_smul] using (hEllIn (x + s • Ex v) a ζ hs hlt).2.2
    have hInS : ∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O (m (s • v) a ζ) a := by
      filter_upwards [hOpenS.mem_nhds h0S] with s hs
      simpa only [hm, map_smul] using (hEllIn (x + s • Ex v) a ζ hs hlt).2.1
    have hLine : HasDerivAt (fun s : ℂ => (x + s • Ex v, ζ)) (Ex v, (0 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => x + s • Ex v) ((1 : ℂ) • Ex v) 0 :=
        ((hasDerivAt_id (0 : ℂ)).smul_const (Ex v)).const_add x
      rw [one_smul] at h1
      exact c_hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) ζ)
    have hdH := ((hHSpec a).1 (x, ζ) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
    have hdS := (by simpa only [zero_smul, add_zero] using hdH :
        HasFDerivAt (H a) _ (x + (0 : ℂ) • Ex v, ζ)).comp_hasDerivAt (0 : ℂ) hLine
    have hHolS : IsAtlasHolAt O φ (fun s : ℂ => m (s • v) a ζ) (0 : ℂ) a :=
      ⟨hInS, hdS.differentiableAt.congr_of_eventuallyEq hEqS⟩
    have hdx_a : deriv (fun s : ℂ => atlasCoord φ (m (s • v) a ζ) a) 0 = fderiv ℂ (H a) (x, ζ) (Ex v, 0) :=
      hEqS.deriv_eq.trans hdS.deriv
    have hdx_j := c_deriv_atlasCoord_chart_change hAtlas (fun s => m (s • v) a ζ) (0 : ℂ) a j hHolS
      (by simpa only [zero_smul] using hj)
    simp only [zero_smul, hm0, hin.2.2] at hdx_j
    have hcr := hHolLt a ζ hlt
    have hvel_j : curveVel φ (m 0) a ζ j = fderiv ℂ (φ a j) (H a (x, ζ)) (fderiv ℂ (H a) (x, ζ) (0, 1)) := by
      rw [hm0]
      have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ a j hcr.1 hj'
      rw [hin.2.2] at hc
      change curveVel φ (ℓ x) a ζ j = fderiv ℂ (φ a j) (H a (x, ζ)) (curveVel φ (ℓ x) a ζ a) at hc
      rwa [hcr.2] at hc
    obtain ⟨t, ht⟩ := hBaseDecomp a ζ hlt
    refine ⟨t, ?_⟩
    rw [hdx_j, hdx_a, hvel_j]
    have hsumEq :
        (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') • cUMark h E φ H x A a ζ j) =
        fderiv ℂ (φ a j) (H a (x, ζ))
          (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') • cUBase h E H x A a ζ) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro A _
      rw [hu_lt A a ζ j hlt hj', map_smul]
    rw [hsumEq, ← map_sub, ht, map_smul]
  · have hgt : 3 / 4 < ‖ζ‖ := by linarith
    obtain ⟨hne, hinv, _, _, hCoord⟩ := hOutAll x hx a ζ hgt
    have hEqS : (fun s : ℂ => atlasCoord φ (m (s • v) a ζ) (!a)) =ᶠ[𝓝 (0 : ℂ)]
        (fun s : ℂ => H (!a) (x + s • Ex v, ζ⁻¹)) := by
      filter_upwards [hOpenS.mem_nhds h0S] with s hs
      simpa only [hm, map_smul] using (hOutAll (x + s • Ex v) hs a ζ hgt).2.2.2.2
    have hInS : ∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O (m (s • v) a ζ) (!a) := by
      filter_upwards [hOpenS.mem_nhds h0S] with s hs
      simpa only [hm, map_smul] using (hOutAll (x + s • Ex v) hs a ζ hgt).2.2.2.1
    have hLine : HasDerivAt (fun s : ℂ => (x + s • Ex v, ζ⁻¹)) (Ex v, (0 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => x + s • Ex v) ((1 : ℂ) • Ex v) 0 :=
        ((hasDerivAt_id (0 : ℂ)).smul_const (Ex v)).const_add x
      rw [one_smul] at h1
      exact c_hasDerivAt_prodMk h1 (hasDerivAt_const (0 : ℂ) ζ⁻¹)
    have hdH := ((hHSpec (!a)).1 (x, ζ⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
    have hdS := (by simpa only [zero_smul, add_zero] using hdH :
        HasFDerivAt (H (!a)) _ (x + (0 : ℂ) • Ex v, ζ⁻¹)).comp_hasDerivAt (0 : ℂ) hLine
    have hHolS : IsAtlasHolAt O φ (fun s : ℂ => m (s • v) a ζ) (0 : ℂ) (!a) :=
      ⟨hInS, hdS.differentiableAt.congr_of_eventuallyEq hEqS⟩
    have hdx_b : deriv (fun s : ℂ => atlasCoord φ (m (s • v) a ζ) (!a)) 0 = fderiv ℂ (H (!a)) (x, ζ⁻¹) (Ex v, 0) :=
      hEqS.deriv_eq.trans hdS.deriv
    have hdx_j := c_deriv_atlasCoord_chart_change hAtlas (fun s => m (s • v) a ζ) (0 : ℂ) (!a) j hHolS
      (by simpa only [zero_smul] using hj)
    simp only [zero_smul, hm0, hCoord] at hdx_j
    have hcr := hHolGt a ζ hgt
    have hvel_j : curveVel φ (m 0) a ζ j =
        (-((ζ ^ 2)⁻¹)) • fderiv ℂ (φ (!a) j) (H (!a) (x, ζ⁻¹)) (fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1)) := by
      rw [hm0]
      have hc := c_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ (!a) j hcr.1 hj'
      rw [hCoord] at hc
      change curveVel φ (ℓ x) a ζ j = fderiv ℂ (φ (!a) j) (H (!a) (x, ζ⁻¹)) (curveVel φ (ℓ x) a ζ (!a)) at hc
      rw [hcr.2, map_smul] at hc
      exact hc
    obtain ⟨t', ht'⟩ := hBaseDecomp (!a) ζ⁻¹ hinv
    refine ⟨t' * (-(ζ ^ 2)), ?_⟩
    rw [hdx_j, hdx_b, hvel_j]
    have hsumEq :
        (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') • cUMark h E φ H x A a ζ j) =
        fderiv ℂ (φ (!a) j) (H (!a) (x, ζ⁻¹))
          (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff (!a) ζ⁻¹ A') •
            cUBase h E H x A (!a) ζ⁻¹) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro A _
      rw [hu_gt A a ζ j hgt hj', map_smul, map_smul, smul_smul]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro A' _
      rw [c_p1LinearCoeff_swap a ζ hne A']; ring
    rw [hsumEq, ← map_sub, ht', map_smul, smul_smul]
    congr 1
    field_simp [hne]

/-! ### Part 4: Main theorem `S_7_2_universal_calibration_v1` -/

/-- Proof of `T_7_2_universal_calibration` (Block PB-1b): constructs `(Ex, m, k, u)` at every
point `x ∈ B_r^{L2}` of the short alpha-leaf quotient. -/
theorem S_7_2_universal_calibration_v1 : T_7_2_universal_calibration := by
  intro Λ h ρ E R₀ r U O φ Ψ H Γ ℓ tFactor lam aK τ
    _hNorm hRad _hR₀pos hR₀ρ hQuot
    hTFDiff hTFBase hLamBundle hLamSlice hTauTrans hTauDescent hAKTrans hAKDescent
    x hx
  have hxNorm : ‖x‖ < r := (c_norm_le_norm_toLp2 x).trans_lt hx
  have hxR₀ : x ∈ ball (0 : Point) R₀ := mem_ball_zero_iff.mpr (by linarith [hQuot.1, hQuot.2.1])
  have hxρ : x ∈ ball (0 : Point) ρ := ball_subset_ball hR₀ρ hxR₀
  have hOrtho : (E x)ᵀ * h x * E x = metric := (hRad.2 x hxρ).2.1
  have hdetE : (E x).det ≠ 0 := c_frame_det_ne_zero h E x hOrtho
  -- Linear orthonormal frame `Ex` and reparametrized line family `m`
  let Ex : MPt →L[ℂ] MPt := (Matrix.mulVecLin (E x)).toContinuousLinearMap
  have hEx_apply (v : MPt) : Ex v = (E x).mulVec v := rfl
  have hEx_inj : Function.Injective Ex := by
    intro v₁ v₂ hEq
    have hmul : (E x).mulVec v₁ = (E x).mulVec v₂ := hEq
    have hinv := congrArg (fun w => (E x)⁻¹.mulVec w) hmul
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetE),
      Matrix.one_mulVec] using hinv
  have hEx_ortho (v v' : MPt) :
      ∑ c, ∑ d, Ex v c * h x c d * Ex v' d =
        ∑ c, ∑ d, v c * FixedTangent.metric c d * v' d := by
    have hM (a b : Index) : ∑ c : Index, ∑ d : Index, E x c a * h x c d * E x d b = metric a b := by
      have hm := congrArg (fun M : Matrix Index Index ℂ => M a b) hOrtho
      rw [Finset.sum_comm]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc] using hm
    calc
      ∑ c, ∑ d, Ex v c * h x c d * Ex v' d
        = ∑ c, ∑ d, ∑ a, ∑ b, (E x c a * v a) * h x c d * (E x d b * v' b) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _
          rw [hEx_apply, hEx_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
            Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
      _ = ∑ a, ∑ b, v a * (∑ c, ∑ d, E x c a * h x c d * E x d b) * v' b := by
          trans ∑ c, ∑ a, ∑ d, ∑ b, v a * (E x c a * h x c d * E x d b) * v' b
          · apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro d _
            apply Finset.sum_congr rfl; intro b _
            ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            trans ∑ c, ∑ b, ∑ d, v a * (E x c a * h x c d * E x d b) * v' b
            · apply Finset.sum_congr rfl; intro c _
              rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a, ∑ b, v a * metric a b * v' b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [hM a b]
  let m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ) := fun y a ζ => ℓ (x + Ex y) a ζ
  have hm0 : m 0 = ℓ x := by funext a ζ; dsimp only [m]; simp
  let W : Set MPt := {y : MPt | ‖(WithLp.toLp 2 (x + Ex y) : EuclideanSpace ℂ Index)‖ < r}
  have hWopen : IsOpen W :=
    isOpen_lt (c_continuous_toLp2_norm.comp (continuous_const.add Ex.continuous)) continuous_const
  have hW_nhds : W ∈ 𝓝 (0 : MPt) := hWopen.mem_nhds (by simpa [W] using hx)
  have hEllHol := hQuot.2.2.2.2.2.2.2.2.2.1
  have hLineProps := hQuot.2.2.2.2.2.2.2.2.2.2.2.1
  have hmHol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => m y.1 a y.2) := by
    intro a ⟨y, ζ⟩ ⟨hyW, _⟩
    obtain ⟨j, hIn, hDiff⟩ := hEllHol a (x + Ex y, ζ) ⟨hyW, trivial⟩
    let step : MPt × ℂ → Point × ℂ := fun q => (x + Ex q.1, q.2)
    have hstepDiff : DifferentiableAt ℂ step (y, ζ) :=
      ((differentiableAt_const x).add (Ex.differentiableAt.comp (y, ζ) differentiableAt_fst)).prodMk
        differentiableAt_snd
    refine ⟨j, hstepDiff.continuousAt.tendsto.eventually hIn, ?_⟩
    exact hDiff.comp (g := fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) j) (y, ζ) hstepDiff
  have hmSame : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ, ∃ a' ζ',
      AtlasSame O φ (m y a ζ) (ℓ (x + Ex y) a' ζ') := by
    filter_upwards [hW_nhds] with y hy a ζ
    exact ⟨a, ζ, ((hLineProps (x + Ex y) hy).1 a ζ a ζ).mp (Or.inl ⟨rfl, rfl⟩)⟩
  have hmEmb : IsLineEmbedding O φ (m 0) := by
    rw [hm0]
    refine ⟨fun a ζ a' ζ' hp => ((hLineProps x hx).1 a ζ a' ζ').mp hp,
      fun a ζ a' ζ' hs => ((hLineProps x hx).1 a ζ a' ζ').mpr hs,
      (hLineProps x hx).2.1⟩
  have hkCal : IsLineCentralCalibration O φ lam τ (m 0) (cKCal lam tFactor H x) := by
    rw [hm0]
    exact c_kCal_spec h E R₀ r U O φ Ψ H Γ ℓ tFactor lam τ hQuot
      hTFDiff hTFBase hLamBundle hLamSlice hTauTrans hTauDescent x hx
  have hRootCal : IsOrdinaryRootCalibration O φ m aK (cKCal lam tFactor H x) (cUMark h E φ H x) :=
    c_rootCal_spec h E R₀ r U O φ Ψ H Γ ℓ tFactor lam aK hQuot
      hTFBase hLamBundle hLamSlice hAKTrans hAKDescent x hx hdetE m hm0
  have hLinInd : ∀ a ζ j, AtlasInChart O (m 0 a ζ) j →
      LinearIndependent ℂ ![curveVel φ (m 0) a ζ j, cUMark h E φ H x 0 a ζ j, cUMark h E φ H x 1 a ζ j] := by
    intro a ζ j hj
    have hrc := hRootCal a ζ j hj
    have hdetS : (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (m 0) a ζ j,
        cUMark h E φ H x 0 a ζ j, cUMark h E φ H x 1 a ζ j]).det ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrc; exact zero_ne_one hrc
    have hM : Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (m 0) a ζ j,
          cUMark h E φ H x 0 a ζ j, cUMark h E φ H x 1 a ζ j] =
        Matrix.diagonal ![if a then (1 : ℂ) else -1, 1, 1] *
          Matrix.of ![curveVel φ (m 0) a ζ j, cUMark h E φ H x 0 a ζ j, cUMark h E φ H x 1 a ζ j] := by
      ext r c
      rw [Matrix.diagonal_mul]
      fin_cases r <;> cases a <;> simp
    rw [hM, Matrix.det_mul, Matrix.det_diagonal] at hdetS
    exact c_linearIndependent_of_det_ne_zero (right_ne_zero_of_mul hdetS)
  have hMarking : IsOrdinaryMarking O φ m (cUMark h E φ H x) :=
    ⟨fun A => by rw [hm0]; exact c_uMark_section h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx A,
      hLinInd,
      c_kodaira_marking_spec h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx Ex hEx_apply m (fun _ _ _ => rfl)⟩
  exact ⟨Ex, m, cKCal lam tFactor H x, cUMark h E φ H x, hEx_apply, hEx_inj, fun _ _ _ => rfl,
    hEx_ortho, ⟨W, hW_nhds, hmHol⟩, hmSame, hmEmb, hMarking, hkCal, hRootCal⟩

end ProjectiveTwistorEinsteinGerms.Cards
