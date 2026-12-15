module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_7_lorentz_antilinear_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Proposition J.7 (`S_j_7_lorentz_antilinear_duality_v1_v1`)

Proves `T_j_7_lorentz_antilinear_duality_v1` (manuscript L5326–5366) directly from the algebraic,
differential, and finite-jet definitions of `D_j_1_normal_spin_and_lorentz_duality_v1`, combined with
closed `T_8_4_real_spin_arrows_v1`, `T_h_4c2d_real_structure_transport_v1`,
`T_f_1_local_model_v1`, `T_g_1_local_model_v1`, `T_h_4a_closed_star_and_contracts_v1`, and
`T_h_4b2a_linear_and_sheaf_mod_v1` (including the constructive ruling-swapped coupled
operator/module Real-structure witness in Part 6c).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix

/-! ### Private Algebraic Helpers -/

private theorem j7_hermitianH_conjTranspose : j7HermitianH.conjTranspose = j7HermitianH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [j7HermitianH, j1Block4]

private theorem j7_hermitianH_mul_self : j7HermitianH * j7HermitianH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [j7HermitianH, j1Block4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem j7_hermitianH_det : j7HermitianH.det = 1 := by
  simp [j7HermitianH, j1Block4, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix, Fin.succAbove]

private theorem j7_hermitianH_inv : j7HermitianH⁻¹ = j7HermitianH :=
  Matrix.inv_eq_left_inv j7_hermitianH_mul_self

private theorem j7_sl2_inv_eq_adj (B : FullSpinGroup.Factor) :
    ((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) = j1Adj2 B.val := by
  have hdet : B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 = 1 := FullSpinGroup.determinant_one B
  have hmul2 : ((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * B.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hr : B.val * j1Adj2 B.val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1Adj2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  calc ((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ)
      = ((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * 1 := (Matrix.mul_one _).symm
    _ = ((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * (B.val * j1Adj2 B.val) := by
          rw [hr]
    _ = (((B⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * B.val) * j1Adj2 B.val := by
          rw [Matrix.mul_assoc]
    _ = j1Adj2 B.val := by rw [hmul2, Matrix.one_mul]

private theorem j7_block4_mul {R : Type*} [CommRing R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    j1Block4 A₁ B₁ C₁ D₁ * j1Block4 A₂ B₂ C₂ D₂ =
      j1Block4 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [j1Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private theorem j7_block4_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (j1Block4 A B C D).conjTranspose =
      j1Block4 A.conjTranspose C.conjTranspose B.conjTranspose D.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [j1Block4, Matrix.conjTranspose]

private theorem j7_block4_det_diag {R : Type*} [CommRing R]
    (A D : Matrix (Fin 2) (Fin 2) R) :
    (j1Block4 A 0 0 D).det = A.det * D.det := by
  simp [j1Block4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  ring

private theorem j7_antilinearDual_eq_vecMul (Z : Fin 4 → ℂ) :
    j7AntilinearDual Z = Matrix.vecMul (fun i => star (Z i)) j7HermitianH := by
  rfl

private theorem j7_star_mulVec (G : Matrix (Fin 4) (Fin 4) ℂ) (Z : Fin 4 → ℂ) :
    (fun i => star (G.mulVec Z i)) = Matrix.vecMul (fun a => star (Z a)) G.conjTranspose := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul']
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem j7_antilinearDual_mulVec (G : Matrix (Fin 4) (Fin 4) ℂ) (Z : Fin 4 → ℂ) :
    j7AntilinearDual (G.mulVec Z) =
      Matrix.vecMul (fun a => star (Z a)) (G.conjTranspose * j7HermitianH) := by
  rw [j7_antilinearDual_eq_vecMul, j7_star_mulVec, Matrix.vecMul_vecMul]

private theorem j7_pairing_from_matrix (G₁ G₂ : Matrix (Fin 4) (Fin 4) ℂ)
    (hG : G₁.conjTranspose * j7HermitianH * G₂ = j7HermitianH) (Z Z' : Fin 4 → ℂ) :
    dotProduct (j7AntilinearDual (G₁.mulVec Z)) (G₂.mulVec Z') =
      dotProduct (j7AntilinearDual Z) Z' := by
  rw [j7_antilinearDual_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hG,
    ← j7_antilinearDual_eq_vecMul]

private theorem j7_minusIdentity_inv : FullSpinGroup.minusIdentity⁻¹ = FullSpinGroup.minusIdentity := by
  have hsq : FullSpinGroup.minusIdentity * FullSpinGroup.minusIdentity = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;>
      simp [FullSpinGroup.minusIdentity, Matrix.mul_apply, Fin.sum_univ_two]
  exact (eq_inv_of_mul_eq_one_left hsq).symm

private theorem j7_central_inv : FullSpinGroup.central⁻¹ = FullSpinGroup.central := by
  apply Prod.ext <;> exact j7_minusIdentity_inv

private theorem j7_fullSpin_central :
    j7FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold j7FullSpinMatrix
  change j1Block4 FullSpinGroup.minusIdentity.val 0 0
      ((FullSpinGroup.minusIdentity⁻¹ : FullSpinGroup.Factor).val.transpose) = _
  rw [j7_minusIdentity_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [j1Block4, FullSpinGroup.minusIdentity]

/-! ### Private ODE Helper on Real Intervals and Complex Disks -/

private theorem j7_hasDerivAt_star_real {f : ℝ → ℂ} {d : ℂ} {s : ℝ} (hf : HasDerivAt f d s) :
    HasDerivAt (fun u : ℝ => star (f u)) (star d) s := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hf
  exact h

private theorem j7_ode_pair_const_on_Icc
    (G₁ G₂ A₁ A₂ : ℝ → Matrix (Fin 4) (Fin 4) ℂ)
    (h10 : G₁ 0 = 1) (h20 : G₂ 0 = 1)
    (hD1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4,
      HasDerivAt (fun u => G₁ u i j) (-(A₁ s * G₁ s) i j) s)
    (hD2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 4,
      HasDerivAt (fun u => G₂ u i j) (-(A₂ s * G₂ s) i j) s)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (A₁ s).conjTranspose * j7HermitianH + j7HermitianH * A₂ s = 0) :
    (G₁ 1).conjTranspose * j7HermitianH * G₂ 1 = j7HermitianH := by
  ext i j
  let F : ℝ → ℂ := fun s => ((G₁ s).conjTranspose * j7HermitianH * G₂ s) i j
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 s := by
    intro s hs
    have hF_eq : F = fun u => ∑ k : Fin 4, ∑ l : Fin 4,
        star (G₁ u k i) * j7HermitianH k l * G₂ u l j := by
      funext u
      simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hF_eq]
    have hterm : ∀ k l : Fin 4,
        HasDerivAt (fun u => star (G₁ u k i) * j7HermitianH k l * G₂ u l j)
          ((star (-(A₁ s * G₁ s) k i) * j7HermitianH k l) * G₂ s l j +
            (star (G₁ s k i) * j7HermitianH k l) * (-(A₂ s * G₂ s) l j)) s := by
      intro k l
      exact ((j7_hasDerivAt_star_real (hD1 s hs k i)).mul_const (j7HermitianH k l)).mul
        (hD2 s hs l j)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm k l
    have hzero : (∑ k : Fin 4, ∑ l : Fin 4,
        (star (-(A₁ s * G₁ s) k i) * j7HermitianH k l * G₂ s l j +
          star (G₁ s k i) * j7HermitianH k l * (-(A₂ s * G₂ s) l j))) = 0 := by
      have hmat :
          (-(A₁ s * G₁ s)).conjTranspose * j7HermitianH * G₂ s +
            (G₁ s).conjTranspose * j7HermitianH * (-(A₂ s * G₂ s)) = 0 := by
        calc (-(A₁ s * G₁ s)).conjTranspose * j7HermitianH * G₂ s +
              (G₁ s).conjTranspose * j7HermitianH * (-(A₂ s * G₂ s))
            = -((G₁ s).conjTranspose * ((A₁ s).conjTranspose * j7HermitianH +
                j7HermitianH * A₂ s) * G₂ s) := by
              rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.neg_mul,
                Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul]
              simp only [Matrix.mul_assoc]
              abel
          _ = 0 := by rw [hA s hs, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
      have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hmat
      rw [Matrix.add_apply, Matrix.zero_apply] at hentry
      rw [← hentry]
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
    rw [hzero] at hsum
    exact hsum
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := F)
    (fun s hs => (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hd := (hF_deriv s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      rw [hd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs)]
      ext
      simp)
    (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one)
  have hF0 : F 0 = j7HermitianH i j := by
    simp [F, h10, h20]
  exact hconst.trans hF0

/-! ### Private Finite-Jet Conjugation Helpers -/

private theorem j7_jetConj_mk (M : ℕ) (p : Polynomial ℂ) :
    j7JetConj M (AdjoinRoot.mk (vanishingPolynomial M) p) =
      AdjoinRoot.mk (vanishingPolynomial M) (Polynomial.map (starRingEnd ℂ) p) := by
  unfold j7JetConj
  have hdiv : p %ₘ vanishingPolynomial M + vanishingPolynomial M * (p /ₘ vanishingPolynomial M) = p :=
    Polynomial.modByMonic_add_div p (vanishingPolynomial M)
  have hvan : Polynomial.map (starRingEnd ℂ) (vanishingPolynomial M) = vanishingPolynomial M := by
    simp [vanishingPolynomial]
  have hmap := congrArg (Polynomial.map (starRingEnd ℂ)) hdiv
  simp only [Polynomial.map_add, Polynomial.map_mul, hvan] at hmap
  have hmk := congrArg (AdjoinRoot.mk (vanishingPolynomial M)) hmap
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  simpa only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk] using hmk

private theorem j7_hasDerivAt_conjFun {f : ℂ → ℂ} {d z₀ : ℂ} (hf : HasDerivAt f d z₀) :
    HasDerivAt (fun w : ℂ => star (f (star w))) (star d) (star z₀) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hstar_tend : Tendsto (fun h : ℂ => star h) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa using Complex.continuous_conj.tendsto (0 : ℂ)
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh
  have hcomp := (Complex.continuous_conj.tendsto d).comp (hf.comp hstar_tend)
  refine hcomp.congr fun h => ?_
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub,
    map_add, RingHomCompTriple.comp_apply, RingHom.id_apply]

private theorem j7_analyticAt_iteratedDeriv (n : ℕ) :
    ∀ (f : ℂ → ℂ), AnalyticAt ℂ f 0 → AnalyticAt ℂ (iteratedDeriv n f) 0 := by
  induction n with
  | zero =>
    intro f hf
    simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    intro f hf
    have h := (ih f hf).deriv
    simpa [iteratedDeriv_succ] using h

private theorem j7_iteratedDeriv_conjFun (n : ℕ) :
    ∀ (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
      ∀ᶠ z in 𝓝 (0 : ℂ),
        iteratedDeriv n (fun w => star (f (star w))) z = star (iteratedDeriv n f (star z)) := by
  induction n with
  | zero =>
    intro f _
    exact Filter.Eventually.of_forall fun z => by simp [iteratedDeriv_zero]
  | succ n ih =>
    intro f hf
    have h_ev := ih f hf
    have h_an_n : AnalyticAt ℂ (iteratedDeriv n f) 0 := j7_analyticAt_iteratedDeriv n f hf
    have h_diff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (iteratedDeriv n f) (star z) := by
      have h_st : Tendsto (fun z : ℂ => star z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [Complex.star_def] using Complex.continuous_conj.tendsto (0 : ℂ)
      exact h_st.eventually (h_an_n.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    filter_upwards [eventually_eventually_nhds.2 h_ev, h_diff_ev] with z hz hd
    have hz_eq : iteratedDeriv n (fun w => star (f (star w))) =ᶠ[𝓝 z]
        fun x => star (iteratedDeriv n f (star x)) := hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hz_eq.deriv_eq]
    have hder := j7_hasDerivAt_conjFun (hd.hasDerivAt)
    rw [star_star] at hder
    exact hder.deriv

private theorem j7_jetConj_jetTrunc (M : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    j7JetConj M (jetTrunc M f) = jetTrunc M (fun ε => star (f (star ε))) := by
  unfold jetTrunc
  rw [j7_jetConj_mk]
  congr 1
  unfold jetTruncPoly
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  unfold ampTaylorCoeff
  have hiter : iteratedDeriv n (fun w => star (f (star w))) 0 = star (iteratedDeriv n f 0) := by
    simpa [star_zero] using (j7_iteratedDeriv_conjFun n f hf).self_of_nhds
  simp only [smul_eq_mul, hiter, map_mul, map_inv₀, map_natCast, starRingEnd_apply]

private theorem j7_jetConj_ringHom (M : ℕ) :
    ∃ φ : JetAlgebra M →+* JetAlgebra M,
      (∀ x, φ x = j7JetConj M x) ∧
      (∀ x, φ (φ x) = x) ∧
      (∀ z : ℂ, φ (algebraMap ℂ (JetAlgebra M) z) = algebraMap ℂ (JetAlgebra M) (star z)) ∧
      φ (parameter M) = parameter M := by
  have hadd : ∀ x y : JetAlgebra M, j7JetConj M (x + y) = j7JetConj M x + j7JetConj M y := by
    intro x y
    induction x using AdjoinRoot.induction_on with | _ p =>
    induction y using AdjoinRoot.induction_on with | _ q =>
    rw [← map_add, j7_jetConj_mk, j7_jetConj_mk, j7_jetConj_mk, Polynomial.map_add, map_add]
  have hmul : ∀ x y : JetAlgebra M, j7JetConj M (x * y) = j7JetConj M x * j7JetConj M y := by
    intro x y
    induction x using AdjoinRoot.induction_on with | _ p =>
    induction y using AdjoinRoot.induction_on with | _ q =>
    rw [← map_mul, j7_jetConj_mk, j7_jetConj_mk, j7_jetConj_mk, Polynomial.map_mul, map_mul]
  have hzero : j7JetConj M 0 = 0 := by
    change j7JetConj M (AdjoinRoot.mk _ 0) = 0
    rw [j7_jetConj_mk, Polynomial.map_zero, map_zero]
  have hone : j7JetConj M 1 = 1 := by
    change j7JetConj M (AdjoinRoot.mk _ 1) = 1
    rw [j7_jetConj_mk, Polynomial.map_one, map_one]
  have hinv : ∀ x : JetAlgebra M, j7JetConj M (j7JetConj M x) = x := by
    intro x
    induction x using AdjoinRoot.induction_on with | _ p =>
    rw [j7_jetConj_mk, j7_jetConj_mk, Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    rw [hcomp, Polynomial.map_id]
  have halg : ∀ z : ℂ, j7JetConj M (algebraMap ℂ (JetAlgebra M) z) =
      algebraMap ℂ (JetAlgebra M) (star z) := by
    intro z
    change j7JetConj M (AdjoinRoot.mk _ (Polynomial.C z)) = AdjoinRoot.mk _ (Polynomial.C (star z))
    rw [j7_jetConj_mk, Polynomial.map_C]
    rfl
  have hpar : j7JetConj M (parameter M) = parameter M := by
    change j7JetConj M (AdjoinRoot.mk _ Polynomial.X) = AdjoinRoot.mk _ Polynomial.X
    rw [j7_jetConj_mk, Polynomial.map_X]
  refine ⟨⟨⟨⟨j7JetConj M, hone⟩, hmul⟩, hzero, hadd⟩, fun _ => rfl, hinv, halg, hpar⟩

/-! ### Private Helpers for Blocks 4 and 5 (Fast Block Algebra) -/

private theorem j7_pointPlane_duality (X : Matrix (Fin 2) (Fin 2) ℂ) :
    j7PointPlaneAnn X = {W : Fin 4 → ℂ | ∀ Z ∈ j7PointPlane X, dotProduct W Z = 0} ∧
    j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X.conjTranspose ∧
    (X.conjTranspose = X → j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X) := by
  have hann : j7PointPlaneAnn X =
      {W : Fin 4 → ℂ | ∀ Z ∈ j7PointPlane X, dotProduct W Z = 0} := by
    ext W
    constructor
    · rintro ⟨κ, rfl⟩ Z ⟨π, rfl⟩
      simp [j1Vec4, dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    · intro hW
      refine ⟨![W 0, W 1], ?_⟩
      have h0 := hW (j1Vec4 ((Complex.I • X).mulVec ![1, 0]) ![1, 0]) ⟨![1, 0], rfl⟩
      have h1 := hW (j1Vec4 ((Complex.I • X).mulVec ![0, 1]) ![0, 1]) ⟨![0, 1], rfl⟩
      simp [j1Vec4, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two] at h0 h1
      funext i
      fin_cases i
      · rfl
      · rfl
      · simp [j1Vec4, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        linear_combination h0
      · simp [j1Vec4, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        linear_combination h1
  have himg : j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X.conjTranspose := by
    ext W
    constructor
    · rintro ⟨Z, ⟨π, rfl⟩, rfl⟩
      refine ⟨fun i => star (π i), ?_⟩
      funext i
      fin_cases i <;>
        simp [j7AntilinearDual, j7HermitianH, j1Block4, j1Vec4, Matrix.mulVec,
          Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four,
          Fin.sum_univ_two] <;> ring
    · rintro ⟨κ, rfl⟩
      refine ⟨j1Vec4 ((Complex.I • X).mulVec (fun i => star (κ i))) (fun i => star (κ i)),
        ⟨fun i => star (κ i), rfl⟩, ?_⟩
      funext i
      fin_cases i <;>
        simp [j7AntilinearDual, j7HermitianH, j1Block4, j1Vec4, Matrix.mulVec,
          Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four,
          Fin.sum_univ_two] <;> ring
  exact ⟨hann, himg, fun hX => by rw [himg, hX]⟩

private theorem j7_infinity_duality_C (c : ℂ) :
    j7HermitianH⁻¹ * (j7InfinityCov c).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
      j7InfinityContra (star c) ∧
    j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    2 * j1Pfaffian4 (j7InfinityCov c) = -2 * c := by
  have hHt : j7HermitianH.transpose = j7HermitianH := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [j7HermitianH, j1Block4]
  have hcov_map : (j7InfinityCov c).map (starRingEnd ℂ) = j7InfinityCov (star c) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7InfinityCov, j1Block4, j1SymplecticJ]
  have hJ2 : (j1SymplecticJ : Matrix (Fin 2) (Fin 2) ℂ) * j1SymplecticJ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [j1SymplecticJ, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [j7_hermitianH_inv, hHt, hcov_map]
    unfold j7HermitianH j7InfinityCov j7InfinityContra
    rw [j7_block4_mul, j7_block4_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  · unfold j7InfinityCov j7InfinityContra
    rw [j7_block4_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [smul_mul_assoc, mul_smul_comm, hJ2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [j1Block4]
  · simp [j1Pfaffian4, j7InfinityCov, j1Block4, j1SymplecticJ]

private theorem j7_jet_infinity_duality (M : ℕ) (c : JetAlgebra M) :
    j7HermitianHOver (JetAlgebra M) * j7JetMatConj M (j7InfinityCov c) *
        (j7HermitianHOver (JetAlgebra M)).transpose =
      j7InfinityContra (j7JetConj M c) ∧
    j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) (JetAlgebra M)) := by
  obtain ⟨φ, hφ, _, _, _⟩ := j7_jetConj_ringHom M
  have hHt : (j7HermitianHOver (JetAlgebra M)).transpose = j7HermitianHOver (JetAlgebra M) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [j7HermitianHOver, j1Block4]
  have hcov : j7JetMatConj M (j7InfinityCov c) = j7InfinityCov (j7JetConj M c) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7JetMatConj, j7InfinityCov, j1Block4, j1SymplecticJ, ← hφ]
  have hJ2 : (j1SymplecticJ : Matrix (Fin 2) (Fin 2) (JetAlgebra M)) * j1SymplecticJ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [j1SymplecticJ, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [hHt, hcov]
    unfold j7HermitianHOver j7InfinityCov j7InfinityContra
    rw [j7_block4_mul, j7_block4_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  · unfold j7InfinityCov j7InfinityContra
    rw [j7_block4_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [smul_mul_assoc, mul_smul_comm, hJ2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [j1Block4]

private theorem j7_jet_spin_equivariance (M : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) (JetAlgebra M)) (hA : A.det = 1) (hB : B.det = 1) :
    let L := j7SpinFactorOver (JetAlgebra M) A B
    let L_conj := j7SpinFactorOver (JetAlgebra M) (j7JetMatConj M B) (j7JetMatConj M A)
    j7JetMatConjTranspose M L * j7HermitianHOver (JetAlgebra M) * L_conj =
      j7HermitianHOver (JetAlgebra M) := by
  intro L L_conj
  obtain ⟨φ, hφ, _, _, _⟩ := j7_jetConj_ringHom M
  have hAdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hB
  have hAφ : φ (A 0 0) * φ (A 1 1) - φ (A 0 1) * φ (A 1 0) = 1 := by
    simpa [map_sub, map_mul, map_one] using congrArg φ hAdet
  have hBφ : φ (B 0 0) * φ (B 1 1) - φ (B 0 1) * φ (B 1 0) = 1 := by
    simpa [map_sub, map_mul, map_one] using congrArg φ hBdet
  have hLct : j7JetMatConjTranspose M L =
      j1Block4 (j7JetMatConjTranspose M A) 0 0
        (j7JetMatConjTranspose M (j1Adj2 B).transpose) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, j7SpinFactorOver, j7JetMatConjTranspose, j1Block4, ← hφ]
  rw [hLct]
  unfold L_conj j7SpinFactorOver j7HermitianHOver
  rw [j7_block4_mul, j7_block4_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7JetMatConjTranspose, j7JetMatConj, j1Adj2, Matrix.mul_apply, Fin.sum_univ_two, ← hφ]
    · linear_combination hAφ
    · ring
    · ring
    · linear_combination hAφ
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7JetMatConjTranspose, j7JetMatConj, j1Adj2, Matrix.mul_apply, Fin.sum_univ_two, ← hφ]
    · linear_combination hBφ
    · ring
    · ring
    · linear_combination hBφ

private theorem j7_jet_conn_compat (M : ℕ) (P₁ θ₁ : Matrix (Fin 2) (Fin 2) (JetAlgebra M)) :
    let I_M : JetAlgebra M := algebraMap ℂ (JetAlgebra M) Complex.I
    let Ω₁ := j1Block4 0 (I_M • θ₁) (I_M • j1Adj2 P₁) 0
    let Ω₂ := j1Block4 0 (I_M • j7JetMatConjTranspose M θ₁)
      (I_M • j1Adj2 (j7JetMatConjTranspose M P₁)) 0
    j7JetMatConjTranspose M Ω₁ * j7HermitianHOver (JetAlgebra M) +
      j7HermitianHOver (JetAlgebra M) * Ω₂ = 0 := by
  intro I_M Ω₁ Ω₂
  obtain ⟨φ, hφ, _, halg, _⟩ := j7_jetConj_ringHom M
  have hI : φ I_M = -I_M := by
    dsimp only [I_M]; rw [halg]; simp [map_neg]
  have hΩ1ct : j7JetMatConjTranspose M Ω₁ =
      j1Block4 0 (j7JetMatConjTranspose M (I_M • j1Adj2 P₁))
        (j7JetMatConjTranspose M (I_M • θ₁)) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω₁, j7JetMatConjTranspose, j1Block4, ← hφ]
  rw [hΩ1ct]
  unfold Ω₂ j7HermitianHOver
  rw [j7_block4_mul, j7_block4_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  have h1 : j7JetMatConjTranspose M (I_M • j1Adj2 P₁) +
      I_M • j1Adj2 (j7JetMatConjTranspose M P₁) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7JetMatConjTranspose, j1Adj2, ← hφ, hI]
  have h2 : j7JetMatConjTranspose M (I_M • θ₁) + I_M • j7JetMatConjTranspose M θ₁ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j7JetMatConjTranspose, ← hφ, hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [j1Block4]
  all_goals first
    | exact congrArg (fun M => M 0 0) h1
    | exact congrArg (fun M => M 0 1) h1
    | exact congrArg (fun M => M 1 0) h1
    | exact congrArg (fun M => M 1 1) h1
    | exact congrArg (fun M => M 0 0) h2
    | exact congrArg (fun M => M 0 1) h2
    | exact congrArg (fun M => M 1 0) h2
    | exact congrArg (fun M => M 1 1) h2

/-! ### Private Helpers for Part 6c: Constructive Coupled Ruling-Swapped Real-Structure Witness -/

private theorem j7_conicSector_open_conic :
    IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd),
    fun _ hq _ hc => mul_ne_zero hc hq⟩

private theorem j7_g1Tube_open_conic {V : Set G1Q} {rZ rTheta : ℝ}
    (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTheta) ∧ f1IsConic (g1Tube V rZ rTheta) := by
  refine ⟨?_, ?_⟩
  · have hP0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hBaseCont : Continuous g1BaseQ := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have hQ : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hOV.preimage hBaseCont
    have hZ : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
      isOpen_lt (((continuous_apply 0).comp continuous_fst).norm) continuous_const
    have hCont1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 1).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hCont2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 2).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hT1 := hCont1.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hT2 := hCont2.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hEq : g1Tube V rZ rTheta =
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < rTheta}) ∩
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < rTheta}) ∩
        {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} := by
      ext pt; constructor
      · intro h; exact ⟨⟨⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩, h.2.1⟩, h.2.2.1⟩
      · intro h; exact ⟨h.1.1.1.1, h.1.2, h.2, h.1.1.1.2, h.1.1.2.2⟩
    rw [hEq]; exact ((hT1.inter hT2).inter hQ).inter hZ
  · intro pt hpt c hc
    refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
    · change ‖(c * pt.2 1) / (c * pt.2 0)‖ < rTheta
      rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.1
    · change ‖(c * pt.2 2) / (c * pt.2 0)‖ < rTheta
      rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.2

private theorem j7_expInvP0_analytic (c : ℂ) :
    f1ZIsAnalytic 0 f1ConicSector (g5ExpInvP0 c) := by
  have ⟨hO, hC⟩ := j7_conicSector_open_conic
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [g5ExpInvP0, hnd],
    hO, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r =
        fun q : F1PhasePt => ((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [hEq]
    refine ⟨fun q hq => analyticAt_const.mul
        ((analyticAt_const.div (((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q) hq).pow r),
      fun q _ s _ => ?_⟩
    change ((r.factorial : ℂ))⁻¹ * (c / (s * q.2 0)) ^ r =
      s ^ ((0 : ℤ) - (r : ℤ)) * (((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r)
    rw [div_mul_eq_div_div, div_pow, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · by_cases hKe : K.Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hKe
        ((((continuous_apply 0).comp continuous_snd).norm).continuousOn)
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKs hq0)
      refine ⟨1, max 1 (‖c‖ / ‖q0.2 0‖), zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      change ‖g5ExpInvP0 c ((0 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _
      simp only [g5ExpInvP0, hle, ↓reduceIte, htn, norm_mul, norm_inv, Complex.norm_natCast,
        norm_pow, norm_div]
      have hinv_le : ((r.factorial : ℝ))⁻¹ ≤ (r.factorial : ℝ) := by
        have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        exact (inv_le_one_of_one_le₀ hf).trans hf
      have hdiv_le : ‖c‖ / ‖q.2 0‖ ≤ max 1 (‖c‖ / ‖q0.2 0‖) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) hpos (hmin hq)).trans (le_max_right _ _)
      calc ((r.factorial : ℝ))⁻¹ * (‖c‖ / ‖q.2 0‖) ^ r
          ≤ (r.factorial : ℝ) * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r :=
            mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hdiv_le r) (by positivity) (by positivity)
        _ = 1 * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKe; subst hKe
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private theorem j7_expInvP0_dir_zero (c : ℂ) (r : ℕ) {v : F1PhasePt} (hv : v.2 0 = 0) :
    Set.EqOn (fun q => fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q v)
      (fun _ => 0) f1ConicSector := by
  intro q hq
  let emb : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
  have hdiff : DifferentiableAt ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q :=
    ((j7_expInvP0_analytic c).2.2.2.1 r).1 q hq |>.differentiableAt
  have h1 : HasFDerivAt (fun t : ℂ => q + t • v) emb 0 := by
    have heq : (fun t : ℂ => q + t • v) = fun t => emb t + q := by
      funext t; simp [emb, add_comm]
    rw [heq]
    have h := (emb.hasFDerivAt (x := (0 : ℂ))).fun_add (hasFDerivAt_const (𝕜 := ℂ) q (0 : ℂ))
    rwa [add_zero] at h
  have hcomp : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      ((fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q).comp emb) 0 := by
    have hdiff' : HasFDerivAt (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)
        (fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q) (q + (0 : ℂ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp (0 : ℂ) h1
  have hzero : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      (0 : ℂ →L[ℂ] ℂ) 0 := by
    have heq : (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v)) =
        fun _ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r q := by
      funext t; simp [f1Piece, f1ToDrop, g5ExpInvP0, hv]
    rw [heq]; exact hasFDerivAt_const (𝕜 := ℂ) _ 0
  have hEq := hcomp.unique hzero
  have happ := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hEq
  simpa [emb] using happ

private theorem j7_expInvP0_algebra (hF1 : T_f_1_local_model_v1) (c c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) ∧
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 c1) (g5ExpInvP0 c2)) (g5ExpInvP0 (c1 + c2)) ∧
    g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 c) := by
  have hO := j7_conicSector_open_conic.1
  have hProdCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g f1ConicSector → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (j7_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (j7_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (j7_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have h0 : f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne := by
    intro d q _
    unfold g5ExpInvP0 f1ZOne f1OfDrop f1DropOne
    split_ifs with h1 h2
    · rw [h2]; simp
    · have hne : (-d).toNat ≠ 0 := by omega
      simp [zero_div, zero_pow hne]
    · rfl
  have hadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      set k := (0 - d).toNat
      have hneg_eq : ∀ r : ℕ, Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))
          (f1Piece (f1ToDrop 0 (g5ExpInvP0 (-c))) r) f1ConicSector := by
        intro r z _
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
        simp only [f1NegMom, f1Piece, f1ToDrop, g5ExpInvP0, hle, ↓reduceIte, htn, Pi.neg_apply]
        rw [div_neg, ← neg_div]
      rw [Finset.sum_eq_single k]
      · have hEq := hneg_eq k hq
        have hdk : (0 : ℤ) - (k : ℤ) = d := by omega
        change f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) k))) q) =
          g5ExpInvP0 (-c) d q.1 q.2
        rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]; rw [hEq]
        change g5ExpInvP0 (-c) ((0 : ℤ) - (k : ℤ)) q.1 q.2 = g5ExpInvP0 (-c) d q.1 q.2; rw [hdk]
      · intro r hr hne
        have hrlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r := by have := Finset.mem_range.mp ha0; omega
        have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
        have hlen : (![a0, a1, k - r - a0 - a1] 0) + (![a0, a1, k - r - a0 - a1] 1) +
            (![a0, a1, k - r - a0 - a1] 2) ≠ 0 := by simp; omega
        have hYeq : Set.EqOn (f1IterY ![a0, a1, k - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)))
            (fun _ => 0) f1ConicSector := fun z hz =>
          (hDirCongr _ _ (hDirCongr _ _ (hDirCongr _ _ (hneg_eq r))) hz).trans (hIterY0 (-c) r _ hlen hz)
        have hPz := hDirZero (0, Pi.single 2 1) (k - r - a0 - a1)
          (hDirZero (0, Pi.single 1 1) a1 (hDirZero (0, Pi.single 0 1) a0 hYeq)) hq
        change ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))) q = 0
        rw [show f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0 from hPz, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    · simp [g5ExpInvP0, hd]
  have hprod : ∀ a b : ℂ, f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b))
      (g5ExpInvP0 (a + b)) := by
    intro a b d q hq
    unfold f1ZProd f1OfDrop; rw [zero_add]
    split_ifs with hd
    · set k := (0 - d).toNat
      unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (∑ s ∈ Finset.range (k + 1 - r),
            f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 b)) s) (q.1, q.2)) =
          ((r.factorial : ℂ))⁻¹ * (a / q.2 0) ^ r *
            (((k - r).factorial : ℂ))⁻¹ * (b / q.2 0) ^ (k - r) := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.sum_eq_single (k - r)]
        · rw [Nat.sub_self]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, g5ExpInvP0]; ring
        · intro s hs hne
          have hsk : s < k - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k - r - s := by have := Finset.mem_range.mp ha0; omega
          have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
          have hlen : (![a0, a1, k - r - s - a0 - a1] 0) + (![a0, a1, k - r - s - a0 - a1] 1) +
              (![a0, a1, k - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
          dsimp only; rw [hIterY0 b s _ hlen hq, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      rw [Finset.sum_congr rfl hterm]
      simp only [g5ExpInvP0, hd, ↓reduceIte]
      change _ = ((k.factorial : ℂ))⁻¹ * ((a + b) / q.2 0) ^ k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf
      rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, add_div, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k.factorial : ℂ) = (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrk).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      rw [hch]; field_simp [hrf, hkrf]
    · simp [g5ExpInvP0, hd]
  refine ⟨h0, hadj, hprod c1 c2, j7_expInvP0_analytic c,
    ⟨(j7_expInvP0_analytic c).1, fun q _ => by simp [g5ExpInvP0]⟩, ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 c) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 (-c)) (g5ExpInvP0 c) d q.1 q.2 :=
          hProdCongr f1ConicSector hO 0 0 _ _ _ _ hadj (fun _ _ _ => rfl) d q hq
      _ = g5ExpInvP0 (-c + c) d q.1 q.2 := hprod (-c) c d q hq
      _ = f1ZOne d q.1 q.2 := by rw [neg_add_cancel]; exact h0 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (g5ExpInvP0 c) (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 c) (g5ExpInvP0 (-c)) d q.1 q.2 :=
          hProdCongr f1ConicSector hO 0 0 _ _ _ _ (fun _ _ _ => rfl) hadj d q hq
      _ = g5ExpInvP0 (c + -c) d q.1 q.2 := hprod c (-c) d q hq
      _ = f1ZOne d q.1 q.2 := by rw [add_neg_cancel]; exact h0 d q hq

private theorem j7_expInvP0_g1Act (c : ℂ) (f : G1ModForm) (r : ℕ) (q : G1Q) (t : ℂ) :
    g1Act 0 (g5ExpInvP0 c) f r q t =
      ∑ r0 ∈ Finset.range (r + 1),
        (((r - r0).factorial : ℂ))⁻¹ * c ^ (r - r0) *
          t ^ (-((r - r0 : ℕ) : ℤ)) * f r0 q t := by
  have hO := j7_conicSector_open_conic.1
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      Set.EqOn g (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro g hg z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hg)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hTay : ∀ (l h b0 b1 : ℕ),
      g1SymTaylorCoeff 0 (g5ExpInvP0 c) l h ![b0, b1] q =
        if h = 0 ∧ b0 = 0 ∧ b1 = 0 then ((l.factorial : ℂ))⁻¹ * c ^ l else 0 := by
    intro l h b0 b1
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ f1ConicSector := by simp [f1ConicSector]
    have hpiece : f1ZPiece (g5ExpInvP0 c) (0 - (l : ℤ)) = f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l := rfl
    unfold g1SymTaylorCoeff
    rw [hpiece]
    by_cases hcond : h = 0 ∧ b0 = 0 ∧ b1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hcond
      simp [f1Piece, f1ToDrop, g5ExpInvP0]
    · simp only [hcond, ↓reduceIte]
      have hval0 : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l))))
          (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
        by_cases hb1 : b1 ≠ 0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb1
          rw [Function.iterate_succ_apply]
          exact hDirZero _ h (hDirZero _ b0 (hDirZero _ k
            (j7_expInvP0_dir_zero c l (v := (0, Pi.single 2 1)) (by simp)))) hpt
        · push Not at hb1; subst hb1; rw [Function.iterate_zero_apply]
          by_cases hb0 : b0 ≠ 0
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
            rw [Function.iterate_succ_apply]
            exact hDirZero _ h (hDirZero _ k
              (j7_expInvP0_dir_zero c l (v := (0, Pi.single 1 1)) (by simp))) hpt
          · push Not at hb0; subst hb0; rw [Function.iterate_zero_apply]
            have hh : h ≠ 0 := by intro h0; exact hcond ⟨h0, rfl, rfl⟩
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
            rw [Function.iterate_succ_apply]
            exact hDirZero _ k (j7_expInvP0_dir_zero c l (v := (Pi.single 0 1, 0)) rfl) hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hval0, mul_zero]
  unfold g1Act
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0r : r0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
  rw [Finset.sum_eq_single (r - r0)]
  · have hsub : r + 1 - r0 - (r - r0) = 1 := by omega
    rw [hsub, Finset.sum_range_one]
    simp only [Nat.sub_zero, Finset.sum_range_one, Nat.sub_self]
    rw [hTay (r - r0) 0 0 0]
    simp [g1ModIterQ, g1ModPiece]
    ring
  · intro l hl hne
    have hlt : l < r - r0 := lt_of_le_of_ne (by have := Finset.mem_range.mp hl; omega) hne
    refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hh' : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
    have hb0' : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
    have hnot : ¬ (h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
    dsimp only
    rw [hTay l h b0 (r - r0 - l - h - b0)]
    simp [hnot]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

private theorem j7_expInvP0_ad_y0_neg2 (hF1 : T_f_1_local_model_v1) (c : ℂ) :
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    q0 ∈ f1ConicSector ∧ g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
  intro q0
  have hO := j7_conicSector_open_conic.1
  have hProdCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hq0 : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  refine ⟨hq0, ?_⟩
  have hadj := (j7_expInvP0_algebra hF1 c c c).2.1
  have hDY_y0 : ∀ (i : Fin 3) (q : F1PhasePt),
      f1DY i (fun z : F1PhasePt => z.1 0) q = if i = 0 then 1 else 0 := by
    intro i q
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have hL : (fun z : F1PhasePt => z.1 0) = L := rfl
    rw [f1DY, hL, L.fderiv]; fin_cases i <;> simp [L]
  have hconst0 : ∀ (i : Fin 3) (k : ℕ) (val : ℂ) (z : F1PhasePt),
      (f1DY i)^[k] (fun _ : F1PhasePt => val) z = if k = 0 then val else 0 := by
    intro i k val; induction k with
    | zero => intro _; simp
    | succ k _ =>
      intro z; rw [Function.iterate_succ_apply]
      have h0 : f1DY i (fun _ : F1PhasePt => val) = fun _ => 0 := by
        funext w; unfold f1DY; rw [fderiv_const_apply]; rfl
      rw [h0]
      have hiter0 : ∀ (m : ℕ) (w : F1PhasePt), (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) w = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro w; rw [Function.iterate_succ_apply']
          have hfun : (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext ihm
          rw [hfun]; unfold f1DY; rw [fderiv_const_apply]; rfl
      simp [hiter0]
  have hIterY_y0 : ∀ (α : Fin 3 → ℕ) (q : F1PhasePt),
      f1IterY α (fun z : F1PhasePt => z.1 0) q =
        if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 0
        else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := by
    intro α q; unfold f1IterY
    cases h0 : α 0 with
    | zero =>
      rw [Function.iterate_zero_apply]
      cases h1 : α 1 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h2 : α 2 with
        | zero => simp
        | succ k2 =>
          rw [Function.iterate_succ_apply]
          have h2z : f1DY 2 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
          rw [h2z, hconst0]; simp
      | succ k1 =>
        rw [Function.iterate_succ_apply]
        have h1z : f1DY 1 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
        rw [h1z]
        have h10 : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10, hconst0]; simp
    | succ k0 =>
      rw [Function.iterate_succ_apply]
      have h01 : f1DY 0 (fun z : F1PhasePt => z.1 0) = fun _ => 1 := funext fun z => by simp [hDY_y0]
      rw [h01]
      cases k0 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h1 : α 1 with
        | zero =>
          rw [Function.iterate_zero_apply]
          cases h2 : α 2 with
          | zero => simp
          | succ k2 =>
            rw [Function.iterate_succ_apply]
            have h20 : f1DY 2 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
              funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
            rw [h20, hconst0]; simp
        | succ k1 =>
          rw [Function.iterate_succ_apply]
          have h10 : f1DY 1 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
            funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
          rw [h10]
          have h10' : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => by rw [hconst0]; split_ifs <;> rfl
          rw [h10', hconst0]; simp
      | succ k0' =>
        rw [Function.iterate_succ_apply]
        have h00 : f1DY 0 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
          funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
        rw [h00]
        have h00' : (f1DY 0)^[k0'] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h00']
        have h10' : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10', hconst0]; simp
  have hDP0_inv : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 = -c := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1 = fun q : F1PhasePt => c * (q.2 0)⁻¹ := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0, div_eq_mul_inv]
    rw [heq, f1DP]
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have h1 : HasFDerivAt (fun q : F1PhasePt => (L q)⁻¹) ((-(L q0 ^ 2)⁻¹) • L) q0 :=
      (hasDerivAt_inv (by simp [L, q0])).comp_hasFDerivAt q0 L.hasFDerivAt
    have h2 := h1.const_mul c
    change (fderiv ℂ (fun q => c * (L q)⁻¹) q0) (0, Pi.single 0 1) = -c
    rw [h2.fderiv]; simp [L, q0]
  have hDP0_one : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 = 0 := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0 = fun _ : F1PhasePt => (1 : ℂ) := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [heq, f1DP, fderiv_const_apply]; rfl
  have hAd_eq : g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 =
      f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 :=
    hProdCongr f1ConicSector hO 0 0 _ _ _ _ (fun _ _ _ => rfl) hadj (-2) q0 hq0
  rw [hAd_eq]
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (j7_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (j7_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (j7_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have houter : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 =
      ∑ r ∈ Finset.range 3,
        f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(r : ℤ)) q0.1 q0.2 *
          g5ExpInvP0 (-c) (-((2 - r : ℕ) : ℤ)) q0.1 q0.2 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_eq_single (2 - r)]
    · rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    · intro s hs hne
      have hslt : s < 2 - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have ha0' : a0 ≤ 2 - r - s := by have := Finset.mem_range.mp ha0; omega
      have ha1' : a1 ≤ 2 - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
      have hlen : (![a0, a1, 2 - r - s - a0 - a1] 0) + (![a0, a1, 2 - r - s - a0 - a1] 1) +
          (![a0, a1, 2 - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
      dsimp only; rw [hIterY0 (-c) s _ hlen hq0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [houter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hY0 : ∀ α : Fin 3 → ℕ, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) q0 = 0 := by
    intro α; unfold f1IterY
    have h0 : (f1DY 0)^[α 0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    have h1 : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    rw [h0, h1, hconst0]; split_ifs <;> rfl
  have hy0_piece0 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0 = fun z : F1PhasePt => z.1 0 := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece1 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece2 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hP0 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) 0 q0.1 q0.2 = 0 := by
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, f1ZCoordY, f1DropQ0, q0]
  have hP1 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-1) q0.1 q0.2 = 0 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-1 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-1 : ℤ)).toNat = 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = 0
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_one
  have hP2 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change (f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2) q0)) +
      (f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0)) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 2) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = -c
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hy0_piece2, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_inv
  have hE0 : g5ExpInvP0 (-c) 0 q0.1 q0.2 = 1 := by simp [g5ExpInvP0]
  norm_num at hP0 hP1 hP2 ⊢
  rw [hP0, hP1, hP2, hE0]; ring

private theorem j7_modFormConj_analytic {d : ℤ} {f : G1ModForm}
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := by
  let conjModPt : G1ModPt → G1ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
  have hAdd : ∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b := fun a b => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hSmul : ∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a := fun c a => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hNorm : ∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖ := fun qt => by
    have hq : ‖(![star (qt.1 1), star (qt.1 0)] : G1Q)‖ = ‖qt.1‖ := by
      have hle : ∀ u : G1Q, ‖(![star (u 1), star (u 0)] : G1Q)‖ ≤ ‖u‖ := fun u => by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
        intro i; fin_cases i
        · simpa [norm_star] using norm_le_pi_norm u 1
        · simpa [norm_star] using norm_le_pi_norm u 0
      refine le_antisymm (hle qt.1) ?_
      have h2 := hle ![star (qt.1 1), star (qt.1 0)]
      have heq : (![star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 1),
          star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 0)] : G1Q) = qt.1 := by
        funext i; fin_cases i <;> simp
      rwa [heq] at h2
    simp only [conjModPt, Prod.norm_def, hq, norm_star]
  have hMem : ∀ qt ∈ g1ConeDom Set.univ, conjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    obtain ⟨p, rad, hp⟩ := (hf.2.2.2.1 r).1 (conjModPt qt) (hMem qt hqt)
    let pConj : FormalMultilinearSeries ℂ G1ModPt ℂ := fun n =>
      MultilinearMap.mkContinuous
        { toFun := fun v => star (p n (fun i => conjModPt (v i)))
          map_update_add' := fun v i x y => by
            classical
            have hupd : (fun j => conjModPt (Function.update v i (x + y) j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x + conjModPt y) := by
              funext j; by_cases hj : j = i
              · subst hj; simp [hAdd]
              · simp [hj]
            have hu1 : (fun j => conjModPt (Function.update v i x j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x) := by
              funext j; by_cases hj : j = i <;> simp [hj]
            have hu2 : (fun j => conjModPt (Function.update v i y j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt y) := by
              funext j; by_cases hj : j = i <;> simp [hj]
            rw [hupd, hu1, hu2, (p n).map_update_add, star_add]
          map_update_smul' := fun v i c x => by
            classical
            have hupd : (fun j => conjModPt (Function.update v i (c • x) j)) =
                Function.update (fun j => conjModPt (v j)) i (star c • conjModPt x) := by
              funext j; by_cases hj : j = i
              · subst hj; simp [hSmul]
              · simp [hj]
            have hu1 : (fun j => conjModPt (Function.update v i x j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x) := by
              funext j; by_cases hj : j = i <;> simp [hj]
            rw [hupd, hu1, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
        ‖p n‖
        (fun v => by
          change ‖star (p n (fun i => conjModPt (v i)))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
          rw [norm_star]
          calc ‖p n (fun i => conjModPt (v i))‖
              ≤ ‖p n‖ * ∏ i, ‖conjModPt (v i)‖ := (p n).le_opNorm _
            _ = ‖p n‖ * ∏ i, ‖v i‖ := by simp_rw [hNorm])
    have hnorm_le : ∀ n, ‖pConj n‖ ≤ ‖p n‖ := fun n =>
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _
    have hrad : p.radius ≤ pConj.radius := by
      rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
      refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => ?_
      refine le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
      intro n; exact (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
    refine ⟨pConj, rad, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
    have hy' : conjModPt y ∈ Metric.eball (0 : G1ModPt) rad := by
      rw [Metric.mem_eball, edist_zero_right] at hy ⊢
      have hnn : ‖conjModPt y‖₊ = ‖y‖₊ := NNReal.coe_inj.mp (hNorm y)
      simpa [enorm_eq_nnnorm, hnn] using hy
    have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
    have hEq : ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => conjModPt y)) =
        fun n => pConj n (fun _ => y) := funext fun _ => rfl
    rw [hEq, ← hAdd] at hsum
    exact hsum
  · intro qt hqt c hc
    have hsm : conjModPt (qt.1, c * qt.2) = ((conjModPt qt).1, star c * (conjModPt qt).2) := by
      simp [conjModPt]
    change star (g1ModPiece f r (conjModPt (qt.1, c * qt.2))) = _
    rw [hsm, (hf.2.2.2.1 r).2 (conjModPt qt) (hMem qt hqt) (star c) (star_ne_zero.mpr hc),
      star_mul', star_zpow₀, star_star]
    rfl
  · intro K hK hKW
    have hcont : Continuous conjModPt := by
      have h1 : Continuous (fun qt : G1ModPt => (![star (qt.1 1), star (qt.1 0)] : G1Q)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
          · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
      exact h1.prodMk (continuous_star.comp continuous_snd)
    have hKc : IsCompact (conjModPt '' K) := hK.image hcont
    have hKs : conjModPt '' K ⊆ g1ConeDom Set.univ := by
      rintro _ ⟨qt, hqt, rfl⟩; exact hMem qt (hKW hqt)
    obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 _ hKc hKs
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    change ‖star (f r (conjModPt qt).1 (conjModPt qt).2)‖ ≤ _
    rw [norm_star]; exact hG r (conjModPt qt) ⟨qt, hqt, rfl⟩

private theorem j7_modFormConj_g1Act (hG1 : T_g_1_local_model_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m d : ℤ} {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P)
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, g5RulingSwapMatrix 0 0, g5RulingSwapMatrix 0 1],
        ![0, g5RulingSwapMatrix 1 0, g5RulingSwapMatrix 1 1]]
    g1ModEqOn (g1ConeDom Set.univ) (g5ModFormConj (g1Act m P f))
      (g1Act m (h4LinearBaseOp M_swap (f1ZConj P)) (g5ModFormConj f)) := by
  intro M_swap
  let conjModPt : G1ModPt → G1ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
  let swapPhase : F1PhasePt → F1PhasePt := fun q => (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1])
  have hM_sq : M_swap * M_swap = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_swap, g5RulingSwapMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_inv : M_swap⁻¹ = M_swap := Matrix.inv_eq_left_inv hM_sq
  have hM_tr : M_swap.transpose = M_swap := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_swap, g5RulingSwapMatrix]
  have hM_mulVec : ∀ v : F1Coord, M_swap.mulVec v = ![v 0, v 2, v 1] := fun v => by
    funext i; fin_cases i <;> simp [M_swap, g5RulingSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hSwapOpEq : ∀ Q : F1ZSym, h4LinearBaseOp M_swap Q = fun e y p => Q e (swapPhase (y, p)).1 (swapPhase (y, p)).2 := by
    intro Q; funext e y p; unfold h4LinearBaseOp
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec]
  have hOW : IsOpen (g1ConeDom Set.univ) := hf.1
  have hMemW : ∀ qt ∈ g1ConeDom Set.univ, conjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  have hConjModAdd : ∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b := fun a b => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hConjModSmul : ∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a := fun c a => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hConjModNorm : ∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖ := fun qt => by
    have hq : ‖(![star (qt.1 1), star (qt.1 0)] : G1Q)‖ = ‖qt.1‖ := by
      have hle : ∀ u : G1Q, ‖(![star (u 1), star (u 0)] : G1Q)‖ ≤ ‖u‖ := fun u => by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
        intro i; fin_cases i
        · simpa [norm_star] using norm_le_pi_norm u 1
        · simpa [norm_star] using norm_le_pi_norm u 0
      refine le_antisymm (hle qt.1) ?_
      have h2 := hle ![star (qt.1 1), star (qt.1 0)]
      have heq : (![star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 1),
          star ((![star (qt.1 1), star (qt.1 0)] : G1Q) 0)] : G1Q) = qt.1 := by
        funext i; fin_cases i <;> simp
      rwa [heq] at h2
    simp only [conjModPt, Prod.norm_def, hq, norm_star]
  have hConjModFderiv : ∀ {g : G1ModPt → ℂ} {qt : G1ModPt},
      DifferentiableAt ℂ g (conjModPt qt) → ∀ v : G1ModPt,
        fderiv ℂ (fun x => star (g (conjModPt x))) qt v =
          star (fderiv ℂ g (conjModPt qt) (conjModPt v)) := by
    intro g qt hg v
    let L := fderiv ℂ g (conjModPt qt)
    have hL : HasFDerivAt g L (conjModPt qt) := hg.hasFDerivAt
    let Lc : G1ModPt →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun w => star (L (conjModPt w))
          map_add' := fun w1 w2 => by rw [hConjModAdd, map_add, star_add]
          map_smul' := fun c w => by rw [hConjModSmul, map_smul]; simp }
        ‖L‖ (fun w => by
          change ‖star (L (conjModPt w))‖ ≤ ‖L‖ * ‖w‖
          rw [norm_star, ← hConjModNorm w]; exact L.le_opNorm _)
    have hLc : HasFDerivAt (fun x => star (g (conjModPt x))) Lc qt := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
      rw [Asymptotics.isLittleO_iff] at hL ⊢
      intro c hc
      have hev := hL hc
      have hcont : Continuous conjModPt := by
        have h1 : Continuous (fun qt : G1ModPt => (![star (qt.1 1), star (qt.1 0)] : G1Q)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
            · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
        exact h1.prodMk (continuous_star.comp continuous_snd)
      have htend : Filter.Tendsto conjModPt (𝓝 0) (𝓝 0) := by
        have h0 : conjModPt 0 = 0 := by
          apply Prod.ext <;> (try funext i; fin_cases i) <;> simp [conjModPt]
        have hc0 := hcont.continuousAt (x := (0 : G1ModPt))
        rwa [ContinuousAt, h0] at hc0
      filter_upwards [htend.eventually hev] with h hh
      have hEq : star (g (conjModPt (qt + h))) - star (g (conjModPt qt)) - Lc h =
          star (g (conjModPt qt + conjModPt h) - g (conjModPt qt) - L (conjModPt h)) := by
        rw [hConjModAdd]; simp [Lc]
      rw [hEq, norm_star, ← hConjModNorm h]
      exact hh
    exact congrArg (fun M : G1ModPt →L[ℂ] ℂ => M v) hLc.fderiv
  have hModDirCongr : ∀ (v : G1ModPt) (k : ℕ) {g1 g2 : G1ModPt → ℂ},
      Set.EqOn g1 g2 (g1ConeDom Set.univ) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g1) ((fun h z => fderiv ℂ h z v)^[k] g2) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro g1 g2 h qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : G1ModPt →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih h)))
  have hModDirAna : ∀ (v : G1ModPt) (k : ℕ) {g : G1ModPt → ℂ},
      AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] g) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ hg; exact hg
    | succ k ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun qt hqt => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg qt hqt).fderiv
  have hModConjIter : ∀ (v : G1ModPt) (k : ℕ) {g : G1ModPt → ℂ},
      AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (g (conjModPt z))))
        (fun z => star (((fun h x => fderiv ℂ h x (conjModPt v))^[k] g) (conjModPt z))) (g1ConeDom Set.univ) := by
    intro v k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih hg)))
      have hgk := hModDirAna (conjModPt v) k hg (conjModPt qt) (hMemW qt hqt)
      exact h1.trans (hConjModFderiv hgk.differentiableAt v)
  have hDqCommIter : ∀ (k l : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn ((g1ModDq 0)^[k] ((g1ModDq 1)^[l] g)) ((g1ModDq 1)^[l] ((g1ModDq 0)^[k] g)) (g1ConeDom Set.univ) := by
    intro k l; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      have hstep : ∀ (n : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
          Set.EqOn (g1ModDq 0 ((g1ModDq 1)^[n] g)) ((g1ModDq 1)^[n] (g1ModDq 0 g)) (g1ConeDom Set.univ) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg qt hqt
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hgn : AnalyticOnNhd ℂ ((g1ModDq 1)^[n] g) (g1ConeDom Set.univ) :=
            hModDirAna (Pi.single 1 1, 0) n hg
          have hc : g1ModDq 0 (g1ModDq 1 ((g1ModDq 1)^[n] g)) qt = g1ModDq 1 (g1ModDq 0 ((g1ModDq 1)^[n] g)) qt :=
            (hG1.1.1 (g1ConeDom Set.univ) _ hOW hf.2.2.1 hgn qt hqt).2.2.2.1
          have heq := hModDirCongr (Pi.single 1 1, 0) 1 (ihn hg) hqt
          exact hc.trans heq
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := hModDirCongr (Pi.single 0 1, 0) 1 (ihk hg) hqt
      have hgk : AnalyticOnNhd ℂ ((g1ModDq 0)^[k] g) (g1ConeDom Set.univ) := hModDirAna _ k hg
      exact h1.trans (hstep l hgk hqt)
  have hIterQConj : ∀ (b0 b1 : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (conjModPt z))))
        (fun z => star (g1ModIterQ ![b1, b0] g (conjModPt z))) (g1ConeDom Set.univ) := by
    intro b0 b1 g hg qt hqt
    have hv0 : conjModPt (Pi.single 0 1, 0) = (Pi.single 1 1, 0) := by
      apply Prod.ext
      · funext i; fin_cases i <;> simp [conjModPt]
      · simp [conjModPt]
    have hv1 : conjModPt (Pi.single 1 1, 0) = (Pi.single 0 1, 0) := by
      apply Prod.ext
      · funext i; fin_cases i <;> simp [conjModPt]
      · simp [conjModPt]
    have hDqEq : ∀ j : Fin 2, g1ModDq j = fun h z => fderiv ℂ h z (Pi.single j 1, 0) := fun _ => rfl
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : Set.EqOn ((g1ModDq 0)^[b0] (fun z => star (g (conjModPt z))))
        (fun z => star (((g1ModDq 1)^[b0] g) (conjModPt z))) (g1ConeDom Set.univ) := by
      rw [hDqEq 0, hDqEq 1]
      simpa [hv0] using hModConjIter (Pi.single 0 1, 0) b0 hg
    have hg0 : AnalyticOnNhd ℂ ((g1ModDq 1)^[b0] g) (g1ConeDom Set.univ) := hModDirAna _ b0 hg
    have h1a := hModDirCongr (Pi.single 1 1, 0) b1 h0 hqt
    have h1b : (g1ModDq 1)^[b1] (fun z => star (((g1ModDq 1)^[b0] g) (conjModPt z))) qt =
        star (((g1ModDq 0)^[b1] ((g1ModDq 1)^[b0] g)) (conjModPt qt)) := by
      change ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[b1]
          (fun z => star (((g1ModDq 1)^[b0] g) (conjModPt z)))) qt =
        star (((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[b1] ((g1ModDq 1)^[b0] g)) (conjModPt qt))
      simpa [hv1] using hModConjIter (Pi.single 1 1, 0) b1 hg0 hqt
    have hcomm := congrArg star (hDqCommIter b1 b0 hg (hMemW qt hqt))
    exact h1a.trans (h1b.trans hcomm)
  have hWeylZAna : ∀ {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      AnalyticOnNhd ℂ (g1WeylZ g) (g1ConeDom Set.univ) := by
    intro g hg qt hqt
    have hdt : AnalyticAt ℂ (g1ModDt g) qt :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : G1ModPt)).analyticAt _).comp (hg qt hqt).fderiv
    have hinv : AnalyticAt ℂ (fun x : G1ModPt => (1 : ℂ) / (2 * x.2)) qt :=
      analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero (by norm_num) hqt.2)
    exact hdt.neg.add (hinv.mul (hg qt hqt))
  have hWeylZConj : ∀ (h : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[h] (fun z => star (g (conjModPt z))))
        (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) (g1ConeDom Set.univ) := by
    intro h; induction h with
    | zero => intro _ _ _ _; rfl
    | succ h ih =>
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hgh : AnalyticOnNhd ℂ (g1WeylZ^[h] g) (g1ConeDom Set.univ) := by
        clear ih hqt qt; induction h with
        | zero => exact hg
        | succ k ihk => rw [Function.iterate_succ']; exact hWeylZAna ihk
      have hcongr : g1WeylZ (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt =
          g1WeylZ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt := by
        have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
          (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih hg)))
        change -(fderiv ℂ (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt (0, 1)) +
            1 / (2 * qt.2) * (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt =
          -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt (0, 1)) +
            1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (conjModPt qt))
        rw [hfd, ih hg hqt]
      rw [hcongr]
      have hvt : conjModPt (0, 1) = (0, 1) := by
        apply Prod.ext
        · funext i; fin_cases i <;> simp [conjModPt]
        · simp [conjModPt]
      have hdt := hConjModFderiv (hgh (conjModPt qt) (hMemW qt hqt)).differentiableAt (0, 1)
      rw [hvt] at hdt
      change -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt (0, 1)) +
          1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (conjModPt qt)) =
        star (-(fderiv ℂ (g1WeylZ^[h] g) (conjModPt qt) (0, 1)) +
          1 / (2 * (conjModPt qt).2) * (g1WeylZ^[h] g) (conjModPt qt))
      rw [hdt]
      simp [conjModPt]
  have hOTube : IsOpen (g1Tube Set.univ 1 1) := hP.2.1
  have hTubeConj : ∀ z ∈ g1Tube Set.univ 1 1, g5ConjPhasePt z ∈ g1Tube Set.univ 1 1 := fun z hz => by
    refine ⟨star_ne_zero.mpr hz.1, Set.mem_univ _, ?_, ?_, ?_⟩
    · simpa [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1
    · simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1
    · simpa [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2
  have hTubeSwap : ∀ z ∈ g1Tube Set.univ 1 1, swapPhase z ∈ g1Tube Set.univ 1 1 := fun _ hz =>
    ⟨hz.1, Set.mem_univ _, hz.2.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
  have hTubeConjEq : f1ConjPhaseSet (g1Tube Set.univ 1 1) = g1Tube Set.univ 1 1 := by
    ext z; constructor
    · intro hz
      have hinv : g5ConjPhasePt (g5ConjPhasePt z) = z := by
        apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
      simpa [hinv] using hTubeConj (g5ConjPhasePt z) hz
    · intro hz; exact hTubeConj z hz
  -- Phase-space directional derivative helpers on g1Tube Set.univ 1 1
  have hPhDirCongr : ∀ (v : F1PhasePt) (n : ℕ) {g1 g2 : F1PhasePt → ℂ},
      Set.EqOn g1 g2 (g1Tube Set.univ 1 1) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] g1) ((fun h z => fderiv ℂ h z v)^[n] g2) (g1Tube Set.univ 1 1) := by
    intro v n; induction n with
    | zero => intro _ _ h; exact h
    | succ n ih =>
      intro g1 g2 h q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOTube.mem_nhds hq) (ih h)))
  have hPhDirAna : ∀ (v : F1PhasePt) (n : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[n] g) (g1Tube Set.univ 1 1) := by
    intro v n; induction n with
    | zero => intro _ hg; exact hg
    | succ n ih =>
      intro g hg; rw [Function.iterate_succ']
      exact fun q hq => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih hg q hq).fderiv
  have hPhDirComm : ∀ (v w : F1PhasePt) (k l : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] ((fun h z => fderiv ℂ h z w)^[l] g))
        ((fun h z => fderiv ℂ h z w)^[l] ((fun h z => fderiv ℂ h z v)^[k] g)) (g1Tube Set.univ 1 1) := by
    have hcomm1 : ∀ (v w : F1PhasePt) {g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
        ∀ {q}, q ∈ g1Tube Set.univ 1 1 →
          fderiv ℂ (fun z => fderiv ℂ g z w) q v = fderiv ℂ (fun z => fderiv ℂ g z v) q w := by
      intro v w g hg q hq
      have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) g q := (hg q hq).contDiffAt
      have h1 : fderiv ℂ (fun z => fderiv ℂ g z w) q v = (fderiv ℂ (fderiv ℂ g) q v) w := by
        have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ g z))
            ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ g) q)) q :=
          (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp q ((hg q hq).fderiv.differentiableAt.hasFDerivAt)
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hd.fderiv
      have h2 : fderiv ℂ (fun z => fderiv ℂ g z v) q w = (fderiv ℂ (fderiv ℂ g) q w) v := by
        have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ g z))
            ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ g) q)) q :=
          (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp q ((hg q hq).fderiv.differentiableAt.hasFDerivAt)
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) hd.fderiv
      rw [h1, h2]; exact (hcd.isSymmSndFDerivAt le_top).eq v w
    intro v w k l; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      have hstep1 : ∀ (n : ℕ) {g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
          Set.EqOn (fun z => fderiv ℂ ((fun h x => fderiv ℂ h x w)^[n] g) z v)
            ((fun h x => fderiv ℂ h x w)^[n] (fun z => fderiv ℂ g z v)) (g1Tube Set.univ 1 1) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg q hq
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hgn := hPhDirAna w n hg
          exact (hcomm1 v w hgn hq).trans (hPhDirCongr w 1 (ihn hg) hq)
      intro g hg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hPhDirCongr v 1 (ihk hg) hq).trans (hstep1 l (hPhDirAna v k hg) hq)
  let swapCLM : F1PhasePt →L[ℂ] F1PhasePt :=
    LinearMap.mkContinuous
      { toFun := swapPhase
        map_add' := fun a b => by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
        map_smul' := fun c a => by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase]) }
      1 (fun q => by
        rw [one_mul]
        have hvec : ∀ v : F1Coord, ‖(![v 0, v 2, v 1] : F1Coord)‖ ≤ ‖v‖ := fun v => by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
          intro i; fin_cases i
          · exact norm_le_pi_norm v 0
          · exact norm_le_pi_norm v 2
          · exact norm_le_pi_norm v 1
        simp only [swapPhase, Prod.norm_def]
        exact max_le_max (hvec q.1) (hvec q.2))
  have hSwapDirIter : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => g (swapPhase z)))
        (fun z => ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase z)) (g1Tube Set.univ 1 1) := by
    intro v k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := hPhDirCongr v 1 (ih hg) hq
      have hfk := hPhDirAna (swapPhase v) k hg (swapPhase q) (hTubeSwap q hq)
      have hcomp : HasFDerivAt (fun z => ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapCLM z))
          ((fderiv ℂ ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase q)).comp swapCLM) q :=
        hfk.differentiableAt.hasFDerivAt.comp q swapCLM.hasFDerivAt
      have h2 : fderiv ℂ (fun z => ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase z)) q v =
          fderiv ℂ ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase q) (swapPhase v) :=
        congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv
      exact h1.trans h2
  have hConjPhaseAdd : ∀ q1 q2 : F1PhasePt, g5ConjPhasePt (q1 + q2) = g5ConjPhasePt q1 + g5ConjPhasePt q2 := fun q1 q2 => by
    apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
  have hConjPhaseSmul : ∀ (c : ℂ) (q : F1PhasePt), g5ConjPhasePt (c • q) = (star c) • g5ConjPhasePt q := fun c q => by
    apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
  have hConjPhaseNorm : ∀ q : F1PhasePt, ‖g5ConjPhasePt q‖ = ‖q‖ := fun q => by
    have hvec : ∀ v : F1Coord, ‖conjVec v‖ = ‖v‖ := fun v => by
      simp only [Pi.norm_def, conjVec, nnnorm_star]
    simp only [Prod.norm_def, g5ConjPhasePt, hvec]
  have hConjPhaseCont : Continuous g5ConjPhasePt := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]; intro i
      exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)
    · rw [continuous_pi_iff]; intro i
      exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd)
  have hConjDirIter : ∀ {v : F1PhasePt}, g5ConjPhasePt v = v → ∀ (k : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      ∀ q ∈ g1Tube Set.univ 1 1,
        ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (g (g5ConjPhasePt z)))) q =
          star (((fun h z => fderiv ℂ h z v)^[k] g) (g5ConjPhasePt q)) := by
    intro v hv k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (fun h z => fderiv ℂ h z v)^[k] (fun z => star (g (g5ConjPhasePt z))) =ᶠ[𝓝 q]
          fun z => star (((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt z)) :=
        Filter.eventually_of_mem (hOTube.mem_nhds hq) (ih hg)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq]
      have hgk := (hPhDirAna v k hg (g5ConjPhasePt q) (hTubeConj q hq)).differentiableAt
      let L := fderiv ℂ ((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt q)
      have hL : HasFDerivAt ((fun h w => fderiv ℂ h w v)^[k] g) L (g5ConjPhasePt q) := hgk.hasFDerivAt
      let Lc : F1PhasePt →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun w => star (L (g5ConjPhasePt w))
            map_add' := fun w1 w2 => by rw [hConjPhaseAdd, map_add, star_add]
            map_smul' := fun c w => by
              rw [hConjPhaseSmul, map_smul, smul_eq_mul, star_mul', star_star]; simp }
          ‖L‖ (fun w => by
            change ‖star (L (g5ConjPhasePt w))‖ ≤ ‖L‖ * ‖w‖
            rw [norm_star, ← hConjPhaseNorm w]; exact L.le_opNorm _)
      have hLc : HasFDerivAt (fun z => star (((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt z))) Lc q := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
        rw [Asymptotics.isLittleO_iff] at hL ⊢
        intro c hc
        have hev' := hL hc
        have hcont0 : Tendsto g5ConjPhasePt (𝓝 0) (𝓝 0) := by
          have h0 : g5ConjPhasePt 0 = 0 := by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec])
          have hc0 : Tendsto g5ConjPhasePt (𝓝 (0 : F1PhasePt)) (𝓝 (g5ConjPhasePt 0)) :=
            hConjPhaseCont.continuousAt
          rwa [h0] at hc0
        filter_upwards [hcont0.eventually hev'] with h hh
        have hEq : star (((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt (q + h))) -
              star (((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt q)) - Lc h =
            star (((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt q + g5ConjPhasePt h) -
              ((fun h w => fderiv ℂ h w v)^[k] g) (g5ConjPhasePt q) - L (g5ConjPhasePt h)) := by
          rw [hConjPhaseAdd]; simp [Lc]
        rw [hEq, norm_star, ← hConjPhaseNorm h]; exact hh
      rw [hLc.fderiv]
      change star (L (g5ConjPhasePt v)) = star (L v)
      rw [hv]
  have hConjAna := hh4b2a.2.2.2.2.2.2.2.1
  have hTayConj : ∀ (l h b0 b1 : ℕ) (q : G1Q),
      g1SymTaylorCoeff m (h4LinearBaseOp M_swap (f1ZConj P)) l h ![b0, b1] q =
        star (g1SymTaylorCoeff m P l h ![b1, b0] ![star (q 1), star (q 0)]) := by
    intro l h b0 b1 q
    have hPconj_ana : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZConj P) := by
      rw [← hTubeConjEq]; exact hConjAna m (g1Tube Set.univ 1 1) P hP
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube Set.univ 1 1 :=
      ⟨by norm_num, Set.mem_univ _, by simp, by simp, by simp⟩
    have hv0 : swapPhase (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
    have hv1 : swapPhase (0, Pi.single 1 1) = (0, Pi.single 2 1) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
    have hv2 : swapPhase (0, Pi.single 2 1) = (0, Pi.single 1 1) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
    have hPc_f : AnalyticOnNhd ℂ (f1ZPiece (f1ZConj P) (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
      (hPconj_ana.2.2.2.1 l).1
    have hP_f : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
      (hP.2.2.2.1 l).1
    have hDPeq : ∀ j : Fin 3, f1DP j = fun h z => fderiv ℂ h z (0, Pi.single j 1) := fun _ => rfl
    have hpiece_sw : f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ)) =
        fun z => f1ZPiece (f1ZConj P) (m - (l : ℤ)) (swapPhase z) := by
      funext ⟨y, p⟩; rw [f1ZPiece, hSwapOpEq]; rfl
    have hs1 : Set.EqOn ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ))))
        (fun z => ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (swapPhase z)) (g1Tube Set.univ 1 1) := by
      rw [hpiece_sw, hDPeq 2, hDPeq 1]
      simpa [hv2] using hSwapDirIter (0, Pi.single 2 1) b1 hPc_f
    have hs1_ana : AnalyticOnNhd ℂ ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (g1Tube Set.univ 1 1) :=
      hPhDirAna _ b1 hPc_f
    have hs2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ)))))
        (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (swapPhase z))
        (g1Tube Set.univ 1 1) := fun z hz => by
      have ha := hPhDirCongr (0, Pi.single 1 1) b0 hs1 hz
      have hb := hSwapDirIter (0, Pi.single 1 1) b0 hs1_ana hz
      rw [hv1] at hb; exact ha.trans hb
    have hs2_ana : AnalyticOnNhd ℂ ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        (g1Tube Set.univ 1 1) := hPhDirAna _ b0 hs1_ana
    have hs3a := hPhDirCongr (Pi.single 0 1, 0) h hs2 hpt
    have hs3b := hSwapDirIter (Pi.single 0 1, 0) h hs2_ana hpt
    rw [hv0] at hs3b
    have hsw_comm : Set.EqOn ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (g1Tube Set.univ 1 1) :=
      hPhDirComm (0, Pi.single 2 1) (0, Pi.single 1 1) b0 b1 hPc_f
    have hs3c := hPhDirCongr (Pi.single 0 1, 0) h hsw_comm (hTubeSwap _ hpt)
    have hc1 : Set.EqOn ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))
        (fun z => star (((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g5ConjPhasePt z))) (g1Tube Set.univ 1 1) :=
      fun z hz => hConjDirIter (v := (0, Pi.single 2 1))
        (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) b0 hP_f z hz
    have hc1_ana : AnalyticOnNhd ℂ ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g1Tube Set.univ 1 1) :=
      hPhDirAna _ b0 hP_f
    have hc2 : Set.EqOn ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
        (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))
        (g1Tube Set.univ 1 1) := fun z hz => by
      have ha := hPhDirCongr (0, Pi.single 1 1) b1 hc1 hz
      have hb := hConjDirIter (v := (0, Pi.single 1 1))
        (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) b1 hc1_ana z hz
      exact ha.trans hb
    have hc2_ana : AnalyticOnNhd ℂ ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))))
        (g1Tube Set.univ 1 1) := hPhDirAna _ b1 hc1_ana
    have hc3a := hPhDirCongr (Pi.single 0 1, 0) h hc2 (hTubeSwap _ hpt)
    have hc3b := hConjDirIter (v := (Pi.single 0 1, 0))
      (by apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, conjVec])) h hc2_ana
      (swapPhase (![0, q 0, q 1], ![1, 0, 0])) (hTubeSwap _ hpt)
    have hpt_eq : g5ConjPhasePt (swapPhase (![0, q 0, q 1], ![1, 0, 0])) =
        (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0]) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, swapPhase, conjVec])
    rw [hpt_eq] at hc3b
    unfold g1SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
    have hmain : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ))))))
          (![0, q 0, q 1], ![1, 0, 0]) =
        star (((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))))
          (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0])) :=
      hs3a.trans (hs3b.trans (hs3c.trans (hc3a.trans hc3b)))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
    rw [hmain]; ring
  intro r qt hqt
  change star (g1Act m P f r (conjModPt qt).1 (conjModPt qt).2) =
    g1Act m (h4LinearBaseOp M_swap (f1ZConj P)) (g5ModFormConj f) r qt.1 qt.2
  unfold g1Act
  simp only [star_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l hl =>
    Finset.sum_congr rfl fun h hh => ?_
  have hle : r0 + l + h ≤ r := by
    have := Finset.mem_range.mp hr0; have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hh; omega
  set N : ℕ := r - r0 - l - h
  have hN : r + 1 - r0 - l - h = N + 1 := by omega
  rw [hN, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b0 hb0 => ?_
  have hb0N : b0 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
  have hs1 : N + 1 - 1 - b0 = N - b0 := by omega
  have hs2 : r - r0 - l - h - (N - b0) = b0 := by omega
  have hs3 : r - r0 - l - h - b0 = N - b0 := by omega
  have hsum_b : N - b0 + b0 = b0 + (N - b0) := Nat.add_comm _ _
  have hq1 : (conjModPt qt).1 = ![star (qt.1 1), star (qt.1 0)] := rfl
  rw [hs1, hs2, hs3, hsum_b, star_mul', hq1, ← hTayConj l h b0 (N - b0) qt.1]
  congr 1
  set s : ℤ := m - (l : ℤ) - ((b0 + (N - b0) : ℕ) : ℤ)
  have hf_r0 : AnalyticOnNhd ℂ (g1ModPiece f r0) (g1ConeDom Set.univ) := (hf.2.2.2.1 r0).1
  have hInner_ana : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) x)
      (g1ConeDom Set.univ) := fun x hx =>
    (analyticAt_snd.zpow hx.2).mul (hModDirAna _ b0 (hModDirAna _ (N - b0) hf_r0) x hx)
  have hInner_eq : Set.EqOn
      (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, N - b0] (g1ModPiece (g5ModFormConj f) r0) x)
      (fun x : G1ModPt => star ((conjModPt x).2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) (conjModPt x)))
      (g1ConeDom Set.univ) := fun x hx => by
    dsimp only
    have hqeq : g1ModPiece (g5ModFormConj f) r0 = fun z => star (g1ModPiece f r0 (conjModPt z)) := rfl
    rw [hqeq, hIterQConj b0 (N - b0) hf_r0 hx]
    simp [conjModPt, star_mul', star_zpow₀]
  have hWeylCongr : ∀ (k : ℕ) {g1 g2 : G1ModPt → ℂ}, Set.EqOn g1 g2 (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (g1ConeDom Set.univ) := by
    intro k; induction k with
    | zero => intro _ _ he; exact he
    | succ k ihk =>
      intro g1 g2 he x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hx) (ihk he)))
      change -(fderiv ℂ (g1WeylZ^[k] g1) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g1 x) =
        -(fderiv ℂ (g1WeylZ^[k] g2) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g2 x)
      rw [hfd, ihk he hx]
  exact ((hWeylCongr h hInner_eq hqt).trans (hWeylZConj h hInner_ana hqt)).symm

private theorem j7_part6c_coupled_witness
    (hh4 : T_h_4c2d_real_structure_transport_v1)
    (hF1 : T_f_1_local_model_v1)
    (hG1 : T_g_1_local_model_v1)
    (hh4a : T_h_4a_closed_star_and_contracts_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    ∃ (J_U J_cU : F1ZSym → F1ZSym)
      (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
      let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
      f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
       (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
       (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
       (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
       (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      ∃ q ∈ f1ConicSector,
        Z_U (-1) q.1 q.2 ≠ 0 ∧
        g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
          f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0 := by
  have ⟨hOs, hCs⟩ := j7_conicSector_open_conic
  have ⟨hOTube, hCTube⟩ := j7_g1Tube_open_conic (V := Set.univ) (rZ := 1) (rTheta := 1) isOpen_univ
  have hSubTube : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
  rcases hF1.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨_, hOneAna, _, _, hSmulAna, _, _, hProdAna, hAdjAna, hEqOnAna, _⟩
  rcases hF1.2.2.2.2.2.2.2.2.2.2.2 with
    ⟨hProdCongr, hAdjCongr, hProdAssoc, _, hProdOneR, _, _, _, _, _, _, hAdjProd, _, _⟩
  rcases hh4b2a.2.2.2.2 with
    ⟨_, _, _, hConjAna, _, _, hAnaMono, _, _, _, _, _, _, _, _, _⟩
  have hConjAd := hh4.1.2.1
  have hActUniv := hG1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
  rcases hActUniv with ⟨hActAna, hActCongr, _, _, _, _, _, hActAssoc, _⟩
  have hSectConj : f1ConjPhaseSet f1ConicSector = f1ConicSector := by
    ext q; simp [f1ConjPhaseSet, f1ConicSector, conjVec]
  -- Algebraic properties of U = exp(1/p₀) and Z = exp(2/p₀)
  have hE1_alg := j7_expInvP0_algebra hF1 1 1 1
  have hE1_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 1) := hE1_alg.2.2.2
  have hE1_sq : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) (g5ExpInvP0 2) := by
    simpa [show (1 : ℂ) + 1 = 2 by norm_num] using hE1_alg.2.2.1
  have hE2_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 2) :=
    (j7_expInvP0_algebra hF1 2 1 1).2.2.2
  have hE1_s_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 1)) :=
    hAdjAna f1ConicSector 0 (g5ExpInvP0 1) hE1_unit.1
  have hE1_conj : f1ZConj (g5ExpInvP0 1) = g5ExpInvP0 1 := by
    funext d y p; unfold f1ZConj g5ExpInvP0
    split_ifs <;> simp [conjVec]
  have hE2_conj : f1ZConj (g5ExpInvP0 2) = g5ExpInvP0 2 := by
    funext d y p; unfold f1ZConj g5ExpInvP0
    split_ifs <;> simp [conjVec]
  -- Ruling-swap linear base operator S = h4LinearBaseOp M_swap and inner conjugation A_U = h4AdUnit
  let A_swap : Matrix (Fin 2) (Fin 2) ℂ := g5RulingSwapMatrix
  let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, A_swap 0 0, A_swap 0 1], ![0, A_swap 1 0, A_swap 1 1]]
  have hAdet : A_swap.det ≠ 0 := by
    have h : A_swap.det = -1 := by
      simp [A_swap, g5RulingSwapMatrix, Matrix.det_fin_two]
    rw [h]; norm_num
  have hM_sq : M_swap * M_swap = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_swap, A_swap, g5RulingSwapMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_inv : M_swap⁻¹ = M_swap := Matrix.inv_eq_left_inv hM_sq
  have hM_tr : M_swap.transpose = M_swap := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_swap, A_swap, g5RulingSwapMatrix]
  have hM_mulVec : ∀ v : F1Coord, M_swap.mulVec v = ![v 0, v 2, v 1] := fun v => by
    funext i; fin_cases i <;>
      simp [M_swap, A_swap, g5RulingSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hSwapPhase_eq : ∀ q : F1PhasePt,
      h4LinearBasePhase M_swap q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := fun q => by
    unfold h4LinearBasePhase
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec]
  have hSwapPhase_maps : Set.MapsTo (h4LinearBasePhase M_swap) f1ConicSector f1ConicSector := by
    intro q hq; rw [hSwapPhase_eq]; exact hq
  have hS_sheaf : f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (h4LinearBaseOp M_swap) (h4LinearBasePhase M_swap) :=
    (hh4b2a.1.1 A_swap 1 1 hAdet one_ne_zero one_ne_zero).1
  have hS_loc : f1IsLocalOpMap f1ConicSector f1ConicSector
      (h4LinearBaseOp M_swap) (fun g q => g (h4LinearBasePhase M_swap q)) :=
    hS_sheaf f1ConicSector f1ConicSector hOs hCs (Set.Subset.refl _) hOs hCs (Set.Subset.refl _) hSwapPhase_maps
  have hAd_pair := hh4a.2.2.1 f1ConicSector (g5ExpInvP0 1) hOs hCs (Set.Subset.refl _)
    hE1_unit.1 hE1_unit.2.1 hE1_unit.2.2.1 hE1_unit.2.2.2
  have hAd_loc : f1IsLocalOpMap f1ConicSector f1ConicSector
      (h4AdUnit f1ConicSector (g5ExpInvP0 1)) (fun g q => g q) :=
    hAd_pair.1 f1ConicSector f1ConicSector hOs hCs (Set.Subset.refl _) hOs hCs (Set.Subset.refl _) (fun _ h => h)
  have hAd_spec : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (h4AdUnit f1ConicSector (g5ExpInvP0 1) P) (g5Ad (g5ExpInvP0 1) m P) :=
    fun m P hP => (hAd_pair.2 f1ConicSector m P hOs hCs (Set.Subset.refl _) hP).1
  let S : F1ZSym → F1ZSym := h4LinearBaseOp M_swap
  let A_U : F1ZSym → F1ZSym := h4AdUnit f1ConicSector (g5ExpInvP0 1)
  let J_U : F1ZSym → F1ZSym := fun P => A_U (S P)
  let EJ_U : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun g q => g (h4LinearBasePhase M_swap q)
  let Z_U : F1ZSym := g5ExpInvP0 2
  let j_U : G1ModForm → G1ModForm := g3ActDeg0 (g5ExpInvP0 1)
  have hS_exp : ∀ c : ℂ, S (g5ExpInvP0 c) = g5ExpInvP0 c := fun c => by
    funext d y p; unfold S h4LinearBaseOp g5ExpInvP0
    rw [hM_inv, hM_tr, hM_mulVec]; split_ifs <;> rfl
  have hS_invol : ∀ P : F1ZSym, S (S P) = P := fun P => by
    funext d y p; unfold S h4LinearBaseOp
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec, hM_mulVec, hM_mulVec]
    have hy : (![(![y 0, y 2, y 1] : F1Coord) 0, (![y 0, y 2, y 1] : F1Coord) 2,
        (![y 0, y 2, y 1] : F1Coord) 1] : F1Coord) = y := by funext i; fin_cases i <;> rfl
    have hp : (![(![p 0, p 2, p 1] : F1Coord) 0, (![p 0, p 2, p 1] : F1Coord) 2,
        (![p 0, p 2, p 1] : F1Coord) 1] : F1Coord) = p := by funext i; fin_cases i <;> rfl
    rw [hy, hp]
  have hS_conj : ∀ P : F1ZSym, f1ZConj (S (f1ZConj P)) = S P := fun P => by
    funext d y p; unfold S h4LinearBaseOp f1ZConj
    dsimp only
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec, hM_mulVec, hM_mulVec]
    have hy : conjVec (![conjVec y 0, conjVec y 2, conjVec y 1] : F1Coord) = ![y 0, y 2, y 1] := by
      funext i; fin_cases i <;> simp [conjVec]
    have hp : conjVec (![conjVec p 0, conjVec p 2, conjVec p 1] : F1Coord) = ![p 0, p 2, p 1] := by
      funext i; fin_cases i <;> simp [conjVec]
    rw [hy, hp, star_star]
  have hJ_loc : f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U := by
    refine ⟨fun _ _ hPQ => hAd_loc.1 _ _ (hS_loc.1 _ _ hPQ),
      fun d q hq => (hAd_loc.1 _ _ hS_loc.2.1 d q hq).trans (hAd_loc.2.1 d q hq),
      fun P Q d q hq => (hAd_loc.1 _ _ (hS_loc.2.2.1 P Q) d q hq).trans (hAd_loc.2.2.1 _ _ d q hq),
      fun c P d q hq => (hAd_loc.1 _ _ (hS_loc.2.2.2.1 c P) d q hq).trans (hAd_loc.2.2.2.1 c _ d q hq),
      fun m P hP => ⟨(hAd_loc.2.2.2.2.1 m _ (hS_loc.2.2.2.2.1 m P hP).1).1, fun q hq =>
        ((hAd_loc.2.2.2.2.1 m _ (hS_loc.2.2.2.2.1 m P hP).1).2 q hq).trans
          ((hS_loc.2.2.2.2.1 m P hP).2 q hq)⟩,
      fun m n P Q hP hQ d q hq =>
        (hAd_loc.1 _ _ (hS_loc.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
          (hAd_loc.2.2.2.2.2.1 m n _ _ (hS_loc.2.2.2.2.1 m P hP).1 (hS_loc.2.2.2.2.1 n Q hQ).1 d q hq),
      fun m P hP d q hq =>
        (hAd_loc.1 _ _ (hS_loc.2.2.2.2.2.2 m P hP) d q hq).trans
          (hAd_loc.2.2.2.2.2.2 m _ (hS_loc.2.2.2.2.1 m P hP).1 d q hq)⟩
  -- Operator real square g5SatisfiesRealSquare
  have hRealSq : g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_U Z_U Z_U := by
    refine ⟨hE2_unit, hE2_unit, fun m P hP => ?_, ?_⟩
    · have hPc : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by
        rw [← hSectConj]; exact hConjAna m f1ConicSector P hP
      have hSPc : f1ZIsAnalytic m f1ConicSector (S (f1ZConj P)) := (hS_loc.2.2.2.2.1 m _ hPc).1
      have hJP_eq : f1ZEqOn f1ConicSector (J_U (f1ZConj P)) (g5Ad (g5ExpInvP0 1) m (S (f1ZConj P))) :=
        hAd_spec m _ hSPc
      have hConj_JP : f1ZEqOn f1ConicSector (f1ZConj (J_U (f1ZConj P))) (g5Ad (g5ExpInvP0 1) m (S P)) := by
        intro d q hq
        have hq' : g5ConjPhasePt q ∈ f1ConicSector := by
          change q ∈ f1ConjPhaseSet f1ConicSector; rwa [hSectConj]
        have h1 : f1ZConj (J_U (f1ZConj P)) d q.1 q.2 =
            f1ZConj (g5Ad (g5ExpInvP0 1) m (S (f1ZConj P))) d q.1 q.2 := by
          change star (J_U (f1ZConj P) d (conjVec q.1) (conjVec q.2)) = _
          rw [hJP_eq d (conjVec q.1, conjVec q.2) hq']; rfl
        have h2 := hConjAd f1ConicSector m (g5ExpInvP0 1) (S (f1ZConj P)) hE1_unit.1 hSPc d q (by rwa [hSectConj])
        rw [hE1_conj, hS_conj] at h2
        exact h1.trans h2
      have hSP_ana : f1ZIsAnalytic m f1ConicSector (S P) := (hS_loc.2.2.2.2.1 m P hP).1
      have hE1_SP_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) (S P)) := by
        simpa [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) (S P) hE1_unit.1 hSP_ana
      have hS_Conj_JP : f1ZEqOn f1ConicSector (S (f1ZConj (J_U (f1ZConj P)))) (g5Ad (g5ExpInvP0 1) m P) := by
        intro d q hq
        have h1 : S (f1ZConj (J_U (f1ZConj P))) d q.1 q.2 =
            S (g5Ad (g5ExpInvP0 1) m (S P)) d q.1 q.2 :=
          hS_loc.1 _ _ hConj_JP d q hq
        have h2 : S (g5Ad (g5ExpInvP0 1) m (S P)) d q.1 q.2 =
            f1ZProd m 0 (S (f1ZProd 0 m (g5ExpInvP0 1) (S P))) (S (f1ZAdjoint 0 (g5ExpInvP0 1))) d q.1 q.2 :=
          hS_loc.2.2.2.2.2.1 m 0 _ _ hE1_SP_ana hE1_s_ana d q hq
        have hL : f1ZEqOn f1ConicSector (S (f1ZProd 0 m (g5ExpInvP0 1) (S P)))
            (f1ZProd 0 m (g5ExpInvP0 1) P) := by
          intro e z hz
          have h : S (f1ZProd 0 m (g5ExpInvP0 1) (S P)) e z.1 z.2 =
              f1ZProd 0 m (S (g5ExpInvP0 1)) (S (S P)) e z.1 z.2 :=
            hS_loc.2.2.2.2.2.1 0 m _ _ hE1_unit.1 hSP_ana e z hz
          rwa [hS_exp, hS_invol] at h
        have hR : f1ZEqOn f1ConicSector (S (f1ZAdjoint 0 (g5ExpInvP0 1)))
            (f1ZAdjoint 0 (g5ExpInvP0 1)) := by
          intro e z hz
          have h : S (f1ZAdjoint 0 (g5ExpInvP0 1)) e z.1 z.2 =
              f1ZAdjoint 0 (S (g5ExpInvP0 1)) e z.1 z.2 :=
            hS_loc.2.2.2.2.2.2 0 _ hE1_unit.1 e z hz
          rwa [hS_exp] at h
        exact h1.trans (h2.trans (hProdCongr f1ConicSector hOs m 0 _ _ _ _ hL hR d q hq))
      have hE1P_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) P) := by
        simpa [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) P hE1_unit.1 hP
      have hAd1P_ana : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 1) m P) := by
        simpa [g5Ad, add_zero] using hProdAna f1ConicSector m 0 _ _ hE1P_ana hE1_s_ana
      have hE1E1P_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P)) := by
        simpa [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) _ hE1_unit.1 hE1P_ana
      intro d q hq
      calc J_U (f1ZConj (J_U (f1ZConj P))) d q.1 q.2
          = A_U (g5Ad (g5ExpInvP0 1) m P) d q.1 q.2 := hAd_loc.1 _ _ hS_Conj_JP d q hq
        _ = g5Ad (g5ExpInvP0 1) m (g5Ad (g5ExpInvP0 1) m P) d q.1 q.2 := hAd_spec m _ hAd1P_ana d q hq
        _ = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P))
              (f1ZAdjoint 0 (g5ExpInvP0 1))) (f1ZAdjoint 0 (g5ExpInvP0 1)) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (fun e z hz => by
                simpa [g5Ad, zero_add, add_zero] using
                  (hProdAssoc f1ConicSector 0 m 0 (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P)
                    (f1ZAdjoint 0 (g5ExpInvP0 1)) hE1_unit.1 hE1P_ana hE1_s_ana e z hz).symm)
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P))
              (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 1)) (f1ZAdjoint 0 (g5ExpInvP0 1))) d q.1 q.2 := by
            simpa [add_zero] using
              hProdAssoc f1ConicSector m 0 0 _ (f1ZAdjoint 0 (g5ExpInvP0 1)) (f1ZAdjoint 0 (g5ExpInvP0 1))
                hE1E1P_ana hE1_s_ana hE1_s_ana d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) P)
              (f1ZAdjoint 0 (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1))) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (fun e z hz => by
                simpa [zero_add] using
                  (hProdAssoc f1ConicSector 0 0 m (g5ExpInvP0 1) (g5ExpInvP0 1) P
                    hE1_unit.1 hE1_unit.1 hP e z hz).symm)
              (fun e z hz => by
                simpa [zero_add] using
                  (hAdjProd f1ConicSector 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1) hE1_unit.1 hE1_unit.1 e z hz).symm)
              d q hq
        _ = g5Ad (g5ExpInvP0 2) m P d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (hProdCongr f1ConicSector hOs 0 m _ _ _ _ hE1_sq (fun _ _ _ => rfl))
              (hAdjCongr f1ConicSector hOs hCs 0 _ _ hE1_sq) d q hq
    · -- J_U (f1ZConj Z_U) = Z_U on f1ConicSector
      change f1ZEqOn f1ConicSector (A_U (S (f1ZConj (g5ExpInvP0 2)))) (g5ExpInvP0 2)
      rw [hE2_conj, hS_exp]
      have h12 := (j7_expInvP0_algebra hF1 1 1 2).2.2.1
      have h3m1 := (j7_expInvP0_algebra hF1 1 (1 + 2) (-1)).2.2.1
      have h1adj := hE1_alg.2.1
      intro d q hq
      calc A_U (g5ExpInvP0 2) d q.1 q.2
          = g5Ad (g5ExpInvP0 1) 0 (g5ExpInvP0 2) d q.1 q.2 := hAd_spec 0 _ hE2_unit.1 d q hq
        _ = f1ZProd 0 0 (g5ExpInvP0 (1 + 2)) (g5ExpInvP0 (-1)) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs 0 0 _ _ _ _ h12 h1adj d q hq
        _ = g5ExpInvP0 (1 + 2 + -1) d q.1 q.2 := h3m1 d q hq
        _ = g5ExpInvP0 2 d q.1 q.2 := by rw [show (1 : ℂ) + 2 + -1 = 2 by ring]
  -- Module real square and unconditional locality / ℂ-linearity / analyticity / antilinear semilinearity
  have hE1_tube : f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) (g5ExpInvP0 1) :=
    hAnaMono 0 f1ConicSector (g1Tube Set.univ 1 1) (g5ExpInvP0 1) hOTube hCTube hSubTube hE1_unit.1
  have hE1_s_tube : f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) (f1ZAdjoint 0 (g5ExpInvP0 1)) :=
    hAnaMono 0 f1ConicSector (g1Tube Set.univ 1 1) _ hOTube hCTube hSubTube hE1_s_ana
  have hConj_comm : ∀ f : G1ModForm, g5ModFormConj (j_U (g5ModFormConj f)) = j_U f := by
    intro f; funext r q t
    unfold g5ModFormConj j_U g3ActDeg0
    rw [j7_expInvP0_g1Act 1, j7_expInvP0_g1Act 1, star_sum]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    have hqeq : (![star ((![star (q 1), star (q 0)] : G1Q) 1),
        star ((![star (q 1), star (q 0)] : G1Q) 0)] : G1Q) = q := by
      funext i; fin_cases i <;> simp
    simp only [star_mul', star_inv₀, star_natCast, star_pow, star_one, star_zpow₀, star_star, hqeq]
  have hRealModSq : g5SatisfiesRealModSquare (g1ConeDom Set.univ) (g1ConeDom Set.univ) j_U j_U Z_U := by
    intro d m hm r qt hqt
    rw [hConj_comm m]
    calc j_U (j_U m) r qt.1 qt.2
        = g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) m r qt.1 qt.2 := by
          simpa [j_U, g3ActDeg0, zero_add] using
            (hActAssoc 0 0 d (g5ExpInvP0 1) (g5ExpInvP0 1) m hE1_tube hE1_tube hm r qt hqt).symm
      _ = g3ActDeg0 Z_U m r qt.1 qt.2 :=
          hActCongr 0 _ _ m m (fun e z hz => hE1_sq e z (hSubTube hz)) (fun _ _ _ => rfl) r qt hqt
  have hModProps :
      (∀ f g, g1ModEqOn (g1ConeDom Set.univ) f g → g1ModEqOn (g1ConeDom Set.univ) (j_U f) (j_U g)) ∧
      (∀ f g, g1ModEqOn (g1ConeDom Set.univ) (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
      (∀ c f, g1ModEqOn (g1ConeDom Set.univ) (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom Set.univ) f → g1ModIsAnalytic d (g1ConeDom Set.univ) (j_U f)) ∧
      (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d (g1ConeDom Set.univ) f →
        g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1Act m P f)))
          (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f)))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f g hfg r qt hqt
      change g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2 = g1Act 0 (g5ExpInvP0 1) g r qt.1 qt.2
      rw [j7_expInvP0_g1Act 1, j7_expInvP0_g1Act 1]
      exact Finset.sum_congr rfl fun r0 _ => by rw [hfg r0 qt hqt]
    · intro f g r qt _
      change g1Act 0 (g5ExpInvP0 1) (g1ModAdd f g) r qt.1 qt.2 =
        g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2 + g1Act 0 (g5ExpInvP0 1) g r qt.1 qt.2
      rw [j7_expInvP0_g1Act 1, j7_expInvP0_g1Act 1, j7_expInvP0_g1Act 1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r0 _ => by simp only [g1ModAdd]; ring
    · intro c f r qt _
      change g1Act 0 (g5ExpInvP0 1) (g1ModSmul c f) r qt.1 qt.2 =
        c * g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2
      rw [j7_expInvP0_g1Act 1, j7_expInvP0_g1Act 1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r0 _ => by simp only [g1ModSmul]; ring
    · intro d f hf
      simpa [j_U, g3ActDeg0, zero_add] using hActAna 0 d (g5ExpInvP0 1) f hE1_tube hf
    · intro m d P f hP hf
      have hP_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P :=
        hAnaMono m f1ConicSector (g1Tube Set.univ 1 1) P hOTube hCTube hSubTube hP
      have hPc_sect : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by
        rw [← hSectConj]; exact hConjAna m f1ConicSector P hP
      set Q := S (f1ZConj P)
      have hQ_sect : f1ZIsAnalytic m f1ConicSector Q := (hS_loc.2.2.2.2.1 m _ hPc_sect).1
      have hQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) Q :=
        hAnaMono m f1ConicSector (g1Tube Set.univ 1 1) Q hOTube hCTube hSubTube hQ_sect
      have hfc : g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := j7_modFormConj_analytic hf
      have hJQ_sect : f1ZEqOn f1ConicSector (J_U (f1ZConj P)) (g5Ad (g5ExpInvP0 1) m Q) :=
        hAd_spec m Q hQ_sect
      have hEQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 1) Q) := by
        simpa [zero_add] using hProdAna (g1Tube Set.univ 1 1) 0 m (g5ExpInvP0 1) Q hE1_tube hQ_tube
      have hAdQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (g5Ad (g5ExpInvP0 1) m Q) := by
        simpa [g5Ad, add_zero] using hProdAna (g1Tube Set.univ 1 1) m 0 _ _ hEQ_tube hE1_s_tube
      have hJQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (J_U (f1ZConj P)) :=
        hEqOnAna (g1Tube Set.univ 1 1) m _ _ hAdQ_tube (fun e z hz => (hJQ_sect e z (hSubTube hz)).symm)
      have hProdEq : f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 1) Q)
          (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) := by
        intro e z hz
        calc f1ZProd 0 m (g5ExpInvP0 1) Q e z.1 z.2
            = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) Q) f1ZOne e z.1 z.2 :=
              (hProdOneR (g1Tube Set.univ 1 1) m _ hEQ_tube e z hz).symm
          _ = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) Q)
                (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 1)) (g5ExpInvP0 1)) e z.1 z.2 :=
              hProdCongr (g1Tube Set.univ 1 1) hOTube m 0 _ _ _ _ (fun _ _ _ => rfl)
                (fun e' w hw => (hE1_unit.2.2.1 e' w (hSubTube hw)).symm) e z hz
          _ = f1ZProd m 0 (g5Ad (g5ExpInvP0 1) m Q) (g5ExpInvP0 1) e z.1 z.2 := by
              simpa [g5Ad, add_zero] using
                (hProdAssoc (g1Tube Set.univ 1 1) m 0 0 _ (f1ZAdjoint 0 (g5ExpInvP0 1)) (g5ExpInvP0 1)
                  hEQ_tube hE1_s_tube hE1_tube e z hz).symm
          _ = f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1) e z.1 z.2 :=
              hProdCongr (g1Tube Set.univ 1 1) hOTube m 0 _ _ _ _
                (fun e' w hw => (hJQ_sect e' w (hSubTube hw)).symm) (fun _ _ _ => rfl) e z hz
      intro r qt hqt
      have hL1 : j_U (g5ModFormConj (g1Act m P f)) r qt.1 qt.2 =
          g1Act 0 (g5ExpInvP0 1) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 :=
        hActCongr 0 _ _ _ _ (fun _ _ _ => rfl) (j7_modFormConj_g1Act hG1 hh4b2a hP_tube hf) r qt hqt
      have hL2 : g1Act 0 (g5ExpInvP0 1) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 =
          g1Act m (f1ZProd 0 m (g5ExpInvP0 1) Q) (g5ModFormConj f) r qt.1 qt.2 := by
        simpa [zero_add] using
          (hActAssoc 0 m d (g5ExpInvP0 1) Q (g5ModFormConj f) hE1_tube hQ_tube hfc r qt hqt).symm
      have hL3 : g1Act m (f1ZProd 0 m (g5ExpInvP0 1) Q) (g5ModFormConj f) r qt.1 qt.2 =
          g1Act m (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) (g5ModFormConj f) r qt.1 qt.2 :=
        hActCongr m _ _ _ _ hProdEq (fun _ _ _ => rfl) r qt hqt
      have hL4 : g1Act m (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) (g5ModFormConj f) r qt.1 qt.2 =
          g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f)) r qt.1 qt.2 := by
        simpa [add_zero, j_U, g3ActDeg0] using
          hActAssoc m 0 d (J_U (f1ZConj P)) (g5ExpInvP0 1) (g5ModFormConj f) hJQ_tube hE1_tube hfc r qt hqt
      exact hL1.trans (hL2.trans (hL3.trans hL4))
  -- Pointwise nontriviality witness at q0 = (0, ![1, 0, 0])
  obtain ⟨hq0, hAd_neg2⟩ := j7_expInvP0_ad_y0_neg2 hF1 2
  refine ⟨J_U, J_U, EJ_U, EJ_U, Z_U, Z_U, j_U, j_U,
    hJ_loc, hJ_loc, hRealSq, hRealModSq, hModProps, hModProps,
    (0, ![1, 0, 0]), hq0, ?_, ?_, ?_, ?_⟩
  · simp [Z_U, g5ExpInvP0]
  · rw [hAd_neg2]; norm_num
  · have hI_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZConj (f1ZSmul Complex.I f1ZOne)) := by
      rw [← hSectConj]
      exact hConjAna 0 f1ConicSector _ (hSmulAna f1ConicSector 0 Complex.I f1ZOne (hOneAna f1ConicSector hOs hCs))
    have hSI : S (f1ZConj (f1ZSmul Complex.I f1ZOne)) = f1ZConj (f1ZSmul Complex.I f1ZOne) := by
      funext d y p; unfold S h4LinearBaseOp f1ZConj f1ZSmul f1ZOne f1OfDrop f1DropOne
      split_ifs <;> simp
    have hJ_val : J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] = -Complex.I := by
      change A_U (S (f1ZConj (f1ZSmul Complex.I f1ZOne))) 0 0 ![1, 0, 0] = -Complex.I
      rw [hSI]
      have hAd0 : A_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] =
          g5Ad (g5ExpInvP0 1) 0 (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] :=
        hAd_spec 0 _ hI_ana 0 (0, ![1, 0, 0]) hq0
      rw [hAd0]
      have he1 : g5ExpInvP0 1 0 0 ![1, 0, 0] = 1 := by simp [g5ExpInvP0]
      have hes1 : f1ZAdjoint 0 (g5ExpInvP0 1) 0 0 ![1, 0, 0] = 1 := by
        rw [hE1_alg.2.1 0 (0, ![1, 0, 0]) hq0]; simp [g5ExpInvP0]
      simp [g5Ad, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, f1ZConj, f1ZSmul, f1ZOne, f1DropOne, he1, hes1]
    have hAdj_val : f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = Complex.I := by
      simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne]
    rw [hJ_val, hAdj_val]
    intro hEq
    have hIm := congrArg Complex.im hEq
    norm_num at hIm
  · change g1Act 0 (g5ExpInvP0 1) g1ModGen 1 ![0, 0] 1 ≠ 0
    rw [j7_expInvP0_g1Act 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [g1ModGen]

/-! ### Main Theorem Proof -/

theorem S_j_7_lorentz_antilinear_duality_v1_v1
    (h84 : T_8_4_real_spin_arrows_v1)
    (hh4 : T_h_4c2d_real_structure_transport_v1)
    (hF1 : T_f_1_local_model_v1)
    (hG1 : T_g_1_local_model_v1)
    (hh4a : T_h_4a_closed_star_and_contracts_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_j_7_lorentz_antilinear_duality_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Algebraic Hermitian local-twistor duality H_LT and antilinear J_LT
  · refine ⟨j7_hermitianH_conjTranspose, j7_hermitianH_mul_self, j7_hermitianH_det,
      j7_hermitianH_inv, ?_, ?_, ?_, ?_, ?_⟩
    · intro Z₁ Z₂
      funext i
      simp [j7AntilinearDual, add_mul, Finset.sum_add_distrib]
    · intro a Z
      funext i
      simp only [j7AntilinearDual, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro Z
      funext i
      fin_cases i <;>
        simp [j7AntilinearDualComp, j7AntilinearDual, j7HermitianH, j1Block4,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro W
      funext i
      fin_cases i <;>
        simp [j7AntilinearDualComp, j7AntilinearDual, j7HermitianH, j1Block4,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · intro Z₁ Z₂
      simp [dotProduct, j7AntilinearDual, j7HermitianH, j1Block4, Fin.sum_univ_four]
      ring
  -- (2) Full-spin equivariance, real Lorentz specialization, and central (-1, -1) ↦ -1_4 ≠ 1_4
  · have h_spin_eq : ∀ g : FullSpinGroup.Spin,
        (j7FullSpinMatrix g).conjTranspose * j7HermitianH * j7FullSpinMatrix (spinConj g) =
          j7HermitianH := by
      intro g
      unfold j7FullSpinMatrix spinConj j7HermitianH
      rw [j7_block4_conjTranspose, j7_block4_mul, j7_block4_mul]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
        zero_add, add_zero, Matrix.conjTranspose_zero]
      congr 1
      · ext i j
        have hA := FullSpinGroup.determinant_one g.1
        have hinv : ((FullSpinLorentz.conjugateFactor g.1)⁻¹ : FullSpinGroup.Factor).val =
            j1Adj2 (FullSpinLorentz.conjugateFactor g.1).val :=
          j7_sl2_inv_eq_adj (FullSpinLorentz.conjugateFactor g.1)
        rw [hinv]
        have hA_conj :
            (starRingEnd ℂ) (g.1 0 0) * (starRingEnd ℂ) (g.1 1 1) -
              (starRingEnd ℂ) (g.1 0 1) * (starRingEnd ℂ) (g.1 1 0) = 1 := by
          simpa [map_sub, map_mul] using congrArg (starRingEnd ℂ) hA
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
            j1Adj2, FullSpinLorentz.conjugateFactor_apply, Fin.sum_univ_two]
        · linear_combination hA_conj
        · ring
        · ring
        · linear_combination hA_conj
      · ext i j
        have hB := FullSpinGroup.determinant_one g.2
        have hinv : (g.2⁻¹ : FullSpinGroup.Factor).val = j1Adj2 g.2.val := j7_sl2_inv_eq_adj g.2
        rw [hinv]
        have hB_conj :
            (starRingEnd ℂ) (g.2 0 0) * (starRingEnd ℂ) (g.2 1 1) -
              (starRingEnd ℂ) (g.2 0 1) * (starRingEnd ℂ) (g.2 1 0) = 1 := by
          simpa [map_sub, map_mul] using congrArg (starRingEnd ℂ) hB
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
            j1Adj2, FullSpinLorentz.conjugateFactor_apply, Fin.sum_univ_two]
        · linear_combination hB_conj
        · ring
        · ring
        · linear_combination hB_conj
    have h_mul : ∀ g₁ g₂ : FullSpinGroup.Spin,
        j7FullSpinMatrix (g₁ * g₂) = j7FullSpinMatrix g₁ * j7FullSpinMatrix g₂ := by
      intro g₁ g₂
      unfold j7FullSpinMatrix
      rw [j7_block4_mul]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Prod.fst_mul, Prod.snd_mul,
        Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev, Matrix.transpose_mul]
    have h_one : j7FullSpinMatrix 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [j7FullSpinMatrix, j1Block4]
    have h_cent_ne : j7FullSpinMatrix FullSpinGroup.central ≠ 1 := by
      rw [j7_fullSpin_central]
      intro h
      have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
      norm_num at h00
    refine ⟨?_, h_one, h_mul, ?_, j7_fullSpin_central, h_cent_ne, ?_⟩
    · intro g
      refine ⟨?_, ?_, h_spin_eq g, ?_⟩
      · have hpm0 : g5PointMatrix 0 = 0 := by
          ext a b; rfl
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [j7FullSpinMatrix, g5FlatTwistorMatrix, hpm0, j1Block4]
      · unfold j7FullSpinMatrix
        rw [j7_block4_det_diag, g.1.det_coe, Matrix.det_transpose, (g.2⁻¹).det_coe, one_mul]
      · intro Z
        have hright : (j7FullSpinMatrix g).conjTranspose * j7HermitianH =
            j7HermitianH * j7FullSpinMatrix (spinConj g)⁻¹ := by
          calc (j7FullSpinMatrix g).conjTranspose * j7HermitianH
              = ((j7FullSpinMatrix g).conjTranspose * j7HermitianH *
                  j7FullSpinMatrix (spinConj g)) * j7FullSpinMatrix (spinConj g)⁻¹ := by
                    rw [Matrix.mul_assoc, ← h_mul, mul_inv_cancel, h_one, Matrix.mul_one]
            _ = j7HermitianH * j7FullSpinMatrix (spinConj g)⁻¹ := by rw [h_spin_eq g]
        rw [j7_antilinearDual_mulVec, hright, ← Matrix.vecMul_vecMul, ← j7_antilinearDual_eq_vecMul]
    · intro g hg
      have hfix : spinConj g = g := (h84.1.1 g).2.1.mp hg
      simpa [hfix] using h_spin_eq g
    · intro Z
      have hsc : spinConj FullSpinGroup.central = FullSpinGroup.central :=
        h84.1.2.2.2.2.2.2.2.2.2.2.1
      constructor
      · rw [j7_fullSpin_central]
        funext i
        simp [j7AntilinearDual, Matrix.neg_mulVec, Finset.sum_neg_distrib]
      · rw [hsc, j7_central_inv, j7_fullSpin_central]
        rw [Matrix.vecMul_neg, Matrix.vecMul_one]
  -- (3) Pre-admission & Einstein connection compatibility and paired ODE parallel transport
  · have h_paired_conn : ∀ (U₁ V₁ P₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ),
        (j1SpinConnBlock P₁ θ₁).conjTranspose * j7HermitianH +
          j7HermitianH * j1SpinConnBlock P₁.conjTranspose θ₁.conjTranspose = 0 ∧
        (j1FullSpinConn U₁ V₁ P₁ θ₁).conjTranspose * j7HermitianH +
          j7HermitianH * j1FullSpinConn (V₁.map (starRingEnd ℂ)) (U₁.map (starRingEnd ℂ))
            P₁.conjTranspose θ₁.conjTranspose = 0 := by
      intro U₁ V₁ P₁ θ₁
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [j1SpinConnBlock, j7HermitianH, j1Block4, j1Adj2,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [j1FullSpinConn, j1SpinConnBlock, j7HermitianH, j1Block4, j1Adj2,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
    refine ⟨?_, h_paired_conn, ?_, ?_, ?_, ?_⟩
    · intro v
      ext a b
      simp [j1PointToMat, LorentzWavePair.sigma, Matrix.conjTranspose_apply]
    · intro c θ
      have h := (h_paired_conn 0 0 (c • θ) θ).1
      simpa [Matrix.conjTranspose_smul] using h
    · intro U P θ hP hθ
      have h := (h_paired_conn U (U.map (starRingEnd ℂ)) P θ).2
      have hU2 : (U.map (starRingEnd ℂ)).map (starRingEnd ℂ) = U := by
        ext a b; simp
      simpa [hP, hθ, hU2] using h
    · intro I G₁ G₂ A₁ A₂ hconv h0 h10 h20 hD1 hD2 hA t ht
      have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, u * t ∈ I := by
        intro u hu
        have h := hconv h0 ht (sub_nonneg.2 hu.2) hu.1 (by ring)
        simpa [smul_eq_mul] using h
      have hmat : (G₁ t).conjTranspose * j7HermitianH * G₂ t = j7HermitianH := by
        let G₁' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => G₁ (u * t)
        let G₂' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => G₂ (u * t)
        let A₁' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => (t : ℂ) • A₁ (u * t)
        let A₂' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => (t : ℂ) • A₂ (u * t)
        have hres := j7_ode_pair_const_on_Icc G₁' G₂' A₁' A₂'
          (by simp [G₁', h10]) (by simp [G₂', h20])
          (fun u hu i j => by
            have hlin : HasDerivAt (fun s : ℝ => s * t) t u := by
              simpa using (hasDerivAt_id u).mul_const t
            have hc := (hD1 (u * t) (hseg u hu) i j).hasFDerivAt.comp_hasDerivAt u hlin
            exact hc.congr_deriv (by
              change t • (-(A₁ (u * t) * G₁ (u * t)) i j) = -(A₁' u * G₁' u) i j
              simp only [A₁', G₁', Matrix.smul_mul, Matrix.smul_apply,
                smul_eq_mul, Complex.real_smul]; ring))
          (fun u hu i j => by
            have hlin : HasDerivAt (fun s : ℝ => s * t) t u := by
              simpa using (hasDerivAt_id u).mul_const t
            have hc := (hD2 (u * t) (hseg u hu) i j).hasFDerivAt.comp_hasDerivAt u hlin
            exact hc.congr_deriv (by
              change t • (-(A₂ (u * t) * G₂ (u * t)) i j) = -(A₂' u * G₂' u) i j
              simp only [A₂', G₂', Matrix.smul_mul, Matrix.smul_apply,
                smul_eq_mul, Complex.real_smul]; ring))
          (fun u hu => by
            simp only [A₁', A₂', Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
              hA (u * t) (hseg u hu), smul_zero])
        simpa [G₁', G₂'] using hres
      exact ⟨hmat, j7_pairing_from_matrix (G₁ t) (G₂ t) hmat⟩
    · intro r _ G₁ G₂ A₁ A₂ h10 h20 hD1 hD2 hA t ht
      have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((u : ℂ) * t) ∈ Metric.ball (0 : ℂ) r := by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        calc u * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
          _ = ‖t‖ := one_mul _
          _ < r := ht
      have hseg_conj : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ((u : ℂ) * star t) ∈ Metric.ball (0 : ℂ) r := by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right] at ht ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1, norm_star]
        calc u * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
          _ = ‖t‖ := one_mul _
          _ < r := ht
      have hmat : (G₁ t).conjTranspose * j7HermitianH * G₂ (star t) = j7HermitianH := by
        let G₁' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => G₁ ((u : ℂ) * t)
        let G₂' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => G₂ ((u : ℂ) * star t)
        let A₁' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => t • A₁ ((u : ℂ) * t)
        let A₂' : ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun u => (star t) • A₂ ((u : ℂ) * star t)
        have hres := j7_ode_pair_const_on_Icc G₁' G₂' A₁' A₂'
          (by simp [G₁', h10]) (by simp [G₂', h20])
          (fun u hu i j => by
            have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * t) t u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const t
            have hcomp := ((hD1 ((u : ℂ) * t) (hseg u hu) i j).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
            exact hcomp.congr_deriv (by
              change t • (-(A₁ ((u : ℂ) * t) * G₁ ((u : ℂ) * t)) i j) = -(A₁' u * G₁' u) i j
              simp only [A₁', G₁', Matrix.smul_mul, Matrix.smul_apply,
                smul_eq_mul]; ring))
          (fun u hu i j => by
            have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * star t) (star t) u := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (star t)
            have hcomp := ((hD2 ((u : ℂ) * star t) (hseg_conj u hu) i j).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
            exact hcomp.congr_deriv (by
              change (star t) • (-(A₂ ((u : ℂ) * star t) * G₂ ((u : ℂ) * star t)) i j) = -(A₂' u * G₂' u) i j
              simp only [A₂', G₂', Matrix.smul_mul, Matrix.smul_apply,
                smul_eq_mul]; ring))
          (fun u hu => by
            have hst : star ((u : ℂ) * t) = (u : ℂ) * star t := by
              simp [mul_comm]
            simp only [A₁', A₂', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              ← smul_add, ← hst, hA ((u : ℂ) * t) (hseg u hu), smul_zero])
        simpa [G₁', G₂'] using hres
      exact ⟨hmat, j7_pairing_from_matrix (G₁ t) (G₂ (star t)) hmat⟩
  -- (4) Flag exchange, point-plane duality, and infinity-form duality (all c ∈ ℂ, including c = 0)
  · refine ⟨?_, ?_, j7_pointPlane_duality, j7_infinity_duality_C, ?_, ?_⟩
    · intro π
      funext i
      fin_cases i <;>
        simp [j7AntilinearDual, j1Vec4, j7HermitianH, j1Block4, Fin.sum_univ_four]
    · intro κ
      funext i
      fin_cases i <;>
        simp [j7AntilinearDual, j1Vec4, j7HermitianH, j1Block4, Fin.sum_univ_four]
    · intro c
      simpa using (j7_infinity_duality_C (c : ℂ)).1
    · have h0 := j7_infinity_duality_C (0 : ℂ)
      exact ⟨by simpa using h0.1, by simpa using h0.2.1⟩
  -- (5) Finite jet-ring antilinear conjugation j7JetConj on JetAlgebra M
  · refine ⟨?_, j7_jetConj_jetTrunc, j7_jet_infinity_duality, j7_jet_spin_equivariance,
      j7_jet_conn_compat⟩
    intro M
    obtain ⟨φ, hφ, hinv, halg, hpar⟩ := j7_jetConj_ringHom M
    refine ⟨by rw [← hφ, map_zero], by rw [← hφ, map_one], by rw [← hφ, hpar],
      fun x y => by rw [← hφ, ← hφ, ← hφ, map_add],
      fun x y => by rw [← hφ, ← hφ, ← hφ, map_mul],
      fun x => by rw [← hφ, ← hφ, hinv],
      fun z => by rw [← hφ, halg]⟩
  -- (6) Coupled compatibility with T_8_4, T_h_4c2d, and constructive ruling-swapped Real-structure witness
  · rcases h84.1 with ⟨h84_iff, _, _, _, _, _, h84_invol, _, _, _, _, h84_realL, _, h84_cent1, _⟩
    refine ⟨?_, h84_cent1, j7_fullSpin_central, h84.2.1.1, hh4.2.1.2.1,
      j7_part6c_coupled_witness hh4 hF1 hG1 hh4a hh4b2a⟩
    · intro A
      exact ⟨(h84_iff A).2.1, h84_invol A, fun hA => (h84_realL A hA).2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
