module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d1_off_origin_flag_and_pencil_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1

/-!
# Solution Card for Theorem J.6d1 Helper (`S_j_6d1_off_origin_flag_and_pencil_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6d1_off_origin_flag_and_pencil_v1_v1`),
zero `S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*`/direct-Mathlib imports, zero division by `Λ`,
zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Analytic Derivative and Matrix-Inverse Helpers -/

private theorem j6d_const_of_hasDerivAt_zero {D : Set ℂ} {f : ℂ → ℂ} {s0 t : ℂ}
    (hconv : Convex ℝ D) (hs0 : s0 ∈ D) (ht : t ∈ D)
    (hd : ∀ u ∈ D, HasDerivAt f 0 u) : f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1 : ℝ) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) • s0 + x • t) ((-1 : ℝ) • s0 + (1 : ℝ) • t) u :=
      (h1.smul_const s0).fun_add ((hasDerivAt_id u).smul_const t)
    exact h2.congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := fun u hu => by
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [((hcomp u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        ((uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)) u hu)]
      ext; simp)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
  simpa [γ] using hconst.symm

private theorem j6d_hasDerivAt_pi {α : Type*} [Fintype α] {f : ℂ → α → ℂ} {f' : α → ℂ} {t : ℂ} :
    HasDerivAt f f' t ↔ ∀ a : α, HasDerivAt (fun s => f s a) (f' a) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ⟨fun h a => (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => ℂ) a).hasFDerivAt.comp t h).hasDerivAt).congr_deriv (by simp),
         fun h => hasFDerivAt_pi.mpr fun a => (h a).hasFDerivAt⟩

private theorem j6d_hasDerivAt_shift (x : Point) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a (1 : ℂ)) 0 := by
  rw [j6d_hasDerivAt_pi]
  intro b
  by_cases h : b = a
  · subst h
    have h1 : HasDerivAt (fun s : ℂ => x b + s) 1 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0 : ℂ) (x b)).fun_add (hasDerivAt_id' (0 : ℂ))
    simpa only [shift, ite_true, Pi.single_eq_same] using h1
  · simpa only [shift, h, ite_false, add_zero, Pi.single_eq_of_ne h] using hasDerivAt_const (0 : ℂ) (x b)

private theorem j6d_coordPartial_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f x = coordPartial a g x :=
  (he.comp_tendsto (by simpa only [CoordinateFields.shift_zero] using
    ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto)).deriv_eq

private theorem j6d_coordPartial_eq_fderiv {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) :=
  ((by simpa [shift_zero] using hf.hasFDerivAt : HasFDerivAt f (fderiv ℂ f x) (shift x a 0)).comp_hasDerivAt
    0 (j6d_hasDerivAt_shift x a)).deriv

private theorem j6d_frame_det_ne_zero {gmat Fmat : Matrix Index Index ℂ}
    (hO : Fmat.transpose * gmat * Fmat = FixedTangent.metric) : Fmat.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det hO
  simp only [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul] at hd
  have hm := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one, ← hd, mul_zero] at hm
  exact zero_ne_one hm

private theorem j6d_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private theorem j6d_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := by
  intro i j
  have hAdjAn : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    have hEq : (fun z => (M z).adjugate i j) =
        fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
      funext z; rw [Matrix.adjugate_apply]
    rw [hEq]
    refine j6d_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  have hInvEq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hInvEq]
  exact ((j6d_analyticAt_det hAn).inv hDet).fun_mul hAdjAn

private theorem j6d_hasDerivAt_mat_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {dM : Matrix n n ℂ} {t : ℂ}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun s => M s i j) t) (hDet : (M t).det ≠ 0)
    (hDer : ∀ i j : n, HasDerivAt (fun s => M s i j) (dM i j) t) :
    ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (-((M t)⁻¹ * dM * (M t)⁻¹) i j) t := by
  have hInvAn := j6d_analyticAt_inv hAn hDet
  let dMinv : Matrix n n ℂ := Matrix.of fun i j => deriv (fun s => (M s)⁻¹ i j) t
  have hInvDer : ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (dMinv i j) t :=
    fun i j => (hInvAn i j).differentiableAt.hasDerivAt
  have hEvUnit : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    Filter.Eventually.mono ((j6d_analyticAt_det hAn).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hDet)) fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hProd0 : dM * (M t)⁻¹ + M t * dMinv = 0 := by
    ext i j
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hDer i k).fun_mul (hInvDer k j)
    have hconst : (fun s => ∑ k : n, M s i k * (M s)⁻¹ k j) =ᶠ[𝓝 t] fun _ => (1 : Matrix n n ℂ) i j :=
      hEvUnit.mono fun s hs => by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv (M s) hs) i) j
    have heq := hsum.unique ((hasDerivAt_const t ((1 : Matrix n n ℂ) i j)).congr_of_eventuallyEq hconst)
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Finset.sum_add_distrib, add_comm] using heq
  have hMinv_eq : dMinv = -((M t)⁻¹ * dM * (M t)⁻¹) := by
    have h1 := congrArg (fun X => (M t)⁻¹ * X) hProd0
    simp only [mul_add, mul_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  intro i j; rw [← Matrix.neg_apply, ← congrFun (congrFun hMinv_eq i) j]; exact hInvDer i j

private theorem j6d_inv_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hdetA : IsUnit A.det) (hAB : A * B = 1) : A⁻¹ = B := by
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]


/-! ### Section 4: Part 3 — Fast Block Algebra, Global Curved Flag Transport, Pencil & JetAlgebra -/

private theorem j6d_block4_mulVec {R : Type} [CommRing R]
    (A B C D : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    (i3Block4 A B C D).mulVec (j2Vec4Over u v) = j2Vec4Over (A.mulVec u + B.mulVec v) (C.mulVec u + D.mulVec v) := by
  funext k; fin_cases k <;>
    simp [i3Block4, j2Vec4Over, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private theorem j6d_block4_diag_mul_diag {R : Type} [CommRing R]
    (A1 D1 A2 D2 : Matrix (Fin 2) (Fin 2) R) :
    i3Block4 A1 0 0 D1 * i3Block4 A2 0 0 D2 = i3Block4 (A1 * A2) 0 0 (D1 * D2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [i3Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem j6d_block4_diag_transpose {R : Type} [Zero R] (A D : Matrix (Fin 2) (Fin 2) R) :
    (i3Block4 A 0 0 D).transpose = i3Block4 A.transpose 0 0 D.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6d_sl2_symp {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1) :
    A.transpose * i3SympJOver R * A = i3SympJOver R ∧
    A * i3SympJOver R * A.transpose = i3SympJOver R := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination hdet
    · linear_combination -hdet
    · ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination hdet
    · linear_combination -hdet
    · ring

private theorem j6d_analyticAt_block4_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hU : ∀ a b, AnalyticAt ℂ (fun p => U p a b) x)
    (hV : ∀ a b, AnalyticAt ℂ (fun p => V p a b) x) :
    ∀ i j : Fin 4, AnalyticAt ℂ (fun p => i3Block4 (U p) 0 0 (V p) i j) x := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [i3Block4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply] <;>
    first | exact hU _ _ | exact hV _ _ | exact analyticAt_const

private theorem j6d_fullSpin_flag_and_pencil (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (S : FullSpinGroup.Spin) :
    (∀ π : Fin 2 → ℂ, (i3FullSpinMatrix S).mulVec (j2FlagVec π) =
      j2FlagVec (FullSpinGroup.spinorAction S.2 π)) ∧
    (∀ κ : Fin 2 → ℂ, Matrix.vecMul (j2FlagCovec κ) (i3FullSpinMatrix S)⁻¹ =
      j2FlagCovec (FullSpinGroup.spinorAction S.1 κ)) ∧
    (∀ κ π : Fin 2 → ℂ,
      spinCovector (FullSpinGroup.spinorAction S.1 κ) (FullSpinGroup.spinorAction S.2 π) =
        FullSpinGroup.vectorAction S (spinCovector κ π)) ∧
    (∀ (v : Point) (a b : ℂ),
      Submodule.map (Matrix.toLin' (i3FullSpinMatrix S)) (j4PencilKer (i3SolderMat v) a b) =
        j4PencilKer (i3SolderMat (FullSpinGroup.vectorAction S v)) a b) := by
  have hS_inv : (i3FullSpinMatrix S)⁻¹ = i3FullSpinMatrix S⁻¹ :=
    j6d_inv_mul_eq (by rw [(hi3.2.2.2.1.2.2.1 S).2.2]; exact isUnit_one) (hi3.2.2.2.1.2.2.1 S).1
  have hJ_comm : ∀ A : FullSpinGroup.Factor, (A⁻¹.val).transpose * i3SympJ = i3SympJ * A.val := fun A => by
    have h : A.val.transpose * i3SympJ * A.val = i3SympJ := (j6d_sl2_symp A.val (FullSpinGroup.determinant_one A)).1
    have hL : (A⁻¹.val).transpose * A.val.transpose = 1 := by
      rw [← Matrix.transpose_mul]
      exact (congrArg (fun X : FullSpinGroup.Factor => X.val.transpose) (mul_inv_cancel A)).trans Matrix.transpose_one
    calc (A⁻¹.val).transpose * i3SympJ
        = (A⁻¹.val).transpose * (A.val.transpose * i3SympJ * A.val) := by rw [h]
      _ = ((A⁻¹.val).transpose * A.val.transpose) * (i3SympJ * A.val) := by simp [Matrix.mul_assoc]
      _ = i3SympJ * A.val := by rw [hL, Matrix.one_mul]
  refine ⟨fun π => ?_, fun κ => ?_, fun κ π => (FullSpinGroup.vectorAction_product_coordinates S κ π).symm, fun v a b => ?_⟩
  · change (i3Block4 S.1.val 0 0 (S.2⁻¹.val).transpose).mulVec (j2Vec4Over 0 (j2LowerSpinor π)) =
      j2Vec4Over 0 (j2LowerSpinor (FullSpinGroup.spinorAction S.2 π))
    rw [j6d_block4_mulVec, Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    congr 1
    rw [j2LowerSpinor, j2LowerSpinor, Matrix.mulVec_mulVec, hJ_comm S.2, ← Matrix.mulVec_mulVec]; rfl
  · rw [hS_inv]
    have htr : Matrix.vecMul (j2FlagCovec κ) (i3FullSpinMatrix S⁻¹) =
        (i3FullSpinMatrix S⁻¹).transpose.mulVec (j2FlagCovec κ) := by
      funext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [htr]
    change (i3Block4 S.1⁻¹.val 0 0 ((S.2⁻¹)⁻¹.val).transpose).transpose.mulVec (j2Vec4Over (j2LowerSpinor κ) 0) =
      j2Vec4Over (j2LowerSpinor (FullSpinGroup.spinorAction S.1 κ)) 0
    rw [j6d_block4_diag_transpose, j6d_block4_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.zero_mulVec, add_zero, zero_add]
    congr 1
    rw [j2LowerSpinor, j2LowerSpinor, Matrix.mulVec_mulVec, hJ_comm S.1, ← Matrix.mulVec_mulVec]; rfl
  · have hPull : (i3FullSpinMatrix S⁻¹).transpose * j4PencilMat (i3SolderMat v) a b *
        i3FullSpinMatrix S⁻¹ = j4PencilMat (i3SolderMat (FullSpinGroup.vectorAction S v)) a b := by
      have h1 := hi3.2.2.2.1.2.2.2.2.2.2.1 S 0 1 0
      have h2 := hi3.2.2.2.1.2.2.2.2.2.2.1 S 0 0 (i3SolderMat v)
      have h3 := hi3.2.2.2.1.2.2.2.2.1 S v
      change (i3FullSpinMatrix S⁻¹).transpose *
          (a • i3ExteriorSquareMap 0 0 1 + b • i3ExteriorSquareMap 0 (i3SolderMat v) 0) *
          i3FullSpinMatrix S⁻¹ =
        a • i3ExteriorSquareMap 0 0 1 +
          b • i3ExteriorSquareMap 0 (i3SolderMat (FullSpinGroup.vectorAction S v)) 0
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      simpa only [h3, Matrix.mul_zero, Matrix.zero_mul] using congrArg₂ (fun X Y => a • X + b • Y) h1 h2
    have hLmul := (hi3.2.2.2.1.2.2.1 S).1; have hRmul := (hi3.2.2.2.1.2.2.1 S).2.1
    ext Z
    simp only [Submodule.mem_map, j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply]
    refine ⟨fun ⟨W, hW, hWZ⟩ => by
        rw [← hWZ, ← hPull, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRmul,
          Matrix.mul_one, ← Matrix.mulVec_mulVec, hW, Matrix.mulVec_zero],
      fun hZ => ⟨(i3FullSpinMatrix S⁻¹).mulVec Z, ?_, by rw [Matrix.mulVec_mulVec, hLmul, Matrix.one_mulVec]⟩⟩
    rw [← hPull, ← Matrix.mulVec_mulVec] at hZ
    have hTr : (i3FullSpinMatrix S).transpose * (i3FullSpinMatrix S⁻¹).transpose = 1 := by
      rw [← Matrix.transpose_mul, hRmul, Matrix.transpose_one]
    have h0 := congrArg (Matrix.mulVec (i3FullSpinMatrix S).transpose) hZ
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hTr, Matrix.one_mul, Matrix.mulVec_zero] at h0

private theorem j6d_block4_diag_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 2) :
    (i3Block4 U 0 0 V * M) (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      (U * Matrix.of (fun (a b : Fin 2) => M (Fin.castAdd 2 a) (Fin.castAdd 2 b))) i j ∧
    (i3Block4 U 0 0 V * M) (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      (V * Matrix.of (fun (a b : Fin 2) => M (Fin.natAdd 2 a) (Fin.natAdd 2 b))) i j := by
  constructor <;>
  · fin_cases i <;> fin_cases j <;>
      simp [i3Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem j6d_hasDerivAt_det2_ode {U A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hTF : SpinConnectionAlgebra.TraceFree (U t))
    (hDer : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U t * A t) i j) t) :
    HasDerivAt (fun s => (A s).det) 0 t := by
  have htr : U t 0 0 + U t 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hTF
  have hEq : (fun s => (A s).det) = fun s => A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0 := by
    funext s; simp [Matrix.det_fin_two]
  rw [hEq]
  refine (((hDer 0 0).fun_mul (hDer 1 1)).fun_sub ((hDer 0 1).fun_mul (hDer 1 0))).congr_deriv ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0) * htr

private theorem j6d_tensorSum_cancel (A' B' U V : Matrix (Fin 2) (Fin 2) ℂ) (v : Point) (p : Index) :
    ∑ q : Index,
      (((A' * U) p.1 q.1 * B' p.2 q.2 + A' p.1 q.1 * (B' * V) p.2 q.2) * v q +
        A' p.1 q.1 * B' p.2 q.2 * -((SpinConnectionAlgebra.tensorSum U V).mulVec v q)) = 0 := by
  have hIn1 : ∀ q : Index, ∑ r : Index, U q.1 r.1 * (if q.2 = r.2 then (1 : ℂ) else 0) * v r =
      ∑ r1 : SpinIndex, U q.1 r1 * v (r1, q.2) := fun q => by
    simp [Fintype.sum_prod_type]
  have hIn2 : ∀ q : Index, ∑ r : Index, (if q.1 = r.1 then (1 : ℂ) else 0) * V q.2 r.2 * v r =
      ∑ r2 : SpinIndex, V q.2 r2 * v (q.1, r2) := fun q => by
    simp [Fintype.sum_prod_type]
  have hS1 : ∑ q : Index, (A' * U) p.1 q.1 * B' p.2 q.2 * v q =
      ∑ q : Index, A' p.1 q.1 * B' p.2 q.2 * (∑ r : Index, U q.1 r.1 * (if q.2 = r.2 then 1 else 0) * v r) := by
    simp only [hIn1, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun r1 _ => by ring
  have hS2 : ∑ q : Index, A' p.1 q.1 * (B' * V) p.2 q.2 * v q =
      ∑ q : Index, A' p.1 q.1 * B' p.2 q.2 * (∑ r : Index, (if q.1 = r.1 then 1 else 0) * V q.2 r.2 * v r) := by
    simp only [hIn2, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun r2 _ => by ring
  have hsplit : ∑ q : Index, A' p.1 q.1 * B' p.2 q.2 * ((SpinConnectionAlgebra.tensorSum U V).mulVec v q) =
      (∑ q : Index, A' p.1 q.1 * B' p.2 q.2 * (∑ r : Index, U q.1 r.1 * (if q.2 = r.2 then 1 else 0) * v r)) +
      (∑ q : Index, A' p.1 q.1 * B' p.2 q.2 * (∑ r : Index, (if q.1 = r.1 then 1 else 0) * V q.2 r.2 * v r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [SpinConnectionAlgebra.tensorSum, Matrix.mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, mul_add]
  simp only [add_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hS1, hS2, ← hsplit, add_neg_cancel]

private theorem j6d_global_curved_parallel_flag
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ r K Tm : ℝ} {P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {x k : Point} {κ₀ π₀ : Fin 2 → ℂ}
    (hHit : IsHitFlowData g F γ ρ r K Tm) (hRad : IsRadialFrameOn g ρ F)
    (hx : ‖x‖ < r) (hk : ‖k‖ < K)
    (hODE : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
      (fun t => j6EinsteinLTConn Λ g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t))
    (hv0 : (F x)⁻¹.mulVec k = spinCovector κ₀ π₀) :
    ∀ t ∈ Metric.ball (0 : ℂ) Tm,
      ∃ κ_t π_t : Fin 2 → ℂ,
        (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector κ_t π_t ∧
        (P_LT x k t).mulVec (j2FlagVec π₀) = j2FlagVec π_t ∧
        Matrix.vecMul (j2FlagCovec κ₀) (P_LT x k t)⁻¹ = j2FlagCovec κ_t := by
  let D : Set ℂ := Metric.ball (0 : ℂ) Tm
  have hTm_pos : 0 < Tm := by linarith [hHit.1, hHit.2.1]
  have hgReg := hHit.2.2.2.2.1; have hGeo := hHit.2.2.2.2.2.2.1
  have hStay := hHit.2.2.2.2.2.2.2.2.1; have hγAn := hHit.2.2.2.2.2.2.2.2.2.1
  let U_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    SpinConnectionAlgebra.alpha (j6FrameConn g F (γ x k t) (deriv (γ x k) t))
  let V_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    SpinConnectionAlgebra.beta (j6FrameConn g F (γ x k t) (deriv (γ x k) t))
  let Γ_LT : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t =>
    j6EinsteinLTConn Λ g F (γ x k t) (deriv (γ x k) t)
  let v_F : ℂ → Point := fun t => (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t)
  have hγ_an_t : ∀ t ∈ D, AnalyticAt ℂ (γ x k) t := fun t ht =>
    (hγAn (x, k, t) ⟨hx, hk, by simpa [D, Metric.mem_ball, dist_zero_right] using ht⟩).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
  have hSkew : ∀ t ∈ D, SpinConnectionAlgebra.TraceFree (U_ray t) ∧
      SpinConnectionAlgebra.TraceFree (V_ray t) ∧
      j6FrameConn g F (γ x k t) (deriv (γ x k) t) = SpinConnectionAlgebra.tensorSum (U_ray t) (V_ray t) ∧
      (Γ_LT t).trace = 0 := fun t ht => by
    have hs := hj6a.2.1 Λ g F ρ (γ x k t) (hStay x k t hx hk (by simpa [D, Metric.mem_ball, dist_zero_right] using ht))
      hgReg hRad (deriv (γ x k) t)
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  have hP_prop := hj2.1.2.1 D Γ_LT (fun t => P_LT x k t) Metric.isOpen_ball (convex_ball 0 Tm)
    hODE (fun t ht => (hSkew t ht).2.2.2)
  have hvF_der : ∀ t ∈ D, ∀ i : Index,
      HasDerivAt (fun s => v_F s i) (-((j6FrameConn g F (γ x k t) (deriv (γ x k) t)).mulVec (v_F t)) i) t := by
    intro t ht i
    have ht' : ‖t‖ < Tm := by simpa [D, Metric.mem_ball, dist_zero_right] using ht
    have hstay := hStay x k t hx hk ht'
    have hstayB : γ x k t ∈ Metric.ball (0 : Point) ρ := by simpa [Metric.mem_ball, dist_zero_right] using hstay
    have hFdet_t := j6d_frame_det_ne_zero (hRad.2 _ hstayB).2.1
    let dF : Matrix Index Index ℂ := Matrix.of fun m r =>
      ∑ a : Index, deriv (γ x k) t a * coordPartial a (fun z => F z m r) (γ x k t)
    have hF_der_t : ∀ m r, HasDerivAt (fun s => F (γ x k s) m r) (dF m r) t := fun m r => by
      refine (((hRad.2 _ hstayB).1 m r).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (hγ_an_t t ht).differentiableAt.hasDerivAt).congr_deriv ?_
      have hd : deriv (γ x k) t = ∑ a : Index, deriv (γ x k) t a • Pi.single a (1 : ℂ) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hd]; rw [map_sum]
      simp only [dF, Matrix.of_apply]
      exact Finset.sum_congr rfl fun a _ => by
        rw [map_smul, smul_eq_mul, j6d_coordPartial_eq_fderiv ((hRad.2 _ hstayB).1 m r).differentiableAt a]
    have hFinv_der := j6d_hasDerivAt_mat_inv (fun m r => ((hRad.2 _ hstayB).1 m r).comp (hγ_an_t t ht)) hFdet_t hF_der_t
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (hFinv_der i m).fun_mul ((j6d_hasDerivAt_pi.mp ((hGeo.2 x k hx hk).2.2 t ht')) m)
    refine hsum.congr_deriv ?_
    have hFvF : (F (γ x k t)).mulVec (v_F t) = deriv (γ x k) t := by
      simp only [v_F, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet_t), Matrix.one_mulVec]
    let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
    have hgS_ev : gS =ᶠ[𝓝 (γ x k t)] g := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hstayB) fun z hz => by
      ext a b; simp [gS, (hgReg z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).2.1 a b]; ring
    have hconn_eq : ∀ a n m,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m =
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (γ x k t) a n m := fun a n m => by
      have hmf : metricFirst gS (γ x k t) = metricFirst g (γ x k t) := by
        funext a' b' c'; exact j6d_coordPartial_congr (hgS_ev.mono fun z hz => congrFun (congrFun hz b') c') a'
      simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, hgS_ev.self_of_nhds]
    have hchr : christoffelAction g (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) =
        (Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
          connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
            deriv (γ x k) t a * F (γ x k t) n r).mulVec (v_F t) := by
      funext m
      conv_lhs => rw [show christoffelAction g (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) m =
          christoffelAction g (γ x k t) (deriv (γ x k) t) ((F (γ x k t)).mulVec (v_F t)) m by rw [hFvF]]
      simp only [christoffelAction, Matrix.mulVec, dotProduct, Matrix.of_apply, hconn_eq, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring
    unfold j6FrameConn
    dsimp only [Function.comp_apply]
    change _ = -(((F (γ x k t))⁻¹ * (dF + Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
      connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
        deriv (γ x k) t a * F (γ x k t) n r)).mulVec (v_F t) i)
    rw [Matrix.mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hchr, Matrix.mulVec_mulVec]
    simp only [v_F, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.neg_apply, mul_neg, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    exact (neg_add _ _).symm
  have hUV_an : ∀ t ∈ D, ∀ i j : Fin 2, AnalyticAt ℂ (fun s => U_ray s i j) t ∧
      AnalyticAt ℂ (fun s => V_ray s i j) t := fun t ht => by
    have hstay := hStay x k t hx hk (by simpa [D, Metric.mem_ball, dist_zero_right] using ht)
    have hstayB : γ x k t ∈ Metric.ball (0 : Point) ρ := by simpa [Metric.mem_ball, dist_zero_right] using hstay
    have hγd_an : ∀ a : Index, AnalyticAt ℂ (fun s => deriv (γ x k) s a) t := fun a =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt (γ x k t)).comp
        (hγ_an_t t ht)).deriv.congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs =>
          ((j6d_hasDerivAt_pi.mp (hγ_an_t s hs).differentiableAt.hasDerivAt) a).deriv)
    let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
    have hgS_an : ∀ a b, AnalyticAt ℂ (fun z => gS z a b) (γ x k t) := fun a b =>
      analyticAt_const.fun_mul (((hgReg _ hstay).1 a b).fun_add ((hgReg _ hstay).1 b a))
    have hgS_det : (gS (γ x k t)).det ≠ 0 := by
      have heq : gS (γ x k t) = g (γ x k t) := by ext a b; simp [gS, (hgReg _ hstay).2.1 a b]; ring
      rw [heq]; exact (hgReg _ hstay).2.2
    have hω_an : ∀ p q : Index, AnalyticAt ℂ (fun s => j6FrameConn g F (γ x k s) (deriv (γ x k) s) p q) t := fun p q => by
      have hFinv_an := j6d_analyticAt_inv (fun r c => ((hRad.2 _ hstayB).1 r c).comp (hγ_an_t t ht))
        (j6d_frame_det_ne_zero (hRad.2 _ hstayB).2.1)
      have hFpar_an : ∀ a m, AnalyticAt ℂ (fun s => coordPartial a (fun z => F z m q) (γ x k s)) t := fun a m => by
        have h1 : AnalyticAt ℂ (fun z => fderiv ℂ (fun y => F y m q) z (Pi.single a (1 : ℂ))) (γ x k t) :=
          ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ)) : (Point →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt
            (fderiv ℂ (fun y => F y m q) (γ x k t))).comp (AnalyticAt.fderiv ((hRad.2 _ hstayB).1 m q))
        exact (h1.congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hstayB) fun z hz =>
          (j6d_coordPartial_eq_fderiv ((hRad.2 _ hz).1 m q).differentiableAt a).symm)).comp (hγ_an_t t ht)
      have hEqω : (fun s => j6FrameConn g F (γ x k s) (deriv (γ x k) s) p q) =
          fun s => ∑ m : Index, (F (γ x k s))⁻¹ p m *
            ((∑ a : Index, deriv (γ x k) s a * coordPartial a (fun z => F z m q) (γ x k s)) +
              ∑ a : Index, ∑ n : Index,
                connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k s) a n m *
                  deriv (γ x k) s a * F (γ x k s) n q) := by
        funext s; simp only [j6FrameConn, gS, Matrix.mul_apply, Matrix.of_apply]
      rw [hEqω]
      exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (hFinv_an p m).fun_mul
        ((Finset.analyticAt_fun_sum Finset.univ fun a _ => (hγd_an a).fun_mul (hFpar_an a m)).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            Finset.analyticAt_fun_sum Finset.univ fun n _ =>
              (((ActualMetricCovariantSlotCommutator.analyticAt_connection gS (γ x k t) hgS_an hgS_det a n m).comp
                (hγ_an_t t ht)).fun_mul (hγd_an a)).fun_mul (((hRad.2 _ hstayB).1 n q).comp (hγ_an_t t ht))))
    exact fun i j => ⟨analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun c _ => hω_an (i, c) (j, c)),
                      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun c _ => hω_an (c, i) (c, j))⟩
  let S : Set ℂ := {t ∈ D | ∃ κ_t π_t : Fin 2 → ℂ,
    v_F t = spinCovector κ_t π_t ∧
    (P_LT x k t).mulVec (j2FlagVec π₀) = j2FlagVec π_t ∧
    Matrix.vecMul (j2FlagCovec κ₀) (P_LT x k t)⁻¹ = j2FlagCovec κ_t}
  have hLoc : ∀ t₀ ∈ D, ∃ δ > 0, Metric.ball t₀ δ ⊆ D ∧
      ((Metric.ball t₀ δ ∩ S).Nonempty → Metric.ball t₀ δ ⊆ S) := by
    intro t₀ ht₀
    let Γ_sh : Unit × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun p => i3Block4 (U_ray (t₀ + p.2)) 0 0 (V_ray (t₀ + p.2))
    have hΓ_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p : Unit × ℂ => Γ_sh p i j) ((), 0) :=
      j6d_analyticAt_block4_diag
        (fun a b => ((hUV_an t₀ ht₀ a b).1).comp_of_eq (analyticAt_const.fun_add analyticAt_snd) (by simp))
        (fun a b => ((hUV_an t₀ ht₀ a b).2).comp_of_eq (analyticAt_const.fun_add analyticAt_snd) (by simp))
    rcases hj2.1.1 () Γ_sh hΓ_an with ⟨G_loc, r_loc, hG_tr, _, _⟩
    rcases Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds ht₀) with ⟨ε, hε, hBε⟩
    let δ : ℝ := min ε r_loc
    have hδ : 0 < δ := lt_min hε hG_tr.1
    have hBsub : Metric.ball t₀ δ ⊆ D := (Metric.ball_subset_ball (min_le_left _ _)).trans hBε
    refine ⟨δ, hδ, hBsub, ?_⟩
    rintro ⟨t₁, ht₁B, _, κ₁, π₁, hv₁, hPv₁, hPc₁⟩ t htB
    let As : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      Matrix.of fun a b => G_loc ((), s - t₀) (Fin.castAdd 2 a) (Fin.castAdd 2 b)
    let Bs : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      Matrix.of fun a b => G_loc ((), s - t₀) (Fin.natAdd 2 a) (Fin.natAdd 2 b)
    have hmemG : ∀ s ∈ Metric.ball t₀ δ, (((), s - t₀) : Unit × ℂ) ∈ Metric.ball (((), (0 : ℂ)) : Unit × ℂ) r_loc := fun s hs => by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)
    have hsub_an : ∀ s : ℂ, AnalyticAt ℂ (fun u : ℂ => ((), u - t₀)) s := fun s =>
      analyticAt_const.prod (analyticAt_id.fun_sub analyticAt_const)
    have hAs_an : ∀ s ∈ Metric.ball t₀ δ, ∀ a b, AnalyticAt ℂ (fun u => As u a b) s := fun s hs a b =>
      (hG_tr.2.1 (Fin.castAdd 2 a) (Fin.castAdd 2 b) ((), s - t₀) (hmemG s hs)).comp_of_eq (hsub_an s) rfl
    have hBs_an : ∀ s ∈ Metric.ball t₀ δ, ∀ a b, AnalyticAt ℂ (fun u => Bs u a b) s := fun s hs a b =>
      (hG_tr.2.1 (Fin.natAdd 2 a) (Fin.natAdd 2 b) ((), s - t₀) (hmemG s hs)).comp_of_eq (hsub_an s) rfl
    have hAs_der : ∀ s ∈ Metric.ball t₀ δ, ∀ a b, HasDerivAt (fun u => As u a b) (-(U_ray s * As s) a b) s := fun s hs a b => by
      change HasDerivAt (fun u => G_loc ((), u - t₀) (Fin.castAdd 2 a) (Fin.castAdd 2 b)) (-(U_ray s * As s) a b) s
      simpa only [Function.comp_def] using
        ((hG_tr.2.2.2 _ (hmemG s hs) (Fin.castAdd 2 a) (Fin.castAdd 2 b)).comp s ((hasDerivAt_id' s).sub_const t₀)).congr_deriv
          (by simp only [mul_one, Γ_sh, add_sub_cancel]; exact congrArg Neg.neg (j6d_block4_diag_mul (U_ray s) (V_ray s) (G_loc ((), s - t₀)) a b).1)
    have hBs_der : ∀ s ∈ Metric.ball t₀ δ, ∀ a b, HasDerivAt (fun u => Bs u a b) (-(V_ray s * Bs s) a b) s := fun s hs a b => by
      change HasDerivAt (fun u => G_loc ((), u - t₀) (Fin.natAdd 2 a) (Fin.natAdd 2 b)) (-(V_ray s * Bs s) a b) s
      simpa only [Function.comp_def] using
        ((hG_tr.2.2.2 _ (hmemG s hs) (Fin.natAdd 2 a) (Fin.natAdd 2 b)).comp s ((hasDerivAt_id' s).sub_const t₀)).congr_deriv
          (by simp only [mul_one, Γ_sh, add_sub_cancel]; exact congrArg Neg.neg (j6d_block4_diag_mul (U_ray s) (V_ray s) (G_loc ((), s - t₀)) a b).2)
    have hAs0 : As t₀ = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [As, hG_tr.2.2.1 ((), 0) (Metric.mem_ball_self hG_tr.1)]
    have hBs0 : Bs t₀ = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Bs, hG_tr.2.2.1 ((), 0) (Metric.mem_ball_self hG_tr.1)]
    have hDetA : ∀ s ∈ Metric.ball t₀ δ, (As s).det = 1 := fun s hs => by
      have h0 := j6d_const_of_hasDerivAt_zero (convex_ball t₀ δ) (Metric.mem_ball_self hδ) hs
        fun u hu => j6d_hasDerivAt_det2_ode (hSkew u (hBsub hu)).1 (hAs_der u hu)
      rwa [hAs0, Matrix.det_one] at h0
    have hDetB : ∀ s ∈ Metric.ball t₀ δ, (Bs s).det = 1 := fun s hs => by
      have h0 := j6d_const_of_hasDerivAt_zero (convex_ball t₀ δ) (Metric.mem_ball_self hδ) hs
        fun u hu => j6d_hasDerivAt_det2_ode (hSkew u (hBsub hu)).2.1 (hBs_der u hu)
      rwa [hBs0, Matrix.det_one] at h0
    let κ : ℂ → Fin 2 → ℂ := fun s => (As s * (As t₁)⁻¹).mulVec κ₁
    let π : ℂ → Fin 2 → ℂ := fun s => (Bs s * (Bs t₁)⁻¹).mulVec π₁
    have hκ₁ : κ t₁ = κ₁ := by simp [κ, Matrix.mul_nonsing_inv _ (by rw [hDetA t₁ ht₁B]; exact isUnit_one)]
    have hπ₁ : π t₁ = π₁ := by simp [π, Matrix.mul_nonsing_inv _ (by rw [hDetB t₁ ht₁B]; exact isUnit_one)]
    have hPar : J2IsSpinorParallelOn (Metric.ball t₀ δ) U_ray V_ray κ π := by
      refine ⟨fun s hs => ⟨(hSkew s (hBsub hs)).1, (hSkew s (hBsub hs)).2.1⟩, fun s hs a => ⟨?_, ?_⟩⟩
      · have hEq : (fun u => κ u a) = fun u => ∑ b : Fin 2, As u a b * ((As t₁)⁻¹.mulVec κ₁) b := by
          funext u; simp [κ, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        rw [hEq]
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hAs_der s hs a b).mul_const _).congr_deriv ?_
        simp only [κ, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · have hEq : (fun u => π u a) = fun u => ∑ b : Fin 2, Bs u a b * ((Bs t₁)⁻¹.mulVec π₁) b := by
          funext u; simp [π, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        rw [hEq]
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hBs_der s hs a b).mul_const _).congr_deriv ?_
        simp only [π, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
    let Minv : ℂ → Matrix Index Index ℂ := fun s p q => (As s)⁻¹ p.1 q.1 * (Bs s)⁻¹ p.2 q.2
    have hMinv_const : ∀ s ∈ Metric.ball t₀ δ, ∀ p : Index,
        ((Minv s).mulVec (v_F s)) p = ((Minv t₁).mulVec (v_F t₁)) p := fun s hs p =>
      j6d_const_of_hasDerivAt_zero (convex_ball t₀ δ) ht₁B hs fun u hu => by
        have hAi := j6d_hasDerivAt_mat_inv (dM := -(U_ray u * As u)) (hAs_an u hu) (by rw [hDetA u hu]; exact one_ne_zero) (hAs_der u hu)
        have hBi := j6d_hasDerivAt_mat_inv (dM := -(V_ray u * Bs u)) (hBs_an u hu) (by rw [hDetB u hu]; exact one_ne_zero) (hBs_der u hu)
        have hAneg : ∀ q1, -(((As u)⁻¹ * -(U_ray u * As u) * (As u)⁻¹) p.1 q1) = ((As u)⁻¹ * U_ray u) p.1 q1 := fun q1 => by
          rw [← Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (by rw [hDetA u hu]; exact isUnit_one), Matrix.mul_one]
        have hBneg : ∀ q2, -(((Bs u)⁻¹ * -(V_ray u * Bs u) * (Bs u)⁻¹) p.2 q2) = ((Bs u)⁻¹ * V_ray u) p.2 q2 := fun q2 => by
          rw [← Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (by rw [hDetB u hu]; exact isUnit_one), Matrix.mul_one]
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
          ((hAi p.1 q.1).fun_mul (hBi p.2 q.2)).fun_mul (hvF_der u (hBsub hu) q)).congr_deriv ?_
        simp_rw [hAneg, hBneg]
        rw [(hSkew u (hBsub hu)).2.2.1]
        exact j6d_tensorSum_cancel (As u)⁻¹ (Bs u)⁻¹ (U_ray u) (V_ray u) (v_F u) p
    have hvF_eq : ∀ s ∈ Metric.ball t₀ δ, v_F s = spinCovector (κ s) (π s) := fun s hs => by
      let M : Matrix Index Index ℂ := fun p q => As s p.1 q.1 * Bs s p.2 q.2
      have hMM : M * Minv s = 1 := by
        have hAm := Matrix.mul_nonsing_inv (As s) (by rw [hDetA s hs]; exact isUnit_one)
        have hBm := Matrix.mul_nonsing_inv (Bs s) (by rw [hDetB s hs]; exact isUnit_one)
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        have hA' := congrFun (congrFun hAm a1) b1; have hB' := congrFun (congrFun hBm a2) b2
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at hA' hB'
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [M, Minv, Matrix.one_apply, Fin.sum_univ_two]
        calc (As s a1 0 * Bs s a2 0 * ((As s)⁻¹ 0 b1 * (Bs s)⁻¹ 0 b2) +
                As s a1 0 * Bs s a2 1 * ((As s)⁻¹ 0 b1 * (Bs s)⁻¹ 1 b2)) +
              (As s a1 1 * Bs s a2 0 * ((As s)⁻¹ 1 b1 * (Bs s)⁻¹ 0 b2) +
                As s a1 1 * Bs s a2 1 * ((As s)⁻¹ 1 b1 * (Bs s)⁻¹ 1 b2))
            = (As s a1 0 * (As s)⁻¹ 0 b1 + As s a1 1 * (As s)⁻¹ 1 b1) *
              (Bs s a2 0 * (Bs s)⁻¹ 0 b2 + Bs s a2 1 * (Bs s)⁻¹ 1 b2) := by ring
          _ = (if a1 = b1 then 1 else 0) * (if a2 = b2 then 1 else 0) := by rw [hA', hB']
          _ = if (a1, a2) = (b1, b2) then 1 else 0 := by by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]
      calc v_F s = (M * Minv s).mulVec (v_F s) := by rw [hMM, Matrix.one_mulVec]
        _ = M.mulVec ((Minv t₁).mulVec (v_F t₁)) := by rw [← Matrix.mulVec_mulVec, funext (hMinv_const s hs)]
        _ = spinCovector (κ s) (π s) := by
            rw [hv₁]; funext ⟨a1, a2⟩
            simp only [M, Minv, κ, π, spinCovector, Matrix.mulVec, dotProduct, Matrix.mul_apply,
              Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hΓ_eq : ∀ s ∈ Metric.ball t₀ δ, Γ_LT s = i3FullLTConn (Λ / 6) (U_ray s) (V_ray s) (j2NullSolder (κ s) (π s)) :=
      fun s hs => congrArg (i3FullLTConn (Λ / 6) (U_ray s) (V_ray s))
        (by ext a b; simpa [i3SolderMat, j2NullSolder, spinCovector] using congrFun (hvF_eq s hs) (a, b))
    have hFlagPar := hj2.2.1.2.1 (Metric.ball t₀ δ) (Λ / 6) U_ray V_ray κ π hPar
    let B' : Set ℂ := (fun u : ℂ => t₁ + u) ⁻¹' Metric.ball t₀ δ
    have hB'_conv : Convex ℝ B' := fun u hu v hv a b ha hb hab => by
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      have h1 : t₁ + (a • u + b • v) = a • (t₁ + u) + b • (t₁ + v) := by
        simp only [smul_add, Complex.real_smul]; linear_combination -t₁ * hab'
      change t₁ + (a • u + b • v) ∈ Metric.ball t₀ δ; rw [h1]; exact convex_ball t₀ δ hu hv ha hb hab
    have hODE_sh : J2IsRayMatrixODEOn B' (fun u => Γ_LT (t₁ + u)) (fun u => P_LT x k (t₁ + u) * (P_LT x k t₁)⁻¹) :=
      ⟨by simpa [B'] using ht₁B, by simpa only [add_zero] using (hP_prop.1 t₁ (hBsub ht₁B)).2.1, fun u hu i j => by
        simpa only [Function.comp_def, zero_add, mul_one] using
          ((hP_prop.2.1 t₁ (hBsub ht₁B)).2.2 (t₁ + u) (hBsub hu) i j).comp u
            ((hasDerivAt_const u t₁).fun_add (hasDerivAt_id' u))⟩
    have hShProp := hj2.1.2.1 B' (fun u => Γ_LT (t₁ + u)) (fun u => P_LT x k (t₁ + u) * (P_LT x k t₁)⁻¹)
      (Metric.isOpen_ball.preimage (continuous_const.add continuous_id)) hB'_conv hODE_sh
      (fun u hu => (hSkew (t₁ + u) (hBsub hu)).2.2.2)
    have ht_B' : t - t₁ ∈ B' := by change t₁ + (t - t₁) ∈ Metric.ball t₀ δ; rwa [add_sub_cancel]
    have hVec_t := (hShProp.2.2.2.2.2.1 _).mp (fun u hu i => by
      have h := hFlagPar.1 (t₁ + u) hu i; dsimp only at h; rw [← hΓ_eq (t₁ + u) hu] at h
      simpa only [Function.comp_def, zero_add, mul_one] using
        h.comp u ((hasDerivAt_const u t₁).fun_add (hasDerivAt_id' u))) (t - t₁) ht_B'
    have hCov_t := (hShProp.2.2.2.2.2.2.1 _).mp (fun u hu i => by
      have h := hFlagPar.2.1 (t₁ + u) hu i; dsimp only at h; rw [← hΓ_eq (t₁ + u) hu] at h
      simpa only [Function.comp_def, zero_add, mul_one] using
        h.comp u ((hasDerivAt_const u t₁).fun_add (hasDerivAt_id' u))) (t - t₁) ht_B'
    rw [add_sub_cancel, add_zero, hπ₁, ← hPv₁, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      (hP_prop.1 t₁ (hBsub ht₁B)).2.2, Matrix.mul_one] at hVec_t
    have hPinv : (P_LT x k t * (P_LT x k t₁)⁻¹)⁻¹ = P_LT x k t₁ * (P_LT x k t)⁻¹ :=
      j6d_inv_mul_eq (by rw [Matrix.det_mul, Matrix.det_nonsing_inv, (hP_prop.1 t (hBsub htB)).1,
        (hP_prop.1 t₁ (hBsub ht₁B)).1]; simp)
        (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P_LT x k t₁)⁻¹, (hP_prop.1 t₁ (hBsub ht₁B)).2.2,
          Matrix.one_mul, (hP_prop.1 t (hBsub htB)).2.1])
    rw [add_sub_cancel, add_zero, hκ₁, ← hPc₁, hPinv, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, (hP_prop.1 t₁ (hBsub ht₁B)).2.2, Matrix.one_mul] at hCov_t
    exact ⟨hBsub htB, κ t, π t, hvF_eq t htB, hVec_t.symm, hCov_t.symm⟩
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t₀ ht₀ => by
    rcases hLoc t₀ ht₀.1 with ⟨δ, hδ, _, hprop⟩
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (hprop ⟨t₀, Metric.mem_ball_self hδ, ht₀⟩)
  have hDcS_open : IsOpen (D \ S) := isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht₀D, ht₀nS⟩ => by
    rcases hLoc t₀ ht₀D with ⟨δ, hδ, hBsub, hprop⟩
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      fun s hs => ⟨hBsub hs, fun hsS => ht₀nS (hprop ⟨s, hs, hsS⟩ (Metric.mem_ball_self hδ))⟩
  have h0S : (0 : ℂ) ∈ S := ⟨Metric.mem_ball_self hTm_pos, κ₀, π₀,
    by simpa [v_F, (hGeo.2 x k hx hk).1, (hGeo.2 x k hx hk).2.1] using hv0, by simp [hODE.2.1], by simp [hODE.2.1]⟩
  intro t ht
  by_contra hnot
  rcases (convex_ball (0 : ℂ) Tm).isPreconnected S (D \ S) hS_open hDcS_open
    (fun z hz => (Classical.em (z ∈ S)).elim Or.inl fun h => Or.inr ⟨hz, h⟩)
    ⟨0, Metric.mem_ball_self hTm_pos, h0S⟩ ⟨t, ht, ht, fun h => hnot h.2⟩ with ⟨z, _, hzS, _, hznS⟩
  exact hznS hzS

private theorem j6d_flag_subspaces_from_scaled
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {M : Matrix (Fin 4) (Fin 4) ℂ} {κ₁ π₁ κ₂ π₂ : Fin 2 → ℂ} {α β : ℂ}
    (hdet : M.det = 1) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hVec : M.mulVec (j2FlagVec π₁) = β • j2FlagVec π₂)
    (hCov : Matrix.vecMul (j2FlagCovec κ₁) M⁻¹ = α • j2FlagCovec κ₂) :
    (Matrix.toLin' M '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) = (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' M '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' (M⁻¹).transpose '' (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ₂ : Set (Fin 4 → ℂ))) ∧
    (∀ v : MPt, j2FlagLinePairing (M.mulVec (j2FlagVec π₁))
      (Matrix.vecMul (j2FlagCovec κ₁) M⁻¹) v = (α * β) * rayKodModel κ₂ π₂ v) := by
  have hMu : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hML := Matrix.mul_nonsing_inv M hMu; have hMR := Matrix.nonsing_inv_mul M hMu
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext Z; simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, Submodule.mem_span_singleton, Matrix.toLin'_apply]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ => ⟨c * β, by rw [← h, Matrix.mulVec_smul, hVec, smul_smul]⟩,
      fun ⟨c, h⟩ => ⟨(c * β⁻¹) • j2FlagVec π₁, ⟨c * β⁻¹, rfl⟩, by rw [Matrix.mulVec_smul, hVec, smul_smul, mul_assoc, inv_mul_cancel₀ hβ, mul_one, h]⟩⟩
  · ext Z; simp only [Set.mem_image, SetLike.mem_coe, j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply]
    have hdot : ∀ (κ : Fin 2 → ℂ) (W : Fin 4 → ℂ), (j2CovecMat (j2FlagCovec κ)).mulVec W = 0 ↔ dotProduct (j2FlagCovec κ) W = 0 :=
      fun κ W => ⟨fun h => by simpa [j2CovecMat, Matrix.mulVec] using congrFun h (),
                  fun h => by funext ⟨⟩; simpa [j2CovecMat, Matrix.mulVec] using h⟩
    rw [hdot]
    refine ⟨fun ⟨W, hW, h⟩ => ?_, fun hZ => ⟨M⁻¹.mulVec Z, ?_, by rw [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec]⟩⟩
    · rw [hdot] at hW; rw [← h]
      have h1 : dotProduct (α • j2FlagCovec κ₂) (M.mulVec W) = 0 := by
        rw [← hCov, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hMR, Matrix.vecMul_one]; exact hW
      rw [smul_dotProduct, smul_eq_mul] at h1; exact (mul_eq_zero.mp h1).resolve_left hα
    · rw [hdot, Matrix.dotProduct_mulVec, hCov, smul_dotProduct, smul_eq_mul, hZ, mul_zero]
  · ext W; simp only [Set.mem_image, SetLike.mem_coe, j2FlagAnnLine, Submodule.mem_span_singleton, Matrix.toLin'_apply]
    have htr : (M⁻¹).transpose.mulVec (j2FlagCovec κ₁) = α • j2FlagCovec κ₂ := by
      rw [← hCov]; funext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ => ⟨c * α, by rw [← h, Matrix.mulVec_smul, htr, smul_smul]⟩,
      fun ⟨c, h⟩ => ⟨(c * α⁻¹) • j2FlagCovec κ₁, ⟨c * α⁻¹, rfl⟩, by rw [Matrix.mulVec_smul, htr, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one, h]⟩⟩
  · intro v; rw [hVec, hCov]
    have hpair : j2FlagLinePairing (β • j2FlagVec π₂) (α • j2FlagCovec κ₂) v =
        (α * β) * j2FlagLinePairing (j2FlagVec π₂) (j2FlagCovec κ₂) v := by
      simp only [j2FlagLinePairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hpair, (hj2.2.1.1 0 κ₂ π₂).2.2.2.2 v]

private theorem j6d_ray_pencil_basis (c : Bool × Bool) (z₁ z₂ : ℂ) :
    let κ := p1Spinor c.1 z₁
    let π := p1Spinor c.2 z₂
    let e : Fin 2 → ℂ := j2LowerSpinor π
    let wv : Fin 2 → ℂ := Pi.single (p1Hat c.2) (1 : ℂ)
    j4IsPrimitiveVec2 κ ∧ dotProduct π e = 0 ∧ dotProduct π wv = 1 ∧
    (!![e 0, wv 0; e 1, wv 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
    i3SolderMat (nullDir c (z₁, z₂)) = j4Outer2 κ π ∧
    j4PencilLineOver e = j2FlagLine π ∧
    j4PencilHyperplaneOver κ e wv = j2FlagHyperplane κ := by
  intro κ π e wv
  have hκ_hat : κ (p1Hat c.1) = 1 := by simp [κ, p1Spinor]
  have hπ_hat : π (p1Hat c.2) = 1 := by simp [π, p1Spinor]
  have hκ_prim : j4IsPrimitiveVec2 κ := by
    cases hc : c.1
    · left; rw [show κ 0 = 1 by simpa [p1Hat, hc] using hκ_hat]; exact isUnit_one
    · right; rw [show κ 1 = 1 by simpa [p1Hat, hc] using hκ_hat]; exact isUnit_one
  have hdot_e : dotProduct π e = 0 := by
    simp only [e, j2LowerSpinor, i3SympJ, i3SympJOver, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdot_w : dotProduct π wv = 1 := by
    simp only [wv, dotProduct, Fin.sum_univ_two, Pi.single_apply]; cases hc : c.2 <;> simp [p1Hat, hc, π, p1Spinor]
  have hdet_ew : (!![e 0, wv 0; e 1, wv 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hEq : e 0 * wv 1 - wv 0 * e 1 = dotProduct π wv := by
      simp only [e, j2LowerSpinor, i3SympJ, i3SympJOver, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hEq, hdot_w]
  refine ⟨hκ_prim, hdot_e, hdot_w, hdet_ew, by ext a b; rfl,
    by have hg : j4PencilGen1 e = j2FlagVec π := by funext k; fin_cases k <;> rfl
       simp [j4PencilLineOver, j2FlagLine, hg], ?_⟩
  apply le_antisymm
  · rw [j4PencilHyperplaneOver, Submodule.span_le]
    intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    simp only [SetLike.mem_coe, j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply]
    funext ⟨⟩
    rcases hZ with rfl | rfl | rfl
    · simp [j2CovecMat, j2FlagCovec, j2LowerSpinor, i3TwistorCol, j2Vec4Over, i3SympJ, i3SympJOver,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]; ring
    · simp [j2CovecMat, j2FlagCovec, j2LowerSpinor, i3TwistorCol, j2Vec4Over, i3SympJ, i3SympJOver,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    · simp [j2CovecMat, j2FlagCovec, j2LowerSpinor, i3TwistorCol, j2Vec4Over, i3SympJ, i3SympJOver,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · intro Z hZ
    simp only [j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply] at hZ
    have hdotZ : κ 1 * Z 0 - κ 0 * Z 1 = 0 := by
      have h0 := congrFun hZ ()
      simp [j2CovecMat, j2FlagCovec, j2LowerSpinor, i3TwistorCol, i3SympJ, i3SympJOver,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] at h0
      linear_combination h0
    have hdet' : e 0 * wv 1 - wv 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hdet_ew
    have hdecomp : Z = Z (Fin.castAdd 2 (p1Hat c.1)) • j2Vec4Over κ 0 +
        (wv 1 * Z 2 - wv 0 * Z 3) • j2Vec4Over 0 e + (-e 1 * Z 2 + e 0 * Z 3) • j2Vec4Over 0 wv := by
      funext k; fin_cases k
      · cases hc : c.1
        · simp [p1Hat, hc, κ, p1Spinor, j2Vec4Over]
        · change Z 0 = _; simp [p1Hat, hc, κ, p1Spinor, j2Vec4Over] at hdotZ ⊢; linear_combination hdotZ
      · cases hc : c.1
        · change Z 1 = _; simp [p1Hat, hc, κ, p1Spinor, j2Vec4Over] at hdotZ ⊢; linear_combination -hdotZ
        · simp [p1Hat, hc, κ, p1Spinor, j2Vec4Over]
      · change Z 2 = _; simp [j2Vec4Over]; linear_combination -Z 2 * hdet'
      · change Z 3 = _; simp [j2Vec4Over]; linear_combination -Z 3 * hdet'
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem j6d_pencil_target_coords
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (c : Bool × Bool) (z₁ z₂ : ℂ) (K : Submodule ℂ (Fin 4 → ℂ))
    (hfin : Module.finrank ℂ K = 2)
    (hlo : j2FlagLine (p1Spinor c.2 z₂) ≤ K)
    (hhi : K ≤ j2FlagHyperplane (p1Spinor c.1 z₁)) :
    let μ₂ := i3SolderMat (nullDir c (z₁, z₂))
    ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      K = j6TransportedPencilPlane 1 μ₂ a' b' ∧
      ∀ a'' b'' : ℂ, (a'' ≠ 0 ∨ b'' ≠ 0) →
        j6TransportedPencilPlane 1 μ₂ a'' b'' = j6TransportedPencilPlane 1 μ₂ a' b' →
        ∃ u : ℂˣ, a'' = (u : ℂ) * a' ∧ b'' = (u : ℂ) * b' := by
  intro μ₂
  let κ₂ := p1Spinor c.1 z₁; let π₂ := p1Spinor c.2 z₂
  let e : Fin 2 → ℂ := j2LowerSpinor π₂; let wv : Fin 2 → ℂ := Pi.single (p1Hat c.2) (1 : ℂ)
  have hB := j6d_ray_pencil_basis c z₁ z₂
  have hκ_ne : κ₂ ≠ 0 := fun hz => by have := congrFun hz (p1Hat c.1); simp [κ₂, p1Spinor] at this
  have hπ_ne : π₂ ≠ 0 := fun hz => by have := congrFun hz (p1Hat c.2); simp [π₂, p1Spinor] at this
  have hline_fin : Module.finrank ℂ (j4PencilLineOver e) = 1 := by
    rw [hB.2.2.2.2.2.1]; exact (hj2.2.1.2.2.1 κ₂ π₂ hκ_ne hπ_ne).1
  rcases Set.not_subset.mp (fun hle : K ≤ j4PencilLineOver e => by have := Submodule.finrank_mono hle; omega)
    with ⟨v, hvK, hvnL⟩
  have hvH : v ∈ j4PencilHyperplaneOver κ₂ e wv := by rw [hB.2.2.2.2.2.2]; exact hhi hvK
  rw [j4PencilHyperplaneOver, Submodule.mem_span_insert] at hvH
  rcases hvH with ⟨c1, u1, hu1, hv_eq1⟩
  rw [Submodule.mem_span_insert] at hu1
  rcases hu1 with ⟨c0, u2, hu2, rfl⟩
  rw [Submodule.mem_span_singleton] at hu2
  rcases hu2 with ⟨c2, rfl⟩
  let v' : Fin 4 → ℂ := j2Vec4Over (c1 • κ₂) (c2 • wv)
  have hv'_eq : v' = v - c0 • j2Vec4Over 0 e := by
    rw [hv_eq1]; funext k; fin_cases k <;> simp [v', j2Vec4Over]
  have hv'_in_K : v' ∈ K := by
    rw [hv'_eq]
    exact Submodule.sub_mem _ hvK (Submodule.smul_mem _ _ (hlo (by rw [← hB.2.2.2.2.2.1]; exact Submodule.subset_span rfl)))
  have hv'_not_L : v' ∉ j4PencilLineOver e := fun hv'L => hvnL (by
    rw [show v = v' + c0 • j2Vec4Over 0 e by rw [hv'_eq, sub_add_cancel]]
    exact Submodule.add_mem _ hv'L (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hc12_prim : j4IsPrimitivePair c1 c2 := by
    by_contra hnot; simp only [j4IsPrimitivePair, isUnit_iff_ne_zero, not_or, not_not] at hnot
    exact hv'_not_L ((show v' = 0 by funext k; fin_cases k <;> simp [v', j2Vec4Over, hnot.1, hnot.2]) ▸ Submodule.zero_mem _)
  have hSub_le : Submodule.span ℂ {j2Vec4Over 0 e, v'} ≤ K :=
    Submodule.span_le.mpr fun Z hZ => by
      rcases hZ with rfl | rfl
      · exact hlo (by rw [← hB.2.2.2.2.2.1]; exact Submodule.subset_span rfl)
      · exact hv'_in_K
  have hLI : LinearIndependent ℂ (![j2Vec4Over 0 e, v'] : Fin 2 → Fin 4 → ℂ) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2; have h3 := congrFun hg 3
    simp [Fin.sum_univ_two, j2Vec4Over, v'] at h0 h1 h2 h3
    have hdet' : e 0 * wv 1 - wv 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hB.2.2.2.1
    have hg1 : g 1 = 0 := by
      rcases hc12_prim with hc1 | hc2
      · cases hc : c.1
        · simp [κ₂, p1Spinor, p1Hat, hc] at h0
          exact h0.resolve_right (isUnit_iff_ne_zero.mp hc1)
        · simp [κ₂, p1Spinor, p1Hat, hc] at h1
          exact h1.resolve_right (isUnit_iff_ne_zero.mp hc1)
      · exact (mul_eq_zero.mp (by linear_combination e 0 * h3 - e 1 * h2 - g 1 * c2 * hdet' : g 1 * c2 = 0)).resolve_right
          (isUnit_iff_ne_zero.mp hc2)
    have hg0 : g 0 = 0 := by rw [hg1] at h2 h3; linear_combination wv 1 * h2 - wv 0 * h3 - g 0 * hdet'
    intro i; fin_cases i <;> assumption
  have hSpan_fin : Module.finrank ℂ (Submodule.span ℂ {j2Vec4Over 0 e, v'}) = 2 := by
    rw [← show Set.range (![j2Vec4Over 0 e, v'] : Fin 2 → Fin 4 → ℂ) = {j2Vec4Over 0 e, v'} by ext z; simp [or_comm],
      finrank_span_eq_card hLI, Fintype.card_fin]
  have hInter : j4IsIntermediatePencilPlane κ₂ e wv K :=
    ⟨c1, c2, hc12_prim, (Submodule.eq_of_le_of_finrank_eq hSub_le (by rw [hSpan_fin, hfin])).symm⟩
  have hJ4 := hj4.2.2.2.1.2.1 ℂ κ₂ π₂ e wv hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1
  rcases (hJ4.2.2.2.2.2.2 K).mp hInter with ⟨a', b', hprim', hK_ker⟩
  have h1Map : ∀ a b, j6TransportedPencilPlane 1 μ₂ a b = j4PencilKer μ₂ a b := fun a b => by
    simp [j6TransportedPencilPlane, Matrix.toLin'_one]
  have hμ₂ : μ₂ = j4Outer2 κ₂ π₂ := hB.2.2.2.2.1
  refine ⟨a', b', by simpa [j4IsPrimitivePair, isUnit_iff_ne_zero] using hprim',
    by rw [h1Map, hμ₂]; exact hK_ker, fun a'' b'' hne hEq => ?_⟩
  rw [h1Map, h1Map, hμ₂] at hEq
  exact (hJ4.2.2.2.2.2.1 a' b' a'' b'' hprim' (by simpa [j4IsPrimitivePair, isUnit_iff_ne_zero] using hne)).mp hEq.symm

private theorem j6d_jetAlgebra_infinity_pair
    (B : Matrix (Fin 4) (Fin 4) ℂ) (S : FullSpinGroup.Spin) (Λ : ℂ)
    (hBcov : j3PullbackTwoForm B (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6))
    (hBcon : j3PushforwardContraTwoForm B (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6))
    (M : ℕ) :
    let BM := B.map (algebraMap ℂ (Amplitude.JetAlgebra M))
    let BM_inv := B⁻¹.map (algebraMap ℂ (Amplitude.JetAlgebra M))
    let cM₀ := algebraMap ℂ (Amplitude.JetAlgebra M) (Λ / 6)
    let LM := (i3FullSpinMatrix S).map (algebraMap ℂ (Amplitude.JetAlgebra M))
    let LM_inv := (i3FullSpinMatrix S⁻¹).map (algebraMap ℂ (Amplitude.JetAlgebra M))
    let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
    BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv =
      i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ ∧
    BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose =
      i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ ∧
    LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv =
      i3InfinityCovOver (Amplitude.JetAlgebra M) cM ∧
    LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose =
      i3InfinityContraOver (Amplitude.JetAlgebra M) cM := by
  intro BM BM_inv cM₀ LM LM_inv cM
  let f := algebraMap ℂ (Amplitude.JetAlgebra M)
  have hBlockMap : ∀ A D : Matrix (Fin 2) (Fin 2) ℂ, (i3Block4 A 0 0 D).map f = i3Block4 (A.map f) 0 0 (D.map f) := by
    intro A D; ext i j; fin_cases i <;> fin_cases j <;> simp [i3Block4]
  have hSympMap : i3SympJ.map f = i3SympJOver (Amplitude.JetAlgebra M) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [i3SympJ, i3SympJOver]
  have hSmulMap : ∀ (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ), (c • A).map f = (f c) • (A.map f) := fun c A => by
    ext a b; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hMulMap : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ), (A * B).map f = A.map f * B.map f := fun A B => by
    ext a b; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hCovMap : (i3InfinityCov (Λ / 6)).map f = i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ := by
    change (i3Block4 ((-(Λ / 6)) • i3SympJ) 0 0 i3SympJ).map f =
      i3Block4 ((-cM₀) • i3SympJOver _) 0 0 (i3SympJOver _)
    rw [hBlockMap, hSmulMap, hSympMap, map_neg]
  have hConMap : (i3InfinityContra (Λ / 6)).map f = i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ := by
    change (i3Block4 i3SympJ 0 0 ((-(Λ / 6)) • i3SympJ)).map f =
      i3Block4 (i3SympJOver _) 0 0 ((-cM₀) • i3SympJOver _)
    rw [hBlockMap, hSmulMap, hSympMap, map_neg]
  have h1 : BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv =
      i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ := by
    have h := congrArg (Matrix.map · f) hBcov
    simpa only [j3PullbackTwoForm, BM_inv, hCovMap, hMulMap, Matrix.transpose_map] using h
  have h2 : BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose =
      i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ := by
    have h := congrArg (Matrix.map · f) hBcon
    simpa only [j3PushforwardContraTwoForm, BM, hConMap, hMulMap, Matrix.transpose_map] using h
  have hDetMap : ∀ A : FullSpinGroup.Factor, (A.val.map f) 0 0 * (A.val.map f) 1 1 - (A.val.map f) 0 1 * (A.val.map f) 1 0 = 1 :=
    fun A => by simpa [map_sub, map_mul, map_one] using congrArg f (FullSpinGroup.determinant_one A)
  have h3 : LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv =
      i3InfinityCovOver (Amplitude.JetAlgebra M) cM := by
    have hA1 := (j6d_sl2_symp (S.1⁻¹.val.map f) (hDetMap S.1⁻¹)).1
    have hB1 := (j6d_sl2_symp (S.2.val.map f) (hDetMap S.2)).2
    have hLMi : LM_inv = i3Block4 (S.1⁻¹.val.map f) 0 0 ((S.2.val.map f).transpose) := by
      change (i3Block4 S.1⁻¹.val 0 0 ((S.2⁻¹)⁻¹.val).transpose).map f = _
      rw [inv_inv, hBlockMap, Matrix.transpose_map]
    rw [hLMi, j6d_block4_diag_transpose, i3InfinityCovOver, j6d_block4_diag_mul_diag,
      j6d_block4_diag_mul_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_transpose, hA1, hB1]
  have h4 : LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose =
      i3InfinityContraOver (Amplitude.JetAlgebra M) cM := by
    have hA2 := (j6d_sl2_symp (S.1.val.map f) (hDetMap S.1)).2
    have hB2 := (j6d_sl2_symp (S.2⁻¹.val.map f) (hDetMap S.2⁻¹)).1
    have hLM : LM = i3Block4 (S.1.val.map f) 0 0 ((S.2⁻¹.val.map f).transpose) := by
      change (i3Block4 S.1.val 0 0 (S.2⁻¹.val).transpose).map f = _
      rw [hBlockMap, Matrix.transpose_map]
    rw [hLM, j6d_block4_diag_transpose, i3InfinityContraOver, j6d_block4_diag_mul_diag,
      j6d_block4_diag_mul_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_transpose, hA2, hB2]
  exact ⟨h1, h2, h3, h4⟩

private theorem j6d_pencilMat_smul (lam : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    j4PencilMat (lam • μ) a b = j4PencilMat μ a (lam * b) := by
  have hE : i3ExteriorSquareMapOver (0 : ℂ) (lam • μ) (0 : ℂ) =
      lam • i3ExteriorSquareMapOver (0 : ℂ) μ (0 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareMapOver, i3Block4, i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  simp only [j4PencilMat, hE, smul_smul, mul_comm]


/-! ### Section 5: Off-Origin Raywise Flag & Curved Pencil Driver -/

private theorem j6d_off_origin_flag_pencil_at
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {Λ : ℂ} {ι κ : Type} {g₂ : MetricField} {comp : OpPhysicalComparison ι κ}
    {F₁ : Point → Matrix Index Index ℂ} {γ₁ : Point → Point → ℂ → Point} {r₁ T₁ : ℝ}
    {F₂ : Point → Matrix Index Index ℂ} {γ₂ : Point → Point → ℂ → Point} {ρ₂ r₂ K₂ T₂ : ℝ}
    {P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    {S_Φ S_Q₂ : Point → FullSpinGroup.Spin}
    (hHit₂ : IsHitFlowData g₂ F₂ γ₂ ρ₂ r₂ K₂ T₂) (hRad₂ : IsRadialFrameOn g₂ ρ₂ F₂)
    (hODE₂ : ∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
        (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t))
    (hSΦ_rel : ∀ y : Point, ‖y‖ < r₁ → ‖comp.affHom.base y‖ < r₂ / 5 ∧
      FullSpinGroup.vectorMatrix (S_Φ y) =
        (F₂ (comp.affHom.base y))⁻¹ * ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y)
    {i : (Bool × Bool) × (Bool × Bool)} {w : Fin 5 → ℂ}
    (hw₁ : w ∈ canonChart r₁ i.1) (hw₂ : f_ray i w ∈ canonChart r₂ i.2)
    (hBdet : (B i w).det = 1)
    (hBinf : j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
      j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6))
    (hPt : let y₁ := hitBase i.1 w; let k₁ := canonDir F₁ i.1 w; let w₂ := f_ray i w
      ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
        (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
        (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
          comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
        canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
        B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
        (y₁ = 0 →
          B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
            i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
          (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp))) :
    let y₁ := hitBase i.1 w; let k₁ := canonDir F₁ i.1 w; let w₂ := f_ray i w
    let κ₁ := p1Spinor i.1.1 (w 3); let π₁ := p1Spinor i.1.2 (w 4)
    let κ₂ := p1Spinor i.2.1 (w₂ 3); let π₂ := p1Spinor i.2.2 (w₂ 4)
    let μ₁ := i3SolderMat (nullDir i.1 (hitDir w)); let μ₂ := i3SolderMat (nullDir i.2 (hitDir w₂))
    ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
      (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
      (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
        comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
      canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
      B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
      (y₁ = 0 →
        B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
          i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
        (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp)) ∧
      (B i w).det = 1 ∧
      (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam * s ∧
        (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ ∧
        Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂) ∧
      (Matrix.toLin' (B i w) '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) = (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
      (Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) = (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
      (Matrix.toLin' ((B i w)⁻¹).transpose '' (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ)) = (j2FlagAnnLine κ₂ : Set (Fin 4 → ℂ))) ∧
      (∀ v : MPt, j2FlagLinePairing ((B i w).mulVec (j2FlagVec π₁))
        (Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹) v = (lam * s) * rayKodModel κ₂ π₂ v) ∧
      (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
        Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
          j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
            (i3SolderMat (FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)))) a b ∧
        Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
          j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
            (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) ∧
        Module.finrank ℂ (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) = 2 ∧
        (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) : Set (Fin 4 → ℂ)) =
          (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (B i w) (j4PencilMat μ₁ a b))) : Set (Fin 4 → ℂ)) ∧
        j2FlagLine π₂ ≤ Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ∧
        Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤ j2FlagHyperplane κ₂ ∧
        ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
          Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
            j6TransportedPencilPlane 1 μ₂ a' b' ∧
          ∀ a'' b'' : ℂ, (a'' ≠ 0 ∨ b'' ≠ 0) →
            j6TransportedPencilPlane 1 μ₂ a'' b'' = j6TransportedPencilPlane 1 μ₂ a' b' →
            ∃ u : ℂˣ, a'' = (u : ℂ) * a' ∧ b'' = (u : ℂ) * b') ∧
      (∀ (Ex₁ : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
        Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ μ a b) =
          j6TransportedPencilPlane (B i w * Ex₁) μ a b) ∧
      (∀ (Ex₁ Ex₂ : Matrix (Fin 4) (Fin 4) ℂ) (S : FullSpinGroup.Spin) (v : Point) (a b : ℂ),
        B i w * Ex₁ = Ex₂ * i3FullSpinMatrix S →
        Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ (i3SolderMat v) a b) =
          j6TransportedPencilPlane Ex₂ (i3SolderMat (FullSpinGroup.vectorAction S v)) a b) ∧
      j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
      j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
      (Λ = 0 →
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
      (Λ ≠ 0 → Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 4) ∧
      ∀ M : ℕ,
        let BM := (B i w).map (algebraMap ℂ (Amplitude.JetAlgebra M))
        let BM_inv := (B i w)⁻¹.map (algebraMap ℂ (Amplitude.JetAlgebra M))
        let cM₀ := algebraMap ℂ (Amplitude.JetAlgebra M) (Λ / 6)
        let LM := (i3FullSpinMatrix (S_Φ y₁)).map (algebraMap ℂ (Amplitude.JetAlgebra M))
        let LM_inv := (i3FullSpinMatrix (S_Φ y₁)⁻¹).map (algebraMap ℂ (Amplitude.JetAlgebra M))
        let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
        BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv =
          i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ ∧
        BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose =
          i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ ∧
        LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv =
          i3InfinityCovOver (Amplitude.JetAlgebra M) cM ∧
        LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose =
          i3InfinityContraOver (Amplitude.JetAlgebra M) cM := by
  intro y₁ k₁ w₂ κ₁ π₁ κ₂ π₂ μ₁ μ₂
  rcases hPt with ⟨k₂, lam, s, τ, hlam, hs, hk₂, hτ, hJac, hGeod, hHitAt, hB_eq, hOrig⟩
  have hy₁_lt : ‖y₁‖ < r₁ := hw₁.1
  have hΦy₁_lt : ‖comp.affHom.base y₁‖ < r₂ := by have := (hSΦ_rel y₁ hy₁_lt).1; linarith [hHit₂.1]
  have hSp := j6d_fullSpin_flag_and_pencil hi3 (S_Φ y₁)
  have hv_act : FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)) =
      lam • ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂) := by
    change (FullSpinGroup.vectorMatrix (S_Φ y₁)).mulVec (nullDir i.1 (hitDir w)) = _
    rw [(hSΦ_rel y₁ hy₁_lt).2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (F₂ (comp.affHom.base y₁))⁻¹.mulVec ((ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁) = _
    rw [hJac, Matrix.mulVec_smul]
  let κ_mid := FullSpinGroup.spinorAction (S_Φ y₁).1 κ₁
  let π_mid := FullSpinGroup.spinorAction (S_Φ y₁).2 π₁
  let κ₀ := lam⁻¹ • κ_mid
  have hv0 : (F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂ = spinCovector κ₀ π_mid := by
    have h1 := hSp.2.2.1 κ₁ π₁
    change spinCovector κ_mid π_mid = FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)) at h1
    rw [hv_act] at h1
    have h2 : (F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂ = lam⁻¹ • spinCovector κ_mid π_mid := by
      rw [h1, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [h2]; funext ⟨a, b⟩; simp [κ₀, spinCovector, mul_assoc]
  rcases j6d_global_curved_parallel_flag hj6a hj2 hHit₂ hRad₂ hΦy₁_lt hk₂
      (hODE₂ (comp.affHom.base y₁) k₂ hΦy₁_lt hk₂) hv0 τ (by simpa [Metric.mem_ball, dist_zero_right] using hτ) with
    ⟨κ_τ, π_τ, hv_τ, hP_vec, hP_cov⟩
  have hF₂_det : (F₂ (hitBase i.2 w₂)).det ≠ 0 := j6d_frame_det_ne_zero (hRad₂.2 _
    (by simpa [Metric.mem_ball, dist_zero_right] using hw₂.1.trans hHit₂.2.2.1)).2.1
  have hv_τ_hit : (F₂ (γ₂ (comp.affHom.base y₁) k₂ τ))⁻¹.mulVec (deriv (γ₂ (comp.affHom.base y₁) k₂) τ) =
      s • spinCovector κ₂ π₂ := by
    rw [hHitAt.2.1, hHitAt.2.2, Matrix.mulVec_smul]
    unfold canonDir
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF₂_det), Matrix.one_mulVec]; rfl
  have hsp_eq : spinCovector (lam • κ_τ) π_τ = (lam * s) • spinCovector κ₂ π₂ := by
    have h1 := hv_τ.symm.trans hv_τ_hit
    funext ⟨a, b⟩; have h2 := congrFun h1 (a, b)
    simp only [spinCovector, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    calc lam * κ_τ a * π_τ b = lam * (κ_τ a * π_τ b) := by ring
      _ = lam * (s * (κ₂ a * π₂ b)) := by rw [h2]
      _ = lam * s * (κ₂ a * π₂ b) := by ring
  let α : ℂ := (lam • κ_τ) (p1Hat i.2.1); let β : ℂ := π_τ (p1Hat i.2.2)
  have hαβ : α * β = lam * s := by simpa [α, β, spinCovector, κ₂, π₂, p1Spinor] using congrFun hsp_eq (p1Hat i.2.1, p1Hat i.2.2)
  have hα : α ≠ 0 := fun hz => by rw [hz, zero_mul] at hαβ; exact mul_ne_zero hlam hs hαβ.symm
  have hβ : β ≠ 0 := fun hz => by rw [hz, mul_zero] at hαβ; exact mul_ne_zero hlam hs hαβ.symm
  have hκ_scale : lam • κ_τ = α • κ₂ := funext fun a => mul_right_cancel₀ hβ (by
    have h := congrFun hsp_eq (a, p1Hat i.2.2)
    simp only [spinCovector, Pi.smul_apply, smul_eq_mul, π₂, p1Spinor, ite_true, mul_one] at h
    simpa [β, ← hαβ, mul_assoc, mul_comm, mul_left_comm] using h)
  have hπ_scale : π_τ = β • π₂ := funext fun b => mul_left_cancel₀ hα (by
    have h := congrFun hsp_eq (p1Hat i.2.1, b)
    simp only [spinCovector, Pi.smul_apply, smul_eq_mul, κ₂, p1Spinor, ite_true, one_mul] at h
    simpa [α, ← hαβ, mul_assoc] using h)
  have hB_vec : (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ := by
    rw [hB_eq, ← Matrix.mulVec_mulVec, hSp.1 π₁, hP_vec, hπ_scale]
    funext k; fin_cases k <;> simp [j2FlagVec, j2LowerSpinor, i3TwistorCol, Matrix.mulVec_smul]
  have hB_cov : Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂ := by
    have hLdet := (hi3.2.2.2.1.2.2.1 (S_Φ y₁)).2.2
    have hPdet : (P_LT₂ (comp.affHom.base y₁) k₂ τ).det = 1 := by
      have h1 := congrArg Matrix.det hB_eq; rw [hBdet, Matrix.det_mul, hLdet, mul_one] at h1; exact h1.symm
    have hBinv : (B i w)⁻¹ = (i3FullSpinMatrix (S_Φ y₁))⁻¹ * (P_LT₂ (comp.affHom.base y₁) k₂ τ)⁻¹ :=
      j6d_inv_mul_eq (by rw [hBdet]; exact isUnit_one) (by
        rw [hB_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (i3FullSpinMatrix (S_Φ y₁)),
          Matrix.mul_nonsing_inv _ (by rw [hLdet]; exact isUnit_one), Matrix.one_mul,
          Matrix.mul_nonsing_inv _ (by rw [hPdet]; exact isUnit_one)])
    have hCovScale : ∀ (c : ℂ) (u : Fin 2 → ℂ), j2FlagCovec (c • u) = c • j2FlagCovec u := fun c u => by
      funext k; fin_cases k <;> simp [j2FlagCovec, j2LowerSpinor, i3TwistorCol, Matrix.mulVec_smul]
    rw [hBinv, ← Matrix.vecMul_vecMul, hSp.2.1 κ₁,
      show j2FlagCovec κ_mid = lam • j2FlagCovec κ₀ by rw [← hCovScale, smul_smul, mul_inv_cancel₀ hlam, one_smul],
      Matrix.smul_vecMul, hP_cov, ← hCovScale, hκ_scale, hCovScale]
  have hFlagSub := j6d_flag_subspaces_from_scaled hj2 hBdet hα hβ hB_vec hB_cov
  have hnd₁_ne : nullDir i.1 (hitDir w) ≠ 0 := fun hz => by
    have h1 := congrFun hz (p1Hat i.1.1, p1Hat i.1.2); simp [nullDir, p1Spinor] at h1
  have hnd₁_null : metricPair FixedTangent.metric (nullDir i.1 (hitDir w)) (nullDir i.1 (hitDir w)) = 0 := by
    simp [metricPair, nullDir, FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hMapComp : ∀ (Ex₁ : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ μ a b) =
        j6TransportedPencilPlane (B i w * Ex₁) μ a b := fun Ex₁ μ a b => by
    simp only [j6TransportedPencilPlane, ← Submodule.map_comp, ← Matrix.toLin'_mul]
  have hB1 := j6d_ray_pencil_basis i.1 (w 3) (w 4)
  have hJ4_1 := hj4.2.2.2.1.2.1 ℂ κ₁ π₁ (j2LowerSpinor π₁) (Pi.single (p1Hat i.1.2) (1 : ℂ))
    hB1.1 hB1.2.1 hB1.2.2.1 hB1.2.2.2.1
  refine ⟨k₂, lam, s, τ, hlam, hs, hk₂, hτ, hJac, hGeod, hHitAt, hB_eq, hOrig, hBdet,
    ⟨α, β, hα, hβ, hαβ, hB_vec, hB_cov⟩, hFlagSub.1, hFlagSub.2.1, hFlagSub.2.2.1,
    fun v => by rw [← hαβ]; exact hFlagSub.2.2.2 v,
    fun a b hab => ?_, hMapComp, fun Ex₁ Ex₂ S v a b hEq => by
      rw [hMapComp, hEq]; simp only [j6TransportedPencilPlane, Matrix.toLin'_mul, Submodule.map_comp]
      rw [(j6d_fullSpin_flag_and_pencil hi3 S).2.2.2 v a b],
    hBinf.1, hBinf.2,
    fun hΛ0 => ⟨((hj2.2.2.2.1.1 Λ).2.2.2.2.2.2.2.1 hΛ0).1, ((hj2.2.2.2.1.1 Λ).2.2.2.2.2.2.2.1 hΛ0).2.1⟩,
    fun hΛne => ((hj2.2.2.2.1.1 Λ).2.2.2.2.2.2.1 hΛne).2.1,
    fun M => j6d_jetAlgebra_infinity_pair (B i w) (S_Φ y₁) Λ hBinf.1 hBinf.2 M⟩
  have h1Map : j6TransportedPencilPlane 1 μ₁ a b = j4PencilKer μ₁ a b := by
    simp [j6TransportedPencilPlane, Matrix.toLin'_one]
  have hPen1 : Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
      j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
        (i3SolderMat (FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)))) a b := by
    rw [h1Map, hB_eq, Matrix.toLin'_mul, Submodule.map_comp, hSp.2.2.2 (nullDir i.1 (hitDir w)) a b]; rfl
  have hPen2 : Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
      j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
        (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) := by
    rw [hPen1, hv_act]
    have hMat := j6d_pencilMat_smul lam (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a b
    change j6TransportedPencilPlane _ (lam • i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a b = _
    simp [j6TransportedPencilPlane, j4PencilKer, hMat]
  have hJ6a := hj6a.1.2.2.2.2.2.2.2.2.2 (B i w) (nullDir i.1 (hitDir w)) a b hBdet hnd₁_ne hnd₁_null hab
  have hB_pen : Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
      j6TransportedPencilPlane (B i w) μ₁ a b := by rw [hMapComp, Matrix.mul_one]
  have hfin : Module.finrank ℂ (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) = 2 := by
    rw [hB_pen]; exact hJ6a.1
  have hprim₁ : j4IsPrimitivePair a b := by simpa [j4IsPrimitivePair, isUnit_iff_ne_zero] using hab
  have hμ₁ : μ₁ = j4Outer2 κ₁ π₁ := hB1.2.2.2.2.1
  have hLine₁_le : j2FlagLine π₁ ≤ j4PencilKer μ₁ a b := by
    rw [← hB1.2.2.2.2.2.1, hμ₁]; exact (hJ4_1.1 a b hprim₁).2.2.2.2.2.1
  have hKer₁_le : j4PencilKer μ₁ a b ≤ j2FlagHyperplane κ₁ := by
    rw [← hB1.2.2.2.2.2.2, hμ₁]; exact (hJ4_1.1 a b hprim₁).2.2.2.2.2.2
  have hlo₂ : j2FlagLine π₂ ≤ Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) := by
    intro Z hZ; rw [← SetLike.mem_coe, ← hFlagSub.1] at hZ; rcases hZ with ⟨W, hW, rfl⟩
    exact ⟨W, by rw [h1Map]; exact hLine₁_le hW, rfl⟩
  have hhi₂ : Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤ j2FlagHyperplane κ₂ := by
    rintro Z ⟨W, hW, rfl⟩; rw [h1Map] at hW
    have hmem : Matrix.toLin' (B i w) W ∈ Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) :=
      ⟨W, hKer₁_le hW, rfl⟩
    rwa [hFlagSub.2.1] at hmem
  exact ⟨hPen1, hPen2, hfin, by rw [hB_pen]; exact hJ6a.2.1, hlo₂, hhi₂,
    j6d_pencil_target_coords hj4 hj2 i.2 (w₂ 3) (w₂ 4)
      (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) hfin hlo₂ hhi₂⟩


/-! ### Main Theorem -/

/-- Solution card for `T_j_6d1_off_origin_flag_and_pencil_v1`: off-origin raywise flag `ℓ ⊂ h`,
curved optical pencil `j6TransportedPencilPlane`, and `(I_cov, I_contra)` / `JetAlgebra M`
covariance under `B i w` directly from `J6SimultaneousNaturality`. -/
theorem S_j_6d1_off_origin_flag_and_pencil_v1_v1
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3 : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    T_j_6d1_off_origin_flag_and_pencil_v1 := by
  intro Λ ι κ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp hNat
  rcases hNat.2.2.2.1 with
    ⟨F₁, γ₁, ρ₁, r₁, K₁, T₁, P_LT₁, F₂, γ₂, ρ₂, r₂, K₂, T₂, P_LT₂,
     U₁', f_ray, B, r_Q, S_Φ, S_Q₂,
     hHit₁, hRad₁, hTr₁, hODE₁, hCoc₁,
     hHit₂, hRad₂, hTr₂, hODE₂, hCoc₂,
     hrQ_pos, hrQ_le, hbase0_lt, hSQ₂_0, hSQ₂_diff, hSQ₂_rel,
     hSΦ_0, hSΦ_L, hSΦ_diff, hSΦ_rel,
     hU₁'_prop, hU₁'_cov, hPointwise, hOvComm, hMov, hB_inf⟩
  refine ⟨F₁, γ₁, ρ₁, r₁, K₁, T₁, P_LT₁, F₂, γ₂, ρ₂, r₂, K₂, T₂, P_LT₂, U₁', f_ray, B, r_Q, S_Φ, S_Q₂,
    hHit₁, hRad₁, hTr₁, hODE₁, hCoc₁,
    hHit₂, hRad₂, hTr₂, hODE₂, hCoc₂,
    hrQ_pos, hrQ_le, hbase0_lt, hSQ₂_0, hSQ₂_diff, hSQ₂_rel,
    hSΦ_0, hSΦ_L, hSΦ_diff, hSΦ_rel,
    hU₁'_prop, hU₁'_cov, hOvComm, hMov,
    fun i w hw => j6d_off_origin_flag_pencil_at hj6a hj2 hj4 hi3 hHit₂ hRad₂ hODE₂ hSΦ_rel
      ((hU₁'_prop i).2.1 hw) ((hU₁'_prop i).2.2.2 hw) (hMov.2.1 i w hw) (hB_inf i w hw)
      (hPointwise i w hw)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
