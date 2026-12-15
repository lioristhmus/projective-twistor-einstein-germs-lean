module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5d_coupled_lorentz_op_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_compose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_local_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue_speed
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearInitialData
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Proof of Theorem J.2 and Proposition J.3 (`S_j_2_raywise_local_twistor_descent_and_naturality_v1_v1`)

Proves `T_j_2_raywise_local_twistor_descent_and_naturality_v1` (manuscript L5117–5173) using
`AnalyticLinearInitialData.exists_fundamental_operator`, Jacobi's determinant derivative formula,
spinor flag calculations, complete-sky null-direction spanning, and closed cards
`T_i_3_spin_local_twistor_algebra_and_lorentz_v1`,
`T_i_3_projective_infinity_tractor_equivalence_v1`,
`T_5_4_normal_tractor_prolongation_v1`,
`T_5_7_d78_projective_jet_and_root_v1`,
`T_h_4c2c_rooted_comparison_assembly_and_id_v1`, and
`T_g_5d_coupled_lorentz_op_lift_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators Matrix

/-! ### Section 1: Convex Constancy, Jacobi Determinant Formula, and `4 × 4` Matrix ODE Helpers -/

private theorem j2_const_on_convex {D : Set ℂ} {f : ℂ → ℂ} (hconv : Convex ℝ D)
    (hd : ∀ z ∈ D, HasDerivAt f 0 z) {s0 t : ℂ} (hs0 : s0 ∈ D) (ht : t ∈ D) :
    f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) • s0) ((-1 : ℝ) • s0) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)).smul_const s0
    have h2 : HasDerivAt (fun x : ℝ => x • t) ((1 : ℝ) • t) u :=
      (hasDerivAt_id u).smul_const t
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := by
    intro u hu
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hfd := (hcomp u hu).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      rw [hfd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) u hu)]
      ext
      simp)
    (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = t := by simp [γ]
  have h0 : γ 0 = s0 := by simp [γ]
  simpa only [Function.comp_apply, h1, h0] using hconst

private theorem j2_hasDerivAt_det_ode
    (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ)
    (hG : ∀ i j : Fin 4, HasDerivAt (fun u => G u i j) (-(Γ t * G t) i j) t) :
    HasDerivAt (fun u => (G u).det) (-(Γ t).trace * (G t).det) t := by
  have hdet_eq : (fun u => (G u).det) =
      fun u => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ r : Fin 4, G u r (σ r) := by
    funext u
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.transpose_apply]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      HasDerivAt (fun u => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin 4, G u r (σ r))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ r : Fin 4, (∏ j ∈ Finset.univ.erase r, G t j (σ j)) * (-(Γ t * G t) r (σ r))) t := by
    intro σ
    have hprod := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun r u => G u r (σ r)) (f' := fun r => -(Γ t * G t) r (σ r)) (x := t)
      (fun r _ => hG r (σ r))
    exact hprod.const_mul _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ
  refine hsum.congr_deriv ?_
  have hswap :
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ r : Fin 4, (∏ j ∈ Finset.univ.erase r, G t j (σ j)) * (-(Γ t * G t) r (σ r))) =
      ∑ r : Fin 4, ((G t).updateRow r (-(Γ t * G t) r)).det := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    have htr_prod : (∏ i : Fin 4, ((G t).updateRow r (-(Γ t * G t) r)).transpose (σ i) i) =
        ∏ i : Fin 4, ((G t).updateRow r (-(Γ t * G t) r)) i (σ i) := by
      refine Finset.prod_congr rfl fun i _ => rfl
    rw [htr_prod, ← Finset.prod_erase_mul Finset.univ
      (fun j => ((G t).updateRow r (-(Γ t * G t) r)) j (σ j)) (Finset.mem_univ r)]
    simp only [Matrix.updateRow_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
  rw [hswap]
  have hrow : ∀ r : Fin 4,
      ((G t).updateRow r (-(Γ t * G t) r)).det = -(Γ t r r * (G t).det) := by
    intro r
    have hvec : (-(Γ t * G t) r) = ∑ m : Fin 4, (-(Γ t r m)) • (G t m) := by
      funext c
      simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib]
    rw [hvec, Matrix.det_updateRow_sum]
    simp only [smul_eq_mul]
    ring
  simp_rw [hrow, Finset.sum_neg_distrib, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  ring

private theorem j2_det_eq_one_of_ode_trace_zero
    {D : Set ℂ} {Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hconv : Convex ℝ D) (hode : J2IsRayMatrixODEOn D Γ G)
    (htr : ∀ t ∈ D, (Γ t).trace = 0) :
    ∀ t ∈ D, (G t).det = 1 := by
  intro t ht
  have hd : ∀ z ∈ D, HasDerivAt (fun u => (G u).det) 0 z := by
    intro z hz
    have h := j2_hasDerivAt_det_ode Γ G z (hode.2.2 z hz)
    rw [htr z hz, neg_zero, zero_mul] at h
    exact h
  have hc := j2_const_on_convex hconv hd hode.1 ht
  rw [hc, hode.2.1, Matrix.det_one]

private theorem j2_differentiableAt_det
    (M M' : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t : ℂ)
    (hM : ∀ i j : Fin 4, HasDerivAt (fun u => M u i j) (M' t i j) t) :
    DifferentiableAt ℂ (fun u => (M u).det) t := by
  have hdet_eq : (fun u => (M u).det) =
      fun u => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin 4, M u (σ i) i := by
    funext u
    rw [Matrix.det_apply']
  rw [hdet_eq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (DifferentiableAt.fun_finsetProd fun i _ => (hM (σ i) i).differentiableAt).const_mul _

private theorem j2_hasDerivAt_inv_ode
    {D : Set ℂ} {Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hopen : IsOpen D)
    (hdet : ∀ t ∈ D, (G t).det = 1)
    (hG : ∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun u => G u i j) (-(Γ t * G t) i j) t) :
    ∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun u => (G u)⁻¹ i j) (((G t)⁻¹ * Γ t) i j) t := by
  intro t ht
  have hinv_eq_adj : ∀ u ∈ D, (G u)⁻¹ = (G u).adjugate := fun u hu =>
    Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, hdet u hu, one_smul])
  have hdiff_inv : ∀ i j : Fin 4, DifferentiableAt ℂ (fun u => (G u)⁻¹ i j) t := by
    intro i j
    have hev : (fun u => (G u)⁻¹ i j) =ᶠ[𝓝 t] fun u => (G u).adjugate i j :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu =>
        congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (hinv_eq_adj u hu)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    simp_rw [Matrix.adjugate_apply]
    apply j2_differentiableAt_det (fun u => (G u).updateRow j (Pi.single i 1))
      (fun u => (-(Γ u * G u)).updateRow j 0) t
    intro a b
    by_cases ha : a = j
    · subst ha
      simpa [Matrix.updateRow_self] using hasDerivAt_const t ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) b)
    · simpa [Matrix.updateRow_ne ha] using hG t ht a b
  let Dinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => deriv (fun u => (G u)⁻¹ i j) t
  have hDinv_deriv : ∀ i j : Fin 4, HasDerivAt (fun u => (G u)⁻¹ i j) (Dinv i j) t := fun i j =>
    (hdiff_inv i j).hasDerivAt
  have hprod_zero : Dinv * G t + (G t)⁻¹ * (-(Γ t * G t)) = 0 := by
    ext i j
    have hmul_ev : (fun u => ((G u)⁻¹ * G u) i j) =ᶠ[𝓝 t]
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu => by
        dsimp only
        rw [Matrix.nonsing_inv_mul (G u) (isUnit_iff_ne_zero.2 (by rw [hdet u hu]; exact one_ne_zero))]
    have hd1 : HasDerivAt (fun u => ((G u)⁻¹ * G u) i j) 0 t :=
      (hasDerivAt_const t _).congr_of_eventuallyEq hmul_ev
    have hd2 : HasDerivAt (fun u => ∑ k : Fin 4, (G u)⁻¹ i k * G u k j)
        (∑ k : Fin 4, (Dinv i k * G t k j + (G t)⁻¹ i k * (-(Γ t * G t) k j))) t :=
      HasDerivAt.fun_sum fun k _ => (hDinv_deriv i k).mul (hG t ht k j)
    have heq := hd2.unique hd1
    simpa [Matrix.mul_apply, Finset.sum_add_distrib] using heq
  have hDinv_eq : Dinv = (G t)⁻¹ * Γ t := by
    have hGinv : G t * (G t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (G t) (isUnit_iff_ne_zero.2 (by rw [hdet t ht]; exact one_ne_zero))
    have hmul : (Dinv * G t + (G t)⁻¹ * (-(Γ t * G t))) * (G t)⁻¹ = 0 := by
      rw [hprod_zero, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hGinv, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, hGinv, Matrix.mul_one] at hmul
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hmul)
  intro i j
  rw [← hDinv_eq]
  exact hDinv_deriv i j

private theorem j2_mat_mul_hasDerivAt
    {A B A' B' : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {t : ℂ}
    (hA : ∀ i j, HasDerivAt (fun u => A u i j) (A' t i j) t)
    (hB : ∀ i j, HasDerivAt (fun u => B u i j) (B' t i j) t)
    (i j : Fin 4) :
    HasDerivAt (fun u => (A u * B u) i j) ((A' t * B t + A t * B' t) i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA i k).mul (hB k j)
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using h

private theorem j2_ode_unique_on_convex
    {D : Set ℂ} {Γ G H : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {s0 : ℂ}
    (hopen : IsOpen D) (hconv : Convex ℝ D)
    (hG : J2IsRayMatrixODEOn D Γ G)
    (htr : ∀ t ∈ D, (Γ t).trace = 0)
    (hH : J2IsRayMatrixODEFrom D s0 Γ H) :
    ∀ t ∈ D, H t = G t * (G s0)⁻¹ := by
  have hdet := j2_det_eq_one_of_ode_trace_zero hconv hG htr
  have hinv_d := j2_hasDerivAt_inv_ode hopen hdet hG.2.2
  intro t ht
  have hprod_eq : (G t)⁻¹ * H t = (G s0)⁻¹ := by
    ext i j
    have hd : ∀ z ∈ D, HasDerivAt (fun u => ((G u)⁻¹ * H u) i j) 0 z := by
      intro z hz
      have h := j2_mat_mul_hasDerivAt (A := fun u => (G u)⁻¹) (B := H)
        (A' := fun u => (G u)⁻¹ * Γ u) (B' := fun u => -(Γ u * H u))
        (hinv_d z hz) (hH.2.2 z hz) i j
      refine h.congr_deriv ?_
      have hz0 : ((G z)⁻¹ * Γ z) * H z + (G z)⁻¹ * (-(Γ z * H z)) = 0 := by
        rw [Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
      rw [hz0, Matrix.zero_apply]
    have hc := j2_const_on_convex hconv hd hH.1 ht
    rw [hc, hH.2.1, Matrix.mul_one]
  have hGmul : G t * (G t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (G t) (isUnit_iff_ne_zero.2 (by rw [hdet t ht]; exact one_ne_zero))
  calc H t = (G t * (G t)⁻¹) * H t := by rw [hGmul, Matrix.one_mul]
    _ = G t * ((G t)⁻¹ * H t) := by rw [Matrix.mul_assoc]
    _ = G t * (G s0)⁻¹ := by rw [hprod_eq]

private theorem j2_hasDerivAt_conj_ode
    (L : Matrix (Fin 4) (Fin 4) ℂ) (hLinv : L⁻¹ * L = 1)
    {D : Set ℂ} {Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hode : J2IsRayMatrixODEOn D Γ G) :
    J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix L (Γ t))
      (fun t => j3ConjugateLTMatrix L (G t)) := by
  have hLdet : IsUnit L.det := by
    have hd := congrArg Matrix.det hLinv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hLmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  refine ⟨hode.1, ?_, ?_⟩
  · simp [j3ConjugateLTMatrix, hode.2.1, hLmul]
  · intro t ht i j
    have h1 : ∀ a b, HasDerivAt (fun u => (L * G u) a b) ((-(L * (Γ t * G t))) a b) t := by
      intro a b
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hode.2.2 t ht k b).const_mul (L a k)
      refine hs.congr_deriv ?_
      simp [Matrix.mul_apply, Matrix.neg_apply, Finset.mul_sum, Finset.sum_neg_distrib]
    have h2 : HasDerivAt (fun u => ((L * G u) * L⁻¹) i j)
        ((-((L * Γ t * L⁻¹) * (L * G t * L⁻¹))) i j) t := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (h1 i k).mul_const (L⁻¹ k j)
      refine hs.congr_deriv ?_
      have hmat : -(L * (Γ t * G t)) * L⁻¹ = -((L * Γ t * L⁻¹) * (L * G t * L⁻¹)) := by
        calc -(L * (Γ t * G t)) * L⁻¹
            = -(L * Γ t * G t * L⁻¹) := by rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc]
          _ = -(L * Γ t * ((L⁻¹ * L) * G t) * L⁻¹) := by rw [hLinv, Matrix.one_mul]
          _ = -((L * Γ t * L⁻¹) * (L * G t * L⁻¹)) := by simp only [Matrix.mul_assoc]
      have hent := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hmat
      simpa [Matrix.mul_apply] using hent
    simpa [j3ConjugateLTMatrix] using h2

/-! ### Section 2: Spinor Flag, Sky Bundle, and Full-Spin Equivariance Helpers -/

private theorem j2_trace_i3FullLTConn (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : SpinConnectionAlgebra.TraceFree U) (hV : SpinConnectionAlgebra.TraceFree V) :
    (i3FullLTConn c U V θ).trace = 0 := by
  have hU0 : U 0 0 + U 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hU
  have hV0 : V 0 0 + V 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hV
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, i3FullLTConn, i3DiagSpinConn,
    i3SpinConnBlock, i3SpinConnBlockOver, i3Block4, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.zero_apply]
  linear_combination hU0 - hV0

private theorem j2_spinConn_mulVec_flagVec (c : ℂ) (κ π : Fin 2 → ℂ) :
    (i3SpinConnBlock c (j2NullSolder κ π)).mulVec (j2FlagVec π) = 0 := by
  funext i
  fin_cases i <;>
    simp [i3SpinConnBlock, i3SpinConnBlockOver, i3Block4, j2NullSolder, j2FlagVec, i3TwistorCol,
      j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

private theorem j2_flagCovec_vecMul_spinConn (c : ℂ) (κ π : Fin 2 → ℂ) :
    Matrix.vecMul (j2FlagCovec κ) (i3SpinConnBlock c (j2NullSolder κ π)) = 0 := by
  funext i
  fin_cases i <;>
    simp [i3SpinConnBlock, i3SpinConnBlockOver, i3Block4, j2NullSolder, j2FlagCovec, i3TwistorCol,
      j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

private theorem j2_dotProduct_flagCovec_flagVec (κ π : Fin 2 → ℂ) :
    dotProduct (j2FlagCovec κ) (j2FlagVec π) = 0 := by
  simp [j2FlagCovec, j2FlagVec, i3TwistorCol, dotProduct, Fin.sum_univ_four]

private theorem j2_flagLinePairing_eq_rayKodModel (κ π : Fin 2 → ℂ) (v : MPt) :
    j2FlagLinePairing (j2FlagVec π) (j2FlagCovec κ) v = rayKodModel κ π v := by
  have hc0 : Fin.castAdd 2 (0 : Fin 2) = (0 : Fin 4) := rfl
  have hc1 : Fin.castAdd 2 (1 : Fin 2) = (1 : Fin 4) := rfl
  simp [j2FlagLinePairing, rayKodModel, Fintype.sum_prod_type, Fin.sum_univ_two,
    hc0, hc1, j2FlagVec, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
    FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mulVec, dotProduct]

private theorem j2_rayKodModel_eq_metricPair (κ π : Fin 2 → ℂ) (v : MPt) :
    rayKodModel κ π v = metricPair FixedTangent.metric (fun p => κ p.1 * π p.2) v := by
  simp only [rayKodModel, metricPair, Matrix.mulVec, dotProduct, FixedTangent.metric,
    FixedTangent.epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

private theorem j2_lowerSpinor_ne_zero {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    j2LowerSpinor u ≠ 0 := by
  intro h
  apply hu
  funext a
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  fin_cases a
  · exact h1
  · exact h0

private theorem j2_flagVec_ne_zero {π : Fin 2 → ℂ} (hπ : π ≠ 0) : j2FlagVec π ≠ 0 := by
  intro h
  apply j2_lowerSpinor_ne_zero hπ
  funext a
  fin_cases a
  · simpa [j2FlagVec, i3TwistorCol] using congrFun h 2
  · simpa [j2FlagVec, i3TwistorCol] using congrFun h 3

private theorem j2_flagCovec_ne_zero {κ : Fin 2 → ℂ} (hκ : κ ≠ 0) : j2FlagCovec κ ≠ 0 := by
  intro h
  apply j2_lowerSpinor_ne_zero hκ
  funext a
  fin_cases a
  · simpa [j2FlagCovec, i3TwistorCol] using congrFun h 0
  · simpa [j2FlagCovec, i3TwistorCol] using congrFun h 1

private theorem j2_flagVec_smul (a : ℂ) (π : Fin 2 → ℂ) :
    j2FlagVec (a • π) = a • j2FlagVec π := by
  funext i
  fin_cases i <;>
    simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem j2_flagCovec_smul (a : ℂ) (κ : Fin 2 → ℂ) :
    j2FlagCovec (a • κ) = a • j2FlagCovec κ := by
  funext i
  fin_cases i <;>
    simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

private theorem j2_mem_flagHyperplane_iff (κ : Fin 2 → ℂ) (v : Fin 4 → ℂ) :
    v ∈ j2FlagHyperplane κ ↔ dotProduct (j2FlagCovec κ) v = 0 := by
  simp only [j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro h; simpa [j2CovecMat, Matrix.mulVec] using congrFun h ()
  · intro h; funext u; cases u; simpa [j2CovecMat, Matrix.mulVec] using h

private theorem j2_flagLine_le_flagHyperplane (κ π : Fin 2 → ℂ) :
    j2FlagLine π ≤ j2FlagHyperplane κ := by
  rw [j2FlagLine, Submodule.span_singleton_le_iff_mem, j2_mem_flagHyperplane_iff]
  exact j2_dotProduct_flagCovec_flagVec κ π

private theorem j2_finrank_flagHyperplane {κ : Fin 2 → ℂ} (hκ : κ ≠ 0) :
    Module.finrank ℂ (j2FlagHyperplane κ) = 3 := by
  let f : (Fin 4 → ℂ) →ₗ[ℂ] (Unit → ℂ) := Matrix.toLin' (j2CovecMat (j2FlagCovec κ))
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hex : ∃ i : Fin 4, j2FlagCovec κ i ≠ 0 := by
      by_contra h
      push Not at h
      exact j2_flagCovec_ne_zero hκ (funext h)
    rcases hex with ⟨i, hi⟩
    refine ⟨(y () * (j2FlagCovec κ i)⁻¹) • Pi.single i (1 : ℂ), ?_⟩
    funext u; cases u
    simp only [f, Matrix.toLin'_apply, j2CovecMat, Matrix.mulVec, Matrix.of_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]; field_simp [hi]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top] at hrn
  have h1 : Module.finrank ℂ (Unit → ℂ) = 1 := by simp
  have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  rw [h1, h4] at hrn
  change 1 + Module.finrank ℂ (j2FlagHyperplane κ) = 4 at hrn
  omega

private theorem j2_fullSpin_inv_eq (g : FullSpinGroup.Spin)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    (i3FullSpinMatrix g)⁻¹ = i3FullSpinMatrix g⁻¹ :=
  Matrix.inv_eq_right_inv (hi3a.2.2.2.1.2.2.1 g).1

private theorem j2_sl2_inv_eq_adj (A : FullSpinGroup.Factor) :
    ((A⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) = i3Adjugate2 A.val := by
  have hdet := FullSpinGroup.determinant_one A
  have hmul : ((A⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * A.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hr : A.val * i3Adjugate2 A.val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  calc ((A⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ)
      = ((A⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * (A.val * i3Adjugate2 A.val) := by
          rw [hr, Matrix.mul_one]
    _ = (((A⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) * A.val) * i3Adjugate2 A.val := by
          rw [Matrix.mul_assoc]
    _ = i3Adjugate2 A.val := by rw [hmul, Matrix.one_mul]

private theorem j2_fullSpin_mulVec_flagVec (g : FullSpinGroup.Spin) (π : Fin 2 → ℂ) :
    (i3FullSpinMatrix g).mulVec (j2FlagVec π) =
      j2FlagVec (FullSpinGroup.spinorAction g.2 π) := by
  funext i
  unfold i3FullSpinMatrix
  rw [j2_sl2_inv_eq_adj g.2]
  fin_cases i
  · simp [i3Block4, i3Adjugate2, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
      FullSpinGroup.spinorAction_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · simp [i3Block4, i3Adjugate2, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
      FullSpinGroup.spinorAction_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · simp [i3Block4, i3Adjugate2, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
      FullSpinGroup.spinorAction_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    ring
  · simp [i3Block4, i3Adjugate2, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
      FullSpinGroup.spinorAction_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem j2_flagCovec_vecMul_fullSpin_inv (g : FullSpinGroup.Spin) (κ : Fin 2 → ℂ)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    Matrix.vecMul (j2FlagCovec κ) (i3FullSpinMatrix g)⁻¹ =
      j2FlagCovec (FullSpinGroup.spinorAction g.1 κ) := by
  rw [j2_fullSpin_inv_eq g hi3a]
  funext i
  unfold i3FullSpinMatrix
  change Matrix.vecMul (j2FlagCovec κ)
    (i3Block4 ((g.1⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      (((g.2⁻¹)⁻¹ : FullSpinGroup.Factor) : Matrix (Fin 2) (Fin 2) ℂ).transpose) i = _
  rw [j2_sl2_inv_eq_adj g.1]
  fin_cases i <;>
    simp [i3Block4, i3Adjugate2, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
      FullSpinGroup.spinorAction_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two]
  · ring
  · ring

/-! ### Section 3: Normal Prolongation Analyticity, Congruence, and Lowered Hessian Helpers -/

private theorem j2_mul_inv_entry {g : Matrix Index Index ℂ} (hdet : g.det ≠ 0) (a b : Index) :
    (∑ m : Index, g a m * g⁻¹ m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := congrArg (fun M : Matrix Index Index ℂ => M a b)
    (Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hdet))
  simpa only [Matrix.mul_apply] using h

private theorem j2_normalGradient_eq (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hσ : DifferentiableAt ℂ σ x) (m : Index) :
    normalGradient g σ x m = ∑ b : Index, (g x)⁻¹ m b * coordPartial b σ x := by
  simp only [normalGradient, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coordPartial_eq_fderiv σ x hσ b]

private theorem j2_analyticAt_normalGradient (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) (m : Index) :
    AnalyticAt ℂ (fun y => normalGradient g σ y m) x := by
  have hev : (fun y => normalGradient g σ y m) =ᶠ[𝓝 x]
      fun y => ∑ b : Index, (g y)⁻¹ m b * coordPartial b σ y :=
    hσ.eventually_analyticAt.mono fun y hy => j2_normalGradient_eq g σ y hy.differentiableAt m
  exact (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul
      (analytic_coordPartial_at σ x hσ b)).congr hev.symm

private theorem j2_analyticAt_normalProlongationI (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalProlongationI g σ) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hconn := fun p q m => analyticAt_connection g x hg hdet p q m
  have hrc : ∀ a p q m,
      AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y a p q m) x := fun a p q m =>
    ((analytic_coordPartial_at _ x (hconn p q m) a).fun_sub
      (analytic_coordPartial_at _ x (hconn a q m) p)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn a n m).fun_mul (hconn p q n)).fun_sub ((hconn p n m).fun_mul (hconn a q n)))
  have hcurv : ∀ a p q d,
      AnalyticAt ℂ (fun y => curvature g (ordinaryMetricInverse g) y a p q d) x := fun a p q d =>
    Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul (hrc a p q m)
  have hric : ∀ p q,
      AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y p q) x := fun p q =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => (hinv a d).fun_mul (hcurv a p q d)
  have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
  have hsch : ∀ b c, AnalyticAt ℂ (fun y => normalSchouten g y b c) x := fun b c =>
    ((hric b c).fun_sub ((hscal.div_const).fun_mul (hg b c))).div_const
  have hschTr : AnalyticAt ℂ (normalSchoutenTrace g) x := by
    unfold normalSchoutenTrace normalSchoutenSharp
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
    change AnalyticAt ℂ (fun y => ∑ k : Index, (g y)⁻¹ i k * normalSchouten g y k i) x
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hinv i k).fun_mul (hsch k i)
  have hμ := fun m => j2_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_vec : AnalyticAt ℂ (normalGradient g σ) x := AnalyticAt.pi hμ
  have hlap : AnalyticAt ℂ (normalLaplacian g σ) x := by
    have hev : normalLaplacian g σ =ᶠ[𝓝 x]
        fun y => ∑ i : Index, (coordPartial i (fun z => normalGradient g σ z i) y +
          ∑ b : Index, connection g (ordinaryMetricInverse g) y i b i * normalGradient g σ y b) := by
      filter_upwards [hμ_vec.eventually_analyticAt] with y hy
      unfold normalLaplacian normalCovariantDerivative christoffelAction
      refine Finset.sum_congr rfl fun i _ => ?_
      change fderiv ℂ (normalGradient g σ) y (Pi.single i 1) i + _ = _
      rw [← coordPartial_component (normalGradient g σ) y hy.differentiableAt i i]
      congr 1
      refine Eq.trans (Finset.sum_eq_single i ?_ ?_) ?_
      · intro a _ hai; exact Finset.sum_eq_zero fun b _ => by simp [Pi.single_eq_of_ne hai]
      · intro hm; exact absurd (Finset.mem_univ i) hm
      · refine Finset.sum_congr rfl fun b _ => by simp
    exact (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      (analytic_coordPartial_at _ x (hμ i) i).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (hconn i b i).fun_mul (hμ b))).congr hev.symm
  have hρ : AnalyticAt ℂ (normalProlongationRho g σ) x :=
    ((hlap.fun_add (hschTr.fun_mul hσ)).fun_neg).div_const
  apply AnalyticAt.pi
  intro l
  fin_cases l
  · simpa [normalProlongationI, trVec] using hσ
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (0, 0)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (0, 1)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (1, 0)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (1, 1)
  · simpa [normalProlongationI, trVec] using hρ

private theorem j2_metric_compat (g : MetricField) (x : Point) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Index) :
    metricFirst g x a b c =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) := by
  have hsx : ∀ i j, g x i j = g x j i := hsym.self_of_nhds
  have hgi : g x * ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet)
  have h1 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) =
      lowerConnection (metricFirst g x) a b c := by
    rw [← CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hgi a b c]
    refine Finset.sum_congr rfl fun m _ => by rw [hsx c m]; ring
  have h2 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) =
      lowerConnection (metricFirst g x) a c b := by
    rw [← CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hgi a c b]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hmf : ∀ i p q, metricFirst g x i p q = metricFirst g x i q p := fun i p q =>
    coordPartial_congr (hsym.mono fun _ hy => hy p q) i
  rw [h1, h2]
  unfold lowerConnection
  rw [hmf a c b]
  ring

private theorem j2_lower_grad_covDeriv (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    (∑ m : Index, g x b m * normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m) =
      normalHessian g σ x a b := by
  have hμA := fun m => j2_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
  have hpair_ev : ∀ c : Index, (fun y => ∑ m : Index, g y c m * normalGradient g σ y m) =ᶠ[𝓝 x]
      coordPartial c σ := by
    intro c
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hdet_ev, hσ.eventually_analyticAt] with y hyd hyσ
    simp_rw [j2_normalGradient_eq g σ y hyσ.differentiableAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ d : Index, ∑ m : Index, g y c m * ((g y)⁻¹ m d * coordPartial d σ y)
        = ∑ d : Index, (∑ m : Index, g y c m * (g y)⁻¹ m d) * coordPartial d σ y :=
          Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = coordPartial c σ y := by
          simp_rw [j2_mul_inv_entry hyd, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp
  have hpd_pair : coordPartial a (coordPartial b σ) x =
      (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) +
      (∑ m : Index, g x b m * coordPartial a (fun y => normalGradient g σ y m) x) := by
    rw [← coordPartial_congr (hpair_ev b) a,
      coordPartial_finset_sum Finset.univ _ x
        (fun m _ => (hg b m).differentiableAt.fun_mul (hμA m).differentiableAt) a,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ =>
      coordPartial_mul (fun y => g y b m) (fun y => normalGradient g σ y m) x
        (hg b m).differentiableAt (hμA m).differentiableAt a
  have hcov : ∀ m : Index,
      normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m =
      coordPartial a (fun y => normalGradient g σ y m) x +
      ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n := by
    intro m
    change fderiv ℂ (normalGradient g σ) x (Pi.single a 1) m +
      christoffelAction g x (Pi.single a 1) (normalGradient g σ x) m = _
    rw [← coordPartial_component (normalGradient g σ) x hμ_diff a m]
    congr 1
    unfold christoffelAction
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simp_rw [hcov, mul_add, Finset.sum_add_distrib]
  have hsum_mc : (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) =
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * coordPartial p σ x) +
      (∑ m : Index, g x b m *
        ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n) := by
    have h1 : ∀ m, metricFirst g x a b m * normalGradient g σ x m =
        (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p *
          (g x p m * normalGradient g σ x m)) +
        (∑ p : Index, g x b p *
          (connection g (ordinaryMetricInverse g) x a m p * normalGradient g σ x m)) := by
      intro m
      rw [j2_metric_compat g x hdet hsym a b m, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (hpair_ev p).self_of_nhds
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  unfold normalHessian
  linear_combination -(hpd_pair + hsum_mc)

private theorem j2_normalHessian_symm (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    normalHessian g σ x a b = normalHessian g σ x b a := by
  unfold normalHessian
  rw [coordPartial_commute σ x hσ a b]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [connection_torsion_free g x hsym a b m]

private theorem j2_traceFree_of_parallel_prolongation (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x)
    (hpar : ∀ v : Point, normalTractorD g (normalProlongationI g σ) x v = 0) :
    ∀ a b : Index, normalTraceFreeHessianSchouten g σ x a b = 0 := by
  intro a b
  have hmid : normalCovariantDerivative g (normalGradient g σ) x (Pi.single b 1) +
      σ x • (normalSchoutenSharp g x).mulVec (Pi.single b 1) +
      normalProlongationRho g σ x • Pi.single b (1 : ℂ) = 0 := by
    have hm := congrArg trMu (hpar (Pi.single b 1))
    have htrMu_I : (fun y => trMu (normalProlongationI g σ y)) = normalGradient g σ := by
      funext y ⟨p, q⟩; fin_cases p <;> fin_cases q <;> rfl
    have htrMu_D : trMu (normalTractorD g (normalProlongationI g σ) x (Pi.single b 1)) =
        normalCovariantDerivative g (fun y => trMu (normalProlongationI g σ y)) x (Pi.single b 1) +
          normalProlongationI g σ x 0 • (normalSchoutenSharp g x).mulVec (Pi.single b 1) +
          normalProlongationI g σ x 5 • Pi.single b (1 : ℂ) := by
      funext ⟨p, q⟩; fin_cases p <;> fin_cases q <;> rfl
    rw [htrMu_D, htrMu_I] at hm
    have h0 : normalProlongationI g σ x 0 = σ x := rfl
    have h5 : normalProlongationI g σ x 5 = normalProlongationRho g σ x := by
      simp [normalProlongationI, trVec]
    have hz : trMu (0 : Fin 6 → ℂ) = 0 := by funext p; rfl
    rw [h0, h5, hz] at hm
    exact hm
  have hlow0 : (∑ m : Index, g x a m *
      (normalCovariantDerivative g (normalGradient g σ) x (Pi.single b 1) m +
        σ x * ((normalSchoutenSharp g x).mulVec (Pi.single b 1)) m +
        normalProlongationRho g σ x * (Pi.single b (1 : ℂ) : Point) m)) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm := congrFun hmid m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
    rw [hm, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hlow0
  have ht1 : (∑ m : Index, g x a m *
      normalCovariantDerivative g (normalGradient g σ) x (Pi.single b 1) m) =
      normalHessian g σ x a b := by
    rw [j2_lower_grad_covDeriv g σ x hg hdet hsym hσ b a,
      j2_normalHessian_symm g σ x hsym hσ b a]
  have ht2 : (∑ m : Index, g x a m *
      (σ x * ((normalSchoutenSharp g x).mulVec (Pi.single b 1)) m)) =
      normalSchouten g x a b * σ x := by
    have hmv : ∀ m, ((normalSchoutenSharp g x).mulVec (Pi.single b 1)) m =
        ∑ c : Index, (g x)⁻¹ m c * normalSchouten g x c b := by
      intro m
      simp only [Matrix.mulVec, dotProduct, normalSchoutenSharp, Matrix.mul_apply]
      rw [Finset.sum_eq_single b]
      · simp
      · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    simp_rw [hmv, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ c : Index, ∑ m : Index,
          g x a m * (σ x * ((g x)⁻¹ m c * normalSchouten g x c b))
        = ∑ c : Index, (∑ m : Index, g x a m * (g x)⁻¹ m c) *
            (normalSchouten g x c b * σ x) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = normalSchouten g x a b * σ x := by
          simp_rw [j2_mul_inv_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp
  have ht3 : (∑ m : Index, g x a m * (normalProlongationRho g σ x * (Pi.single b (1 : ℂ) : Point) m)) =
      normalProlongationRho g σ x * g x a b := by
    rw [Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro m _ hmb; simp [Pi.single_eq_of_ne hmb]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  rw [ht1, ht2, ht3] at hlow0
  unfold normalTraceFreeHessianSchouten
  unfold normalProlongationRho at hlow0
  linear_combination hlow0

private theorem j2_connection_congr {g1 g2 : MetricField} {x : Point} (he : g1 =ᶠ[𝓝 x] g2)
    (a b m : Index) :
    connection g1 (ordinaryMetricInverse g1) x a b m =
      connection g2 (ordinaryMetricInverse g2) x a b m := by
  have hx : g1 x = g2 x := he.self_of_nhds
  have hmf : ∀ p q r, metricFirst g1 x p q r = metricFirst g2 x p q r := fun p q r =>
    coordPartial_congr (he.mono fun _ hz => congrArg (fun M => M q r) hz) p
  simp only [connection, ordinaryMetricInverse, lowerConnection, hx, hmf]

private theorem j2_ricci_congr {g1 g2 : MetricField} {x : Point} (he : g1 =ᶠ[𝓝 x] g2) (b c : Index) :
    WaveMetricGeometry.ricci g1 (ordinaryMetricInverse g1) x b c =
      WaveMetricGeometry.ricci g2 (ordinaryMetricInverse g2) x b c := by
  have hx : g1 x = g2 x := he.self_of_nhds
  have hconn_ev : ∀ a p m,
      (fun y => connection g1 (ordinaryMetricInverse g1) y a p m) =ᶠ[𝓝 x]
        fun y => connection g2 (ordinaryMetricInverse g2) y a p m := fun a p m =>
    (eventually_eventually_nhds.2 he).mono fun _ hy => j2_connection_congr hy a p m
  have hrc : ∀ a p q m,
      raisedCurvature g1 (ordinaryMetricInverse g1) x a p q m =
        raisedCurvature g2 (ordinaryMetricInverse g2) x a p q m := by
    intro a p q m
    unfold raisedCurvature
    rw [coordPartial_congr (hconn_ev p q m) a, coordPartial_congr (hconn_ev a q m) p]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [j2_connection_congr he a n m, j2_connection_congr he p q n,
      j2_connection_congr he p n m, j2_connection_congr he a q n]
  unfold WaveMetricGeometry.ricci curvature
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  change (g1 x)⁻¹ a d * (∑ m : Index, g1 x d m * raisedCurvature g1 (ordinaryMetricInverse g1) x a b c m) =
    (g2 x)⁻¹ a d * (∑ m : Index, g2 x d m * raisedCurvature g2 (ordinaryMetricInverse g2) x a b c m)
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun m _ => by rw [hrc a b c m]

private theorem j2_normalSchouten_congr {g1 g2 : MetricField} {x : Point} (he : g1 =ᶠ[𝓝 x] g2) :
    normalSchouten g1 x = normalSchouten g2 x := by
  ext b c
  have hx : g1 x = g2 x := he.self_of_nhds
  have hscal : WaveMetricGeometry.scalarCurvature g1 (ordinaryMetricInverse g1) x =
      WaveMetricGeometry.scalarCurvature g2 (ordinaryMetricInverse g2) x := by
    unfold WaveMetricGeometry.scalarCurvature
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change (g1 x)⁻¹ p q * WaveMetricGeometry.ricci g1 (ordinaryMetricInverse g1) x p q =
      (g2 x)⁻¹ p q * WaveMetricGeometry.ricci g2 (ordinaryMetricInverse g2) x p q
    rw [hx, j2_ricci_congr he p q]
  unfold normalSchouten WaveMetricGeometry.schouten
  simp only [Matrix.of_apply, hx, j2_ricci_congr he b c, hscal]

private theorem j2_normalProlongationI_congr {g1 g2 : MetricField} {σ : Point → ℂ} {x : Point}
    (he : g1 =ᶠ[𝓝 x] g2) :
    normalProlongationI g1 σ x = normalProlongationI g2 σ x := by
  have hx : g1 x = g2 x := he.self_of_nhds
  have hgrad_ev : normalGradient g1 σ =ᶠ[𝓝 x] normalGradient g2 σ :=
    he.mono fun y hy => by unfold normalGradient; rw [hy]
  have hlap : normalLaplacian g1 σ x = normalLaplacian g2 σ x := by
    unfold normalLaplacian normalCovariantDerivative christoffelAction
    rw [hgrad_ev.fderiv_eq, hgrad_ev.self_of_nhds]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [j2_connection_congr he a b i]
  have hschTr : normalSchoutenTrace g1 x = normalSchoutenTrace g2 x := by
    unfold normalSchoutenTrace normalSchoutenSharp
    rw [hx, j2_normalSchouten_congr he]
  unfold normalProlongationI normalProlongationRho
  rw [hgrad_ev.self_of_nhds, hlap, hschTr]

private theorem j2_normalTractorD_congr {g1 g2 : MetricField} {I1 I2 : Point → Fin 6 → ℂ} {x : Point}
    (hg : g1 =ᶠ[𝓝 x] g2) (hI : I1 =ᶠ[𝓝 x] I2) (v : Point) :
    normalTractorD g1 I1 x v = normalTractorD g2 I2 x v := by
  have hx : g1 x = g2 x := hg.self_of_nhds
  have hIx : I1 x = I2 x := hI.self_of_nhds
  have hchr : christoffelAction g1 x v (trMu (I1 x)) = christoffelAction g2 x v (trMu (I2 x)) := by
    funext m
    unfold christoffelAction
    rw [hIx]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [j2_connection_congr hg a b m]
  unfold normalTractorD normalCovariantDerivative normalSchoutenSharp
  rw [Filter.EventuallyEq.fderiv_eq (hI.mono fun y hy => congrFun hy 0),
    Filter.EventuallyEq.fderiv_eq (hI.mono fun y hy => congrArg trMu hy),
    Filter.EventuallyEq.fderiv_eq (hI.mono fun y hy => congrFun hy 5),
    hx, hIx, j2_normalSchouten_congr hg, hchr]

private theorem j2_analyticAt_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {u0 : ℂ} (hf : AnalyticAt ℂ f u0) :
    ∀ n : ℕ, AnalyticAt ℂ (iteratedDeriv n f) u0
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by
      have ih := j2_analyticAt_iteratedDeriv hf n
      have heq : iteratedDeriv (n + 1) f = fun u => fderiv ℂ (iteratedDeriv n f) u 1 := by
        funext u; rw [iteratedDeriv_succ]; rfl
      rw [heq]
      exact ((ContinuousLinearMap.apply ℂ F (1 : ℂ)).analyticAt _).comp ih.fderiv

private theorem j2_analyticAt_opticalPotential_of_TSG {ι : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {i : ι} {zc : Fin 5 → ℂ} {ab1 ab2 : Bool}
    {gamma : ℂ → MPt} {z : ℂ → ℂ × ℂ} {e f : Fin 2 → (Fin 5 → ℂ)}
    {Dom : Set ℂ} {Sgr : ℂ → Fin 2 → Fin 2 → ℂ}
    (hTSG : IsTangentSkyGraph O φ α Q i zc ab1 ab2 gamma z e f Dom Sgr)
    {u0 : ℂ} (hu0 : u0 ∈ Dom) :
    AnalyticAt ℂ (opticalPotential Sgr) u0 := by
  have hS_an : AnalyticAt ℂ Sgr u0 := (hTSG.2.2.2.2.2.1.analyticOnNhd hTSG.2.2.1) u0 hu0
  have hmd_an : ∀ n : ℕ, ∀ a b : Fin 2, AnalyticAt ℂ (fun u => matDeriv n Sgr u a b) u0 := by
    intro n a b
    have hn : AnalyticAt ℂ (iteratedDeriv n Sgr) u0 := j2_analyticAt_iteratedDeriv hS_an n
    have ha := ((ContinuousLinearMap.proj a : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)).analyticAt _).comp hn
    exact ((ContinuousLinearMap.proj b : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha
  have hdet1 : (matDeriv 1 Sgr u0).det ≠ 0 := (hTSG.2.2.2.2.2.2 u0 hu0).2.2.2.1
  have hinv1 := fun a b => AnalyticMatrixInverse.analyticAt_inverse_component
    (matDeriv 1 Sgr) (hmd_an 1) hdet1 a b
  have hmul : ∀ A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a b, AnalyticAt ℂ (fun u => A u a b) u0) →
      (∀ a b, AnalyticAt ℂ (fun u => B u a b) u0) →
      ∀ a b, AnalyticAt ℂ (fun u => (A u * B u) a b) u0 := by
    intro A B hA hB a b
    simpa [Matrix.mul_apply] using
      Finset.analyticAt_fun_sum Finset.univ fun k _ => (hA a k).fun_mul (hB k b)
  have h13 := hmul _ _ hinv1 (hmd_an 3)
  have h12 := hmul _ _ hinv1 (hmd_an 2)
  have h12sq := hmul _ _ h12 h12
  have hsch : ∀ a b, AnalyticAt ℂ (fun u => matrixSchwarzian Sgr u a b) u0 := fun a b =>
    (analyticAt_const.fun_mul (h13 a b)).fun_sub (analyticAt_const.fun_mul (h12sq a b))
  unfold opticalPotential
  exact analyticAt_const.fun_mul
    (Finset.analyticAt_fun_sum Finset.univ fun a _ => hsch a a)

private theorem j2_diffAt_atlasCoord_Q {ι : Type} (C : CalibratedAffineTuple ι)
    (hAt : IsHoloAtlas 5 C.U C.O C.phi)
    {W_hol : Set MPt} (ab1 ab2 : Bool)
    (hQhol : IsAtlasHolOn C.O C.phi (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => C.Q y.1 ab1 ab2 y.2))
    {x : MPt} (hx : x ∈ W_hol) (z : ℂ × ℂ) (i : ι)
    (hin : AtlasInChart C.O (C.Q x ab1 ab2 z) i) :
    DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) := by
  obtain ⟨j, hIn_j_ev, hDiff_j⟩ := hQhol (x, z) ⟨hx, Set.mem_univ z⟩
  have hIn_j0 : AtlasInChart C.O (C.Q x ab1 ab2 z) j := hIn_j_ev.self_of_nhds
  have hj_to_i : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i := by
    have hmap : C.phi (C.Q x ab1 ab2 z).1 j (C.Q x ab1 ab2 z).2 ∈ C.O j (C.Q x ab1 ab2 z).1 :=
      hAt.2.2.2.2.1 _ _ hIn_j0
    have hback : C.phi j (C.Q x ab1 ab2 z).1 (C.phi (C.Q x ab1 ab2 z).1 j (C.Q x ab1 ab2 z).2) =
        (C.Q x ab1 ab2 z).2 := hAt.2.2.2.2.2.1 _ _ _ hIn_j0
    exact (hAt.2.2.2.2.2.2.1 j (C.Q x ab1 ab2 z).1 i _ hmap (by rwa [hback])).1
  have hmem_Oji_ev : ∀ᶠ y in 𝓝 (x, z), atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j ∈ C.O j i :=
    hDiff_j.continuousAt.preimage_mem_nhds ((hAt.2.1 j i).1.mem_nhds hj_to_i)
  have heq_ev : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) =ᶠ[𝓝 (x, z)]
      fun y => C.phi j i (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) := by
    filter_upwards [hIn_j_ev, hmem_Oji_ev] with y hyj hyOji
    exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 j i (C.Q y.1 ab1 ab2 y.2).2 hyj hyOji).2.symm
  have hφ_diff : DifferentiableAt ℂ (C.phi j i) (atlasCoord C.phi (C.Q x ab1 ab2 z) j) :=
    (hAt.2.2.2.1 j i).differentiableAt ((hAt.2.1 j i).1.mem_nhds hj_to_i)
  exact (hφ_diff.comp (x, z) hDiff_j).congr_of_eventuallyEq heq_ev

private theorem j2_sky_ker_dq_null {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι)
    (hSkyAt : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hQhol : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z))
    (hrec : ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
      ∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u)
    (hin : AtlasInChart C.O (C.Q x ab1 ab2 z) i)
    (v : MPt) (w : ℂ × ℂ)
    (hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0) :
    metricPair (g x) v v = 0 := by
  rw [hrec v w hker v]
  unfold affineVerticalPairing skyKod
  let F : MPt × (ℂ × ℂ) → Fin 5 → ℂ := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
  have h1 : fderiv ℂ (fun x' : MPt => F (x', z)) x v = fderiv ℂ F (x, z) (v, 0) := by
    have hpair : HasFDerivAt (fun x' : MPt => (x', z))
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] (ℂ × ℂ))) x :=
      (hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const z x)
    have hc := (hQhol.hasFDerivAt.comp x hpair).fderiv
    exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) hc
  have h2 : fderiv ℂ (fun z' : ℂ × ℂ => F (x, z')) z w = fderiv ℂ F (x, z) (0, w) := by
    have hpair : HasFDerivAt (fun z' : ℂ × ℂ => (x, z'))
        ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)
    have hc := (hQhol.hasFDerivAt.comp z hpair).fderiv
    exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => L w) hc
  have hsplit : fderiv ℂ F (x, z) (v, w) =
      fderiv ℂ (fun x' => F (x', z)) x v + fderiv ℂ (fun z' => F (x, z')) z w := by
    rw [h1, h2, ← map_add]
    congr 1
    ext <;> simp
  have hleg := hSkyAt.2.2.1 ab1 ab2 z i hin w
  have hα0 : C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i)
      (fderiv ℂ (fun x' => F (x', z)) x v) = 0 := by
    have h := congrArg (C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) hker
    change C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i) (fderiv ℂ F (x, z) (v, w)) = _ at h
    rw [hsplit, map_add, map_zero, hleg, add_zero] at h
    exact h
  change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) *
      C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i) (fderiv ℂ (fun x' => F (x', z)) x v) = 0
  rw [hα0, mul_zero]

private theorem j2_det_3x3_submatrix_mem_ideal {R : Type} [CommRing R] (c : R)
    (r s : Fin 3 → Fin 4) :
    ((i3InfinityCovOver R c).submatrix r s).det ∈ Ideal.span ({c} : Set R) := by
  let I : Ideal R := Ideal.span ({c} : Set R)
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q (((i3InfinityCovOver R c).submatrix r s).det) = 0
  rw [RingHom.map_det]
  have hc0 : q c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton c))
  by_cases hinj : Function.Injective r
  · have hhit : ∃ i : Fin 3, r i = 0 ∨ r i = 1 := by
      by_contra h
      push Not at h
      have h23 : ∀ i : Fin 3, r i = 2 ∨ r i = 3 := by
        intro i
        have hi := h i
        match hri : r i with
        | ⟨0, _⟩ => exact absurd hri hi.1
        | ⟨1, _⟩ => exact absurd hri hi.2
        | ⟨2, _⟩ => exact Or.inl rfl
        | ⟨3, _⟩ => exact Or.inr rfl
      rcases h23 0 with h0 | h0 <;> rcases h23 1 with h1 | h1 <;> rcases h23 2 with h2 | h2
      · exact absurd (hinj (h0.trans h1.symm)) (by decide)
      · exact absurd (hinj (h0.trans h1.symm)) (by decide)
      · exact absurd (hinj (h0.trans h2.symm)) (by decide)
      · exact absurd (hinj (h1.trans h2.symm)) (by decide)
      · exact absurd (hinj (h1.trans h2.symm)) (by decide)
      · exact absurd (hinj (h0.trans h2.symm)) (by decide)
      · exact absurd (hinj (h0.trans h1.symm)) (by decide)
      · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    rcases hhit with ⟨i, hi⟩
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    rcases hi with hr0 | hr1
    · rw [hr0]
      match s j with
      | ⟨0, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
      | ⟨1, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver, hc0]
      | ⟨2, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
      | ⟨3, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
    · rw [hr1]
      match s j with
      | ⟨0, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver, hc0]
      | ⟨1, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
      | ⟨2, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
      | ⟨3, _⟩ => simp [i3InfinityCovOver, i3Block4, i3SympJOver]
  · unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨i₁, i₂, hreq, hne⟩
    exact Matrix.det_zero_of_row_eq hne (by
      funext j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hreq])

/-! ### Section 4: Modular Clause Proofs -/

private theorem j2_clause_1a :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q0 : E)
      (Γ : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ p i j) (q0, (0 : ℂ))) →
      ∃ (G : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r : ℝ),
        J2IsHolomorphicRayTransport q0 r Γ G ∧
        ((∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (Γ p).trace = 0) →
          ∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, (G p).det = 1) ∧
        ∀ (G' : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) (r' : ℝ),
          J2IsHolomorphicRayTransport q0 r' Γ G' →
          (∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), (Γ p).trace = 0) →
          ∀ p ∈ Metric.ball (q0, (0 : ℂ)) (min r r'), G' p = G p := by
  intro E _ _ q0 Γ hΓ
  let A : E × ℂ → (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
    fun p => (Matrix.toLin' (Γ p)).toContinuousLinearMap
  have hA_an : AnalyticAt ℂ A (q0, (0 : ℂ)) := by
    let M_to_CLM : (Fin 4 → Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => (Matrix.toLin' (Matrix.of M)).toContinuousLinearMap
          map_add' := fun M N => by
            ext v i
            simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul]
          map_smul' := fun c M => by
            ext v i
            simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    have hΓ_pi : AnalyticAt ℂ (fun p i j => Γ p i j) (q0, (0 : ℂ)) :=
      AnalyticAt.pi fun i => AnalyticAt.pi fun j => hΓ i j
    exact (M_to_CLM.analyticAt _).comp hΓ_pi
  obtain ⟨P, r, hr, hP_an, hP0, hPd⟩ :=
    AnalyticLinearInitialData.exists_fundamental_operator A q0 hA_an
  let G : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun p => Matrix.of fun i j => P p (Pi.single j 1) i
  have hG_tr : J2IsHolomorphicRayTransport q0 r Γ G := by
    refine ⟨hr, ?_, ?_, ?_⟩
    · intro i j p hp
      let evj : ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) →L[ℂ] (Fin 4 → ℂ) :=
        ContinuousLinearMap.apply ℂ (Fin 4 → ℂ) (Pi.single j (1 : ℂ))
      have hev_j : AnalyticAt ℂ (fun x => P x (Pi.single j 1)) p :=
        (evj.analyticAt (P p)).comp (hP_an p hp)
      exact ((ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hev_j
    · intro p hp
      ext i j
      simp only [G, Matrix.of_apply, hP0 p hp, ContinuousLinearMap.id_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro p hp i j
      have hd_vec := (hPd p hp).clm_apply (hasDerivAt_const p.2 (Pi.single j (1 : ℂ)))
      have hd_i := ((ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
        p.2 hd_vec)
      refine hd_i.congr_deriv ?_
      simp [G, A, Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine ⟨G, r, hG_tr, ?_, ?_⟩
  · intro htr p hp
    have hp_norm : ‖p - (q0, (0 : ℂ))‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
    have hq_norm : ‖p.1 - q0‖ < r := (norm_fst_le (p - (q0, (0 : ℂ)))).trans_lt hp_norm
    have ht_norm : ‖p.2‖ < r := by simpa using (norm_snd_le (p - (q0, (0 : ℂ)))).trans_lt hp_norm
    have hmem_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) r, (p.1, ζ) ∈ Metric.ball (q0, (0 : ℂ)) r := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_eq_norm] at hζ ⊢
      change max ‖p.1 - q0‖ ‖ζ - 0‖ < r
      exact max_lt hq_norm hζ
    have hode_slice : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) r)
        (fun ζ => Γ (p.1, ζ)) (fun ζ => G (p.1, ζ)) :=
      ⟨Metric.mem_ball_self hr, hG_tr.2.2.1 (p.1, 0) (hmem_ball 0 (Metric.mem_ball_self hr)),
        fun ζ hζ i j => hG_tr.2.2.2 (p.1, ζ) (hmem_ball ζ hζ) i j⟩
    exact j2_det_eq_one_of_ode_trace_zero (convex_ball (0 : ℂ) r) hode_slice
      (fun ζ hζ => htr (p.1, ζ) (hmem_ball ζ hζ)) p.2 (by simpa [Metric.mem_ball] using ht_norm)
  · intro G' r' hG'_tr htr p hp
    have hmin_pos : 0 < min r r' := lt_min hr hG'_tr.1
    have hp_norm : ‖p - (q0, (0 : ℂ))‖ < min r r' := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hp
    have hq_norm : ‖p.1 - q0‖ < min r r' := (norm_fst_le (p - (q0, (0 : ℂ)))).trans_lt hp_norm
    have ht_norm : ‖p.2‖ < min r r' := by
      simpa using (norm_snd_le (p - (q0, (0 : ℂ)))).trans_lt hp_norm
    have hmem_min : ∀ ζ ∈ Metric.ball (0 : ℂ) (min r r'),
        (p.1, ζ) ∈ Metric.ball (q0, (0 : ℂ)) (min r r') := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_eq_norm] at hζ ⊢
      change max ‖p.1 - q0‖ ‖ζ - 0‖ < min r r'
      exact max_lt hq_norm hζ
    have hode_G : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) (min r r'))
        (fun ζ => Γ (p.1, ζ)) (fun ζ => G (p.1, ζ)) :=
      ⟨Metric.mem_ball_self hmin_pos,
        hG_tr.2.2.1 (p.1, 0) (Metric.ball_subset_ball (min_le_left r r')
          (hmem_min 0 (Metric.mem_ball_self hmin_pos))),
        fun ζ hζ i j => hG_tr.2.2.2 (p.1, ζ) (Metric.ball_subset_ball (min_le_left r r')
          (hmem_min ζ hζ)) i j⟩
    have hode_G' : J2IsRayMatrixODEFrom (Metric.ball (0 : ℂ) (min r r')) 0
        (fun ζ => Γ (p.1, ζ)) (fun ζ => G' (p.1, ζ)) :=
      ⟨Metric.mem_ball_self hmin_pos,
        hG'_tr.2.2.1 (p.1, 0) (Metric.ball_subset_ball (min_le_right r r')
          (hmem_min 0 (Metric.mem_ball_self hmin_pos))),
        fun ζ hζ i j => hG'_tr.2.2.2 (p.1, ζ) (Metric.ball_subset_ball (min_le_right r r')
          (hmem_min ζ hζ)) i j⟩
    have huniq := j2_ode_unique_on_convex Metric.isOpen_ball (convex_ball (0 : ℂ) (min r r'))
      hode_G (fun ζ hζ => htr (p.1, ζ) (hmem_min ζ hζ)) hode_G'
      p.2 (by simpa [Metric.mem_ball] using ht_norm)
    have hG0 : G (p.1, 0) = 1 :=
      hG_tr.2.2.1 (p.1, 0) (Metric.ball_subset_ball (min_le_left r r')
        (hmem_min 0 (Metric.mem_ball_self hmin_pos)))
    simpa [hG0] using huniq

private theorem j2_parallel_twoForm_iff {D : Set ℂ} {Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hode : J2IsRayMatrixODEOn D Γ G)
    (hGmul : ∀ t ∈ D, G t * (G t)⁻¹ = 1)
    (hinv_d : ∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun u => (G u)⁻¹ i j) (((G t)⁻¹ * Γ t) i j) t)
    (K : ℂ → Matrix (Fin 4) (Fin 4) ℂ) :
    J2IsRayParallelTwoForm D Γ K ↔ ∀ t ∈ D, K t = ((G t)⁻¹).transpose * K 0 * (G t)⁻¹ := by
  constructor
  · intro hK t ht
    have hform : (G t).transpose * K t * G t = K 0 := by
      ext i j
      have hd : ∀ z ∈ D, HasDerivAt (fun u => ((G u).transpose * K u * G u) i j) 0 z := by
        intro z hz
        have hGT : ∀ a b, HasDerivAt (fun u => (G u).transpose a b)
            ((-(Γ z * G z)).transpose a b) z := fun a b => hode.2.2 z hz b a
        have h1 : ∀ a b, HasDerivAt (fun u => ((G u).transpose * K u) a b)
            (((-(Γ z * G z)).transpose * K z +
              (G z).transpose * ((Γ z).transpose * K z + K z * Γ z)) a b) z :=
          fun a b => j2_mat_mul_hasDerivAt
            (A := fun u => (G u).transpose) (B := K)
            (A' := fun u => (-(Γ u * G u)).transpose)
            (B' := fun u => (Γ u).transpose * K u + K u * Γ u)
            hGT (hK z hz) a b
        have h2 := j2_mat_mul_hasDerivAt
          (A := fun u => (G u).transpose * K u) (B := G)
          (A' := fun u => (-(Γ u * G u)).transpose * K u +
            (G u).transpose * ((Γ u).transpose * K u + K u * Γ u))
          (B' := fun u => -(Γ u * G u))
          h1 (hode.2.2 z hz) i j
        refine h2.congr_deriv ?_
        have h0 :
            ((-(Γ z * G z)).transpose * K z +
              (G z).transpose * ((Γ z).transpose * K z + K z * Γ z)) * G z +
            ((G z).transpose * K z) * (-(Γ z * G z)) = 0 := by
          rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg]
          simp only [Matrix.mul_assoc]
          abel
        rw [h0, Matrix.zero_apply]
      have hc := j2_const_on_convex hconv hd hode.1 ht
      rw [hc, hode.2.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hGTmul : ((G t)⁻¹).transpose * (G t).transpose = 1 := by
      rw [← Matrix.transpose_mul, hGmul t ht, Matrix.transpose_one]
    calc K t = (((G t)⁻¹).transpose * (G t).transpose) * K t * (G t * (G t)⁻¹) := by
          rw [hGTmul, hGmul t ht, Matrix.one_mul, Matrix.mul_one]
      _ = ((G t)⁻¹).transpose * ((G t).transpose * K t * G t) * (G t)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((G t)⁻¹).transpose * K 0 * (G t)⁻¹ := by rw [hform]
  · intro hKeq t ht i j
    have hev : (fun u => K u i j) =ᶠ[𝓝 t]
        fun u => (((G u)⁻¹).transpose * K 0 * (G u)⁻¹) i j :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu =>
        congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (hKeq u hu)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hGTinv : ∀ a b, HasDerivAt (fun u => ((G u)⁻¹).transpose a b)
        (((G t)⁻¹ * Γ t).transpose a b) t := fun a b => hinv_d t ht b a
    have h1 : ∀ a b, HasDerivAt (fun u => (((G u)⁻¹).transpose * K 0) a b)
        ((((G t)⁻¹ * Γ t).transpose * K 0) a b) t := by
      intro a b
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hGTinv a k).mul_const (K 0 k b)
      refine hs.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h2 := j2_mat_mul_hasDerivAt
      (A := fun u => ((G u)⁻¹).transpose * K 0) (B := fun u => (G u)⁻¹)
      (A' := fun u => ((G u)⁻¹ * Γ u).transpose * K 0) (B' := fun u => (G u)⁻¹ * Γ u)
      h1 (hinv_d t ht) i j
    refine h2.congr_deriv ?_
    rw [hKeq t ht]
    have hmat :
        (((G t)⁻¹ * Γ t).transpose * K 0) * (G t)⁻¹ +
          (((G t)⁻¹).transpose * K 0) * ((G t)⁻¹ * Γ t) =
        (Γ t).transpose * (((G t)⁻¹).transpose * K 0 * (G t)⁻¹) +
          (((G t)⁻¹).transpose * K 0 * (G t)⁻¹) * Γ t := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat]

private theorem j2_clause_1b (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hopen : IsOpen D) (hconv : Convex ℝ D)
    (hode : J2IsRayMatrixODEOn D Γ G) (htr : ∀ t ∈ D, (Γ t).trace = 0) :
    let P : ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s t => G t * (G s)⁻¹
    (∀ t ∈ D, (G t).det = 1 ∧ G t * (G t)⁻¹ = 1 ∧ (G t)⁻¹ * G t = 1) ∧
    (∀ s ∈ D, J2IsRayMatrixODEFrom D s Γ (fun t => P s t)) ∧
    (∀ s ∈ D, ∀ t ∈ D, (P s t).det = 1 ∧ P t s * P s t = 1) ∧
    (∀ s₁ ∈ D, ∀ s₂ ∈ D, ∀ s₃ ∈ D, P s₂ s₃ * P s₁ s₂ = P s₁ s₃) ∧
    (∀ s0 ∈ D, ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      J2IsRayMatrixODEFrom D s0 Γ H → ∀ t ∈ D, H t = P s0 t) ∧
    (∀ s : ℂ → Fin 4 → ℂ, J2IsRayParallelVec D Γ s ↔ ∀ t ∈ D, s t = (G t).mulVec (s 0)) ∧
    (∀ α : ℂ → Fin 4 → ℂ, J2IsRayParallelCovec D Γ α ↔ ∀ t ∈ D, α t = Matrix.vecMul (α 0) (G t)⁻¹) ∧
    (∀ K : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      J2IsRayParallelTwoForm D Γ K ↔ ∀ t ∈ D, K t = ((G t)⁻¹).transpose * K 0 * (G t)⁻¹) ∧
    (∀ (s α : ℂ → Fin 4 → ℂ),
      J2IsRayParallelVec D Γ s → J2IsRayParallelCovec D Γ α →
      ∀ t ∈ D, dotProduct (α t) (s t) = dotProduct (α 0) (s 0)) := by
  dsimp only
  have hdet := j2_det_eq_one_of_ode_trace_zero hconv hode htr
  have hGmul : ∀ t ∈ D, G t * (G t)⁻¹ = 1 := fun t ht =>
    Matrix.mul_nonsing_inv (G t) (isUnit_iff_ne_zero.2 (by rw [hdet t ht]; exact one_ne_zero))
  have hGinv_mul : ∀ t ∈ D, (G t)⁻¹ * G t = 1 := fun t ht =>
    Matrix.nonsing_inv_mul (G t) (isUnit_iff_ne_zero.2 (by rw [hdet t ht]; exact one_ne_zero))
  have hinv_d := j2_hasDerivAt_inv_ode hopen hdet hode.2.2
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine ⟨fun t ht => ⟨hdet t ht, hGmul t ht, hGinv_mul t ht⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨hs, hGmul s hs, ?_⟩
    intro t ht i j
    have hs' := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hode.2.2 t ht i k).mul_const ((G s)⁻¹ k j)
    refine hs'.congr_deriv ?_
    have hmat : -(Γ t * G t) * (G s)⁻¹ = -(Γ t * (G t * (G s)⁻¹)) := by
      rw [Matrix.neg_mul, Matrix.mul_assoc]
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hmat
  · intro s hs t ht
    refine ⟨by rw [Matrix.det_mul, Matrix.det_nonsing_inv, hdet t ht, hdet s hs]; simp, ?_⟩
    calc (G s * (G t)⁻¹) * (G t * (G s)⁻¹)
        = G s * ((G t)⁻¹ * G t) * (G s)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G s * (G s)⁻¹ := by rw [hGinv_mul t ht, Matrix.mul_one]
      _ = 1 := hGmul s hs
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃
    calc (G s₃ * (G s₂)⁻¹) * (G s₂ * (G s₁)⁻¹)
        = G s₃ * ((G s₂)⁻¹ * G s₂) * (G s₁)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G s₃ * (G s₁)⁻¹ := by rw [hGinv_mul s₂ hs₂, Matrix.mul_one]
  · intro s0 hs0 H hH t ht
    exact j2_ode_unique_on_convex hopen hconv hode htr hH t ht
  · intro s
    constructor
    · intro hs t ht
      have hvec : (G t)⁻¹.mulVec (s t) = s 0 := by
        funext i
        have hd : ∀ z ∈ D, HasDerivAt (fun u => (G u)⁻¹.mulVec (s u) i) 0 z := by
          intro z hz
          have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
            (hinv_d z hz i k).mul (hs z hz k)
          refine h.congr_deriv ?_
          have h0 : ((G z)⁻¹ * Γ z).mulVec (s z) + (G z)⁻¹.mulVec (-((Γ z).mulVec (s z))) = 0 := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, add_neg_cancel]
          simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using congrFun h0 i
        have hc := j2_const_on_convex hconv hd hode.1 ht
        rw [hc, hode.2.1, h1inv, Matrix.one_mulVec]
      calc s t = (G t * (G t)⁻¹).mulVec (s t) := by rw [hGmul t ht, Matrix.one_mulVec]
        _ = (G t).mulVec ((G t)⁻¹.mulVec (s t)) := by rw [Matrix.mulVec_mulVec]
        _ = (G t).mulVec (s 0) := by rw [hvec]
    · intro hseq t ht i
      have hev : (fun u => s u i) =ᶠ[𝓝 t] fun u => (G u).mulVec (s 0) i :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu => congrFun (hseq u hu) i
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hode.2.2 t ht i k).mul_const (s 0 k)
      refine h.congr_deriv ?_
      rw [hseq t ht]
      simp only [neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_comm]
  · intro α
    constructor
    · intro hα t ht
      have hcov : Matrix.vecMul (α t) (G t) = α 0 := by
        funext j
        have hd : ∀ z ∈ D, HasDerivAt (fun u => Matrix.vecMul (α u) (G u) j) 0 z := by
          intro z hz
          have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
            (hα z hz k).mul (hode.2.2 z hz k j)
          refine h.congr_deriv ?_
          simp only [Matrix.vecMul, dotProduct, mul_neg, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          exact add_neg_cancel _
        have hc := j2_const_on_convex hconv hd hode.1 ht
        rw [hc, hode.2.1, Matrix.vecMul_one]
      calc α t = Matrix.vecMul (α t) (G t * (G t)⁻¹) := by rw [hGmul t ht, Matrix.vecMul_one]
        _ = Matrix.vecMul (Matrix.vecMul (α t) (G t)) (G t)⁻¹ := by rw [Matrix.vecMul_vecMul]
        _ = Matrix.vecMul (α 0) (G t)⁻¹ := by rw [hcov]
    · intro hαeq t ht j
      have hev : (fun u => α u j) =ᶠ[𝓝 t] fun u => Matrix.vecMul (α 0) (G u)⁻¹ j :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu => congrFun (hαeq u hu) j
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hinv_d t ht k j).const_mul (α 0 k)
      refine h.congr_deriv ?_
      rw [hαeq t ht]
      have hvm : Matrix.vecMul (α 0) ((G t)⁻¹ * Γ t) =
          Matrix.vecMul (Matrix.vecMul (α 0) (G t)⁻¹) (Γ t) := by rw [Matrix.vecMul_vecMul]
      simpa [Matrix.vecMul, dotProduct] using congrFun hvm j
  · exact j2_parallel_twoForm_iff hopen hconv hode hGmul hinv_d
  · intro s α hs hα t ht
    have hd : ∀ z ∈ D, HasDerivAt (fun u => dotProduct (α u) (s u)) 0 z := by
      intro z hz
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hα z hz k).mul (hs z hz k)
      refine h.congr_deriv ?_
      have h0 : dotProduct (Matrix.vecMul (α z) (Γ z)) (s z) +
          dotProduct (α z) (-((Γ z).mulVec (s z))) = 0 := by
        rw [dotProduct_neg, Matrix.dotProduct_mulVec, add_neg_cancel]
      simpa [dotProduct, Finset.sum_add_distrib] using h0
    exact j2_const_on_convex hconv hd hode.1 ht

private theorem j2_clause_1b_reparam
    (D₁ D₂ : Set ℂ) (Γ₁ Γ₂ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (t0 a : ℂ)
    (hconv1 : Convex ℝ D₁) (hopen2 : IsOpen D₂) (hconv2 : Convex ℝ D₂)
    (h0D2 : (0 : ℂ) ∈ D₂) (ht0D1 : t0 ∈ D₁) (hmap : ∀ s ∈ D₂, t0 + a * s ∈ D₁)
    (hode1 : J2IsRayMatrixODEOn D₁ Γ₁ G₁) (htr1 : ∀ t ∈ D₁, (Γ₁ t).trace = 0)
    (hΓ2 : ∀ s ∈ D₂, Γ₂ s = a • Γ₁ (t0 + a * s)) :
    let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => G₁ (t0 + a * s) * (G₁ t0)⁻¹
    J2IsRayMatrixODEOn D₂ Γ₂ G₂ ∧
    (∀ s ∈ D₂, (Γ₂ s).trace = 0 ∧ (G₂ s).det = 1) ∧
    ∀ H : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      J2IsRayMatrixODEOn D₂ Γ₂ H → ∀ s ∈ D₂, H s = G₂ s ∧ H s * G₁ t0 = G₁ (t0 + a * s) := by
  dsimp only
  set G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => G₁ (t0 + a * s) * (G₁ t0)⁻¹
  have hdet1 := j2_det_eq_one_of_ode_trace_zero hconv1 hode1 htr1
  have hG1_mul : G₁ t0 * (G₁ t0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (G₁ t0) (isUnit_iff_ne_zero.2 (by rw [hdet1 t0 ht0D1]; exact one_ne_zero))
  have hG1_inv_mul : (G₁ t0)⁻¹ * G₁ t0 = 1 :=
    Matrix.nonsing_inv_mul (G₁ t0) (isUnit_iff_ne_zero.2 (by rw [hdet1 t0 ht0D1]; exact one_ne_zero))
  have hode2 : J2IsRayMatrixODEOn D₂ Γ₂ G₂ := by
    refine ⟨h0D2, ?_, ?_⟩
    · simp only [G₂, mul_zero, add_zero, hG1_mul]
    · intro s hs i j
      have haff : HasDerivAt (fun u : ℂ => t0 + a * u) a s := by
        have h' := ((hasDerivAt_id s).const_mul a).const_add t0
        simpa [mul_one] using h'
      have hcomp : ∀ k : Fin 4,
          HasDerivAt (fun u => G₁ (t0 + a * u) i k)
            (-(Γ₁ (t0 + a * s) * G₁ (t0 + a * s)) i k * a) s := fun k => by
        have h1 : HasDerivAt (fun u => G₁ u i k)
            (-(Γ₁ (t0 + a * s) * G₁ (t0 + a * s)) i k) (t0 + a * s) :=
          hode1.2.2 (t0 + a * s) (hmap s hs) i k
        exact h1.comp s haff
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hcomp k).mul_const ((G₁ t0)⁻¹ k j)
      refine hs'.congr_deriv ?_
      rw [hΓ2 s hs]
      simp only [G₂, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, neg_mul,
        Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have htr2 : ∀ s ∈ D₂, (Γ₂ s).trace = 0 := fun s hs => by
    rw [hΓ2 s hs, Matrix.trace_smul, htr1 (t0 + a * s) (hmap s hs), smul_zero]
  have hdet2 : ∀ s ∈ D₂, (G₂ s).det = 1 :=
    j2_det_eq_one_of_ode_trace_zero hconv2 hode2 htr2
  refine ⟨hode2, fun s hs => ⟨htr2 s hs, hdet2 s hs⟩, ?_⟩
  intro H hH s hs
  have huniq := j2_ode_unique_on_convex hopen2 hconv2 hode2 htr2 hH s hs
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [hode2.2.1, h1inv, Matrix.mul_one] at huniq
  refine ⟨huniq, ?_⟩
  rw [huniq]
  simp only [G₂, Matrix.mul_assoc, hG1_inv_mul, Matrix.mul_one]

private theorem j2_convex_aff (τ a : ℂ) (T : ℝ) : Convex ℝ {s : ℂ | ‖τ + a * s‖ < T} := by
  intro p hp q hq α β hα hβ hαβ
  have hp' : τ + a * p ∈ Metric.ball (0 : ℂ) T := mem_ball_zero_iff.mpr hp
  have hq' : τ + a * q ∈ Metric.ball (0 : ℂ) T := mem_ball_zero_iff.mpr hq
  have h := convex_ball (0 : ℂ) T hp' hq' hα hβ hαβ
  have e : α • (τ + a * p) + β • (τ + a * q) = τ + a * (α • p + β • q) := by
    have h1 : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
    simp only [Complex.real_smul]
    linear_combination τ * h1
  rw [e] at h
  exact mem_ball_zero_iff.mp h

private theorem j2_mat4_inv_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {L : E → Matrix (Fin 4) (Fin 4) ℂ} (hU : IsOpen U)
    (hL : ∀ a b : Fin 4, DifferentiableOn ℂ (fun x => L x a b) U)
    (hdet : ∀ x ∈ U, (L x).det = 1) :
    ∀ a b : Fin 4, DifferentiableOn ℂ (fun x => (L x)⁻¹ a b) U := by
  intro a b x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  have hev : (fun y => (L y)⁻¹ a b) =ᶠ[𝓝 x] fun y => (L y).adjugate a b :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (Matrix.inv_eq_right_inv (by rw [Matrix.mul_adjugate, hdet y hy, one_smul]))
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hdet_eq : (fun y => (L y).adjugate a b) =
      fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin 4, ((L y).updateRow b (Pi.single a 1)) (σ i) i := by
    funext y
    rw [Matrix.adjugate_apply, Matrix.det_apply']
  rw [hdet_eq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  have hprod : ∀ S : Finset (Fin 4),
      DifferentiableAt ℂ (fun y => ∏ i ∈ S, ((L y).updateRow b (Pi.single a 1)) (σ i) i) x := by
    intro S
    refine Finset.induction_on S (by simp) ?_
    intro i s hi ih
    have hfac : DifferentiableAt ℂ (fun y => ((L y).updateRow b (Pi.single a 1)) (σ i) i) x := by
      by_cases hσ : σ i = b
      · simp [hσ, Matrix.updateRow_self]
      · simpa [Matrix.updateRow_ne hσ] using (hL (σ i) i).differentiableAt (hU.mem_nhds hx)
    simpa [Finset.prod_insert hi] using hfac.fun_mul ih
  exact (hprod Finset.univ).const_mul _

private theorem j2_mat4_mul_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix (Fin 4) (Fin 4) ℂ} {x : E}
    (hA : ∀ a b : Fin 4, DifferentiableAt ℂ (fun y => A y a b) x)
    (hB : ∀ a b : Fin 4, DifferentiableAt ℂ (fun y => B y a b) x) :
    ∀ a b : Fin 4, DifferentiableAt ℂ (fun y => (A y * B y) a b) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hA a c).mul (hB c b)

private theorem j2_hitBase_diff (c : Bool × Bool) : Differentiable ℂ (hitBase c) := by
  rw [differentiable_pi]
  intro p
  by_cases h1 : p = (p1Hat c.1, p1Hat c.2)
  · subst h1
    have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Hat c.1, p1Hat c.2)) = fun _ => 0 := by
      funext w; simp [hitBase]
    rw [e]; exact differentiable_const _
  · by_cases h2 : p = (p1Other c.1, p1Hat c.2)
    · subst h2
      have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Other c.1, p1Hat c.2)) = fun w => w 0 := by
        funext w; simp [hitBase, h1]
      rw [e]; exact differentiable_apply 0
    · by_cases h3 : p = (p1Hat c.1, p1Other c.2)
      · subst h3
        have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Hat c.1, p1Other c.2)) = fun w => w 1 := by
          funext w; simp [hitBase, h1, h2]
        rw [e]; exact differentiable_apply 1
      · have e : (fun w : Fin 5 → ℂ => hitBase c w p) = fun w => w 2 := by
          funext w; simp [hitBase, h1, h2, h3]
        rw [e]; exact differentiable_apply 2

private theorem j2_p1Spinor_diff (a : Bool) (n : Fin 5) (q : SpinIndex) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) := by
  by_cases h : q = p1Hat a
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun _ => 1 := by
      funext w; simp [p1Spinor, h]
    rw [e]; exact differentiable_const _
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun w => w n := by
      funext w; simp [p1Spinor, h]
    rw [e]; exact differentiable_apply n

private theorem j2_p1Spinor_coord_diff (a : Bool) (q : SpinIndex) :
    Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ q) := by
  by_cases h : q = p1Hat a
  · have e : (fun ζ : ℂ => p1Spinor a ζ q) = fun _ => 1 := by
      funext ζ; simp [p1Spinor, h]
    rw [e]; exact differentiable_const _
  · have e : (fun ζ : ℂ => p1Spinor a ζ q) = fun ζ => ζ := by
      funext ζ; simp [p1Spinor, h]
    rw [e]; exact differentiable_id

private theorem j2_flowDom_open (R K T : ℝ) : IsOpen (flowDom R K T) := by
  unfold flowDom
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

private theorem j2_spin_prop (a a' : Bool) (ζ ζ' : ℂ) (h : P1Same a ζ a' ζ')
    (hζ' : ‖ζ'‖ < 5 / 4) :
    ∃ μ : ℂ, (∀ s, p1Spinor a ζ s = μ * p1Spinor a' ζ' s) ∧ 4 / 5 ≤ ‖μ‖ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, h0, rfl⟩
  · exact ⟨1, fun s => (one_mul _).symm, by norm_num⟩
  · refine ⟨ζ, fun s => ?_, ?_⟩
    · cases a <;> cases a'
      · exact absurd rfl hne
      · fin_cases s <;> simp [p1Spinor, p1Hat, h0]
      · fin_cases s <;> simp [p1Spinor, p1Hat, h0]
      · exact absurd rfl hne
    · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
      rw [norm_inv] at hζ'
      have h1 := mul_inv_cancel₀ hpos.ne'
      nlinarith [mul_lt_mul_of_pos_left hζ' hpos]

private theorem j2_null_prop (c c' : Bool × Bool) (z z' : ℂ × ℂ)
    (h : P1P1Same c.1 c.2 z c'.1 c'.2 z') (h1 : ‖z'.1‖ < 5 / 4) (h2 : ‖z'.2‖ < 5 / 4) :
    ∃ m : ℂ, nullDir c z = m • nullDir c' z' ∧ 16 / 25 ≤ ‖m‖ := by
  obtain ⟨μ1, hμ1, hn1⟩ := j2_spin_prop _ _ _ _ h.1 h1
  obtain ⟨μ2, hμ2, hn2⟩ := j2_spin_prop _ _ _ _ h.2 h2
  refine ⟨μ1 * μ2, ?_, ?_⟩
  · funext p
    simp only [nullDir, Pi.smul_apply, smul_eq_mul]
    rw [hμ1, hμ2]; ring
  · rw [norm_mul]
    nlinarith [norm_nonneg μ1, norm_nonneg μ2]

private theorem j2_i3ExteriorSquare_trI
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) (Λ : ℂ) :
    i3ExteriorSquareOfTractor (trI Λ) = i3InfinityCov (Λ / 6) := by
  have htrMu : trMu (trI Λ) = 0 := by funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have hsold : i3SolderMat (0 : Point) = 0 := by ext a b; rfl
  unfold i3ExteriorSquareOfTractor
  rw [htrMu, hsold]
  change i3ExteriorSquareMap 1 0 (-Λ / 6) = i3InfinityCov (Λ / 6)
  rw [neg_div]
  exact (hi3a.2.1.1 (Λ / 6)).1

private theorem j2_i3CovExtDeriv_infinityCov
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : SpinConnectionAlgebra.TraceFree U) (hV : SpinConnectionAlgebra.TraceFree V) :
    i3CovExtDeriv (i3FullLTConn c U V θ) 0 (i3InfinityCov c) = 0 := by
  have hzero : i3ExteriorSquareMap 0 0 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareMap, i3ExteriorSquareMapOver, i3Block4, i3SympJOver]
  have hpair0 : i3MatPair θ 0 = 0 := by
    simp [i3MatPair, i3Adjugate2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have heq := hi3a.1.2.2.2.2.2.1 c 1 0 (-c) 0 U V θ 0 0 hU hV
  rw [(hi3a.2.1.1 c).1, hzero, hpair0] at heq
  simpa [mul_zero, sub_zero, add_neg_cancel, zero_smul, hzero] using heq

private theorem j2_i3InfinityContra_comm
    (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : SpinConnectionAlgebra.TraceFree U) (hV : SpinConnectionAlgebra.TraceFree V) :
    i3FullLTConn c U V θ * i3InfinityContra c +
      i3InfinityContra c * (i3FullLTConn c U V θ).transpose = 0 := by
  have hU0 : U 0 0 + U 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hU
  have hV0 : V 0 0 + V 1 1 = 0 := by
    simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hV
  have hU11 : U 1 1 = -U 0 0 := eq_neg_of_add_eq_zero_right hU0
  have hV11 : V 1 1 = -V 0 0 := eq_neg_of_add_eq_zero_right hV0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3FullLTConn, i3DiagSpinConn, i3SpinConnBlock, i3SpinConnBlockOver,
      i3InfinityContra, i3InfinityContraOver, i3Block4, i3Adjugate2, i3SympJOver,
      Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, hU11, hV11] <;>
    ring

private theorem j2_i3Infinity_ode_invariance
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (c : ℂ) (Dom : Set ℂ) (U V θ : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (G : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hopen : IsOpen Dom) (hconv : Convex ℝ Dom)
    (htf : ∀ t ∈ Dom, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t))
    (hode : J2IsRayMatrixODEOn Dom (fun t => i3FullLTConn c (U t) (V t) (θ t)) G) :
    let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullLTConn c (U t) (V t) (θ t)
    J2IsRayParallelTwoForm Dom Γ (fun _ => i3InfinityCov c) ∧
    ∀ t ∈ Dom,
      ((G t)⁻¹).transpose * i3InfinityCov c * (G t)⁻¹ = i3InfinityCov c ∧
      G t * i3InfinityContra c * (G t).transpose = i3InfinityContra c := by
  dsimp only
  set Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullLTConn c (U t) (V t) (θ t)
  have htr : ∀ t ∈ Dom, (Γ t).trace = 0 := fun t ht =>
    j2_trace_i3FullLTConn c (U t) (V t) (θ t) (htf t ht).1 (htf t ht).2
  have hpar : J2IsRayParallelTwoForm Dom Γ (fun _ => i3InfinityCov c) := by
    intro t ht i j
    have hcov0 := j2_i3CovExtDeriv_infinityCov hi3a c (U t) (V t) (θ t) (htf t ht).1 (htf t ht).2
    have hsum0 : (Γ t).transpose * i3InfinityCov c + i3InfinityCov c * Γ t = 0 := by
      have h0 : (Γ t).transpose * i3InfinityCov c + i3InfinityCov c * Γ t =
          -(0 - (Γ t).transpose * i3InfinityCov c - i3InfinityCov c * Γ t) := by abel
      rw [h0]
      change -(i3CovExtDeriv (Γ t) 0 (i3InfinityCov c)) = 0
      rw [hcov0, neg_zero]
    have hent : ((Γ t).transpose * i3InfinityCov c + i3InfinityCov c * Γ t) i j = 0 := by
      rw [hsum0, Matrix.zero_apply]
    rw [hent]
    exact hasDerivAt_const t (i3InfinityCov c i j)
  have h1b := j2_clause_1b Dom Γ G hopen hconv hode htr
  have hcov_inv : ∀ t ∈ Dom, ((G t)⁻¹).transpose * i3InfinityCov c * (G t)⁻¹ = i3InfinityCov c :=
    fun t ht => ((h1b.2.2.2.2.2.2.2.1 (fun _ => i3InfinityCov c)).mp hpar t ht).symm
  have hdet := fun t ht => (h1b.1 t ht).1
  have hGmul := fun t ht => (h1b.1 t ht).2.1
  have hinv_d := j2_hasDerivAt_inv_ode hopen hdet hode.2.2
  have hcontra_inv : ∀ t ∈ Dom, G t * i3InfinityContra c * (G t).transpose = i3InfinityContra c := by
    intro t ht
    have hpull : (G t)⁻¹ * i3InfinityContra c * ((G t)⁻¹).transpose = i3InfinityContra c := by
      ext i j
      have hd : ∀ z ∈ Dom,
          HasDerivAt (fun u => ((G u)⁻¹ * i3InfinityContra c * ((G u)⁻¹).transpose) i j) 0 z := by
        intro z hz
        have h1 : ∀ a b, HasDerivAt (fun u => ((G u)⁻¹ * i3InfinityContra c) a b)
            ((((G z)⁻¹ * Γ z) * i3InfinityContra c) a b) z := by
          intro a b
          have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
            (hinv_d z hz a k).mul_const (i3InfinityContra c k b)
          refine hs.congr_deriv ?_
          simp only [Matrix.mul_apply]
        have hT : ∀ a b, HasDerivAt (fun u => ((G u)⁻¹).transpose a b)
            (((G z)⁻¹ * Γ z).transpose a b) z := fun a b => hinv_d z hz b a
        have h2 := j2_mat_mul_hasDerivAt
          (A := fun u => (G u)⁻¹ * i3InfinityContra c) (B := fun u => ((G u)⁻¹).transpose)
          (A' := fun u => ((G u)⁻¹ * Γ u) * i3InfinityContra c)
          (B' := fun u => ((G u)⁻¹ * Γ u).transpose) h1 hT i j
        refine h2.congr_deriv ?_
        have hcomm := j2_i3InfinityContra_comm c (U z) (V z) (θ z) (htf z hz).1 (htf z hz).2
        have h0 : ((G z)⁻¹ * Γ z) * i3InfinityContra c * ((G z)⁻¹).transpose +
            ((G z)⁻¹ * i3InfinityContra c) * ((G z)⁻¹ * Γ z).transpose = 0 := by
          rw [Matrix.transpose_mul]
          calc ((G z)⁻¹ * Γ z) * i3InfinityContra c * ((G z)⁻¹).transpose +
                ((G z)⁻¹ * i3InfinityContra c) * ((Γ z).transpose * ((G z)⁻¹).transpose)
              = (G z)⁻¹ * (Γ z * i3InfinityContra c + i3InfinityContra c * (Γ z).transpose) *
                  ((G z)⁻¹).transpose := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            _ = 0 := by rw [hcomm, Matrix.mul_zero, Matrix.zero_mul]
        rw [h0, Matrix.zero_apply]
      have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
      have hc := j2_const_on_convex hconv hd hode.1 ht
      rw [hc, hode.2.1, h1inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hGTmul : ((G t)⁻¹).transpose * (G t).transpose = 1 := by
      rw [← Matrix.transpose_mul, hGmul t ht, Matrix.transpose_one]
    calc G t * i3InfinityContra c * (G t).transpose
        = G t * ((G t)⁻¹ * i3InfinityContra c * ((G t)⁻¹).transpose) * (G t).transpose := by
            rw [hpull]
      _ = (G t * (G t)⁻¹) * i3InfinityContra c * (((G t)⁻¹).transpose * (G t).transpose) := by
            simp only [Matrix.mul_assoc]
      _ = i3InfinityContra c := by rw [hGmul t ht, hGTmul, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hpar, fun t ht => ⟨hcov_inv t ht, hcontra_inv t ht⟩⟩

private theorem j2_spinor_solder_factor (κ₁ π₁ κ₂ π₂ : Fin 2 → ℂ) (s : ℂ)
    (hs : s ≠ 0) (hκ₂ : κ₂ ≠ 0) (hπ₂ : π₂ ≠ 0)
    (hsol : j2NullSolder κ₁ π₁ = s • j2NullSolder κ₂ π₂) :
    ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧ κ₁ = α • κ₂ ∧ π₁ = β • π₂ := by
  have hexκ : ∃ a₀ : Fin 2, κ₂ a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hκ₂ (funext h)
  have hexπ : ∃ b₀ : Fin 2, π₂ b₀ ≠ 0 := by
    by_contra h; push Not at h; exact hπ₂ (funext h)
  rcases hexκ with ⟨a₀, ha₀⟩
  rcases hexπ with ⟨b₀, hb₀⟩
  have hent : ∀ a b : Fin 2, κ₁ a * π₁ b = s * (κ₂ a * π₂ b) := fun a b =>
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hsol
  let α : ℂ := κ₁ a₀ / κ₂ a₀
  let β : ℂ := π₁ b₀ / π₂ b₀
  have hαβ : α * β = s := by
    have h0 := hent a₀ b₀
    dsimp only [α, β]
    field_simp [ha₀, hb₀]
    linear_combination h0
  have hα_ne : α ≠ 0 := fun h0 => hs (by rw [← hαβ, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 => hs (by rw [← hαβ, h0, mul_zero])
  have hπ₁b₀ : π₁ b₀ ≠ 0 := by
    intro h0; apply hβ_ne; simp [β, h0]
  have hκ₁a₀ : κ₁ a₀ ≠ 0 := by
    intro h0; apply hα_ne; simp [α, h0]
  refine ⟨α, β, hα_ne, hβ_ne, hαβ, ?_, ?_⟩
  · funext a
    have ha := hent a b₀
    have hmul : κ₁ a * π₁ b₀ = (α * κ₂ a) * π₁ b₀ := by
      dsimp only [α]
      rw [ha, ← hαβ]
      dsimp only [α, β]
      field_simp [ha₀, hb₀]
    exact mul_right_cancel₀ hπ₁b₀ hmul
  · funext b
    have hb := hent a₀ b
    have hmul : κ₁ a₀ * π₁ b = κ₁ a₀ * (β * π₂ b) := by
      dsimp only [β]
      rw [hb, ← hαβ]
      dsimp only [α, β]
      field_simp [ha₀, hb₀]
    exact mul_left_cancel₀ hκ₁a₀ hmul

private theorem j2_flag_transport_of_spinor_ode
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {D : Set ℂ} {c s τ : ℂ} {U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {κ π : ℂ → Fin 2 → ℂ} {κ₀ π₀ κ₁ π₁ : Fin 2 → ℂ}
    {G : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hτD : τ ∈ D)
    (hspin : J2IsSpinorParallelOn D U_s V_s κ π)
    (hκ0 : κ 0 = κ₀) (hπ0 : π 0 = π₀) (hs : s ≠ 0) (hκ1 : κ₁ ≠ 0) (hπ1 : π₁ ≠ 0)
    (hsol : j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ₁ π₁)
    (hode : J2IsRayMatrixODEOn D
      (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t))) G) :
    let M := G τ
    (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧
      M.mulVec (j2FlagVec π₀) = β • j2FlagVec π₁ ∧
      Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ = α • j2FlagCovec κ₁) ∧
    (Matrix.toLin' M '' (j2FlagLine π₀ : Set (Fin 4 → ℂ)) = (j2FlagLine π₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' M '' (j2FlagHyperplane κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ))) ∧
    (Matrix.toLin' (M⁻¹).transpose '' (j2FlagAnnLine κ₀ : Set (Fin 4 → ℂ)) =
      (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ))) ∧
    j3PullbackTwoForm M (i3InfinityCov c) = i3InfinityCov c ∧
    j3PushforwardContraTwoForm M (i3InfinityContra c) = i3InfinityContra c ∧
    ∀ v : MPt,
      j2FlagLinePairing (M.mulVec (j2FlagVec π₀)) (Matrix.vecMul (j2FlagCovec κ₀) M⁻¹) v =
        s * rayKodModel κ₁ π₁ v := by
  dsimp only
  set Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t))
  set M := G τ
  have htr : ∀ t ∈ D, (Γ t).trace = 0 := fun t ht =>
    j2_trace_i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t))
      (hspin.1 t ht).1 (hspin.1 t ht).2
  have h1b := j2_clause_1b D Γ G hopen hconv hode htr
  have hMmul : M * M⁻¹ = 1 := (h1b.1 τ hτD).2.1
  have hMinv_mul : M⁻¹ * M = 1 := (h1b.1 τ hτD).2.2
  have hparV : J2IsRayParallelVec D Γ (fun t => j2FlagVec (π t)) := by
    intro t ht i
    have hVtr : V_s t 0 0 + V_s t 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        using (hspin.1 t ht).2
    have hπ0' := (hspin.2 t ht 0).2
    have hπ1' := (hspin.2 t ht 1).2
    have hdiag_v : (Γ t).mulVec (j2FlagVec (π t)) =
        (i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) := by
      rw [show Γ t = i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)) from rfl,
        i3FullLTConn, Matrix.add_mulVec, j2_spinConn_mulVec_flagVec, add_zero]
    rw [hdiag_v]
    fin_cases i
    · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · have hd : HasDerivAt (fun u => j2FlagVec (π u) 2) (-((V_s t).mulVec (π t)) 1) t := by
        have hfun : (fun u => j2FlagVec (π u) 2) = fun u => π u 1 := by
          funext u; simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hπ1'
      refine hd.congr_deriv ?_
      change -((V_s t).mulVec (π t) 1) = -((i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) 2)
      simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination -(π t 1) * hVtr
    · have hd : HasDerivAt (fun u => j2FlagVec (π u) 3) (-(-((V_s t).mulVec (π t)) 0)) t := by
        have hfun : (fun u => j2FlagVec (π u) 3) = fun u => -(π u 0) := by
          funext u; simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hπ0'.neg
      refine hd.congr_deriv ?_
      change - -((V_s t).mulVec (π t) 0) = -((i3DiagSpinConn (U_s t) (V_s t)).mulVec (j2FlagVec (π t)) 3)
      simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination (π t 0) * hVtr
  have hparC : J2IsRayParallelCovec D Γ (fun t => j2FlagCovec (κ t)) := by
    intro t ht i
    have hUtr : U_s t 0 0 + U_s t 1 1 = 0 := by
      simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
        using (hspin.1 t ht).1
    have hκ0' := (hspin.2 t ht 0).1
    have hκ1' := (hspin.2 t ht 1).1
    have hdiag_c : Matrix.vecMul (j2FlagCovec (κ t)) (Γ t) =
        Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) := by
      rw [show Γ t = i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)) from rfl,
        i3FullLTConn, Matrix.vecMul_add, j2_flagCovec_vecMul_spinConn, add_zero]
    rw [hdiag_c]
    fin_cases i
    · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 0) (-((U_s t).mulVec (κ t)) 1) t := by
        have hfun : (fun u => j2FlagCovec (κ u) 0) = fun u => κ u 1 := by
          funext u; simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hκ1'
      refine hd.congr_deriv ?_
      change -((U_s t).mulVec (κ t) 1) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) 0
      simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination -(κ t 1) * hUtr
    · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 1) (-(-((U_s t).mulVec (κ t)) 0)) t := by
        have hfun : (fun u => j2FlagCovec (κ u) 1) = fun u => -(κ u 0) := by
          funext u; simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hfun]; exact hκ0'.neg
      refine hd.congr_deriv ?_
      change - -((U_s t).mulVec (κ t) 0) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U_s t) (V_s t)) 1
      simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination (κ t 0) * hUtr
    · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
    · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
        i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
        hasDerivAt_const t (0 : ℂ)
  have hvec_τ : j2FlagVec (π τ) = M.mulVec (j2FlagVec π₀) := by
    have h := (h1b.2.2.2.2.2.1 (fun t => j2FlagVec (π t))).mp hparV τ hτD
    rwa [hπ0] at h
  have hcov_τ : j2FlagCovec (κ τ) = Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ := by
    have h := (h1b.2.2.2.2.2.2.1 (fun t => j2FlagCovec (κ t))).mp hparC τ hτD
    rwa [hκ0] at h
  obtain ⟨α, β, hα, hβ, hαβ, hκα, hπβ⟩ :=
    j2_spinor_solder_factor (κ τ) (π τ) κ₁ π₁ s hs hκ1 hπ1 hsol
  have hMvec : M.mulVec (j2FlagVec π₀) = β • j2FlagVec π₁ := by
    rw [← hvec_τ, hπβ, j2_flagVec_smul]
  have hMcov : Matrix.vecMul (j2FlagCovec κ₀) M⁻¹ = α • j2FlagCovec κ₁ := by
    rw [← hcov_τ, hκα, j2_flagCovec_smul]
  have hinf := (j2_i3Infinity_ode_invariance hi3a c D U_s V_s (fun t => j2NullSolder (κ t) (π t))
    G hopen hconv hspin.1 hode).2 τ hτD
  refine ⟨⟨α, β, hα, hβ, hαβ, hMvec, hMcov⟩, ?_, ?_, ?_, hinf.1, hinf.2, ?_⟩
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, Submodule.mem_span_singleton,
      Matrix.toLin'_apply]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r * β, by rw [Matrix.mulVec_smul, hMvec, smul_smul]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r * β⁻¹) • j2FlagVec π₀, ⟨r * β⁻¹, rfl⟩, by
        rw [Matrix.mulVec_smul, hMvec, smul_smul, mul_assoc, inv_mul_cancel₀ hβ, mul_one]⟩
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2_mem_flagHyperplane_iff, Matrix.toLin'_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h0 : α * dotProduct (j2FlagCovec κ₁) (M.mulVec v) = 0 := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hMcov, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hMinv_mul, Matrix.vecMul_one]
        exact hv
      exact (mul_eq_zero.mp h0).resolve_left hα
    · intro hu
      refine ⟨M⁻¹.mulVec u, ?_, by rw [Matrix.mulVec_mulVec, hMmul, Matrix.one_mulVec]⟩
      rw [Matrix.dotProduct_mulVec, hMcov, smul_dotProduct, smul_eq_mul, hu, mul_zero]
  · ext u
    simp only [Set.mem_image, SetLike.mem_coe, j2FlagAnnLine, Submodule.mem_span_singleton,
      Matrix.toLin'_apply]
    have hMT : (M⁻¹).transpose.mulVec (j2FlagCovec κ₀) = α • j2FlagCovec κ₁ := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]; exact hMcov
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r * α, by rw [Matrix.mulVec_smul, hMT, smul_smul]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r * α⁻¹) • j2FlagCovec κ₀, ⟨r * α⁻¹, rfl⟩, by
        rw [Matrix.mulVec_smul, hMT, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one]⟩
  · intro v
    rw [← hvec_τ, ← hcov_τ, j2_flagLinePairing_eq_rayKodModel, j2_rayKodModel_eq_metricPair,
      j2_rayKodModel_eq_metricPair]
    have hpt : (fun p : Index => κ τ p.1 * π τ p.2) = s • (fun p : Index => κ₁ p.1 * π₁ p.2) := by
      funext ⟨a, b⟩
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) hsol
    rw [hpt]
    simp [metricPair, dotProduct, Finset.mul_sum, mul_assoc]

private theorem j2_clause_1d
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hFR : T_4_2_flow_reparam) (hU : T_4_2_hit_unique) (hInv : T_4_2_hit_inverse)
    (hCy : T_4_2_hit_cocycle) (hComp : T_4_2_hit_compose) (hSp : T_4_2_hit_speed)
    (hLT : T_4_2_hit_local_time) (hOH : T_4_2_hit_open_holo) (hBr : T_4_2_sky_branch)
    (hEs : T_4_2_sky_branch_estimates) (hGS : T_4_2_sky_glue_speed) :
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (ρ₀ R K T r Tm : ℝ)
      (ι : Type) (e : ι ≃ Bool × Bool)
      (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (A_LT : Point → Point → Matrix (Fin 4) (Fin 4) ℂ)
      (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (L_F : Point → Matrix (Fin 4) (Fin 4) ℂ),
      IsHitFlowData g F γ ρ₀ R K T →
      0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
      IsHitTransition F γ Tm r e φ →
      (∀ y : Point, ‖y‖ < ρ₀ → ∀ v : Point,
        (A_LT y v).trace = 0 ∧ ∀ a : ℂ, A_LT y (a • v) = a • A_LT y v) →
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom R K T)) →
      (∀ x k : Point, ‖x‖ < R → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T)
          (fun t => A_LT (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t)) →
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun y => L_F y a b) (Metric.ball (0 : Point) R)) →
      (∀ y : Point, ‖y‖ < R → (L_F y).det = 1) →
      let U : ι → Set (Fin 5 → ℂ) := fun i => canonChart r (e i)
      let O : ι → ι → Set (Fin 5 → ℂ) := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition L_F F γ P_LT Tm e φ
      (∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T →
        ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
        (P_LT x k τ).det = 1 ∧
        ∀ s : ℂ, ‖s‖ < T → ‖τ + a * s‖ < T →
          P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s)) ∧
      J2IsDescendedLTBundleCocycle U O φ T_LT ∧
      (∀ x : Point, ‖x‖ < r / 5 →
        let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
          let br := skyBranch F γ Tm r x (a, b) z
          (L_F (hitBase (a, b) br.1))⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2 * L_F x
        let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
        let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
        (∀ a b : Bool,
          (∀ p q : Fin 4, DifferentiableOn ℂ (fun z => Ex a b z p q)
            {z : ℂ × ℂ | ‖z.1‖ < 5 / 4 ∧ ‖z.2‖ < 5 / 4}) ∧
          ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
            (Ex a b z).det = 1 ∧
            LinearIndependent ℂ (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) ∧
            ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0) ∧
        (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
          P1P1Same a b z a' b' z' →
          let i := e.symm (a, b)
          let j := e.symm (a', b')
          let w := (skyBranch F γ Tm r x (a, b) z).1
          let w' := (skyBranch F γ Tm r x (a', b') z').1
          w ∈ O i j ∧ φ i j w = w' ∧
          T_LT i j w * Ex a b z = Ex a' b' z' ∧
          ∀ Z : Fin 4 → ℂ, (T_LT i j w).mulVec ((Ex a b z).mulVec Z) = (Ex a' b' z').mulVec Z) ∧
        (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let i := e.symm (false, b)
          let j := e.symm (true, b)
          let w := (skyBranch F γ Tm r x (false, b) z).1
          (T_LT i j w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
          Matrix.vecMul (α_x false b z) (T_LT i j w)⁻¹ = z.1 • α_x true b (z.1⁻¹, z.2)) ∧
        (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let i := e.symm (a, false)
          let j := e.symm (a, true)
          let w := (skyBranch F γ Tm r x (a, false) z).1
          (T_LT i j w).mulVec (ℓ_x a false z) = z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
          Matrix.vecMul (α_x a false z) (T_LT i j w)⁻¹ = α_x a true (z.1, z.2⁻¹))) ∧
      (∀ (i j : ι) (w : Fin 5 → ℂ), w ∈ O i j →
        let y_i := hitBase (e i) w
        let k_i := canonDir F (e i) w
        let η := γ y_i k_i
        let τ := hitTime F γ Tm e φ i j w
        let s := hitSpeed F γ Tm e φ i j w
        let κ_i := p1Spinor (e i).1 (w 3)
        let π_i := p1Spinor (e i).2 (w 4)
        let κ_j := p1Spinor (e j).1 ((φ i j w) 3)
        let π_j := p1Spinor (e j).2 ((φ i j w) 4)
        ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
          IsOpen D → Convex ℝ D → τ ∈ D →
          J2IsSpinorParallelOn D U_s V_s κ π →
          κ 0 = κ_i → π 0 = π_i →
          j2NullSolder (κ τ) (π τ) = s • j2NullSolder κ_j π_j →
          J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)))
            (fun t => (L_F (η t))⁻¹ * P_LT y_i k_i t * L_F y_i) →
          (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = s ∧
            (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
            Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
          (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
          j3PullbackTwoForm (T_LT i j w) (i3InfinityCov c) = i3InfinityCov c ∧
          j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra c) = i3InfinityContra c ∧
          ∀ v : MPt,
            j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
              (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
            (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
      (∀ (x : Point) (a b : Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        let br := skyBranch F γ Tm r x (a, b) z
        let w := br.1
        let s_x := br.2.1
        let τ_x := br.2.2
        let k_x := (F x).mulVec (nullDir (a, b) z)
        let η_x := γ x k_x
        let Ex_ab := (L_F (hitBase (a, b) w))⁻¹ * P_LT x k_x τ_x * L_F x
        let κ_w := p1Spinor a (w 3)
        let π_w := p1Spinor b (w 4)
        ∀ (D : Set ℂ) (c : ℂ) (U_s V_s : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
          IsOpen D → Convex ℝ D → τ_x ∈ D →
          J2IsSpinorParallelOn D U_s V_s κ π →
          κ 0 = p1Spinor a z.1 → π 0 = p1Spinor b z.2 →
          j2NullSolder (κ τ_x) (π τ_x) = s_x • j2NullSolder κ_w π_w →
          J2IsRayMatrixODEOn D (fun t => i3FullLTConn c (U_s t) (V_s t) (j2NullSolder (κ t) (π t)))
            (fun t => (L_F (η_x t))⁻¹ * P_LT x k_x t * L_F x) →
          (Matrix.toLin' Ex_ab '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' Ex_ab '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Ex_ab⁻¹).transpose '' (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
          Ex_ab.mulVec (j2SkyFlagLineSec a b z) ∈ j2FlagLine π_w ∧
          Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹ ∈ j2FlagAnnLine κ_w ∧
          j3PullbackTwoForm Ex_ab (i3InfinityCov c) = i3InfinityCov c ∧
          j3PushforwardContraTwoForm Ex_ab (i3InfinityContra c) = i3InfinityContra c ∧
          ∀ v : MPt,
            j2FlagLinePairing (Ex_ab.mulVec (j2SkyFlagLineSec a b z))
              (Matrix.vecMul (j2SkyFlagAnnSec a b z) Ex_ab⁻¹) v =
            s_x * rayKodModel κ_w π_w v) := by
  intro g F γ ρ₀ R K T r Tm ι e φ A_LT P_LT L_F hD hr hrR h3r hTm hφ hA hP_diff hP_ode hLF_diff hLF_det
  dsimp only
  have hD' := hD
  obtain ⟨-, -, -, -, hball, hframe, hflow, hdir, hρ, -⟩ := hD'
  have hg2 : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hball y hy).1, (hball y hy).2.2⟩
  have hT_pos : 0 < T := by linarith
  have hTm_pos : 0 < Tm := by linarith
  have hyR : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c → ‖hitBase c w‖ < R :=
    fun c w hw => lt_of_lt_of_le hw.1 hrR
  have hkK : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c → ‖canonDir F c w‖ < K :=
    fun c w hw => hdir c (hitBase c w) (hitDir w) (hyR c w hw) hw.2.1 hw.2.2
  have hL_mul : ∀ y : Point, ‖y‖ < R → L_F y * (L_F y)⁻¹ = 1 := fun y hy =>
    Matrix.mul_nonsing_inv (L_F y) (isUnit_iff_ne_zero.2 (by rw [hLF_det y hy]; exact one_ne_zero))
  have hL_inv_mul : ∀ y : Point, ‖y‖ < R → (L_F y)⁻¹ * L_F y = 1 := fun y hy =>
    Matrix.nonsing_inv_mul (L_F y) (isUnit_iff_ne_zero.2 (by rw [hLF_det y hy]; exact one_ne_zero))
  have hLF_inv_diff : ∀ a b : Fin 4, DifferentiableOn ℂ (fun y => (L_F y)⁻¹ a b) (Metric.ball (0 : Point) R) :=
    j2_mat4_inv_diff Metric.isOpen_ball hLF_diff (fun y hy => hLF_det y (by simpa [Metric.mem_ball] using hy))
  -- (i) Raywise cocycle of P_LT derived from ODE uniqueness + affine-reparametrization covariance
  have hP_coc : ∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T →
      ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
      (P_LT x k τ).det = 1 ∧
      ∀ s : ℂ, ‖s‖ < T → ‖τ + a * s‖ < T →
        P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s) := by
    intro x k τ a hx hk hτ hy hk'
    have hode1 := hP_ode x k hx hk
    have htr1 : ∀ t ∈ Metric.ball (0 : ℂ) T, (A_LT (γ x k t) (deriv (γ x k) t)).trace = 0 := by
      intro t ht
      have ht' : ‖t‖ < T := by simpa [Metric.mem_ball] using ht
      exact (hA (γ x k t) (hρ x k t hx hk ht') (deriv (γ x k) t)).1
    have hdet_τ : (P_LT x k τ).det = 1 :=
      j2_det_eq_one_of_ode_trace_zero (convex_ball 0 T) hode1 htr1 τ (by simpa [Metric.mem_ball] using hτ)
    refine ⟨hdet_τ, ?_⟩
    intro s hs hτs
    let D₂ : Set ℂ := Metric.ball (0 : ℂ) T ∩ {u : ℂ | ‖τ + a * u‖ < T}
    have hD2_open : IsOpen D₂ :=
      Metric.isOpen_ball.inter (isOpen_lt
        (continuous_const.add (continuous_const.mul continuous_id)).norm continuous_const)
    have hD2_conv : Convex ℝ D₂ := (convex_ball 0 T).inter (j2_convex_aff τ a T)
    have h0D2 : (0 : ℂ) ∈ D₂ := ⟨Metric.mem_ball_self hT_pos, by simpa using hτ⟩
    have hmap : ∀ u ∈ D₂, τ + a * u ∈ Metric.ball (0 : ℂ) T := fun u hu => by
      simpa [Metric.mem_ball] using hu.2
    have hΓ2 : ∀ u ∈ D₂,
        A_LT (γ (γ x k τ) (a • deriv (γ x k) τ) u) (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) u) =
          a • A_LT (γ x k (τ + a * u)) (deriv (γ x k) (τ + a * u)) := by
      intro u hu
      have hu1 : ‖u‖ < T := by simpa [Metric.mem_ball] using hu.1
      have hre := hFR g γ ρ₀ R K T hg2 hflow hρ x k τ a hx hk hτ hy hk' u hu1 hu.2
      rw [hre.1, hre.2]
      exact (hA (γ x k (τ + a * u)) (hρ x k (τ + a * u) hx hk hu.2) (deriv (γ x k) (τ + a * u))).2 a
    have hodeH : J2IsRayMatrixODEOn D₂
        (fun u => A_LT (γ (γ x k τ) (a • deriv (γ x k) τ) u)
          (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) u))
        (fun u => P_LT (γ x k τ) (a • deriv (γ x k) τ) u) := by
      have hfull := hP_ode (γ x k τ) (a • deriv (γ x k) τ) hy hk'
      exact ⟨h0D2, hfull.2.1, fun u hu => hfull.2.2 u hu.1⟩
    have hrep := (j2_clause_1b_reparam (Metric.ball 0 T) D₂
      (fun t => A_LT (γ x k t) (deriv (γ x k) t))
      (fun u => A_LT (γ (γ x k τ) (a • deriv (γ x k) τ) u)
        (deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) u))
      (fun t => P_LT x k t) τ a (convex_ball 0 T) hD2_open hD2_conv
      h0D2 (by simpa [Metric.mem_ball] using hτ) hmap hode1 htr1 hΓ2).2.2
    exact (hrep _ hodeH s ⟨by simpa [Metric.mem_ball] using hs, hτs⟩).2
  -- Hit-atlas helper facts
  obtain ⟨hII, hMapsInv, hPhiInv⟩ := hInv g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hsp1, -, -⟩ := hSp g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hHT : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) (hitTime F γ Tm e φ i j w) := by
    intro i j w hw
    obtain ⟨hφU, s0, τ0, h0, -⟩ := hφ i j w hw
    obtain ⟨-, τs, hs⟩ := hsp1 i j w hw
    obtain ⟨s', ht'⟩ := Classical.epsilon_spec (p := fun τ : ℂ => ∃ s : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ) ⟨τ0, s0, h0⟩
    obtain ⟨-, -, hττ⟩ := hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w)
      _ _ _ _ hw.1 hφU hφU hs ht'
    rw [hττ] at hs
    exact hs
  -- (ii) Descended holomorphic SL_4(ℂ) cocycle on the hit atlas
  have hCocycle : J2IsDescendedLTBundleCocycle (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (j2RayLTTransition L_F F γ P_LT Tm e φ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j a b w₀ hw₀
      refine DifferentiableAt.differentiableWithinAt ?_
      obtain ⟨hOo, hφd⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j
      obtain ⟨τl, _sl, hτd, -, hev⟩ := hLT g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j w₀ hw₀
      have hEq : (fun w => j2RayLTTransition L_F F γ P_LT Tm e φ i j w a b) =ᶠ[𝓝 w₀]
          fun w => ((L_F (hitBase (e j) (φ i j w)))⁻¹ *
            P_LT (hitBase (e i) w) (canonDir F (e i) w) (τl w) *
            L_F (hitBase (e i) w)) a b := by
        filter_upwards [hev] with w hw
        obtain ⟨hwO, hhit⟩ := hw
        have hφU := (hφ i j w hwO).1
        have hht := hHT i j w hwO
        have hτeq := (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w)
          _ _ _ _ hwO.1 hφU hφU hhit hht).2.2
        simp only [j2RayLTTransition, hτeq]
      obtain ⟨-, hhit0⟩ := hev.self_of_nhds
      have hyi0 : ‖hitBase (e i) w₀‖ < R := hyR (e i) w₀ hw₀.1
      have hφU0 := (hφ i j w₀ hw₀).1
      have hyj0 : ‖hitBase (e j) (φ i j w₀)‖ < R := hyR (e j) (φ i j w₀) hφU0
      have hφw : DifferentiableAt ℂ (φ i j) w₀ := hφd.differentiableAt (hOo.mem_nhds hw₀)
      have hyiD : DifferentiableAt ℂ (hitBase (e i)) w₀ := j2_hitBase_diff (e i) w₀
      have hyjD : DifferentiableAt ℂ (fun w => hitBase (e j) (φ i j w)) w₀ :=
        (j2_hitBase_diff (e j) _).comp w₀ hφw
      have hFi : ∀ p q, DifferentiableAt ℂ (fun w => F (hitBase (e i) w) p q) w₀ := fun p q =>
        ((hframe.2 _ (mem_ball_zero_iff.mpr hyi0)).1 p q).differentiableAt.comp w₀ hyiD
      have hkD : DifferentiableAt ℂ (fun w => canonDir F (e i) w) w₀ := by
        rw [differentiableAt_pi]
        intro m
        simp only [canonDir, Matrix.mulVec, dotProduct, nullDir, hitDir]
        exact DifferentiableAt.fun_sum fun q _ => (hFi m q).mul
          (((j2_p1Spinor_diff (e i).1 3 q.1).mul (j2_p1Spinor_diff (e i).2 4 q.2)) w₀)
      have hLiD : ∀ p q, DifferentiableAt ℂ (fun w => L_F (hitBase (e i) w) p q) w₀ := fun p q =>
        ((hLF_diff p q).differentiableAt (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball] using hyi0))).comp w₀ hyiD
      have hLjInvD : ∀ p q, DifferentiableAt ℂ (fun w => (L_F (hitBase (e j) (φ i j w)))⁻¹ p q) w₀ :=
        fun p q =>
          ((hLF_inv_diff p q).differentiableAt (Metric.isOpen_ball.mem_nhds
            (by simpa [Metric.mem_ball] using hyj0))).comp w₀ hyjD
      have hpt : ((hitBase (e i) w₀, canonDir F (e i) w₀, τl w₀) : Point × Point × ℂ) ∈ flowDom R K T :=
        ⟨hyi0, hkK (e i) w₀ hw₀.1, lt_of_lt_of_le hhit0.1 hTm⟩
      have hPe : ∀ p q, DifferentiableAt ℂ
          (fun w => P_LT (hitBase (e i) w) (canonDir F (e i) w) (τl w) p q) w₀ := fun p q =>
        DifferentiableAt.comp (g := fun x' : Point × Point × ℂ => P_LT x'.1 x'.2.1 x'.2.2 p q)
          (f := fun w => ((hitBase (e i) w, canonDir F (e i) w, τl w) : Point × Point × ℂ)) w₀
          ((hP_diff p q).differentiableAt ((j2_flowDom_open R K T).mem_nhds hpt))
          (hyiD.prodMk (hkD.prodMk hτd))
      have hmul := j2_mat4_mul_diff (j2_mat4_mul_diff hLjInvD hPe) hLiD a b
      exact DifferentiableAt.congr_of_eventuallyEq hmul hEq
    · intro i j w hw
      have hφU := (hφ i j w hw).1
      have hht := hHT i j w hw
      have hPdet : (P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w)).det = 1 :=
        j2_det_eq_one_of_ode_trace_zero (convex_ball 0 T)
          (hP_ode _ _ (hyR _ w hw.1) (hkK _ w hw.1))
          (fun t ht => (hA _ (hρ _ _ t (hyR _ w hw.1) (hkK _ w hw.1)
            (by simpa [Metric.mem_ball] using ht)) _).1)
          _ (by simpa [Metric.mem_ball] using lt_of_lt_of_le hht.1 hTm)
      simp only [j2RayLTTransition, Matrix.det_mul, Matrix.det_nonsing_inv,
        hLF_det _ (hyR _ _ hφU), hLF_det _ (hyR _ w hw.1), hPdet]
      simp
    · intro i w hw
      have hwO : w ∈ hitOverlap F γ Tm r (e i) (e i) := by rw [(hII i).1]; exact hw
      have hφw : φ i i w = w := (hII i).2 w hw
      obtain ⟨h0, hd0, -⟩ := hflow.2 _ _ (hyR _ w hw) (hkK _ w hw)
      have hit0 : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e i) w 1 0 :=
        ⟨by rw [norm_zero]; exact hTm_pos, h0, by rw [hd0, one_smul]⟩
      have h1 := hHT i i w hwO
      rw [hφw] at h1
      have hτ0 : hitTime F γ Tm e φ i i w = 0 :=
        (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e i) w w w _ _ _ _ hw hw hw h1 hit0).2.2
      simp only [j2RayLTTransition, hφw, hτ0, (hP_ode _ _ (hyR _ w hw) (hkK _ w hw)).2.1,
        Matrix.mul_one, hL_inv_mul _ (hyR _ w hw)]
    · intro i j w hw hwij
      have hφ_inv : φ j i (φ i j w) = w := hPhiInv i j w hw
      have h1 := hHT i j w hw
      have h2 := hHT j i (φ i j w) hwij
      have h1U := (hφ i j w hw).1
      have h3 := hComp g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm (e i) (e j) (e i) w (φ i j w)
        (φ j i (φ i j w)) _ _ _ _ hw.1 h1U (by rw [hφ_inv]; exact hw.1) h1 h2
      rw [hφ_inv] at h3
      obtain ⟨h0, hd0, -⟩ := hflow.2 _ _ (hyR _ w hw.1) (hkK _ w hw.1)
      have hit0 : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e i) w 1 0 :=
        ⟨by rw [norm_zero]; exact hTm_pos, h0, by rw [hd0, one_smul]⟩
      have hτsum : hitTime F γ Tm e φ i j w +
          (hitSpeed F γ Tm e φ i j w)⁻¹ * hitTime F γ Tm e φ j i (φ i j w) = 0 :=
        (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e i) w w w _ _ _ _ hw.1 hw.1 hw.1 h3 hit0).2.2
      have hs1 := (hsp1 i j w hw).1
      obtain ⟨hτ1, hpos1, hvel1⟩ := h1
      have hcoc := (hP_coc _ _ _ (hitSpeed F γ Tm e φ i j w)⁻¹ (hyR _ w hw.1) (hkK _ w hw.1)
        (lt_of_lt_of_le hτ1 hTm) (by rw [hpos1]; exact hyR _ _ h1U)
        (by rw [hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul]; exact hkK _ _ h1U)).2
        (hitTime F γ Tm e φ j i (φ i j w)) (lt_of_lt_of_le h2.1 hTm) (lt_of_lt_of_le h3.1 hTm)
      have hP0 : P_LT (hitBase (e i) w) (canonDir F (e i) w) 0 = 1 :=
        (hP_ode _ _ (hyR _ w hw.1) (hkK _ w hw.1)).2.1
      rw [hpos1, hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul, hτsum, hP0] at hcoc
      simp only [j2RayLTTransition, hφ_inv]
      calc ((L_F (hitBase (e i) w))⁻¹ *
              P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j i (φ i j w)) *
              L_F (hitBase (e j) (φ i j w))) *
            ((L_F (hitBase (e j) (φ i j w)))⁻¹ *
              P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
              L_F (hitBase (e i) w))
          = (L_F (hitBase (e i) w))⁻¹ *
              P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j i (φ i j w)) *
              (L_F (hitBase (e j) (φ i j w)) * (L_F (hitBase (e j) (φ i j w)))⁻¹) *
              P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
              L_F (hitBase (e i) w) := by simp only [Matrix.mul_assoc]
        _ = (L_F (hitBase (e i) w))⁻¹ *
              (P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j i (φ i j w)) *
                P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w)) *
              L_F (hitBase (e i) w) := by
              rw [hL_mul _ (hyR _ _ h1U), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hcoc, Matrix.mul_one, hL_inv_mul _ (hyR _ w hw.1)]
    · intro i j k w hw hwjk hwik
      obtain ⟨-, hφc⟩ := hCy g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j k w hw hwjk
      have h1 := hHT i j w hw
      have h2 := hHT j k (φ i j w) hwjk
      have h1U := (hφ i j w hw).1
      have h2U := (hφ j k (φ i j w) hwjk).1
      have h3 := hComp g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm (e i) (e j) (e k) w (φ i j w)
        (φ j k (φ i j w)) _ _ _ _ hw.1 h1U h2U h1 h2
      have h4 := hHT i k w hwik
      rw [← hφc] at h4
      have hτik := (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e k) w _ _ _ _ _ _ hw.1 h2U h2U
        h4 h3).2.2
      have hs1 := (hsp1 i j w hw).1
      obtain ⟨hτ1, hpos1, hvel1⟩ := h1
      have hcoc := (hP_coc _ _ _ (hitSpeed F γ Tm e φ i j w)⁻¹ (hyR _ w hw.1) (hkK _ w hw.1)
        (lt_of_lt_of_le hτ1 hTm) (by rw [hpos1]; exact hyR _ _ h1U)
        (by rw [hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul]; exact hkK _ _ h1U)).2
        (hitTime F γ Tm e φ j k (φ i j w)) (lt_of_lt_of_le h2.1 hTm) (lt_of_lt_of_le h3.1 hTm)
      rw [hpos1, hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul, ← hτik] at hcoc
      simp only [j2RayLTTransition, hφc]
      calc ((L_F (hitBase (e k) (φ i k w)))⁻¹ *
              P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j k (φ i j w)) *
              L_F (hitBase (e j) (φ i j w))) *
            ((L_F (hitBase (e j) (φ i j w)))⁻¹ *
              P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
              L_F (hitBase (e i) w))
          = (L_F (hitBase (e k) (φ i k w)))⁻¹ *
              P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j k (φ i j w)) *
              (L_F (hitBase (e j) (φ i j w)) * (L_F (hitBase (e j) (φ i j w)))⁻¹) *
              P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
              L_F (hitBase (e i) w) := by simp only [Matrix.mul_assoc]
        _ = (L_F (hitBase (e k) (φ i k w)))⁻¹ *
              (P_LT (hitBase (e j) (φ i j w)) (canonDir F (e j) (φ i j w))
                (hitTime F γ Tm e φ j k (φ i j w)) *
                P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w)) *
              L_F (hitBase (e i) w) := by
              rw [hL_mul _ (hyR _ _ h1U), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (L_F (hitBase (e k) (φ i k w)))⁻¹ *
              P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i k w) *
              L_F (hitBase (e i) w) := by rw [hcoc]
  -- Helper: p1Spinor nonvanishing
  have hp1_ne : ∀ (a : Bool) (ζ : ℂ), p1Spinor a ζ ≠ 0 := by
    intro a ζ h
    have hh := congrFun h (p1Hat a)
    simp [p1Spinor] at hh
  have hp1_trans : ∀ (ζ : ℂ), ζ ≠ 0 → p1Spinor false ζ = ζ • p1Spinor true ζ⁻¹ := by
    intro ζ hζ; funext s; fin_cases s <;> simp [p1Spinor, p1Hat, hζ]
  -- (iii), (iv), (v)
  refine ⟨hP_coc, hCocycle, ?_, ?_, ?_⟩
  · -- (iii) Evaluation-at-x trivialization and curved-sky flag 𝒪(0,-1), 𝒪(-1,0)
    intro x hx
    have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
    obtain ⟨hBr_spec, hBr_diff⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
    set Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
      let br := skyBranch F γ Tm r x (a, b) z
      (L_F (hitBase (a, b) br.1))⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2 * L_F x
    set ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
      (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
    set α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
      Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
    have hEx_det : ∀ (a b : Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        (Ex a b z).det = 1 := by
      intro a b z hz1 hz2
      have hH := (hBr_spec x (a, b) z hx hz1 hz2).1
      obtain ⟨-, hKk, -, -⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (a, b) z hx hz1 hz2
      have hPdet : (P_LT x ((F x).mulVec (nullDir (a, b) z))
          (skyBranch F γ Tm r x (a, b) z).2.2).det = 1 :=
        j2_det_eq_one_of_ode_trace_zero (convex_ball 0 T) (hP_ode x _ hxR hKk)
          (fun t ht => (hA _ (hρ x _ t hxR hKk (by simpa [Metric.mem_ball] using ht)) _).1)
          _ (by simpa [Metric.mem_ball] using lt_of_lt_of_le hH.2.2.1 hTm)
      simp only [Ex, Matrix.det_mul, Matrix.det_nonsing_inv,
        hLF_det _ (hyR (a, b) _ hH.1), hLF_det x hxR, hPdet]
      simp
    have hEx_overlap : ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
        P1P1Same a b z a' b' z' →
        let i := e.symm (a, b)
        let j := e.symm (a', b')
        let w := (skyBranch F γ Tm r x (a, b) z).1
        let w' := (skyBranch F γ Tm r x (a', b') z').1
        w ∈ hitOverlap F γ Tm r (e i) (e j) ∧ φ i j w = w' ∧
        j2RayLTTransition L_F F γ P_LT Tm e φ i j w * Ex a b z = Ex a' b' z' ∧
        ∀ Z : Fin 4 → ℂ,
          (j2RayLTTransition L_F F γ P_LT Tm e φ i j w).mulVec ((Ex a b z).mulVec Z) =
            (Ex a' b' z').mulVec Z := by
      intro a b a' b' z z' hz1 hz2 hz1' hz2' hsame
      dsimp only
      set i := e.symm (a, b)
      set j := e.symm (a', b')
      have hei : e i = (a, b) := e.apply_symm_apply (a, b)
      have hej : e j = (a', b') := e.apply_symm_apply (a', b')
      set k := (F x).mulVec (nullDir (a, b) z)
      set k' := (F x).mulVec (nullDir (a', b') z')
      set w := (skyBranch F γ Tm r x (a, b) z).1
      set s := (skyBranch F γ Tm r x (a, b) z).2.1
      set τ := (skyBranch F γ Tm r x (a, b) z).2.2
      set w' := (skyBranch F γ Tm r x (a', b') z').1
      set s' := (skyBranch F γ Tm r x (a', b') z').2.1
      set τ' := (skyBranch F γ Tm r x (a', b') z').2.2
      have hGlue := (hGS g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x (a, b) (a', b')
        z z' hx hz1 hz2 hz1' hz2' hsame).1
      have hwO : w ∈ hitOverlap F γ Tm r (e i) (e j) := hGlue.1
      have hφw : φ i j w = w' := hGlue.2
      have hH := (hBr_spec x (a, b) z hx hz1 hz2).1
      have hH' := (hBr_spec x (a', b') z' hx hz1' hz2').1
      obtain ⟨-, hKk, -, hEst⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (a, b) z hx hz1 hz2
      obtain ⟨-, hKk', -, hEst'⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (a', b') z' hx hz1' hz2'
      obtain ⟨hτb, _, _, hsu, -⟩ := hEst w s τ hH
      obtain ⟨hτb', _, _, _, -⟩ := hEst' w' s' τ' hH'
      obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hH
      obtain ⟨hwC', _, hτT', hγτ', hdτ'⟩ := hH'
      obtain ⟨m, hm, hm16⟩ := j2_null_prop (a, b) (a', b') z z' hsame hz1' hz2'
      have hmpos : 0 < ‖m‖ := by linarith
      have hm0 : m ≠ 0 := norm_pos_iff.mp hmpos
      have hkm : k = m • k' := by simp only [k, k', hm, Matrix.mulVec_smul]
      obtain ⟨h0', hd0', -⟩ := hflow.2 x k' hxR hKk'
      have hq : ‖τ' / m‖ ≤ 10 / 3 * ‖x‖ := by
        rw [norm_div, div_le_iff₀ hmpos]; nlinarith [norm_nonneg x]
      have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; exact hT_pos
      have hmτ : m * (τ' / m) = τ' := by field_simp [hm0]
      have hτ'm_lt : ‖τ' / m‖ < T := by linarith [norm_nonneg x]
      have hτ'_lt : ‖τ'‖ < T := lt_of_lt_of_le hτT' hTm
      have hA_re := hFR g γ ρ₀ R K T hg2 hflow hρ x k' 0 m hxR hKk' hT0 (by rw [h0']; exact hxR)
        (by rw [hd0', ← hkm]; exact hKk) (τ' / m) hτ'm_lt (by rw [zero_add, hmτ]; exact hτ'_lt)
      rw [h0', hd0', ← hkm, zero_add, hmτ] at hA_re
      set tt := s * (τ' / m - τ)
      have hτtt : τ + s⁻¹ * tt = τ' / m := by
        dsimp only [tt]; rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]; ring
      have httb : ‖tt‖ ≤ 23 / 20 * (10 / 3 * ‖x‖ + 32 / 15 * ‖x‖) := by
        dsimp only [tt]; rw [norm_mul]
        exact mul_le_mul hsu ((norm_sub_le _ _).trans (add_le_add hq hτb)) (norm_nonneg _) (by norm_num)
      have htt_Tm : ‖tt‖ < Tm := by linarith [norm_nonneg x]
      have htt_T : ‖tt‖ < T := lt_of_lt_of_le htt_Tm hTm
      have hτ_T : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
      have hB_re := hFR g γ ρ₀ R K T hg2 hflow hρ x k τ s⁻¹ hxR hKk hτ_T
        (by rw [hγτ]; exact hyR (a, b) w hwC)
        (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]; exact hkK (a, b) w hwC)
        tt htt_T (by rw [hτtt]; exact hτ'm_lt)
      rw [hτtt, hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hB_re
      have hhit : canonHitAt F γ Tm (hitBase (a, b) w) (canonDir F (a, b) w) (a', b') w'
          (s⁻¹ * m * s') tt := by
        refine ⟨htt_Tm, ?_, ?_⟩
        · rw [hB_re.1, hA_re.1, hγτ']
        · rw [hB_re.2, hA_re.2, hdτ', smul_smul, smul_smul]
      have hht := hHT i j w hwO
      rw [hei, hej, hφw] at hht
      have hτ_eq : hitTime F γ Tm e φ i j w = tt :=
        (hU g F γ ρ₀ R K T r Tm hD hrR hTm (a, b) (a', b') w w' w' _ _ _ _ hwC hwC' hwC' hht hhit).2.2
      have hStepA := (hP_coc x k' 0 m hxR hKk' hT0 (by rw [h0']; exact hxR)
        (by rw [hd0', ← hkm]; exact hKk)).2 (τ' / m) hτ'm_lt (by rw [zero_add, hmτ]; exact hτ'_lt)
      have hPk'0 : P_LT x k' 0 = 1 := (hP_ode x k' hxR hKk').2.1
      rw [h0', hd0', ← hkm, zero_add, hmτ, hPk'0, Matrix.mul_one] at hStepA
      have hStepB := (hP_coc x k τ s⁻¹ hxR hKk hτ_T (by rw [hγτ]; exact hyR (a, b) w hwC)
        (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]; exact hkK (a, b) w hwC)).2
        tt htt_T (by rw [hτtt]; exact hτ'm_lt)
      rw [hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul, hτtt, hStepA] at hStepB
      have hMat : j2RayLTTransition L_F F γ P_LT Tm e φ i j w * Ex a b z = Ex a' b' z' := by
        simp only [j2RayLTTransition, Ex, hei, hej, hφw, hτ_eq]
        calc ((L_F (hitBase (a', b') w'))⁻¹ *
                P_LT (hitBase (a, b) w) (canonDir F (a, b) w) tt *
                L_F (hitBase (a, b) w)) *
              ((L_F (hitBase (a, b) w))⁻¹ * P_LT x k τ * L_F x)
            = (L_F (hitBase (a', b') w'))⁻¹ *
                P_LT (hitBase (a, b) w) (canonDir F (a, b) w) tt *
                (L_F (hitBase (a, b) w) * (L_F (hitBase (a, b) w))⁻¹) *
                P_LT x k τ * L_F x := by simp only [Matrix.mul_assoc]
          _ = (L_F (hitBase (a', b') w'))⁻¹ *
                (P_LT (hitBase (a, b) w) (canonDir F (a, b) w) tt * P_LT x k τ) *
                L_F x := by rw [hL_mul _ (hyR (a, b) w hwC), Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (L_F (hitBase (a', b') w'))⁻¹ * P_LT x k' τ' * L_F x := by rw [hStepB]
      refine ⟨hwO, hφw, hMat, fun Z => by rw [Matrix.mulVec_mulVec, hMat]⟩
    refine ⟨?_, hEx_overlap, ?_, ?_⟩
    · intro a b
      refine ⟨?_, ?_⟩
      · intro p q z₀ hz₀
        refine DifferentiableAt.differentiableWithinAt ?_
        have hopen_q : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
        have hbrD : DifferentiableAt ℂ (fun z : ℂ × ℂ => skyBranch F γ Tm r x (a, b) z) z₀ :=
          ((hBr_diff (a, b)).differentiableAt (hopen_q.mem_nhds ⟨hx, hz₀.1, hz₀.2⟩)).comp z₀
            ((differentiableAt_const x).prodMk differentiableAt_id)
        have hwD : DifferentiableAt ℂ (fun z : ℂ × ℂ => (skyBranch F γ Tm r x (a, b) z).1) z₀ :=
          differentiableAt_fst.comp z₀ hbrD
        have hτD : DifferentiableAt ℂ (fun z : ℂ × ℂ => (skyBranch F γ Tm r x (a, b) z).2.2) z₀ :=
          differentiableAt_snd.comp z₀ (differentiableAt_snd.comp z₀ hbrD)
        have hH0 := (hBr_spec x (a, b) z₀ hx hz₀.1 hz₀.2).1
        obtain ⟨-, hKk0, -, -⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (a, b) z₀ hx hz₀.1 hz₀.2
        have hyD : DifferentiableAt ℂ (fun z : ℂ × ℂ => hitBase (a, b) (skyBranch F γ Tm r x (a, b) z).1) z₀ :=
          (j2_hitBase_diff (a, b) _).comp z₀ hwD
        have hLInvD : ∀ u v : Fin 4, DifferentiableAt ℂ
            (fun z : ℂ × ℂ => (L_F (hitBase (a, b) (skyBranch F γ Tm r x (a, b) z).1))⁻¹ u v) z₀ :=
          fun u v => ((hLF_inv_diff u v).differentiableAt (Metric.isOpen_ball.mem_nhds
            (by simpa [Metric.mem_ball] using hyR (a, b) _ hH0.1))).comp z₀ hyD
        have hkD : DifferentiableAt ℂ (fun z : ℂ × ℂ => (F x).mulVec (nullDir (a, b) z)) z₀ := by
          rw [differentiableAt_pi]
          intro m
          simp only [Matrix.mulVec, dotProduct, nullDir]
          refine DifferentiableAt.fun_sum fun q _ => DifferentiableAt.const_mul ?_ _
          exact ((j2_p1Spinor_coord_diff a q.1 z₀.1).comp z₀ differentiableAt_fst).mul
            ((j2_p1Spinor_coord_diff b q.2 z₀.2).comp z₀ differentiableAt_snd)
        have hpt : ((x, (F x).mulVec (nullDir (a, b) z₀), (skyBranch F γ Tm r x (a, b) z₀).2.2) :
            Point × Point × ℂ) ∈ flowDom R K T :=
          ⟨hxR, hKk0, lt_of_lt_of_le hH0.2.2.1 hTm⟩
        have hPD : ∀ u v : Fin 4, DifferentiableAt ℂ
            (fun z : ℂ × ℂ => P_LT x ((F x).mulVec (nullDir (a, b) z))
              (skyBranch F γ Tm r x (a, b) z).2.2 u v) z₀ := fun u v =>
          DifferentiableAt.comp (g := fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 u v)
            (f := fun z : ℂ × ℂ => ((x, (F x).mulVec (nullDir (a, b) z),
              (skyBranch F γ Tm r x (a, b) z).2.2) : Point × Point × ℂ)) z₀
            ((hP_diff u v).differentiableAt ((j2_flowDom_open R K T).mem_nhds hpt))
            ((differentiableAt_const x).prodMk (hkD.prodMk hτD))
        exact j2_mat4_mul_diff (j2_mat4_mul_diff hLInvD hPD)
          (fun u v => differentiableAt_const (L_F x u v)) p q
      · intro z hz1 hz2
        have hdet := hEx_det a b z hz1 hz2
        have hEx_inv_mul : (Ex a b z)⁻¹ * Ex a b z = 1 :=
          Matrix.nonsing_inv_mul (Ex a b z) (isUnit_iff_ne_zero.2 (by rw [hdet]; exact one_ne_zero))
        have hEx_mul_inv : Ex a b z * (Ex a b z)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (Ex a b z) (isUnit_iff_ne_zero.2 (by rw [hdet]; exact one_ne_zero))
        have hli : LinearIndependent ℂ (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) := by
          have hcol : (fun m : Fin 4 => (Ex a b z).mulVec (j2SkyTrivialBasis m a b z)) = (Ex a b z).col := by
            funext m; simp [j2SkyTrivialBasis]
          rw [hcol]
          exact Matrix.linearIndependent_cols_of_det_ne_zero (by rw [hdet]; exact one_ne_zero)
        have hℓ_ne : ℓ_x a b z ≠ 0 := fun h0 =>
          j2_flagVec_ne_zero (hp1_ne b z.2) (by
            have h1 := congrArg (Ex a b z)⁻¹.mulVec h0
            simpa [ℓ_x, j2SkyFlagLineSec, Matrix.mulVec_mulVec, hEx_inv_mul] using h1)
        have hα_ne : α_x a b z ≠ 0 := fun h0 =>
          j2_flagCovec_ne_zero (hp1_ne a z.1) (by
            have h1 := congrArg (fun v => Matrix.vecMul v (Ex a b z)) h0
            simpa [α_x, j2SkyFlagAnnSec, Matrix.vecMul_vecMul, hEx_inv_mul] using h1)
        have hdot : dotProduct (α_x a b z) (ℓ_x a b z) = 0 := by
          dsimp only [α_x, ℓ_x]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hEx_inv_mul, Matrix.vecMul_one]
          exact j2_dotProduct_flagCovec_flagVec (p1Spinor a z.1) (p1Spinor b z.2)
        exact ⟨hdet, hli, hℓ_ne, hα_ne, hdot⟩
    · intro b z hz1l hz1u hz2u
      have hz1_pos : 0 < ‖z.1‖ := by linarith
      have hz1_ne : z.1 ≠ 0 := norm_pos_iff.mp hz1_pos
      have hz1inv_lt : ‖z.1⁻¹‖ < 5 / 4 := by
        rw [norm_inv, inv_lt_iff_one_lt_mul₀ hz1_pos]; linarith
      have hsame : P1P1Same false b z true b (z.1⁻¹, z.2) :=
        ⟨Or.inr ⟨by decide, hz1_ne, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨hwO, _, hMat, _⟩ := hEx_overlap false b true b z (z.1⁻¹, z.2) hz1u hz2u hz1inv_lt hz2u hsame
      have hEx_inv_rel : (Ex false b z)⁻¹ * (j2RayLTTransition L_F F γ P_LT Tm e φ
          (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1)⁻¹ =
          (Ex true b (z.1⁻¹, z.2))⁻¹ := by
        symm
        apply Matrix.inv_eq_left_inv
        have hTdet := hCocycle.2.1 _ _ _ hwO
        have hTinv : (j2RayLTTransition L_F F γ P_LT Tm e φ
            (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1)⁻¹ *
            j2RayLTTransition L_F F γ P_LT Tm e φ
              (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1 = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hTdet]; exact one_ne_zero))
        have hEinv : (Ex false b z)⁻¹ * Ex false b z = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hEx_det false b z hz1u hz2u]; exact one_ne_zero))
        rw [← hMat]
        calc ((Ex false b z)⁻¹ * (j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1)⁻¹) *
              (j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1 *
                Ex false b z)
            = (Ex false b z)⁻¹ * ((j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1)⁻¹ *
                j2RayLTTransition L_F F γ P_LT Tm e φ
                  (e.symm (false, b)) (e.symm (true, b)) (skyBranch F γ Tm r x (false, b) z).1) *
                Ex false b z := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hTinv, Matrix.mul_one, hEinv]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, hMat]; rfl
      · rw [Matrix.vecMul_vecMul, hEx_inv_rel]
        have hAnn : j2SkyFlagAnnSec false b z = z.1 • j2SkyFlagAnnSec true b (z.1⁻¹, z.2) := by
          simp only [j2SkyFlagAnnSec, hp1_trans z.1 hz1_ne, j2_flagCovec_smul]
        rw [hAnn, Matrix.smul_vecMul]
    · intro a z hz2l hz1u hz2u
      have hz2_pos : 0 < ‖z.2‖ := by linarith
      have hz2_ne : z.2 ≠ 0 := norm_pos_iff.mp hz2_pos
      have hz2inv_lt : ‖z.2⁻¹‖ < 5 / 4 := by
        rw [norm_inv, inv_lt_iff_one_lt_mul₀ hz2_pos]; linarith
      have hsame : P1P1Same a false z a true (z.1, z.2⁻¹) :=
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2_ne, rfl⟩⟩
      obtain ⟨hwO, _, hMat, _⟩ := hEx_overlap a false a true z (z.1, z.2⁻¹) hz1u hz2u hz1u hz2inv_lt hsame
      have hEx_inv_rel : (Ex a false z)⁻¹ * (j2RayLTTransition L_F F γ P_LT Tm e φ
          (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1)⁻¹ =
          (Ex a true (z.1, z.2⁻¹))⁻¹ := by
        symm
        apply Matrix.inv_eq_left_inv
        have hTdet := hCocycle.2.1 _ _ _ hwO
        have hTinv : (j2RayLTTransition L_F F γ P_LT Tm e φ
            (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1)⁻¹ *
            j2RayLTTransition L_F F γ P_LT Tm e φ
              (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1 = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hTdet]; exact one_ne_zero))
        have hEinv : (Ex a false z)⁻¹ * Ex a false z = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hEx_det a false z hz1u hz2u]; exact one_ne_zero))
        rw [← hMat]
        calc ((Ex a false z)⁻¹ * (j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1)⁻¹) *
              (j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1 *
                Ex a false z)
            = (Ex a false z)⁻¹ * ((j2RayLTTransition L_F F γ P_LT Tm e φ
                (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1)⁻¹ *
                j2RayLTTransition L_F F γ P_LT Tm e φ
                  (e.symm (a, false)) (e.symm (a, true)) (skyBranch F γ Tm r x (a, false) z).1) *
                Ex a false z := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hTinv, Matrix.mul_one, hEinv]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, hMat]
        have hLine : j2SkyFlagLineSec a false z = z.2 • j2SkyFlagLineSec a true (z.1, z.2⁻¹) := by
          simp only [j2SkyFlagLineSec, hp1_trans z.2 hz2_ne, j2_flagVec_smul]
        rw [hLine, Matrix.mulVec_smul]
      · rw [Matrix.vecMul_vecMul, hEx_inv_rel]; rfl
  · -- (iv) Hit-chart overlap flag preservation and line-pairing ℒ⁻¹ match
    intro i j w hw D c U_s V_s κ π hopen hconv hτD hspin hκ0 hπ0 hsol hode
    have hht := hHT i j w hw
    have hs_ne : hitSpeed F γ Tm e φ i j w ≠ 0 := (hsp1 i j w hw).1
    have hGτ : (L_F (γ (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w)))⁻¹ *
        P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
        L_F (hitBase (e i) w) = j2RayLTTransition L_F F γ P_LT Tm e φ i j w := by
      simp only [j2RayLTTransition, hht.2.1]
    have hres := j2_flag_transport_of_spinor_ode hi3a hopen hconv hτD hspin hκ0 hπ0 hs_ne
      (hp1_ne (e j).1 ((φ i j w) 3)) (hp1_ne (e j).2 ((φ i j w) 4)) hsol hode
    rw [hGτ] at hres
    simpa only [hitContactScale, inv_inv] using hres
  · -- (v) Curved-sky flag identification
    intro x a b z hx hz1 hz2 D c U_s V_s κ π hopen hconv hτD hspin hκ0 hπ0 hsol hode
    obtain ⟨hBr_spec, -⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
    have hH := (hBr_spec x (a, b) z hx hz1 hz2).1
    have hGτ : (L_F (γ x ((F x).mulVec (nullDir (a, b) z))
        (skyBranch F γ Tm r x (a, b) z).2.2))⁻¹ *
        P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ Tm r x (a, b) z).2.2 * L_F x =
        (L_F (hitBase (a, b) (skyBranch F γ Tm r x (a, b) z).1))⁻¹ *
          P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ Tm r x (a, b) z).2.2 * L_F x := by
      rw [hH.2.2.2.1]
    have hres := j2_flag_transport_of_spinor_ode hi3a hopen hconv hτD hspin hκ0 hπ0 hH.2.1
      (hp1_ne a ((skyBranch F γ Tm r x (a, b) z).1 3))
      (hp1_ne b ((skyBranch F γ Tm r x (a, b) z).1 4)) hsol hode
    rw [hGτ] at hres
    obtain ⟨⟨α, β, _, _, _, hMvec, hMcov⟩, hLimg, hHimg, hAimg, hIcov, hIcontra, hPair⟩ := hres
    refine ⟨hLimg, hHimg, hAimg, ?_, ?_, hIcov, hIcontra, hPair⟩
    · change ((L_F (hitBase (a, b) (skyBranch F γ Tm r x (a, b) z).1))⁻¹ *
        P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ Tm r x (a, b) z).2.2 * L_F x).mulVec
          (j2FlagVec (p1Spinor b z.2)) ∈ j2FlagLine (p1Spinor b ((skyBranch F γ Tm r x (a, b) z).1 4))
      rw [hMvec]
      exact Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_singleton _))
    · change Matrix.vecMul (j2FlagCovec (p1Spinor a z.1))
        ((L_F (hitBase (a, b) (skyBranch F γ Tm r x (a, b) z).1))⁻¹ *
          P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ Tm r x (a, b) z).2.2 * L_F x)⁻¹ ∈
          j2FlagAnnLine (p1Spinor a ((skyBranch F γ Tm r x (a, b) z).1 3))
      rw [hMcov]
      exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))

private theorem j2_clause_2 :
    ((∀ (c : ℂ) (κ π : Fin 2 → ℂ),
        (i3SpinConnBlock c (j2NullSolder κ π)).mulVec (j2FlagVec π) = 0 ∧
        Matrix.vecMul (j2FlagCovec κ) (i3SpinConnBlock c (j2NullSolder κ π)) = 0 ∧
        dotProduct (j2FlagCovec κ) (j2FlagVec π) = 0 ∧
        j2FlagLine π ≤ j2FlagHyperplane κ ∧
        (∀ v : MPt, j2FlagLinePairing (j2FlagVec π) (j2FlagCovec κ) v = rayKodModel κ π v)) ∧
     (∀ (D : Set ℂ) (c : ℂ) (U V : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (κ π : ℂ → Fin 2 → ℂ),
        J2IsSpinorParallelOn D U V κ π →
        let Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
          fun t => i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t))
        J2IsRayParallelVec D Γ (fun t => j2FlagVec (π t)) ∧
        J2IsRayParallelCovec D Γ (fun t => j2FlagCovec (κ t)) ∧
        ∀ t ∈ D, (Γ t).trace = 0 ∧ j2FlagLine (π t) ≤ j2FlagHyperplane (κ t)) ∧
     (∀ (κ π : Fin 2 → ℂ), κ ≠ 0 → π ≠ 0 →
        Module.finrank ℂ (j2FlagLine π) = 1 ∧
        Module.finrank ℂ (j2FlagHyperplane κ) = 3 ∧
        Module.finrank ℂ (j2FlagAnnLine κ) = 1 ∧
        j2FlagLine π ≤ j2FlagHyperplane κ ∧
        ∀ (a : ℂ), a ≠ 0 →
          j2FlagLine (a • π) = j2FlagLine π ∧
          j2FlagHyperplane (a • κ) = j2FlagHyperplane κ ∧
          j2FlagAnnLine (a • κ) = j2FlagAnnLine κ) ∧
     ((∀ (a b : Bool) (z : ℂ × ℂ),
        LinearIndependent ℂ (fun m : Fin 4 => j2SkyTrivialBasis m a b z) ∧
        j2SkyFlagLineSec a b z ≠ 0 ∧
        j2SkyFlagAnnSec a b z ≠ 0 ∧
        j2SkyFlagLineSec a b z ∈ j2FlagHyperplane (p1Spinor a z.1) ∧
        ∀ v : MPt,
          j2SkyNullCovecSec a b z v = rayKodModel (p1Spinor a z.1) (p1Spinor b z.2) v ∧
          j2SkyNullCovecSec a b z v = metricPair FixedTangent.metric (nullDir (a, b) z) v) ∧
      (∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 →
        j2SkyFlagLineSec false b z = j2SkyFlagLineSec true b (z.1⁻¹, z.2) ∧
        j2SkyFlagAnnSec false b z = z.1 • j2SkyFlagAnnSec true b (z.1⁻¹, z.2) ∧
        ∀ v : MPt, j2SkyNullCovecSec false b z v = z.1 * j2SkyNullCovecSec true b (z.1⁻¹, z.2) v) ∧
      (∀ (a : Bool) (z : ℂ × ℂ), z.2 ≠ 0 →
        j2SkyFlagLineSec a false z = z.2 • j2SkyFlagLineSec a true (z.1, z.2⁻¹) ∧
        j2SkyFlagAnnSec a false z = j2SkyFlagAnnSec a true (z.1, z.2⁻¹) ∧
        ∀ v : MPt, j2SkyNullCovecSec a false z v = z.2 * j2SkyNullCovecSec a true (z.1, z.2⁻¹) v))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c κ π
    exact ⟨j2_spinConn_mulVec_flagVec c κ π, j2_flagCovec_vecMul_spinConn c κ π,
      j2_dotProduct_flagCovec_flagVec κ π, j2_flagLine_le_flagHyperplane κ π,
      j2_flagLinePairing_eq_rayKodModel κ π⟩
  · intro D c U V κ π hpar
    dsimp only
    refine ⟨?_, ?_, fun t ht =>
      ⟨j2_trace_i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t)) (hpar.1 t ht).1 (hpar.1 t ht).2,
        j2_flagLine_le_flagHyperplane (κ t) (π t)⟩⟩
    · intro t ht i
      have hVtr : V t 0 0 + V t 1 1 = 0 := by
        simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
          using (hpar.1 t ht).2
      have hπ0 := (hpar.2 t ht 0).2
      have hπ1 := (hpar.2 t ht 1).2
      have hdiag_v : (i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t))).mulVec (j2FlagVec (π t)) =
          (i3DiagSpinConn (U t) (V t)).mulVec (j2FlagVec (π t)) := by
        rw [i3FullLTConn, Matrix.add_mulVec, j2_spinConn_mulVec_flagVec, add_zero]
      rw [hdiag_v]
      fin_cases i
      · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
          hasDerivAt_const t (0 : ℂ)
      · simpa [j2FlagVec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
          hasDerivAt_const t (0 : ℂ)
      · have hd : HasDerivAt (fun u => j2FlagVec (π u) 2) (-((V t).mulVec (π t)) 1) t := by
          have hfun : (fun u => j2FlagVec (π u) 2) = fun u => π u 1 := by
            funext u
            simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two]
          rw [hfun]; exact hπ1
        refine hd.congr_deriv ?_
        change -((V t).mulVec (π t) 1) = -((i3DiagSpinConn (U t) (V t)).mulVec (j2FlagVec (π t)) 2)
        simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -(π t 1) * hVtr
      · have hd : HasDerivAt (fun u => j2FlagVec (π u) 3) (-(-((V t).mulVec (π t)) 0)) t := by
          have hfun : (fun u => j2FlagVec (π u) 3) = fun u => -(π u 0) := by
            funext u
            simp [j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two]
          rw [hfun]; exact hπ0.neg
        refine hd.congr_deriv ?_
        change - -((V t).mulVec (π t) 0) = -((i3DiagSpinConn (U t) (V t)).mulVec (j2FlagVec (π t)) 3)
        simp [i3DiagSpinConn, i3Block4, j2FlagVec, i3TwistorCol, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination (π t 0) * hVtr
    · intro t ht i
      have hUtr : U t 0 0 + U t 1 1 = 0 := by
        simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
          using (hpar.1 t ht).1
      have hκ0 := (hpar.2 t ht 0).1
      have hκ1 := (hpar.2 t ht 1).1
      have hdiag_c : Matrix.vecMul (j2FlagCovec (κ t))
            (i3FullLTConn c (U t) (V t) (j2NullSolder (κ t) (π t))) =
          Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U t) (V t)) := by
        rw [i3FullLTConn, Matrix.vecMul_add, j2_flagCovec_vecMul_spinConn, add_zero]
      rw [hdiag_c]
      fin_cases i
      · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 0) (-((U t).mulVec (κ t)) 1) t := by
          have hfun : (fun u => j2FlagCovec (κ u) 0) = fun u => κ u 1 := by
            funext u
            simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two]
          rw [hfun]; exact hκ1
        refine hd.congr_deriv ?_
        change -((U t).mulVec (κ t) 1) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U t) (V t)) 0
        simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -(κ t 1) * hUtr
      · have hd : HasDerivAt (fun u => j2FlagCovec (κ u) 1) (-(-((U t).mulVec (κ t)) 0)) t := by
          have hfun : (fun u => j2FlagCovec (κ u) 1) = fun u => -(κ u 0) := by
            funext u
            simp [j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ, i3SympJOver, Matrix.mulVec,
              dotProduct, Fin.sum_univ_two]
          rw [hfun]; exact hκ0.neg
        refine hd.congr_deriv ?_
        change - -((U t).mulVec (κ t) 0) = Matrix.vecMul (j2FlagCovec (κ t)) (i3DiagSpinConn (U t) (V t)) 1
        simp [i3DiagSpinConn, i3Block4, j2FlagCovec, i3TwistorCol, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination (κ t 0) * hUtr
      · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
          hasDerivAt_const t (0 : ℂ)
      · simpa [j2FlagCovec, i3TwistorCol, i3DiagSpinConn, i3Block4, j2LowerSpinor, i3SympJ,
          i3SympJOver, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] using
          hasDerivAt_const t (0 : ℂ)
  · intro κ π hκ hπ
    refine ⟨finrank_span_singleton (j2_flagVec_ne_zero hπ), j2_finrank_flagHyperplane hκ,
      finrank_span_singleton (j2_flagCovec_ne_zero hκ), j2_flagLine_le_flagHyperplane κ π, ?_⟩
    intro a ha
    refine ⟨?_, ?_, ?_⟩
    · rw [j2FlagLine, j2_flagVec_smul]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ha) (j2FlagVec π)
    · ext v
      rw [j2_mem_flagHyperplane_iff, j2_mem_flagHyperplane_iff, j2_flagCovec_smul,
        smul_dotProduct, smul_eq_mul, mul_eq_zero]
      exact ⟨fun h => h.resolve_left ha, fun h => Or.inr h⟩
    · rw [j2FlagAnnLine, j2_flagCovec_smul]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ha) (j2FlagCovec κ)
  · have hp1_ne : ∀ (a : Bool) (ζ : ℂ), p1Spinor a ζ ≠ 0 := by
      intro a ζ h
      have hh := congrFun h (p1Hat a)
      simp [p1Spinor] at hh
    have hp1_trans : ∀ (ζ : ℂ), ζ ≠ 0 → p1Spinor false ζ = ζ • p1Spinor true ζ⁻¹ := by
      intro ζ hζ; funext s; fin_cases s <;> simp [p1Spinor, p1Hat, mul_inv_cancel₀ hζ]
    refine ⟨?_, ?_, ?_⟩
    · intro a b z
      have hli : LinearIndependent ℂ (fun m : Fin 4 => j2SkyTrivialBasis m a b z) := by
        convert (Pi.basisFun ℂ (Fin 4)).linearIndependent using 1
        funext m
        simp [j2SkyTrivialBasis, Pi.basisFun_apply]
      refine ⟨hli,
        j2_flagVec_ne_zero (hp1_ne b z.2), j2_flagCovec_ne_zero (hp1_ne a z.1), ?_, ?_⟩
      · rw [j2_mem_flagHyperplane_iff]
        exact j2_dotProduct_flagCovec_flagVec (p1Spinor a z.1) (p1Spinor b z.2)
      · intro v
        have h1 := j2_flagLinePairing_eq_rayKodModel (p1Spinor a z.1) (p1Spinor b z.2) v
        exact ⟨h1, h1.trans (j2_rayKodModel_eq_metricPair (p1Spinor a z.1) (p1Spinor b z.2) v)⟩
    · intro b z hz1
      have hA : j2SkyFlagAnnSec false b z = z.1 • j2SkyFlagAnnSec true b (z.1⁻¹, z.2) := by
        unfold j2SkyFlagAnnSec; rw [hp1_trans z.1 hz1, j2_flagCovec_smul]
      refine ⟨rfl, hA, fun v => ?_⟩
      unfold j2SkyNullCovecSec
      rw [hA, show j2SkyFlagLineSec false b z = j2SkyFlagLineSec true b (z.1⁻¹, z.2) from rfl]
      simp [j2FlagLinePairing, mul_assoc]
      ring
    · intro a z hz2
      have hL : j2SkyFlagLineSec a false z = z.2 • j2SkyFlagLineSec a true (z.1, z.2⁻¹) := by
        unfold j2SkyFlagLineSec; rw [hp1_trans z.2 hz2, j2_flagVec_smul]
      refine ⟨hL, rfl, fun v => ?_⟩
      unfold j2SkyNullCovecSec
      rw [hL, show j2SkyFlagAnnSec a false z = j2SkyFlagAnnSec a true (z.1, z.2⁻¹) from rfl]
      simp [j2FlagLinePairing]
      ring

private theorem j2_null_span_top (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (M : Matrix Index Index ℂ) (hMsym : ∀ a b : Index, M a b = M b a) (hMdet : M.det ≠ 0) :
    Submodule.span ℂ {v : Point | metricPair M v v = 0} = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let L : Point →ₗ[ℂ] (Fin 6 → ℂ) := (LinearMap.single ℂ (fun _ : Fin 6 => ℂ) 0).comp φ
  have hL_all := hi3b.2.2.1.1 M L hMsym hMdet fun v hv => by
    have hmem : v ∈ LinearMap.ker φ := hφ_zero (Submodule.subset_span hv)
    simp [L, LinearMap.mem_ker.1 hmem]
  apply hφ_ne
  apply LinearMap.ext
  intro v
  simpa [L] using congrFun (hL_all v) 0

private theorem j2_clause_3c
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h54 : T_5_4_normal_tractor_prolongation_v1)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (ι : Type) (D : I2ProjectiveInfinityData ι) (hReg : J2IsRegularAffineDomain D) :
    let C := i2ToCalibratedAffine D
    ∃ g : MetricField,
      CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric ∧
      (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] g) ∧
      ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = D.e0 →
        let gAux := normalRescaledMetric g ω
        let I := normalProlongationI gAux ω
        let Λ := normalProlongationLambda gAux ω 0
        (∀ᶠ x in 𝓝 (0 : Point),
          (J2IsSkyRayParallelAt C gAux I x ↔ J2IsNullRayParallelAt gAux I x) ∧
          (J2IsNullRayParallelAt gAux I x ↔ ∀ v : Point, normalTractorD gAux I x v = 0)) ∧
        (I2IsAdmittedProjectiveInfinity Λ D ↔
          ∀ᶠ x in 𝓝 (0 : Point), J2IsSkyRayParallelAt C gAux I x) ∧
        (I2IsAdmittedProjectiveInfinity Λ D ↔
          ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) ∧
        (I2IsAdmittedProjectiveInfinity Λ D ↔
          I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0) := by
  dsimp only
  let C := i2ToCalibratedAffine D
  rcases hReg with ⟨hTorsor, hSkyInc, hRul1, hRul2, hAffTor, hLift, he0_ne, hbeta0_ne, hroot, hMark⟩
  obtain ⟨⟨g, hrec, hg0⟩, huniq, hgeo⟩ := h57d.2.2.1.2.1 ι C hSkyInc hAffTor hLift hMark
  refine ⟨g, hrec, hg0, fun g' hrec' => huniq g' g hrec' hrec, ?_⟩
  intro ω hω hω0
  let gAux := normalRescaledMetric g ω
  let I := normalProlongationI gAux ω
  let Λ := normalProlongationLambda gAux ω 0
  obtain ⟨W_geo, hW_geo, _, hTSG_ric, hTSG_ex⟩ := hgeo g hrec
  obtain ⟨W_hol, hW_hol, hQhol⟩ := hSkyInc.2.2.1
  have hω_ne : ∀ᶠ x in 𝓝 (0 : Point), ω x ≠ 0 :=
    hω.continuousAt.eventually_ne (by rw [hω0]; exact he0_ne)
  have hgAux_an : ∀ i j : Index, AnalyticAt ℂ (fun y => gAux y i j) 0 := fun i j =>
    (hω.pow 2).fun_mul (hrec.1 i j)
  have hgAux_sym : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j : Index, gAux y i j = gAux y j i :=
    hrec.2.mono fun y hy i j => by simp [gAux, normalRescaledMetric, hy.1 i j]
  have hgAux0 : gAux 0 = (D.e0 ^ 2) • FixedTangent.metric := by
    ext a b; simp [gAux, normalRescaledMetric, hω0, hg0]
  have hgAux_det0 : (gAux 0).det ≠ 0 := by
    rw [hgAux0, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin]
    have hmdet : FixedTangent.metric.det ≠ 0 := by
      have := hrec.2.self_of_nhds.2.1; rwa [hg0] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 he0_ne)) hmdet
  have hgAux_det_ev : ∀ᶠ x in 𝓝 (0 : Point), (gAux x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det gAux hgAux_an).continuousAt.eventually_ne hgAux_det0
  have hSky_iff_ev : ∀ᶠ x in 𝓝 (0 : Point),
      (J2IsSkyRayParallelAt C gAux I x ↔ J2IsNullRayParallelAt gAux I x) ∧
      (J2IsNullRayParallelAt gAux I x ↔ ∀ v : Point, normalTractorD gAux I x v = 0) := by
    filter_upwards [hW_geo, hW_hol, hSkyInc.2.2.2, hrec.2, hω_ne, hgAux_det_ev, hgAux_sym] with
      x hxW hxHol hxSky hxRec hxω hxDet hxSym
    have hnull_eq : ∀ v : Point, metricPair (gAux x) v v = 0 ↔ metricPair (g x) v v = 0 := by
      intro v
      have hpair : metricPair (gAux x) v v = ω x ^ 2 * metricPair (g x) v v := by
        simp [gAux, normalRescaledMetric, metricPair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hpair, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (pow_ne_zero 2 hxω), fun h => Or.inr h⟩
    have h1 : J2IsSkyRayParallelAt C gAux I x ↔ J2IsNullRayParallelAt gAux I x := by
      constructor
      · intro hSky v hv
        by_cases hv0 : v = 0
        · subst hv0
          have hIn0 : AtlasInChart C.O (C.Q x false false (0, 0)) (C.Q x false false (0, 0)).1 :=
            (hxSky.1 false false (0, 0) false false (0, 0)
              ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
          exact hSky false false (0, 0) (C.Q x false false (0, 0)).1 hIn0 0 0 (map_zero _)
        · obtain ⟨i, zc, ab1, ab2, gamma, z, e, f, Dom, Sgr, lam, hlam, h0Dom, hg0_eq, hdg0, hTSG⟩ :=
            hTSG_ex x hxW v hv0 ((hnull_eq v).mp hv)
          have hIn0 : AtlasInChart C.O (C.Q x ab1 ab2 (z 0)) i := by
            rw [← hg0_eq]; exact (hTSG.2.2.2.2.2.2 0 h0Dom).1
          have hQ_at := j2_diffAt_atlasCoord_Q C hSkyInc.1 ab1 ab2 (hQhol ab1 ab2) hxHol (z 0) i hIn0
          have hg_diff : DifferentiableAt ℂ gamma 0 :=
            hTSG.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds h0Dom)
          have hz_diff : DifferentiableAt ℂ z 0 :=
            hTSG.2.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds h0Dom)
          have hcomp_d : HasDerivAt (fun u => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i)
              (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
                (x, z 0) (lam • v, deriv z 0)) 0 := by
            have hpair_fd : HasFDerivAt (fun u => (gamma u, z u))
                ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (lam • v)).prod
                  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv z 0))) 0 := by
              rw [← hdg0]
              exact hg_diff.hasDerivAt.hasFDerivAt.prodMk hz_diff.hasDerivAt.hasFDerivAt
            have hQ_at' : HasFDerivAt
                (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
                (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
                  (x, z 0)) (gamma 0, z 0) := by
              rw [hg0_eq]; exact hQ_at.hasFDerivAt
            have hcomp0 := (hQ_at'.comp (0 : ℂ) hpair_fd).hasDerivAt
            refine hcomp0.congr_deriv ?_
            simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.smulRight_apply]
          have hconst_d : HasDerivAt (fun u => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i) 0 0 :=
            (hasDerivAt_const (0 : ℂ) zc).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hTSG.2.2.1.mem_nhds h0Dom) fun u hu => (hTSG.2.2.2.2.2.2 u hu).2.1)
          have hker := hcomp_d.unique hconst_d
          have hDlam := hSky ab1 ab2 (z 0) i hIn0 (lam • v) (deriv z 0) hker
          have hDsmul : normalTractorD gAux I x (lam • v) = lam • normalTractorD gAux I x v := by
            unfold normalTractorD normalCovariantDerivative christoffelAction metricPair
            funext q
            fin_cases q <;>
              simp [trVec, trUnIdx, map_smul, Matrix.mulVec, dotProduct, Finset.mul_sum,
                Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_sub, mul_add]
          rw [hDsmul] at hDlam
          exact (smul_eq_zero.mp hDlam).resolve_left hlam
      · intro hNull ab1 ab2 z i hin v w hker
        have hQ_at := j2_diffAt_atlasCoord_Q C hSkyInc.1 ab1 ab2 (hQhol ab1 ab2) hxHol z i hin
        exact hNull v ((hnull_eq v).mpr (j2_sky_ker_dq_null C g x ab1 ab2 z i hxSky
          hQ_at (hxRec.2.2 ab1 ab2 z i hin) hin v w hker))
    exact ⟨h1, hi3b.2.2.1.2 gAux I x hxSym hxDet⟩
  have hAdm_to_par : I2IsAdmittedProjectiveInfinity Λ D →
      I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 := by
    intro hAdm
    obtain ⟨gE, _, huniqE, _, hfwd⟩ := hi3b.1.2.2.1 Λ ι C hAdm.2
    have hge_eq : g =ᶠ[𝓝 (0 : Point)] gE := huniqE g hrec
    have hgAux_eq : gAux =ᶠ[𝓝 (0 : Point)] normalRescaledMetric gE ω :=
      hge_eq.mono fun y hy => by unfold gAux normalRescaledMetric; rw [hy]
    have hI_eq : I =ᶠ[𝓝 (0 : Point)] normalProlongationI (normalRescaledMetric gE ω) ω :=
      (eventually_eventually_nhds.2 hgAux_eq).mono fun _ hy => j2_normalProlongationI_congr hy
    have htrE := (hfwd ω hω hω0).1
    refine ⟨hgAux_an, hgAux_sym, hgAux_det0, he0_ne, hbeta0_ne, hroot, hgAux0,
      j2_analyticAt_normalProlongationI gAux ω 0 hgAux_an hgAux_det0 hω, hω0, ?_, ?_⟩
    · filter_upwards [eventually_eventually_nhds.2 hgAux_eq, eventually_eventually_nhds.2 hI_eq,
        htrE.2.2.2.2.2.2.2.2.2.1] with x hxg hxI hxpar v
      rw [j2_normalTractorD_congr hxg hxI v]
      exact hxpar v
    · filter_upwards [hgAux_eq, hI_eq, htrE.2.2.2.2.2.2.2.2.2.2] with x hxg hxI hxnorm
      rw [hxg, hxI]
      exact hxnorm
  have hPar_to_Adm : (∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0) →
      I2IsAdmittedProjectiveInfinity Λ D ∧ I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 := by
    intro hpar_ev
    have hgAux_an_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j : Index, AnalyticAt ℂ (fun y => gAux y i j) x := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hgAux_an i j).eventually_analyticAt
    have htf_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index,
        normalTraceFreeHessianSchouten gAux ω x a b = 0 := by
      filter_upwards [hpar_ev, hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt] with x hxpar hxan hxdet hxsym hxω
      exact j2_traceFree_of_parallel_prolongation gAux ω x hxan hxdet hxsym hxω hxpar
    have hlam_fd_ev : ∀ᶠ x in 𝓝 (0 : Point), fderiv ℂ (normalProlongationLambda gAux ω) x = 0 := by
      filter_upwards [hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt, eventually_eventually_nhds.2 htf_ev] with
        x hxan hxdet hxsym hxω hxtf
      ext v
      exact (h54.1 gAux ω x hxan hxdet hxsym hxω hxtf).2 v
    have hlam_an : AnalyticAt ℂ (normalProlongationLambda gAux ω) 0 := by
      have hI_an := j2_analyticAt_normalProlongationI gAux ω 0 hgAux_an hgAux_det0 hω
      have hμ_an := fun m => j2_analyticAt_normalGradient gAux ω 0 hgAux_an hgAux_det0 hω m
      have hρ_an : AnalyticAt ℂ (normalProlongationRho gAux ω) 0 := by
        have h5 := ((ContinuousLinearMap.proj (5 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt _).comp hI_an
        exact h5.congr (Filter.Eventually.of_forall fun y => by simp [normalProlongationI, trVec])
      unfold normalProlongationLambda metricPair Matrix.mulVec dotProduct
      exact analyticAt_const.fun_mul
        (((analyticAt_const.fun_mul hω).fun_mul hρ_an).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
            (hμ_an a).fun_mul
              (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hgAux_an a b).fun_mul (hμ_an b))))
    obtain ⟨rL, hrL, hball_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      (hlam_fd_ev.and hlam_an.eventually_analyticAt)
    have hlam_ev : ∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hrL) fun x hx =>
        (convex_ball (0 : Point) rL).is_const_of_fderivWithin_eq_zero
          (fun y hy => (hball_sub y hy).2.differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [((hball_sub y hy).2.differentiableAt.hasFDerivAt.hasFDerivWithinAt
              (s := Metric.ball 0 rL)).fderivWithin (Metric.isOpen_ball.uniqueDiffOn y hy),
              (hball_sub y hy).1])
          hx (Metric.mem_ball_self hrL)
    have hnorm_ev : ∀ᶠ x in 𝓝 (0 : Point), trFormAt (gAux x) (I x) (I x) = -Λ / 3 :=
      hlam_ev.mono fun x hx => by rw [h54.2.1 gAux ω x, hx]
    have hI3 : I3IsCalibratedParallelNormalTractor Λ gAux I D.e0 D.beta0 :=
      ⟨hgAux_an, hgAux_sym, hgAux_det0, he0_ne, hbeta0_ne, hroot, hgAux0,
        j2_analyticAt_normalProlongationI gAux ω 0 hgAux_an hgAux_det0 hω, hω0, hpar_ev, hnorm_ev⟩
    have hgBack_eq : normalRescaledMetric gAux (fun y => (ω y)⁻¹) =ᶠ[𝓝 (0 : Point)] g := by
      filter_upwards [hω_ne] with y hy
      ext a b
      simp only [gAux, normalRescaledMetric, Matrix.smul_apply, smul_eq_mul]
      have : (ω y)⁻¹ ^ 2 * (ω y) ^ 2 = 1 := by field_simp [hy]
      calc (ω y)⁻¹ ^ 2 * (ω y ^ 2 * g y a b) = ((ω y)⁻¹ ^ 2 * ω y ^ 2) * g y a b := by ring
        _ = g y a b := by rw [this, one_mul]
    have hEin_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c : Index,
        normalSchouten g x b c = (Λ / 6) * g x b c ∧
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c := by
      filter_upwards [hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt, hω_ne, htf_ev, hlam_ev,
        eventually_eventually_nhds.2 hgBack_eq] with
        x hxan hxdet hxsym hxω hxωne hxtf hxlam hxgback
      intro b c
      have h5 := h54.2.2.2.2.1 gAux ω x hxan hxdet hxsym hxω hxωne hxtf b c
      rw [hxlam, hxgback.self_of_nhds] at h5
      exact ⟨(congrArg (fun M : Matrix Index Index ℂ => M b c)
        (j2_normalSchouten_congr hxgback)).symm.trans h5.1,
        (j2_ricci_congr hxgback b c).symm.trans h5.2⟩
    have hProjExt : IsCalibratedAffineProjectiveExt C := by
      let W0 : Set MPt := W_geo ∩ W_hol ∩ {x | IsSkyAt C.O C.phi C.alpha C.c C.Q x} ∩
        {x | (∀ p q, g x p q = g x q p) ∧ (g x).det ≠ 0 ∧
          ∀ ab1 ab2 z i, AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            ∀ v w, fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
              (x, z) (v, w) = 0 → ∀ u, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u} ∩
        {x | ∀ b c, normalSchouten g x b c = (Λ / 6) * g x b c ∧
          WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c}
      have hW_mem : W0 ∈ 𝓝 (0 : MPt) :=
        Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hW_geo hW_hol)
          hSkyInc.2.2.2) hrec.2) hEin_ev
      refine ⟨interior W0, interior_mem_nhds.mpr hW_mem, ?_⟩
      intro i zc ab1 ab2 gamma z e f Dom Sgr hTSG
      dsimp only
      have hsch_pt : ∀ u ∈ Dom, gamma u ∈ interior W0 →
          AnalyticAt ℂ (fun s => C.tau (gamma s) ab1 ab2 (z s) i) u ∧
          deriv (fun s => C.tau (gamma s) ab1 ab2 (z s) i) u ≠ 0 ∧
          scalarSchwarzian (fun s => C.tau (gamma s) ab1 ab2 (z s) i) u = 2 * opticalPotential Sgr u := by
        intro u hu hgu
        have hmem := interior_subset hgu
        have h3d := hTSG_ric i zc ab1 ab2 gamma z e f Dom Sgr hTSG u hu hmem.1.1.1.1
        have hIn_u : AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i := (hTSG.2.2.2.2.2.2 u hu).1
        have hQ_at := j2_diffAt_atlasCoord_Q C hSkyInc.1 ab1 ab2 (hQhol ab1 ab2) hmem.1.1.1.2 (z u) i hIn_u
        have hg_diff : DifferentiableAt ℂ gamma u :=
          hTSG.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds hu)
        have hz_diff : DifferentiableAt ℂ z u :=
          hTSG.2.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds hu)
        have hcomp_d : HasDerivAt (fun s => atlasCoord C.phi (C.Q (gamma s) ab1 ab2 (z s)) i)
            (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
              (gamma u, z u) (deriv gamma u, deriv z u)) u := by
          have hcomp0 := (hQ_at.hasFDerivAt.comp u
            (hg_diff.hasDerivAt.hasFDerivAt.prodMk hz_diff.hasDerivAt.hasFDerivAt)).hasDerivAt
          refine hcomp0.congr_deriv ?_
          simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.toSpanSingleton_apply]
        have hconst_d : HasDerivAt (fun s => atlasCoord C.phi (C.Q (gamma s) ab1 ab2 (z s)) i) 0 u :=
          (hasDerivAt_const u zc).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hTSG.2.2.1.mem_nhds hu) fun s hs => (hTSG.2.2.2.2.2.2 s hs).2.1)
        have hker := hcomp_d.unique hconst_d
        have hnull := j2_sky_ker_dq_null C g (gamma u) ab1 ab2 (z u) i hmem.1.1.2 hQ_at
          (hmem.1.2.2.2 ab1 ab2 (z u) i hIn_u) hIn_u (deriv gamma u) (deriv z u) hker
        have hric0 : metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
            (gamma u))) (deriv gamma u) (deriv gamma u) = 0 := by
          have hrmat : Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (gamma u)) =
              Λ • g (gamma u) := by ext a b; exact (hmem.2 a b).2
          rw [hrmat]
          simp [metricPair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            show dotProduct (deriv gamma u) ((g (gamma u)).mulVec (deriv gamma u)) = 0 from hnull]
        rw [hric0, neg_zero] at h3d
        exact ⟨h3d.1, h3d.2.1, sub_eq_zero.mp h3d.2.2⟩
      intro u0 hu0 hgu0
      have h0 := hsch_pt u0 hu0 hgu0
      refine ⟨h0.1, h0.2.1, h0.2.2, ?_⟩
      intro y1 y2 hy1 hy2 hy1_ne hW0
      have hkap_an := j2_analyticAt_opticalPotential_of_TSG hTSG hu0
      obtain ⟨hw_an, hw_dne, hw_ev⟩ :=
        h57d.1.2.2.2 (opticalPotential Sgr) y1 y2 Dom u0 hu0 hkap_an hy1 hy2 hy1_ne hW0
      have hsch_ev : ∀ᶠ u in 𝓝 u0,
          scalarSchwarzian (fun s => C.tau (gamma s) ab1 ab2 (z s) i) u =
            2 * opticalPotential Sgr u := by
        have hW_pre : gamma ⁻¹' interior W0 ∈ 𝓝 u0 :=
          (hTSG.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds hu0)).continuousAt.preimage_mem_nhds
            (isOpen_interior.mem_nhds hgu0)
        filter_upwards [hTSG.2.2.1.mem_nhds hu0, hW_pre] with u hu hgu
        exact (hsch_pt u hu hgu).2.2
      exact (h57d.1.2.2.1 (fun s => C.tau (gamma s) ab1 ab2 (z s) i)
        (fun u => y2 u / y1 u) (opticalPotential Sgr) u0 h0.1 hw_an hkap_an h0.2.1 hw_dne
        (hw_ev.mono fun u hu => hu.2.2)).mpr hsch_ev
    have hLam_rec : ∀ g' : MetricField, CalibratedAffineRecovers C g' →
        normalProlongationLambda g' (fun _ => 1) 0 = Λ := by
      intro g' hrec'
      have hg'_eq : g' =ᶠ[𝓝 (0 : Point)] g := huniq g' g hrec' hrec
      have hsch0 : normalSchouten g' 0 = (Λ / 6) • g' 0 := by
        ext a b
        rw [congrArg (fun M : Matrix Index Index ℂ => M a b) (j2_normalSchouten_congr hg'_eq),
          hg'_eq.self_of_nhds]
        exact (hEin_ev.self_of_nhds a b).1
      have hdet0' : (g' 0).det ≠ 0 := hrec'.2.self_of_nhds.2.1
      have hgrad0 : normalGradient g' (fun _ => (1 : ℂ)) = fun _ => 0 := by
        funext y a; simp [normalGradient, Matrix.mulVec, dotProduct]
      have hlap0 : normalLaplacian g' (fun _ => (1 : ℂ)) 0 = 0 := by
        simp [normalLaplacian, normalCovariantDerivative, christoffelAction, hgrad0]
      have htr0 : normalSchoutenTrace g' 0 = 2 * Λ / 3 := by
        unfold normalSchoutenTrace normalSchoutenSharp
        rw [hsch0, Matrix.mul_smul,
          Matrix.nonsing_inv_mul (g' 0) (isUnit_iff_ne_zero.2 hdet0')]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        norm_num
        ring
      unfold normalProlongationLambda normalProlongationRho
      rw [hgrad0, hlap0, htr0]
      simp [metricPair]
      ring
    exact ⟨⟨hTorsor, hSkyInc, hRul1, hRul2, hAffTor, hLift, he0_ne, hbeta0_ne, hroot, hMark,
      hProjExt, hLam_rec⟩, hI3⟩
  refine ⟨hSky_iff_ev, ?_, ?_, ?_⟩
  · constructor
    · intro hAdm
      filter_upwards [hSky_iff_ev, (hAdm_to_par hAdm).2.2.2.2.2.2.2.2.2.1] with x hxiff hxpar
      exact hxiff.1.mpr (hxiff.2.mpr hxpar)
    · intro hSky_ev
      exact (hPar_to_Adm (by
        filter_upwards [hSky_iff_ev, hSky_ev] with x hxiff hxSky
        exact hxiff.2.mp (hxiff.1.mp hxSky))).1
  · exact ⟨fun hAdm => (hAdm_to_par hAdm).2.2.2.2.2.2.2.2.2.1, fun hpar => (hPar_to_Adm hpar).1⟩
  · exact ⟨hAdm_to_par, fun hI3 => (hPar_to_Adm hI3.2.2.2.2.2.2.2.2.2.1).1⟩

private theorem j2_clause_5
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1) :
    ((∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
        ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
          IsIndependentOperatorObjectV2 Λ O₂ →
          CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
          IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
            ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
              ∀ (ι α β : Type) [Fintype α] [Fintype β]
                (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
                IsIndependentOperatorObjectV2 Λ O₁ →
                CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
                ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                  ∀ (comp : OpPhysicalComparison ι κ)
                    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
                      (fun _ => comp.affHom.base 0) rt),
                    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                      let L := j3InducedLTMatrix comp
                      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
                        ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin ∧
                      IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin ∧
                      L.det = 1 ∧
                      (∀ v : Point,
                        j3ConjugateLTMatrix L (i3SpinConnBlock (Λ / 6) (i3SolderMat v)) =
                          i3SpinConnBlock (Λ / 6) (i3SolderMat (FullSpinGroup.vectorAction comp.spin v))) ∧
                      (∀ (U V : Matrix (Fin 2) (Fin 2) ℂ) (v : Point),
                        j3ConjugateLTMatrix L (i3FullLTConn (Λ / 6) U V (i3SolderMat v)) =
                          i3FullLTConn (Λ / 6)
                            (comp.spin.1.val * U * comp.spin.1⁻¹.val)
                            (comp.spin.2.val * V * comp.spin.2⁻¹.val)
                            (i3SolderMat (FullSpinGroup.vectorAction comp.spin v))) ∧
                      (∀ (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
                        J2IsRayMatrixODEOn D Γ G →
                        J2IsRayMatrixODEOn D (fun t => j3ConjugateLTMatrix L (Γ t))
                          (fun t => j3ConjugateLTMatrix L (G t))) ∧
                      (∀ (κs πs : Fin 2 → ℂ),
                        L.mulVec (j2FlagVec πs) = j2FlagVec (FullSpinGroup.spinorAction comp.spin.2 πs) ∧
                        Matrix.vecMul (j2FlagCovec κs) L⁻¹ =
                          j2FlagCovec (FullSpinGroup.spinorAction comp.spin.1 κs) ∧
                        (Matrix.toLin' L '' (j2FlagLine πs : Set (Fin 4 → ℂ)) =
                          (j2FlagLine (FullSpinGroup.spinorAction comp.spin.2 πs) : Set (Fin 4 → ℂ))) ∧
                        (Matrix.toLin' L '' (j2FlagHyperplane κs : Set (Fin 4 → ℂ)) =
                          (j2FlagHyperplane (FullSpinGroup.spinorAction comp.spin.1 κs) : Set (Fin 4 → ℂ))) ∧
                        ∀ v : MPt,
                          j2FlagLinePairing (L.mulVec (j2FlagVec πs))
                            (Matrix.vecMul (j2FlagCovec κs) L⁻¹)
                            (FullSpinGroup.vectorAction comp.spin v) =
                          j2FlagLinePairing (j2FlagVec πs) (j2FlagCovec κs) v) ∧
                      j3PullbackTwoForm L (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
                      j3PushforwardContraTwoForm L (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6)) ∧
     (∀ (g₁ g₂ : FullSpinGroup.Spin) (M K : Matrix (Fin 4) (Fin 4) ℂ),
        let L₁ := i3FullSpinMatrix g₁
        let L₂ := i3FullSpinMatrix g₂
        i3FullSpinMatrix (g₂ * g₁) = L₂ * L₁ ∧
        j3ConjugateLTMatrix (L₂ * L₁) M = j3ConjugateLTMatrix L₂ (j3ConjugateLTMatrix L₁ M) ∧
        j3PullbackTwoForm (L₂ * L₁) K = j3PullbackTwoForm L₂ (j3PullbackTwoForm L₁ K) ∧
        j3PushforwardContraTwoForm (L₂ * L₁) K =
          j3PushforwardContraTwoForm L₂ (j3PushforwardContraTwoForm L₁ K))) := by
  refine ⟨?_, ?_⟩
  · intro Λ κ κ' hFinκ' O₂ S₂ g₂ hO₂ hrec₂ hS₂ hS₂rec hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
    obtain ⟨ρ₂', hρ₂'_pos, hρ₂'_le, hNat⟩ :=
      hi3b.2.2.2.2.2.1 Λ κ κ' hFinκ' O₂ S₂ g₂ hO₂ hrec₂ hS₂ hS₂rec hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
    refine ⟨ρ₂', hρ₂'_pos, hρ₂'_le, ?_⟩
    intro ι α β _ _ O₁ g₁ hO₁ hrec₁ ρ' hρ'_pos hρ'_le comp rs rt Cs Ct hComp
    obtain ⟨hArr, hIso, hIcov, hIcontra⟩ :=
      hNat ι α β O₁ g₁ hO₁ hrec₁ ρ' hρ'_pos hρ'_le comp Cs Ct hComp
    dsimp only
    have hLdet : (j3InducedLTMatrix comp).det = 1 := (hi3a.2.2.2.1.2.2.1 comp.spin).2.2
    have hLinv : (j3InducedLTMatrix comp)⁻¹ = i3FullSpinMatrix comp.spin⁻¹ :=
      j2_fullSpin_inv_eq comp.spin hi3a
    have hLmul_inv : (j3InducedLTMatrix comp)⁻¹ * j3InducedLTMatrix comp = 1 := by
      rw [hLinv]; exact (hi3a.2.2.2.1.2.2.1 comp.spin).2.1
    refine ⟨hArr, hIso, hLdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      unfold j3ConjugateLTMatrix
      rw [hLinv]
      change i3FullSpinMatrix comp.spin * i3SpinConnBlock (Λ / 6) (i3SolderMat v) *
          i3FullSpinMatrix comp.spin⁻¹ = _
      rw [hi3a.2.2.2.1.2.2.2.2.2.1 comp.spin (Λ / 6) (i3SolderMat v),
        ← hi3a.2.2.2.1.2.2.2.2.1 comp.spin v]
    · intro U V v
      unfold j3ConjugateLTMatrix i3FullLTConn
      rw [Matrix.mul_add, Matrix.add_mul]
      have hspin_part : j3InducedLTMatrix comp * i3SpinConnBlock (Λ / 6) (i3SolderMat v) *
          (j3InducedLTMatrix comp)⁻¹ =
          i3SpinConnBlock (Λ / 6) (i3SolderMat (FullSpinGroup.vectorAction comp.spin v)) := by
        rw [hLinv]
        change i3FullSpinMatrix comp.spin * i3SpinConnBlock (Λ / 6) (i3SolderMat v) *
            i3FullSpinMatrix comp.spin⁻¹ = _
        rw [hi3a.2.2.2.1.2.2.2.2.2.1 comp.spin (Λ / 6) (i3SolderMat v),
          ← hi3a.2.2.2.1.2.2.2.2.1 comp.spin v]
      have hdiag_part : j3InducedLTMatrix comp * i3DiagSpinConn U V * (j3InducedLTMatrix comp)⁻¹ =
          i3DiagSpinConn (comp.spin.1.val * U * comp.spin.1⁻¹.val)
            (comp.spin.2.val * V * comp.spin.2⁻¹.val) := by
        rw [hLinv]
        change i3FullSpinMatrix comp.spin * i3DiagSpinConn U V * i3FullSpinMatrix comp.spin⁻¹ = _
        ext p q
        fin_cases p <;> fin_cases q <;>
          simp [i3FullSpinMatrix, i3DiagSpinConn, i3Block4, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
      rw [hdiag_part, hspin_part]
    · intro D Γ G hode
      exact j2_hasDerivAt_conj_ode (j3InducedLTMatrix comp) hLmul_inv hode
    · intro κs πs
      have hfv : (j3InducedLTMatrix comp).mulVec (j2FlagVec πs) =
          j2FlagVec (FullSpinGroup.spinorAction comp.spin.2 πs) :=
        j2_fullSpin_mulVec_flagVec comp.spin πs
      have hfc : Matrix.vecMul (j2FlagCovec κs) (j3InducedLTMatrix comp)⁻¹ =
          j2FlagCovec (FullSpinGroup.spinorAction comp.spin.1 κs) :=
        j2_flagCovec_vecMul_fullSpin_inv comp.spin κs hi3a
      refine ⟨hfv, hfc, ?_, ?_, ?_⟩
      · ext w
        simp only [Set.mem_image, SetLike.mem_coe, j2FlagLine, Submodule.mem_span_singleton,
          Matrix.toLin'_apply]
        exact ⟨fun ⟨_, ⟨a, rfl⟩, hwu⟩ => ⟨a, by rw [← hwu, Matrix.mulVec_smul, hfv]⟩,
          fun ⟨a, hwa⟩ => ⟨a • j2FlagVec πs, ⟨a, rfl⟩, by rw [Matrix.mulVec_smul, hfv, hwa]⟩⟩
      · ext w
        simp only [Set.mem_image, SetLike.mem_coe, j2_mem_flagHyperplane_iff, Matrix.toLin'_apply]
        have hLinv_mul : j3InducedLTMatrix comp * (j3InducedLTMatrix comp)⁻¹ = 1 := by
          rw [hLinv]; exact (hi3a.2.2.2.1.2.2.1 comp.spin).1
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [← hfc, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hLmul_inv, Matrix.vecMul_one]
          exact hu
        · intro hw
          refine ⟨(j3InducedLTMatrix comp)⁻¹.mulVec w, ?_, ?_⟩
          · rw [Matrix.dotProduct_mulVec, hfc]; exact hw
          · rw [Matrix.mulVec_mulVec, hLinv_mul, Matrix.one_mulVec]
      · intro v
        rw [hfv, hfc, j2_flagLinePairing_eq_rayKodModel, j2_flagLinePairing_eq_rayKodModel,
          j2_rayKodModel_eq_metricPair, j2_rayKodModel_eq_metricPair]
        have hspin_eq : (fun p : Index =>
            FullSpinGroup.spinorAction comp.spin.1 κs p.1 *
              FullSpinGroup.spinorAction comp.spin.2 πs p.2) =
            FullSpinGroup.vectorAction comp.spin (fun p : Index => κs p.1 * πs p.2) :=
          (FullSpinGroup.vectorAction_product_coordinates comp.spin κs πs).symm
        rw [hspin_eq]
        let u : Point := fun p : Index => κs p.1 * πs p.2
        change metricPair FixedTangent.metric (FullSpinGroup.vectorAction comp.spin u)
            (FullSpinGroup.vectorAction comp.spin v) = metricPair FixedTangent.metric u v
        calc metricPair FixedTangent.metric (FullSpinGroup.vectorAction comp.spin u)
              (FullSpinGroup.vectorAction comp.spin v)
            = ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
                (FullSpinGroup.vectorMatrix comp.spin a c * u c) *
                  (FixedTangent.metric a b * (FullSpinGroup.vectorMatrix comp.spin b d * v d)) := by
              simp only [metricPair, Matrix.mulVec, dotProduct, FullSpinGroup.vectorAction_apply,
                FullSpinGroup.vectorMatrix, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ c : Index, ∑ d : Index, u c *
                ((∑ a : Index, ∑ b : Index,
                  FullSpinGroup.vectorMatrix comp.spin a c *
                    FullSpinGroup.vectorMatrix comp.spin b d * FixedTangent.metric a b) * v d) := by
              have hstep1 : ∀ a : Index,
                  (∑ b : Index, ∑ c : Index, ∑ d : Index,
                    (FullSpinGroup.vectorMatrix comp.spin a c * u c) *
                      (FixedTangent.metric a b * (FullSpinGroup.vectorMatrix comp.spin b d * v d))) =
                  ∑ c : Index, ∑ d : Index, ∑ b : Index,
                    u c * ((FullSpinGroup.vectorMatrix comp.spin a c *
                      FullSpinGroup.vectorMatrix comp.spin b d * FixedTangent.metric a b) * v d) := by
                intro a
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
              simp_rw [hstep1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
          _ = metricPair FixedTangent.metric u v := by
              simp_rw [FullSpinGroup.metric_columns_preserved]
              simp [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    · unfold j3PullbackTwoForm; rw [hLinv]; exact hIcov
    · exact hIcontra
  · intro g₁ g₂ M K
    dsimp only
    have hmul := hi3a.2.2.2.1.2.1 g₂ g₁
    have hinv1 := j2_fullSpin_inv_eq g₁ hi3a
    have hinv2 := j2_fullSpin_inv_eq g₂ hi3a
    have hinv12 : (i3FullSpinMatrix g₂ * i3FullSpinMatrix g₁)⁻¹ =
        (i3FullSpinMatrix g₁)⁻¹ * (i3FullSpinMatrix g₂)⁻¹ := by
      rw [← hmul, j2_fullSpin_inv_eq (g₂ * g₁) hi3a, mul_inv_rev,
        hi3a.2.2.2.1.2.1 g₁⁻¹ g₂⁻¹, ← hinv1, ← hinv2]
    refine ⟨hmul, ?_, ?_, ?_⟩
    · unfold j3ConjugateLTMatrix; rw [hinv12]; simp only [Matrix.mul_assoc]
    · unfold j3PullbackTwoForm; rw [hinv12, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    · unfold j3PushforwardContraTwoForm; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private theorem j2_covExtDeriv_linear
    (c : ℂ) (U V : Index → Matrix (Fin 2) (Fin 2) ℂ)
    (σ ρ : ℂ) (dσ dρ : Index → ℂ) (μ : Point) (dμ : Index → Point)
    (v₁ v₂ : Point) (α β : ℂ) :
    i3CovExtDeriv
      (i3FullLTConn c (∑ a : Index, (α • v₁ + β • v₂) a • U a)
        (∑ a : Index, (α • v₁ + β • v₂) a • V a) (i3SolderMat (α • v₁ + β • v₂)))
      (i3ExteriorSquareMap (∑ a : Index, (α • v₁ + β • v₂) a * dσ a)
        (i3SolderMat (∑ a : Index, (α • v₁ + β • v₂) a • dμ a))
        (∑ a : Index, (α • v₁ + β • v₂) a * dρ a))
      (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) =
    α • i3CovExtDeriv
      (i3FullLTConn c (∑ a : Index, v₁ a • U a) (∑ a : Index, v₁ a • V a) (i3SolderMat v₁))
      (i3ExteriorSquareMap (∑ a : Index, v₁ a * dσ a)
        (i3SolderMat (∑ a : Index, v₁ a • dμ a)) (∑ a : Index, v₁ a * dρ a))
      (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) +
    β • i3CovExtDeriv
      (i3FullLTConn c (∑ a : Index, v₂ a • U a) (∑ a : Index, v₂ a • V a) (i3SolderMat v₂))
      (i3ExteriorSquareMap (∑ a : Index, v₂ a * dσ a)
        (i3SolderMat (∑ a : Index, v₂ a • dμ a)) (∑ a : Index, v₂ a * dρ a))
      (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) := by
  have hsum_mat : ∀ (M : Index → Matrix (Fin 2) (Fin 2) ℂ),
      (∑ a : Index, (α • v₁ + β • v₂) a • M a) =
        α • (∑ a : Index, v₁ a • M a) + β • (∑ a : Index, v₂ a • M a) := by
    intro M
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, mul_smul]
  have hsum_sc : ∀ (f : Index → ℂ),
      (∑ a : Index, (α • v₁ + β • v₂) a * f a) =
        α * (∑ a : Index, v₁ a * f a) + β * (∑ a : Index, v₂ a * f a) := by
    intro f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum_pt : ∀ (f : Index → Point),
      (∑ a : Index, (α • v₁ + β • v₂) a • f a) =
        α • (∑ a : Index, v₁ a • f a) + β • (∑ a : Index, v₂ a • f a) := by
    intro f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, mul_smul]
  have hsold : ∀ w₁ w₂ : Point,
      i3SolderMat (α • w₁ + β • w₂) = α • i3SolderMat w₁ + β • i3SolderMat w₂ := by
    intro w₁ w₂; ext p q; fin_cases p <;> fin_cases q <;> simp [i3SolderMat]
  have hLT : ∀ (U₁ U₂ V₁ V₂ θ₁ θ₂ : Matrix (Fin 2) (Fin 2) ℂ),
      i3FullLTConn c (α • U₁ + β • U₂) (α • V₁ + β • V₂) (α • θ₁ + β • θ₂) =
        α • i3FullLTConn c U₁ V₁ θ₁ + β • i3FullLTConn c U₂ V₂ θ₂ := by
    intro U₁ U₂ V₁ V₂ θ₁ θ₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3FullLTConn, i3DiagSpinConn, i3SpinConnBlock, i3SpinConnBlockOver, i3Block4,
        i3Adjugate2] <;> ring
  have hExt : ∀ (s₁ s₂ r₁ r₂ : ℂ) (m₁ m₂ : Matrix (Fin 2) (Fin 2) ℂ),
      i3ExteriorSquareMap (α * s₁ + β * s₂) (α • m₁ + β • m₂) (α * r₁ + β * r₂) =
        α • i3ExteriorSquareMap s₁ m₁ r₁ + β • i3ExteriorSquareMap s₂ m₂ r₂ := by
    intro s₁ s₂ r₁ r₂ m₁ m₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareMap, i3ExteriorSquareMapOver, i3Block4, i3SympJOver,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hsum_mat U, hsum_mat V, hsold v₁ v₂, hLT, hsum_sc dσ, hsum_pt dμ, hsold, hsum_sc dρ, hExt]
  simp only [i3CovExtDeriv, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

/-! ### Main Theorem -/

theorem S_j_2_raywise_local_twistor_descent_and_naturality_v1_v1
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h54 : T_5_4_normal_tractor_prolongation_v1)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (hh4id : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hg5d : T_g_5d_coupled_lorentz_op_lift_v1)
    (hFR : T_4_2_flow_reparam) (hU : T_4_2_hit_unique) (hInv : T_4_2_hit_inverse)
    (hCy : T_4_2_hit_cocycle) (hComp : T_4_2_hit_compose) (hSp : T_4_2_hit_speed)
    (hLT : T_4_2_hit_local_time) (hOH : T_4_2_hit_open_holo) (hBr : T_4_2_sky_branch)
    (hEs : T_4_2_sky_branch_estimates) (hGS : T_4_2_sky_glue_speed) :
    T_j_2_raywise_local_twistor_descent_and_naturality_v1 := by
  refine ⟨⟨j2_clause_1a, j2_clause_1b, j2_clause_1b_reparam, j2_trace_i3FullLTConn,
      j2_clause_1d hi3a hFR hU hInv hCy hComp hSp hLT hOH hBr hEs hGS⟩,
    j2_clause_2, ?_, ?_, j2_clause_5 hi3a hi3b, ?_, ?_⟩
  · -- Clause (3): Null span, exterior-square equivalence, sky-raywise descent, contrast
    refine ⟨j2_null_span_top hi3b, ?_, j2_clause_3c hi3b h54 h57d, ?_⟩
    · intro c U V σ ρ dσ dρ μ dμ _
      constructor
      · intro hnull v
        have hMdet : FixedTangent.metric.det ≠ 0 := by
          let e : Index ≃ Fin 4 :=
            { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
              invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
              left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
              right_inv := fun k => by fin_cases k <;> rfl }
          rw [← Matrix.det_reindex_self e FixedTangent.metric]
          simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
            Fin.succAbove, Matrix.reindex_apply, e, FixedTangent.metric, FixedTangent.epsilonLower]
        have hMsym : ∀ a b : Index, FixedTangent.metric a b = FixedTangent.metric b a := by
          intro ⟨a1, a2⟩ ⟨b1, b2⟩
          fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
            norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
        have hspan := j2_null_span_top hi3b FixedTangent.metric hMsym hMdet
        have hmem : v ∈ Submodule.span ℂ {w : Point | metricPair FixedTangent.metric w w = 0} := by
          rw [hspan]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
        · intro w hw; exact hnull w hw
        · simpa using j2_covExtDeriv_linear c U V σ ρ dσ dρ μ dμ 0 0 0 0
        · intro w₁ w₂ _ _ hw₁ hw₂
          simpa [hw₁, hw₂] using j2_covExtDeriv_linear c U V σ ρ dσ dρ μ dμ w₁ w₂ 1 1
        · intro a w _ hw
          simpa [hw] using j2_covExtDeriv_linear c U V σ ρ dσ dρ μ dμ w 0 a 0
      · intro hall v _; exact hall v
    · intro C hC
      refine ⟨?_, ?_, (hi3b.2.2.2.1.1 (C / 2)).2.2.2.2.2.2.2.2.1, ?_⟩
      · have h0 := (hi3b.2.2.2.1.1 (C / 2)).2.2.2.2.2.2.2.1 0
        have hd0 := (hi3b.2.2.2.1.1 (C / 2)).1
        show trVec 1 0 (-C) = normalProlongationI i3FlatMetric (i3FlatTestDensity (C / 2)) 0
        rw [h0, hd0, smul_zero, show (-2 : ℂ) * (C / 2) = -C by ring]
      · refine ⟨Pi.single (0, 0) 1, fun hzero => ?_⟩
        have hm := congrFun (congrArg trMu hzero) (0, 0)
        have htrMu_vec : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ), trMu (trVec σ μ ρ) = μ := by
          intro σ μ ρ; funext ⟨p, q⟩; fin_cases p <;> fin_cases q <;> rfl
        have htrMu_D : trMu (normalTractorD i3FlatMetric (fun _ => trVec 1 0 (-C)) 0 (Pi.single (0, 0) 1)) =
            normalCovariantDerivative i3FlatMetric (fun _ => (0 : Point)) 0 (Pi.single (0, 0) 1) +
              (1 : ℂ) • (normalSchoutenSharp i3FlatMetric 0).mulVec (Pi.single (0, 0) 1) +
              (-C) • Pi.single (0, 0) (1 : ℂ) := by
          unfold normalTractorD
          rw [htrMu_vec]
          simp [htrMu_vec, trVec]
        rw [htrMu_D] at hm
        have hcp_const : ∀ (a : Index) (c : ℂ) (y : Point), coordPartial a (fun _ => c) y = 0 := by
          intro a c y; simp [coordPartial]
        have hrc0 : ∀ a b c m, raisedCurvature i3FlatMetric (ordinaryMetricInverse i3FlatMetric) 0 a b c m = 0 := by
          intro a b c m
          have hce : ∀ p q r, (fun y => connection i3FlatMetric (ordinaryMetricInverse i3FlatMetric) y p q r) =
              fun _ => 0 := fun p q r => by
            funext y
            have hmf : ∀ a' b' c', metricFirst i3FlatMetric y a' b' c' = 0 := fun a' b' c' => by
              unfold metricFirst i3FlatMetric; exact hcp_const a' _ y
            simp [connection, lowerConnection, hmf, Matrix.mulVec, dotProduct]
          have hce0 : ∀ y p q r, connection i3FlatMetric (ordinaryMetricInverse i3FlatMetric) y p q r = 0 :=
            fun y p q r => congrFun (hce p q r) y
          simp [raisedCurvature, hce0, hcp_const]
        have hsch0 : normalSchoutenSharp i3FlatMetric 0 = 0 := by
          ext a b
          simp [normalSchoutenSharp, normalSchouten, Matrix.mul_apply, WaveMetricGeometry.schouten,
            WaveMetricGeometry.scalarCurvature, WaveMetricGeometry.ricci, curvature, hrc0]
        have hcov0 : normalCovariantDerivative i3FlatMetric (fun _ => (0 : Point)) 0 (Pi.single (0, 0) 1) = 0 := by
          funext m
          simp [normalCovariantDerivative, christoffelAction]
        rw [hcov0, hsch0, Matrix.zero_mulVec, smul_zero, add_zero, zero_add] at hm
        simp [trMu] at hm
        exact hC hm
      · rw [(hi3b.2.2.2.1.1 (C / 2)).2.2.2.2.2.2.2.2.2.2.2.1 0]; ring
  · -- Clause (4): Admitted infinity forms, parallelism, ODE invariance, coupling to D, and JetAlgebra M
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Λ
      dsimp only
      have hc := hi3a.2.1.1 (Λ / 6)
      refine ⟨j2_i3ExteriorSquare_trI hi3a Λ, hc.2.2.2.1, hc.2.2.2.2.1, hi3a.2.1.2.1 Λ,
        hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro hΛ
        have hcne : Λ / 6 ≠ 0 := div_ne_zero hΛ (by norm_num)
        have hrk := hc.2.2.2.2.2.2.2.2.2.2.2 hcne
        exact ⟨hc.2.2.2.2.2.2.2.2.2.2.1.mp hcne,
          by rw [hrk.2.1, finrank_top]; simp, by rw [hrk.2.2.2, finrank_top]; simp⟩
      · intro hΛ; subst hΛ
        rw [zero_div]
        have h0 := hi3a.2.1.2.2.1
        exact ⟨h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2, h0.2.2.1⟩
      · intro U V θ hU hV
        exact ⟨j2_i3CovExtDeriv_infinityCov hi3a (Λ / 6) U V θ hU hV,
          j2_i3InfinityContra_comm (Λ / 6) U V θ hU hV⟩
      · intro Dom U V θ G hopen hconv htf hode
        exact j2_i3Infinity_ode_invariance hi3a (Λ / 6) Dom U V θ G hopen hconv htf hode
    · intro Λ ι D hAdm
      obtain ⟨gE, hrec, _, hEin, hfwd⟩ := hi3b.1.2.2.1 Λ ι (i2ToCalibratedAffine D) hAdm.2
      refine ⟨gE, hrec, hEin, ?_⟩
      intro ω hω hω0
      obtain ⟨hI3, _, _, hgBack, hScale⟩ := hfwd ω hω hω0
      refine ⟨hI3, hgBack, ?_⟩
      filter_upwards [hScale] with x hx
      refine ⟨hx, ?_, ?_⟩
      · rw [hx]; exact j2_i3ExteriorSquare_trI hi3a Λ
      · intro Dom U V θ G hopen hconv htf hode t ht
        rw [hx, j2_i3ExteriorSquare_trI hi3a Λ]
        exact ((j2_i3Infinity_ode_invariance hi3a (Λ / 6) Dom U V θ G hopen hconv htf hode).2 t ht).1
    · intro R _ _ c
      dsimp only
      have hR := hi3a.2.1.2.2.2.1 R c
      refine ⟨hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, ?_, ?_, j2_det_3x3_submatrix_mem_ideal c⟩
      · have hsub : (i3InfinityCovOver R c).submatrix ![2, 3] ![2, 3] = !![0, 1; -1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [i3InfinityCovOver, i3Block4, i3SympJOver]
        rw [hsub, Matrix.det_fin_two]; simp
      · have hsub3 : (i3InfinityCovOver R c).submatrix ![0, 2, 3] ![1, 2, 3] =
            !![-c, 0, 0; 0, 0, 1; 0, -1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [i3InfinityCovOver, i3Block4, i3SympJOver]
        rw [hsub3, Matrix.det_fin_three]; simp
    · intro M Λ
      dsimp only
      let c : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
      have hR := hi3a.2.1.2.2.2.1 (Amplitude.JetAlgebra M) c
      refine ⟨hR.2.1, ?_, ?_, j2_det_3x3_submatrix_mem_ideal c⟩
      · rw [hR.2.2.2.1]
        change (-2 : Amplitude.JetAlgebra M) * ((Λ / 6 : ℂ) • Amplitude.parameter M) =
          ((-Λ / 3 : ℂ) • Amplitude.parameter M)
        have h2 : (-2 : Amplitude.JetAlgebra M) = algebraMap ℂ (Amplitude.JetAlgebra M) (-2 : ℂ) := by
          rw [map_neg, map_ofNat]
        rw [h2, ← Algebra.smul_def, smul_smul]
        congr 1; ring
      · have hsub : (i3InfinityCovOver (Amplitude.JetAlgebra M) c).submatrix ![2, 3] ![2, 3] =
            !![0, 1; -1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [i3InfinityCovOver, i3Block4, i3SympJOver]
        rw [hsub, Matrix.det_fin_two]; simp
  · -- Clause (6): OpNormalizedCompIsoV2 identity, translation+torsor, untouched associators
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ι κ O₁ O₂ c₁ c₂ P hNorm
      obtain ⟨_, hAffGerm, hSpinEq, hMatEq, _⟩ := hi3b.2.2.2.2.2.2 ι κ O₁ O₂ c₁ c₂ P hNorm
      have hRel : j3RelativeLTMatrix c₁ c₂ = 1 := by
        unfold j3RelativeLTMatrix j3InducedLTMatrix
        rw [hSpinEq, j2_fullSpin_inv_eq c₂.spin hi3a]
        exact (hi3a.2.2.2.1.2.2.1 c₂.spin).1
      refine ⟨hAffGerm, hSpinEq, hMatEq, hRel, ?_⟩
      intro D Γ G₁ G₂ hopen hconv htr hode1 hode2 t ht
      have htr1 : ∀ z ∈ D, (j3ConjugateLTMatrix (j3InducedLTMatrix c₁) (Γ z)).trace = 0 := by
        intro z hz
        unfold j3ConjugateLTMatrix j3InducedLTMatrix
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          j2_fullSpin_inv_eq c₁.spin hi3a, (hi3a.2.2.2.1.2.2.1 c₁.spin).2.1, Matrix.one_mul]
        exact htr z hz
      have hode2' : J2IsRayMatrixODEFrom D 0
          (fun z => j3ConjugateLTMatrix (j3InducedLTMatrix c₁) (Γ z)) G₂ := by
        unfold j3InducedLTMatrix
        rw [hMatEq]; exact hode2
      have hu := j2_ode_unique_on_convex hopen hconv hode1 htr1 hode2' t ht
      have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
      rw [hode1.2.1, h1inv, Matrix.mul_one] at hu
      exact hu.symm
    · intro c a₁ a₂ τ
      exact ⟨add_right_inj (c⁻¹ * τ), fun ha1 hEq => ha1 ((add_right_inj ((1 : ℂ)⁻¹ * τ)).mp hEq)⟩
    · intro ι κ h a₀ ha0
      exact ⟨rfl, rfl, rfl, fun i j y heq => ha0 (by simp only [j3ShiftAffHom] at heq; linear_combination heq)⟩
    · intro Λ ι O hO
      rcases hO with ⟨hQuant, _, _, _, _, _, _, _, _, _, _, _, _, hMod, _⟩
      refine ⟨⟨fun i j k => (hQuant.2.2.2.2.2.2.2.1 i j k).2.1,
        hQuant.2.2.2.2.2.2.2.2.1, hQuant.2.2.2.2.2.2.2.2.2, ?_⟩, fun _ => rfl⟩
      rcases hMod with ⟨W, hW_nhds, _, hModAt, _⟩
      filter_upwards [hW_nhds] with x hx
      rcases hModAt x hx with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAssoc, _, _, _⟩
      exact hAssoc
    · obtain ⟨_, _, _, _, Z_U, _, _, _, _, _, hSq, _, _, _, q, hq, hZm1, hAd, _, _⟩ := hg5d.2.2.2.2
      exact ⟨Z_U, hSq.1, q, hq, hZm1, hAd⟩
  · -- Clause (7): Physical central Spin (-1, -1) action
    refine ⟨?_, ?_⟩
    · dsimp only
      have hLc : i3FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) :=
        hi3a.2.2.2.1.2.2.2.2.2.2.2.2.1
      have hLc_ne : i3FullSpinMatrix FullSpinGroup.central ≠ 1 :=
        hi3a.2.2.2.1.2.2.2.2.2.2.2.2.2.1
      have hLc_det : (i3FullSpinMatrix FullSpinGroup.central).det = 1 :=
        (hi3a.2.2.2.1.2.2.1 FullSpinGroup.central).2.2
      have hLc_inv : (i3FullSpinMatrix FullSpinGroup.central)⁻¹ = -(1 : Matrix (Fin 4) (Fin 4) ℂ) :=
        Matrix.inv_eq_right_inv (by rw [hLc]; simp)
      refine ⟨hLc, hLc_ne, hLc_det, ?_, ?_, ?_, ?_, ?_,
        hi3a.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · intro Z hZ
        have hmv : (i3FullSpinMatrix FullSpinGroup.central).mulVec Z = -Z := by
          rw [hLc, Matrix.neg_mulVec, Matrix.one_mulVec]
        refine ⟨hmv, fun heq => ?_⟩
        rw [hmv] at heq
        have h2 : (2 : ℂ) • Z = 0 := by
          funext i
          have hi := congrFun heq i
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          linear_combination -hi
        exact hZ ((smul_eq_zero.mp h2).resolve_left (by norm_num))
      · intro K
        exact ⟨by unfold j3PullbackTwoForm; rw [hLc_inv, Matrix.transpose_neg, Matrix.transpose_one]; simp,
          by unfold j3PushforwardContraTwoForm; rw [hLc, Matrix.transpose_neg, Matrix.transpose_one]; simp⟩
      · intro σ ρ μ
        unfold j3PullbackTwoForm; rw [hLc_inv, Matrix.transpose_neg, Matrix.transpose_one]; simp
      · intro c
        exact ⟨by unfold j3PullbackTwoForm; rw [hLc_inv, Matrix.transpose_neg, Matrix.transpose_one]; simp,
          by unfold j3PushforwardContraTwoForm; rw [hLc, Matrix.transpose_neg, Matrix.transpose_one]; simp⟩
      · intro κ π
        refine ⟨?_, ?_, ?_⟩
        · ext w
          simp only [Set.mem_image, SetLike.mem_coe, Matrix.toLin'_apply, hLc, Matrix.neg_mulVec,
            Matrix.one_mulVec]
          exact ⟨fun ⟨_, hu, hwu⟩ => hwu ▸ Submodule.neg_mem _ hu,
            fun hw => ⟨-w, Submodule.neg_mem _ hw, neg_neg w⟩⟩
        · ext w
          simp only [Set.mem_image, SetLike.mem_coe, Matrix.toLin'_apply, hLc, Matrix.neg_mulVec,
            Matrix.one_mulVec]
          exact ⟨fun ⟨_, hu, hwu⟩ => hwu ▸ Submodule.neg_mem _ hu,
            fun hw => ⟨-w, Submodule.neg_mem _ hw, neg_neg w⟩⟩
        · ext w
          simp only [Set.mem_image, SetLike.mem_coe, Matrix.toLin'_apply, hLc_inv,
            Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec]
          exact ⟨fun ⟨_, hu, hwu⟩ => hwu ▸ Submodule.neg_mem _ hu,
            fun hw => ⟨-w, Submodule.neg_mem _ hw, neg_neg w⟩⟩
      · intro w α v
        rw [hLc_inv, hLc, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.vecMul_neg, Matrix.vecMul_one]
        simp [j2FlagLinePairing]
      · intro m z
        rw [mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro Λ ι _ O rho E phi psi hO hArr
      obtain ⟨n, R, ref, hR, hRef, hComp1, hCompC, hNeq, _⟩ :=
        hh4id.2 Λ ι O rho E phi psi hO hArr
      refine ⟨n, R, ref, hR, hRef, hComp1, hCompC, hi3a.2.2.2.1.1,
        hi3a.2.2.2.1.2.2.2.2.2.2.2.2.1, ?_, hNeq⟩
      rw [show j3InducedLTMatrix (h4IdOpComparison R FullSpinGroup.central) =
          i3FullSpinMatrix FullSpinGroup.central from rfl,
        show j3InducedLTMatrix (h4IdOpComparison R 1) = i3FullSpinMatrix 1 from rfl,
        hi3a.2.2.2.1.1]
      exact hi3a.2.2.2.1.2.2.2.2.2.2.2.2.2.1

end ProjectiveTwistorEinsteinGerms.Cards

end
