module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFiniteTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTaylorMatrixInverse

open ActualFiniteTaylor Filter
open scoped BigOperators Topology Matrix

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixTaylor (M : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) : Matrix ι ι (Series N) :=
  fun i j => taylor (fun x => M x i j) (hM i j)

theorem matrixTaylor_value (M : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) :
    (MvPowerSeries.constantCoeff : Series N →+* ℂ).mapMatrix (matrixTaylor M hM) = M 0 := by
  funext i j
  exact taylor_value (fun x => M x i j) (hM i j)

theorem matrixTaylor_constant (M : Matrix ι ι ℂ) :
    matrixTaylor (fun _ : Point N => M) (fun _ _ => analyticAt_const) =
      (MvPowerSeries.C : ℂ →+* Series N).mapMatrix M := by
  funext i j
  exact taylor_constant (N := N) (M i j)

theorem matrixTaylor_one :
    matrixTaylor (fun _ : Point N => (1 : Matrix ι ι ℂ)) (fun _ _ => analyticAt_const) = 1 := by
  rw [matrixTaylor_constant,map_one]

omit [DecidableEq ι] in
theorem matrixTaylor_mul (M P : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0)
    (hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0) :
    matrixTaylor (fun x => M x * P x)
        (fun i j => Finset.univ.analyticAt_fun_sum (fun k _ => (hM i k).fun_mul (hP k j))) =
      matrixTaylor M hM * matrixTaylor P hP := by
  funext i j
  change taylor (fun x => ∑ k : ι, M x i k * P x k j) _ =
    ∑ k : ι, taylor (fun x => M x i k) (hM i k) * taylor (fun x => P x k j) (hP k j)
  rw [taylor_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact taylor_mul (fun x => M x i k) (fun x => P x k j) (hM i k) (hP k j)

omit [Fintype ι] [DecidableEq ι] in
theorem matrixTaylor_germ_eq (M P : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0)
    (hP : ∀ i j, AnalyticAt ℂ (fun x => P x i j) 0)
    (hMP : M =ᶠ[𝓝 0] P) : matrixTaylor M hM = matrixTaylor P hP := by
  funext i j
  exact taylor_germ_eq (fun x => M x i j) (fun x => P x i j) (hM i j) (hP i j)
    (hMP.mono (fun _ he => congrArg (fun A : Matrix ι ι ℂ => A i j) he))

theorem determinant_eventually_ne_zero (M : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Point N), (M x).det ≠ 0 := by
  have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((M 0).det) :=
    isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using h0)
  have he := (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.tendsto.eventually hn
  simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using he

theorem matrixTaylor_det_isUnit (M : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    IsUnit (matrixTaylor M hM).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,matrixTaylor_value]
  exact isUnit_iff_ne_zero.mpr h0

/-- SAME ordinary matrix inverse of the actual analytic field; no inverse-law premise. -/
theorem matrixTaylor_inverse (M : Point N → Matrix ι ι ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) (h0 : (M 0).det ≠ 0) :
    matrixTaylor (fun x => (M x)⁻¹)
        (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component M hM h0 i j) =
      (matrixTaylor M hM)⁻¹ := by
  let I : Point N → Matrix ι ι ℂ := fun x => (M x)⁻¹
  have hI : ∀ i j, AnalyticAt ℂ (fun x => I x i j) 0 :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component M hM h0 i j
  have hprod : ∀ i j, AnalyticAt ℂ (fun x => (I x * M x) i j) 0 :=
    fun i j => Finset.univ.analyticAt_fun_sum (fun k _ => (hI i k).fun_mul (hM k j))
  have hlocal : (fun x => I x * M x) =ᶠ[𝓝 0] (fun _ : Point N => (1 : Matrix ι ι ℂ)) := by
    filter_upwards [determinant_eventually_ne_zero M hM h0] with x hx
    exact Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hx)
  have hleft : matrixTaylor I hI * matrixTaylor M hM = 1 :=
    (matrixTaylor_mul I M hI hM).symm.trans
      ((matrixTaylor_germ_eq (fun x => I x * M x) (fun _ => 1) hprod
        (fun _ _ => analyticAt_const) hlocal).trans matrixTaylor_one)
  have hright : matrixTaylor M hM * (matrixTaylor M hM)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (matrixTaylor_det_isUnit M hM h0)
  exact left_inv_eq_right_inv hleft hright

end ProjectiveTwistorEinsteinGerms.ActualTaylorMatrixInverse
