module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_calibrated_screen_graph_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_curvature
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_3_calibrated_screen_graph_potential_v1.main (curvature : T_5_3_jacobi_graph_curvature) (Y Z : ℂ → Fin 2 → Fin 2 → ℂ) (R : Matrix (Fin 2) (Fin 2) ℂ) (u c a : ℂ)
    (normalize : a^2 * c = 1) (hY : AnalyticAt ℂ Y u) (hZ : AnalyticAt ℂ Z u)
    (reg : ∀ᶠ t in 𝓝 u, (Matrix.of (Y t)).det ≠ 0)
    (wr : ∀ᶠ t in 𝓝 u,
      let A := Matrix.of (Y t)
      let B := matDeriv 1 Y t
      let C := Matrix.of (Z t)
      let D := matDeriv 1 Z t
      A.transpose * D - B.transpose * C = c • 1 ∧
      A.transpose * B = B.transpose * A ∧ C.transpose * D = D.transpose * C)
    (ode : matDeriv 2 Y u + R * Matrix.of (Y u) = 0) :
    let G : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (Y t))⁻¹ * Matrix.of (Z t)
    (matDeriv 1 G u).det ≠ 0 ∧ opticalPotential G u = (1/2:ℂ) * R.trace := by
  intro G
  have aUnit : a ≠ 0 := by intro h; simp [h] at normalize
  let scale := fun F : ℂ → Fin 2 → Fin 2 → ℂ => fun t => a • F t
  have regular (F : ℂ → Fin 2 → Fin 2 → ℂ) (hF : AnalyticAt ℂ F u) : AnalyticAt ℂ (scale F) u := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i) j)
  have scaled (F : ℂ → Fin 2 → Fin 2 → ℂ) (t : ℂ) :
      Matrix.of (scale F t) = a • Matrix.of (F t) := rfl
  have derivativeNear (F : ℂ → Fin 2 → Fin 2 → ℂ) (hF : AnalyticAt ℂ F u) :
      deriv (scale F) =ᶠ[𝓝 u] fun t => a • deriv F t :=
    hF.eventually_analyticAt.mono fun t h => (h.differentiableAt.hasDerivAt.const_smul a).deriv
  have scaledDeriv (F : ℂ → Fin 2 → Fin 2 → ℂ) (t : ℂ)
      (h : deriv (scale F) t = a • deriv F t) : matDeriv 1 (scale F) t = a • matDeriv 1 F t := by
    ext i j
    simpa only [matDeriv,iteratedDeriv_one,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply]
      using congrFun (congrFun h i) j
  have scaledSecond : matDeriv 2 (scale Y) u = a • matDeriv 2 Y u := by
    have near := derivativeNear Y hY
    have second : deriv (deriv (scale Y)) u = a • deriv (deriv Y) u :=
      near.deriv_eq.trans (hY.deriv.differentiableAt.hasDerivAt.const_smul a).deriv
    ext i j
    simpa only [matDeriv,iteratedDeriv_succ,iteratedDeriv_zero,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply]
      using congrFun (congrFun second i) j
  have invertible : (Matrix.of (scale Y u)).det ≠ 0 := by
    rw [scaled,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ aUnit) reg.self_of_nhds
  have wr₁ : ∀ᶠ t in 𝓝 u,
      let A := Matrix.of (scale Y t)
      let B := matDeriv 1 (scale Y) t
      let C := Matrix.of (scale Z t)
      let D := matDeriv 1 (scale Z) t
      A.transpose * D - B.transpose * C = 1 ∧
      A.transpose * B = B.transpose * A ∧ C.transpose * D = D.transpose * C := by
    filter_upwards [wr,derivativeNear Y hY,derivativeNear Z hZ] with t hs hy hz
    dsimp only at hs ⊢
    simp only [scaled,scaledDeriv Y t hy,scaledDeriv Z t hz,Matrix.transpose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    refine ⟨?_,congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (a*a) • M) hs.2.1,
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (a*a) • M) hs.2.2⟩
    rw [← smul_sub,hs.1,smul_smul,← pow_two,normalize,one_smul]
  have ode₁ : matDeriv 2 (scale Y) u + R * Matrix.of (scale Y u) = 0 := by
    rw [scaledSecond,scaled,Matrix.mul_smul,← smul_add,ode,smul_zero]
  have graph := curvature (scale Y) (scale Z) R u (regular Y hY) (regular Z hZ) invertible wr₁ ode₁
  let G₁ : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (Matrix.of (scale Y t))⁻¹ * Matrix.of (scale Z t)
  have same : G₁ =ᶠ[𝓝 u] G := by
    filter_upwards [reg] with t ht
    change (Matrix.of (scale Y t))⁻¹ * Matrix.of (scale Z t) = (Matrix.of (Y t))⁻¹ * Matrix.of (Z t)
    let := invertibleOfNonzero aUnit
    rw [scaled,scaled,Matrix.inv_smul _ a (isUnit_iff_ne_zero.mpr ht),invOf_eq_inv,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ aUnit,one_smul]
  have derivative : matDeriv 1 G₁ u = matDeriv 1 G u := by
    simp only [matDeriv,same.iteratedDeriv_eq 1]
  have potential : opticalPotential G₁ u = opticalPotential G u := by
    unfold opticalPotential matrixSchwarzian matDeriv
    simp only [same.iteratedDeriv_eq 1,same.iteratedDeriv_eq 2,same.iteratedDeriv_eq 3]
  have value : (matDeriv 1 G₁ u).det ≠ 0 ∧ opticalPotential G₁ u = (1/2:ℂ) * R.trace :=
    ⟨graph.2.1,graph.2.2.2⟩
  simpa only [derivative,potential] using value

theorem S_5_3_calibrated_screen_graph_potential_v1 (h1 : T_5_3_jacobi_graph_curvature) : T_5_3_calibrated_screen_graph_potential :=
  @S_5_3_calibrated_screen_graph_potential_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
