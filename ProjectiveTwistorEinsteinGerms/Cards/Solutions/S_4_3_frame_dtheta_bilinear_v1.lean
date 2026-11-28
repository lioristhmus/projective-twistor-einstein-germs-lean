module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_dtheta_bilinear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_3_frame_dtheta_bilinear_v1.basis (u : MPt) :
    u = ∑ a, u a • (Pi.single a 1 : MPt) := by
  funext c
  simp [Finset.sum_apply, Pi.single_apply]

theorem S_4_3_frame_dtheta_bilinear_v1 (h₁ : T_4_3_ray_theta_linear) :
    T_4_3_frame_dtheta_bilinear := by
  intro A ξ x hξ hA v w
  have hξ1 : DifferentiableAt ℂ ξ x := hξ.differentiableAt (by norm_num)
  have hξ2 : DifferentiableAt ℂ (fderiv ℂ ξ) x :=
    (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hθd : ∀ u : MPt, DifferentiableAt ℂ (fun y => rayTheta A ξ y u) x := by
    intro u
    have h : DifferentiableAt ℂ (fun y => fderiv ℂ ξ y u + fun l => ∑ k, A y l k u * ξ y k) x :=
      (hξ2.clm_apply (differentiableAt_const u)).fun_add (differentiableAt_pi.2 fun l =>
        DifferentiableAt.fun_sum fun k _ =>
          ((hA l k).clm_apply (differentiableAt_const u)).fun_mul (differentiableAt_pi.1 hξ1 k))
    exact h
  have hθw : (fun y => rayTheta A ξ y w) =
      fun y => ∑ b, w b • rayTheta A ξ y (Pi.single b 1) := by
    funext y
    exact (h₁ A ξ y w w 1).2.2
  have hcs : ∀ b, fderiv ℂ (fun y => w b • rayTheta A ξ y (Pi.single b 1)) x =
      w b • fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x :=
    fun b => fderiv_fun_const_smul (hθd _) (w b)
  have hF : fderiv ℂ (fun y => rayTheta A ξ y w) x v =
      ∑ a, ∑ b, (v a * w b) • fderiv ℂ (fun y => rayTheta A ξ y (Pi.single b 1)) x
        (Pi.single a 1) := by
    rw [hθw, fderiv_fun_sum (u := Finset.univ)
      (A := fun b y => w b • rayTheta A ξ y (Pi.single b 1))
      (fun b _ => (hθd (Pi.single b 1)).const_smul (w b)), _root_.sum_apply]
    conv_lhs => rw [S_4_3_frame_dtheta_bilinear_v1.basis v]
    simp only [hcs, map_sum, map_smul, _root_.smul_apply, smul_smul]
    rw [Finset.sum_comm]
  have hAv : ∀ l k, A x l k v = ∑ a, v a * A x l k (Pi.single a 1) := by
    intro l k
    conv_lhs => rw [S_4_3_frame_dtheta_bilinear_v1.basis v]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hθx : ∀ k, rayTheta A ξ x w k = ∑ b, w b * rayTheta A ξ x (Pi.single b 1) k := by
    intro k
    rw [(h₁ A ξ x w w 1).2.2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hF]
  funext l
  simp only [hAv, hθx, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k _ => by ring))

end ProjectiveTwistorEinsteinGerms.Cards
