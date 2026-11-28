module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_bundle_form_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_bundle_form_fderiv_v1.expand (M : Matrix (Fin 6) (Fin 6) ℂ) (u w : Fin 6 → ℂ) :
    bundleForm M u w = ∑ i, ∑ j, u i * M i j * w j := by
  simp only [bundleForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem S_4_bundle_form_fderiv_v1 : T_4_bundle_form_fderiv := by
  intro E _ _ M u w p hM hu hw
  have hui : ∀ i, DifferentiableAt ℂ (fun q => u q i) p := fun i => differentiableAt_pi.1 hu i
  have hwj : ∀ j, DifferentiableAt ℂ (fun q => w q j) p := fun j => differentiableAt_pi.1 hw j
  have e : (fun q => bundleForm (M q) (u q) (w q)) =
      fun q => ∑ i, ∑ j, u q i * M q i j * w q j := by
    funext q
    exact S_4_bundle_form_fderiv_v1.expand _ _ _
  have hterm : ∀ i j, DifferentiableAt ℂ (fun q => u q i * M q i j * w q j) p :=
    fun i j => ((hui i).fun_mul (hM i j)).fun_mul (hwj j)
  have hinner : ∀ i, DifferentiableAt ℂ (fun q => ∑ j, u q i * M q i j * w q j) p :=
    fun i => DifferentiableAt.fun_sum (fun j _ => hterm i j)
  rw [e]
  refine ⟨DifferentiableAt.fun_sum (fun i _ => hinner i), fun δ => ?_⟩
  rw [fderiv_fun_sum (fun i _ => hinner i), _root_.sum_apply,
    S_4_bundle_form_fderiv_v1.expand, S_4_bundle_form_fderiv_v1.expand,
    S_4_bundle_form_fderiv_v1.expand, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fderiv_fun_sum (fun j _ => hterm i j), _root_.sum_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fderiv_fun_mul ((hui i).fun_mul (hM i j)) (hwj j), fderiv_fun_mul (hui i) (hM i j),
    fderiv_apply hu i, fderiv_apply hw j]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Matrix.of_apply]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
