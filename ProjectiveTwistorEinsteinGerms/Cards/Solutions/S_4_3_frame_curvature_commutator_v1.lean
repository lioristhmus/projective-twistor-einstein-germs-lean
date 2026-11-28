module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_curvature_commutator
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Derivative of a CLM-valued map applied to a constant vector. -/
theorem S_4_3_frame_curvature_commutator_v1.clm_const {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (c : MPt → (MPt →L[ℂ] F)) (x v w : MPt)
    (hc : DifferentiableAt ℂ c x) :
    fderiv ℂ (fun y => c y w) x v = fderiv ℂ c x v w := by
  rw [fderiv_clm_apply hc (differentiableAt_const w)]
  simp [fderiv_const_apply]

/-- One covariant derivative of `D_w s`, componentwise. -/
theorem S_4_3_frame_curvature_commutator_v1.dd
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (s : MPt → (Fin 6 → ℂ)) (x : MPt)
    (hs : DifferentiableAt ℂ s x) (hs2 : DifferentiableAt ℂ (fderiv ℂ s) x)
    (hA : ∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) (v w : MPt) (l : Fin 6) :
    fderiv ℂ (fun y => fderiv ℂ s y w + fun l => ∑ k, A y l k w * s y k) x v l =
      fderiv ℂ (fderiv ℂ s) x v w l +
        ∑ k, (fderiv ℂ (fun y => A y l k) x v w * s x k + A x l k w * fderiv ℂ s x v k) := by
  have hc : ∀ l k, DifferentiableAt ℂ (fun y => A y l k w) x :=
    fun l k => (hA l k).clm_apply (differentiableAt_const w)
  have hsk : ∀ k, DifferentiableAt ℂ (fun y => s y k) x := fun k => differentiableAt_pi.1 hs k
  have hd1 : DifferentiableAt ℂ (fun y => fderiv ℂ s y w) x :=
    hs2.clm_apply (differentiableAt_const w)
  have hd2l : ∀ l, DifferentiableAt ℂ (fun y => ∑ k, A y l k w * s y k) x :=
    fun l => DifferentiableAt.fun_sum (fun k _ => (hc l k).fun_mul (hsk k))
  have hd2 : DifferentiableAt ℂ (fun y => fun l => ∑ k, A y l k w * s y k) x :=
    differentiableAt_pi.2 hd2l
  have e2 : fderiv ℂ (fun y => fun l => ∑ k, A y l k w * s y k) x v l =
      fderiv ℂ (fun y => ∑ k, A y l k w * s y k) x v :=
    (congrArg (fun L : MPt →L[ℂ] ℂ => L v) (fderiv_apply hd2 l)).symm
  have hsk' : ∀ k, fderiv ℂ (fun y => s y k) x v = fderiv ℂ s x v k :=
    fun k => congrArg (fun L : MPt →L[ℂ] ℂ => L v) (fderiv_apply hs k)
  have e1 : fderiv ℂ (fun y => fderiv ℂ s y w) x v = fderiv ℂ (fderiv ℂ s) x v w :=
    S_4_3_frame_curvature_commutator_v1.clm_const (fderiv ℂ s) x v w hs2
  rw [fderiv_fun_add hd1 hd2, _root_.add_apply, Pi.add_apply, e1, e2,
    fderiv_fun_sum (fun k _ => (hc l k).fun_mul (hsk k)), _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [fderiv_fun_mul (hc l k) (hsk k), _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    hsk' k, S_4_3_frame_curvature_commutator_v1.clm_const (fun y => A y l k) x v w (hA l k)]
  ring

theorem S_4_3_frame_curvature_commutator_v1.swap
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (s : MPt → (Fin 6 → ℂ)) (x P Q : MPt)
    (l : Fin 6) :
    ∑ k, (∑ m, A x l m P * A x m k Q) * s x k = ∑ k, A x l k P * ∑ m, A x k m Q * s x m := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem S_4_3_frame_curvature_commutator_v1 : T_4_3_frame_curvature_commutator := by
  intro A s x hs hA v w
  have hs1 : DifferentiableAt ℂ s x := hs.differentiableAt (by norm_num)
  have hs2 : DifferentiableAt ℂ (fderiv ℂ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hsym : IsSymmSndFDerivAt ℂ s x := hs.isSymmSndFDerivAt (by simp)
  funext l
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [S_4_3_frame_curvature_commutator_v1.dd A s x hs1 hs2 hA v w l,
    S_4_3_frame_curvature_commutator_v1.dd A s x hs1 hs2 hA w v l, hsym.eq v w]
  simp only [rayCurv, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_add_distrib,
    mul_add, add_mul, sub_mul, Finset.sum_sub_distrib]
  rw [S_4_3_frame_curvature_commutator_v1.swap A s x v w l,
    S_4_3_frame_curvature_commutator_v1.swap A s x w v l]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
