module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_weighted_eval_on_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_c_1_cech_weighted_eval_on_ray_v1.c1CechDerivationScale (c : ℂ) (k : Index → ℂ) :
    wRayD (c • k) = c • wRayD k := by
  simp [wRayD,Finset.smul_sum,smul_smul]

theorem S_c_1_cech_weighted_eval_on_ray_v1.c1CechTensorScale (c : ℂ) (k : Index → ℂ) (H : D5Tensor) :
    wTensorValue H (c • k) = (c*c) • wTensorValue H k := by
  have scalar (i j : Index) : (c * k i) * (c * k j) = (c*c) * (k i * k j) := by ring
  simp only [wTensorValue,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,scalar,smul_smul]

theorem S_c_1_cech_weighted_eval_on_ray_v1.appendixCCechWeightedDifferenceKernel (c : ℂ) (hc : c ≠ 0)
    (k : Index → ℂ) (H : D5Tensor)
    (f g : D5Poly) (hf : wRayD k f = (1/2 : ℂ) • wTensorValue H k)
    (hg : wRayD (c • k) g = (1/2 : ℂ) • wTensorValue H (c • k)) :
    wRayD k (c • f - g) = 0 := by
  rw [c1CechDerivationScale,c1CechTensorScale,Derivation.smul_apply] at hg
  have zero : c • wRayD k (c • f - g) = 0 := by
    rw [map_sub,Derivation.map_smul,smul_sub,hf,hg]
    module
  exact (smul_eq_zero.mp zero).resolve_left hc

theorem S_c_1_cech_weighted_eval_on_ray_v1.appendixCCechKernelEvalOnRay (ray : T_5_trial_ray_derivative)
    (k x : Index → ℂ) (f : D5Poly)
    (constant : wRayD k f = 0) (t : ℂ) : eval (wHitPoint x k t) f = eval x f := by
  let F := fun t : ℂ => eval (wHitPoint x k t) f
  let G := fun _ : ℂ => eval x f
  have hF (s : ℂ) : HasDerivAt F 0 s := by
    simpa only [constant,map_zero] using ray f k x s
  have hG (s : ℂ) : HasDerivAt G 0 s := hasDerivAt_const s _
  have hitZero : wHitPoint x k 0 = x := by
    funext i
    change x i + (0 : ℂ) * k i = x i
    rw [zero_mul,add_zero]
  have initial : F 0 = G 0 := by
    change eval (wHitPoint x k 0) f = eval x f
    rw [hitZero]
  have same : Set.EqOn F G Set.univ := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun s _ => (hF s).differentiableAt.differentiableWithinAt)
    (fun s _ => (hG s).differentiableAt.differentiableWithinAt)
    (fun s _ => (hF s).deriv.trans (hG s).deriv.symm)
    (Set.mem_univ (0 : ℂ)) initial
  exact same (Set.mem_univ t)

/-- `c f - g` has zero ray derivative, so it is constant along the affine ray. -/
theorem S_c_1_cech_weighted_eval_on_ray_v1 (ray : T_5_trial_ray_derivative) :
    T_c_1_cech_weighted_eval_on_ray := by
  intro c hc k H f g hf hg x t
  have evalDiff (y : MPt) : eval y (c • f - g) = c * eval y f - eval y g := by
    change aeval y (c • f - g) = c * aeval y f - aeval y g
    rw [map_sub, map_smul, smul_eq_mul]
  have zero := S_c_1_cech_weighted_eval_on_ray_v1.appendixCCechWeightedDifferenceKernel c hc k H f g hf hg
  simpa only [evalDiff] using
    S_c_1_cech_weighted_eval_on_ray_v1.appendixCCechKernelEvalOnRay ray k x (c • f - g) zero t

end ProjectiveTwistorEinsteinGerms.Cards
