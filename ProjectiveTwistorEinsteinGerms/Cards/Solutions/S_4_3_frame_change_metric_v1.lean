module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_metric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `θ(v) = ∂_v ξ + A(v) ξ` with the matrix `A(v)_{lk} = A x l k v`. -/
theorem S_4_3_frame_change_metric_v1.theta_form (B : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (η : MPt → (Fin 6 → ℂ)) (x v : MPt) :
    rayTheta B η x v = fderiv ℂ η x v + (Matrix.of fun l k => B x l k v).mulVec (η x) := by
  funext l
  simp [rayTheta, Matrix.mulVec, dotProduct]

/-- Product rule for one component of `M ξ'`. -/
theorem S_4_3_frame_change_metric_v1.dcomp (ξ' : MPt → (Fin 6 → ℂ))
    (M : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x v : MPt)
    (hξ' : ∀ k, DifferentiableAt ℂ (fun y => ξ' y k) x)
    (hM : ∀ l k, DifferentiableAt ℂ (fun y => M y l k) x) (l : Fin 6) :
    HasFDerivAt (fun y => ∑ k, M y l k * ξ' y k)
      (∑ k, (M x l k • fderiv ℂ (fun y => ξ' y k) x +
        ξ' x k • fderiv ℂ (fun y => M y l k) x)) x ∧
    fderiv ℂ (fun y => ∑ k, M y l k * ξ' y k) x v =
      ∑ k, (M x l k * fderiv ℂ (fun y => ξ' y k) x v +
        ξ' x k * fderiv ℂ (fun y => M y l k) x v) := by
  have h : HasFDerivAt (fun y => ∑ k, M y l k * ξ' y k)
      (∑ k, (M x l k • fderiv ℂ (fun y => ξ' y k) x +
        ξ' x k • fderiv ℂ (fun y => M y l k) x)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hM l k).hasFDerivAt.mul (hξ' k).hasFDerivAt)
  refine ⟨h, ?_⟩
  rw [h.fderiv]
  simp

/-- `∂_v ξ = (∂_v M) ξ' + M ∂_v ξ'` at `x`. -/
theorem S_4_3_frame_change_metric_v1.dxi (ξ ξ' : MPt → (Fin 6 → ℂ))
    (M : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x v : MPt) (hξ' : DifferentiableAt ℂ ξ' x)
    (hM : ∀ l k, DifferentiableAt ℂ (fun y => M y l k) x)
    (hξ : ∀ᶠ y in nhds x, ξ y = (M y).mulVec (ξ' y)) :
    fderiv ℂ ξ x v = (Matrix.of fun l k => fderiv ℂ (fun y => M y l k) x v).mulVec (ξ' x) +
      (M x).mulVec (fderiv ℂ ξ' x v) := by
  have hξ'k : ∀ k, DifferentiableAt ℂ (fun y => ξ' y k) x := fun k => differentiableAt_pi.1 hξ' k
  have hcompD : ∀ l, DifferentiableAt ℂ (fun y => (M y).mulVec (ξ' y) l) x := fun l =>
    (S_4_3_frame_change_metric_v1.dcomp ξ' M x v hξ'k hM l).1.differentiableAt
  have hF : DifferentiableAt ℂ (fun y => (M y).mulVec (ξ' y)) x := differentiableAt_pi.2 hcompD
  have e1 : fderiv ℂ ξ x = fderiv ℂ (fun y => (M y).mulVec (ξ' y)) x :=
    Filter.EventuallyEq.fderiv_eq hξ
  funext l
  rw [e1]
  have e2 := congrArg (fun L : MPt →L[ℂ] ℂ => L v) (fderiv_apply hF l)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at e2
  rw [← e2]
  rw [show (fun y => (M y).mulVec (ξ' y) l) = fun y => ∑ k, M y l k * ξ' y k from rfl,
    (S_4_3_frame_change_metric_v1.dcomp ξ' M x v hξ'k hM l).2]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_apply hξ' k]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  ring

/-- Algebra of the frame change: `θ(v) = M θ'(v)`, then `θᵀ Hm θ = θ'ᵀ (Mᵀ Hm M) θ'`. -/
theorem S_4_3_frame_change_metric_v1 : T_4_3_frame_change_metric := by
  intro A A' ξ ξ' Hm Hm' M x hξ' hM hξ hH hA
  have hθ : ∀ v, rayTheta A ξ x v = (M x).mulVec (rayTheta A' ξ' x v) := by
    intro v
    rw [S_4_3_frame_change_metric_v1.theta_form A ξ x v,
      S_4_3_frame_change_metric_v1.theta_form A' ξ' x v,
      S_4_3_frame_change_metric_v1.dxi ξ ξ' M x v hξ' hM hξ, hξ.self_of_nhds,
      Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec]
    rw [hA v, Matrix.add_mulVec]
    abel
  have key : ∀ u w : Fin 6 → ℂ, bundleForm (Hm x) ((M x).mulVec u) ((M x).mulVec w) =
      bundleForm ((M x).transpose * Hm x * M x) u w := by
    intro u w
    simp only [bundleForm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u (M x).transpose,
      Matrix.vecMul_transpose]
  refine Matrix.ext fun a b => ?_
  simp only [rayMetric, Matrix.of_apply]
  rw [hθ, hθ, key, hH]

end ProjectiveTwistorEinsteinGerms.Cards
