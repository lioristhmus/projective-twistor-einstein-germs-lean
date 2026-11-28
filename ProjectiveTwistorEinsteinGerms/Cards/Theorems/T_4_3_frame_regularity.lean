module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Regularity of the reconstruction (manuscript 617–640 use it tacitly): if `ξ`, every
`A · l k` and every entry of `Hm` are complex differentiable at every point near the mark,
then near the mark `ξ` and every `y ↦ θ_y(u)` are `C²`, every `y ↦ θ_y(w)` and every entry of
the recovered metric `rayMetric A ξ Hm` are differentiable, and the entries of the recovered
metric are analytic at the mark. -/
def T_4_3_frame_regularity : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
    (∀ᶠ x in nhds (0 : MPt), DifferentiableAt ℂ ξ x ∧
      (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) ∧
      (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x)) →
    (∀ᶠ x in nhds (0 : MPt), ContDiffAt ℂ 2 ξ x ∧
      (∀ u, ContDiffAt ℂ 2 (fun y => rayTheta A ξ y u) x) ∧
      (∀ a b, DifferentiableAt ℂ (fun y => rayMetric A ξ Hm y a b) x) ∧
      (∀ w, DifferentiableAt ℂ (fun y => rayTheta A ξ y w) x)) ∧
    (∀ a b, AnalyticAt ℂ (fun x => rayMetric A ξ Hm x a b) 0)

end ProjectiveTwistorEinsteinGerms.Cards
