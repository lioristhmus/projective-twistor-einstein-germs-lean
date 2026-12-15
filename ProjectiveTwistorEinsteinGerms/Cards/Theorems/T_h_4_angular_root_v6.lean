module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A moving angular identification admits a holomorphic Jacobian
root at every incident point. Its sign can realize either prescribed
central square root. The inverse only needs to be a left inverse germ. -/
def T_h_4_angular_root_v6 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E) (v : H3ModQ) (χ ψ : E → H3ModQ → H3ModQ),
    let d := fun μ q =>
      fderiv ℂ (fun u => χ μ u 0) q ![1,0] * fderiv ℂ (fun u => χ μ u 1) q ![0,1] -
      fderiv ℂ (fun u => χ μ u 0) q ![0,1] * fderiv ℂ (fun u => χ μ u 1) q ![1,0]
    AnalyticAt ℂ (fun r : E × H3ModQ => χ r.1 r.2) (p,v) →
    AnalyticAt ℂ (fun r : E × H3ModQ => ψ r.1 r.2) (p,χ p v) →
    (∀ᶠ r : E × H3ModQ in 𝓝 (p,v), ψ r.1 (χ r.1 r.2) = r.2) →
    d p v ≠ 0 ∧ ∃ J : E → H3ModQ → ℂ,
      AnalyticAt ℂ (fun r : E × H3ModQ => J r.1 r.2) (p,v) ∧
      (∀ᶠ r : E × H3ModQ in 𝓝 (p,v), J r.1 r.2 ≠ 0 ∧ J r.1 r.2 ^ 2 = d r.1 r.2) ∧
      ∀ t : ℂ, t ^ 2 = d p v →
        ∃ s : ℂ, s ^ 2 = 1 ∧ s * J p v = t ∧
          ∀ᶠ r : E × H3ModQ in 𝓝 (p,v), (s * J r.1 r.2) ^ 2 = d r.1 r.2

end ProjectiveTwistorEinsteinGerms.Cards

end
