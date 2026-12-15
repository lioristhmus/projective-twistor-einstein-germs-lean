module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/-- J.6, original side. At a central source point in an actual ray
overlap, the same stored transition, multiplier and inverse work on
a joint germ. Only the source needs a model sky bound. The second
label can be any actual ancestor of an operator chart. -/
def T_9_12_generated_ray_germ_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ},
    IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ (μ : H1PassiveParameterV1 k), μ ∈ B.nearby ×ˢ ball (0 : ℂ) B.Tc →
    ∀ (i j : K5Chart) (z : P9Pt), ModelSkyIn B.D z →
    z ∈ (B.ray μ.1 μ.2).2.1 i j →
    let E := H1PassiveParameterV1 k
    let F := fun (i j : K5Chart) (ν : E) => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun (ν : E) => B.Y ν.1 ν.2 (.multiplier i j false)
    (∀ᶠ x : E × P9Pt in 𝓝 (μ,z),
      let S := B.ray x.1.1 x.1.2
      x.2 ∈ S.2.1 i j ∧ S.2.2.1 i j x.2 = F i j x.1 x.2 ∧
      S.2.2.2.2.1 i j x.2 = c x.1 x.2 ∧
      AnalyticAt ℂ (fun p : E × P9Pt => F i j p.1 p.2) x ∧
      AnalyticAt ℂ (fun p : E × P9Pt => c p.1 p.2) x ∧
      c x.1 x.2 ≠ 0 ∧ F i j x.1 x.2 ∈ S.2.1 j i ∧
      F j i x.1 (F i j x.1 x.2) = x.2 ∧
      ∀ v, p81ContactForm (F i j x.1 x.2) (fderiv ℂ (F i j x.1) x.2 v) =
        c x.1 x.2 * p81ContactForm x.2 v) ∧
    ∀ᶠ x : E × P9Pt in 𝓝 (μ,F i j μ z),
      x.2 ∈ (B.ray x.1.1 x.1.2).2.1 j i ∧
      AnalyticAt ℂ (fun p : E × P9Pt => F j i p.1 p.2) x ∧
      F i j x.1 (F j i x.1 x.2) = x.2

end ProjectiveTwistorEinsteinGerms.Cards
end
