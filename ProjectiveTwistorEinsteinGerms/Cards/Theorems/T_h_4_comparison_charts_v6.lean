module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The same local contact and angular maps on a moving native incidence.
The analytic families, inverse germs, and the square root of the moving
angular Jacobian are consequences of the pointwise original comparisons
and their common marked physical germ. -/
def T_h_4_comparison_charts_v6 : Prop :=
  ∀ {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U V : Set E} {P Q : Set (E × MPt)}
    {S : E → CalibratedAffineTuple ι} {T : E → CalibratedAffineTuple κ}
    {X : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    {Y : H1SkyHomogeneousPtV1 E → κ × (Fin 5 → ℂ)},
    H1RelativeContactSkyCoordinatesV1 U P S X →
    H1RelativeContactSkyCoordinatesV1 V Q T Y →
    ∀ p, (p,0) ∈ P → (p,0) ∈ Q →
    ∀ (f : E × MPt → MPt) (h : E → CalibratedAffineHom ι κ),
    AnalyticAt ℂ f (p,0) →
    (∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      (h q).base =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
      IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
      IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
      IsCalibratedAffineSkyLift (S q).O (S q).phi (S q).c (S q).Q (S q).a (S q).tau ∧
      h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q)) →
    ∀ a b (z : H3ModQ) i, AtlasInChart (S p).O ((S p).Q 0 a b (z 0,z 1)) i →
    ∀ c d (w : H3ModQ) j, AtlasInChart (T p).O ((T p).Q 0 c d (w 0,w 1)) j →
    AtlasMapsTo (S p).O (S p).phi (T p).O (T p).phi (h p).Vsrc (h p).f
      ((S p).Q 0 a b (z 0,z 1)) ((T p).Q 0 c d (w 0,w 1)) →
    let o := (p,(0 : MPt))
    let y := fun r : (E × MPt) × H3ModQ =>
      atlasCoord (S r.1.1).phi ((S r.1.1).Q r.1.2 a b (r.2 0,r.2 1)) i
    let u := y (o,z)
    ∃ (Φ Ψ : E → P9Pt → P9Pt) (α : E → P9Pt → ℂ)
      (χ ψ : E × MPt → H3ModQ → H3ModQ) (J : E × MPt → H3ModQ → ℂ),
      AnalyticAt ℂ (fun x : E × P9Pt => Φ x.1 x.2) (p,u) ∧
      AnalyticAt ℂ (fun x : E × P9Pt => Ψ x.1 x.2) (p,Φ p u) ∧
      AnalyticAt ℂ (fun x : E × P9Pt => α x.1 x.2) (p,u) ∧ α p u ≠ 0 ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,u), ∀ v,
        p81ContactForm (Φ x.1 x.2) (fderiv ℂ (Φ x.1) x.2 v) = α x.1 x.2 * p81ContactForm x.2 v) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,u), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
      (∀ᶠ x : E × P9Pt in 𝓝 (p,Φ p u), Φ x.1 (Ψ x.1 x.2) = x.2) ∧
      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (y ((q,0),z)),
        AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi (h q).Vsrc (h q).f
          (i,x) (j,Φ q x)) ∧
      χ o z = w ∧
      AnalyticAt ℂ (fun r : (E × MPt) × H3ModQ => χ r.1 r.2) (o,z) ∧
      AnalyticAt ℂ (fun r : (E × MPt) × H3ModQ => ψ r.1 r.2) (o,w) ∧
      AnalyticAt ℂ (fun r : (E × MPt) × H3ModQ => J r.1 r.2) (o,z) ∧
      ∀ᶠ r : (E × MPt) × H3ModQ in 𝓝 (o,z),
        let μ := r.1
        let q := r.2
        ψ μ (χ μ q) = q ∧ J μ q ≠ 0 ∧
        J μ q ^ 2 =
          (fderiv ℂ (fun t => χ μ t 0) q ![1,0] * fderiv ℂ (fun t => χ μ t 1) q ![0,1] -
           fderiv ℂ (fun t => χ μ t 0) q ![0,1] * fderiv ℂ (fun t => χ μ t 1) q ![1,0]) ∧
        Φ μ.1 (y r) = atlasCoord (T μ.1).phi ((T μ.1).Q (f μ) c d (χ μ q 0,χ μ q 1)) j

end ProjectiveTwistorEinsteinGerms.Cards

end
