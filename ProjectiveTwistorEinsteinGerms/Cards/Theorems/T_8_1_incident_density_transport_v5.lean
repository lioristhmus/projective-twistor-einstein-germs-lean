module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Proposition 8.1, lines 1519–1567, D.8, lines 3463–3487.
Use the recovered metric scale. The square of a density is tested by
multiplying the actual vertical derivative and the Kodaira covector.
The initialized root is unique on the base. Choose the source lift once
before all targets and all represented comparisons. On every regular
optical graph close to each marked hit, transport the physical lifted
incidence and the full projective jet in every optical coordinate.
In a ray frame e is the coefficient of the chosen initial density.
At the mark in a unit-speed clock it can be taken equal to C.e0.
The target derivative uses the pulled-back contact frame. -/
def T_8_1_incident_density_transport_v5 : Prop :=
  let root := fun {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField) (s : MPt → ℂ) =>
    ContinuousAt s 0 ∧ s 0 = C.e0 ∧
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart C.O (C.Q x a b z) i →
      ∀ v w, fderiv ℂ (fun y : MPt × R4Z => atlasCoord C.phi (C.Q y.1 a b y.2) i)
        (x,z) (v,w) = 0 →
      ∀ u, C.beta0 * s x ^ 2 * affineVerticalPairing C x a b z i v w u = metricPair (g x) v u
  let lift := fun {ι : Type} (S : RayTuple ι) (C : CalibratedAffineTuple ι) (g : MetricField) =>
    RayRecoversT S g ∧ CalibratedAffineRecovers C g ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
    C.phi = r4Phi S ∧ C.alpha = r4Alpha S ∧ C.c = r4C S ∧
    (∀ a b z, C.Q 0 a b z = r4Q S 0 a b z) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasSame (r4O S) (r4Phi S) (C.Q x a b z) (r4Q S x a b z)) ∧
    root C g (fun _ => 1) ∧ ∀ s, root C g s → s =ᶠ[𝓝 0] (fun _ => 1)
  ∀ {l : ℂ} {ι : Type} [Fintype ι] (S : RayTuple ι), IsRayObjectT l S →
    ∃ (C : CalibratedAffineTuple ι) (g : MetricField), IsCalibratedAffineObject l C ∧ lift S C g ∧
    ∀ {κ : Type} [Fintype κ] (T : RayTuple κ), IsRayObjectT l T →
    ∃ (D : CalibratedAffineTuple κ) (g' : MetricField), IsCalibratedAffineObject l D ∧ lift T D g' ∧
    ∀ h : RayHom ι κ, IsRayComparisonT S T h →
      IsFixedMarkIsometryVia h.1 g g' ∧
      (∀ s t, root C g s → root D g' t → (t ∘ h.1) =ᶠ[𝓝 0] s) ∧
      ∀ V W R U, IsContactDualTranslation S V R → IsContactDualTranslation T W U →
      ∀ i j i' j' P B Q,
        IsCalibratedChartTransition S V R i i' P →
        IsProp81ChartComparison S T V R W U h i' j' B →
        IsCalibratedChartTransition T W U j j' Q →
        let A := (P.comp B).comp Q.inverse
        ∀ a₀ b₀ z₀, r4Sees S 0 a₀ b₀ z₀ i →
        let y := r4Coord S 0 a₀ b₀ z₀ i
        y ∈ A.ray.source →
        ∃ N ∈ 𝓝 (0 : MPt), ∀ᶠ z in 𝓝 y, z ∈ A.ray.source ∧
          let w := A.ray z
          let d := A.unit z
          let u := A.shift z
          let J := (r4G T j j' w)⁻¹ * (h.2.2.2.2.2 i' j' (P.ray z) * r4G S i i' z)
          let X := fun v : R4Z => v.2 • r4Y S i z + v.1 • R i z
          let Y := fun v : R4Z => v.2 • r4Y T j w + v.1 • U j w
          let L := fun v : R4Z => (d⁻¹ * v.1 + u * v.2,v.2)
          d ≠ 0 ∧ J.mulVec (r4I S i z) = r4I T j w ∧
          (∀ v, J.mulVec (X v) = Y (L v) ∧
            bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
            bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2) ∧
          ∀ a b γ ζ E F O G, IsTangentSkyGraph C.O C.phi C.alpha C.Q i z a b γ ζ E F O G →
          let τ := fun t => C.tau (γ t) a b (ζ t) i
          let τ' := fun t => d⁻¹ * τ t + u
          ∀ p ∈ O, γ p ∈ N →
            (∀ᶠ t in 𝓝 p, r4Sees S (γ t) a b (ζ t) i ∧ r4Coord S (γ t) a b (ζ t) i = z ∧
              ∃ c b' Z, r4Sees T (h.1 (γ t)) c b' Z j ∧ r4Coord T (h.1 (γ t)) c b' Z j = w ∧
                AtlasInChart D.O (D.Q (h.1 (γ t)) c b' Z) j ∧ D.tau (h.1 (γ t)) c b' Z j = τ' t) ∧
            AnalyticAt ℂ τ p ∧ deriv τ p ≠ 0 ∧
            (∀ f g, IsRayOpticalSolution (opticalPotential G) O f →
              IsRayOpticalSolution (opticalPotential G) O g →
              f p ≠ 0 → f p * deriv g p - deriv f p * g p ≠ 0 →
              let r := fun t => g t / f t
              IsProjectiveAffineExtension τ r p ∧ IsProjectiveAffineExtension τ' r p ∧
              ∃ t₀ v₀ b₀ : ℂ, v₀ ≠ 0 ∧
                (∀ᶠ t in 𝓝 p, 1 - b₀ * (r t - r p) ≠ 0 ∧
                  τ t = p57ProjectiveJet t₀ v₀ b₀ (r t - r p)) ∧
                let M := p57ProjectiveJetMatrix t₀ v₀ b₀
                let M' := p57ProjectiveJetMatrix (d⁻¹ * t₀ + u) (d⁻¹ * v₀) b₀
                M.det ≠ 0 ∧ M'.det ≠ 0 ∧ M' = !![d⁻¹,u;0,1] * M) ∧
            ∀ e : ℂ, e ^ 2 * deriv τ p = 1 →
              ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ p ∧ σ p = e ∧
                (∀ᶠ t in 𝓝 p, σ t ≠ 0 ∧ σ t ^ 2 * deriv τ t = 1 ∧
                  σ t ^ 2 * (d * deriv τ' t) = 1 ∧
                  iteratedDeriv 2 σ t + opticalPotential G t * σ t = 0 ∧
                  iteratedDeriv 2 (fun x => σ x * τ x) t + opticalPotential G t * (σ t * τ t) = 0 ∧
                  σ t * deriv (fun x => σ x * τ x) t - deriv σ t * (σ t * τ t) = 1 ∧
                  J.mulVec (X (σ t * τ t,σ t)) = Y (σ t * τ' t,σ t) ∧
                  bundleForm (r4H T j w) (r4I T j w) (Y (σ t * τ' t,σ t)) = σ t) ∧
                ∀ s : ℂ → ℂ, ContinuousAt s p → s p = e →
                  (∀ᶠ t in 𝓝 p, s t ^ 2 * (d * deriv τ' t) = 1) → s =ᶠ[𝓝 p] σ

end ProjectiveTwistorEinsteinGerms.Cards
end
