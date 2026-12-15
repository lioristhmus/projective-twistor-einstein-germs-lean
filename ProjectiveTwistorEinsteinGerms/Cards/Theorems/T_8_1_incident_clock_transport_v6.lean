module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- §8.1 and D.8. Select the metric lift once per ray object.
The reading of this very lift in every chart is represented by a joint
analytic function of the parameter, point and angle. Every represented
comparison acts on this reading on the original incidence neighborhood,
with its actual target clock and the completed pencil in both directions. -/
def T_8_1_incident_clock_transport_v6 : Prop :=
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
  let chosen := fun {ι : Type} (l : ℂ) (S : RayTuple ι) (C : CalibratedAffineTuple ι) (g : MetricField) =>
    IsCalibratedAffineObject l C ∧ lift S C g ∧
    ∃ E A u v M,
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O S) (r4Phi S) (r4Q S)
        (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) E A u v M x) ∧
      ∀ V R, IsContactDualTranslation S V R →
      ∀ a b z i, r4Sees S 0 a b z i →
        let y := r4Coord S 0 a b z i
        y ∈ V i →
        ∃ O ∈ 𝓝 y, ∀ᶠ x in 𝓝 (0 : MPt), ∀ c d t,
          (AtlasInChart C.O (C.Q x c d t) i →
            r4Sees S x c d t i ∧ r4Coord S x c d t i = atlasCoord C.phi (C.Q x c d t) i) ∧
          (r4Sees S x c d t i → r4Coord S x c d t i ∈ O →
            let z' := r4Coord S x c d t i
            AtlasInChart C.O (C.Q x c d t) i ∧
            ∑ k, v x k • E x k c d t i = r4Y S i z' + C.tau x c d t i • R i z')
  (∀ {l : ℂ} {ι : Type} [Fintype ι] (S : RayTuple ι), IsRayObjectT l S →
    ∃ C g, chosen l S C g) ∧
  (∀ {ι : Type} [Fintype ι] {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι), IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω,
    (∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    ∀ a b z i, r4Sees (S p) 0 a b z i →
    ∃ τ : R4Base k × R4Z → ℂ, AnalyticAt ℂ τ ((p,0),z) ∧
    ∀ᶠ q in 𝓝 p, ∀ C g, chosen (L q) (S q) C g →
      ∃ N ∈ 𝓝 ((0 : MPt),z), IsOpen N ∧ ∀ w ∈ N,
        AtlasInChart C.O (C.Q w.1 a b w.2) i ∧
        r4Sees (S q) w.1 a b w.2 i ∧
        r4Coord (S q) w.1 a b w.2 i = atlasCoord C.phi (C.Q w.1 a b w.2) i ∧
        C.tau w.1 a b w.2 i = τ ((q,w.1),w.2) ∧
        ∀ γ ζ e f D G y t, IsTangentSkyGraph C.O C.phi C.alpha C.Q i y a b γ ζ e f D G →
          t ∈ D → γ t = w.1 → ζ t = w.2 →
          let fτ := fun u => τ ((q,γ u),ζ u)
          deriv fτ t ≠ 0 ∧ scalarSchwarzian fτ t = 2 * opticalPotential G t) ∧
  ∀ {l : ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : RayTuple ι) (T : RayTuple κ) (C : CalibratedAffineTuple ι) (g : MetricField)
    (D : CalibratedAffineTuple κ) (g' : MetricField),
    IsRayObjectT l S → IsRayObjectT l T → chosen l S C g → chosen l T D g' →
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
          (∀ v, J.mulVec (X v) = Y (L v) ∧ J⁻¹.mulVec (Y (L v)) = X v ∧
            bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
            bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2) ∧
          ∀ x ∈ N, ∀ a b t, r4Sees S x a b t i → r4Coord S x a b t i = z →
            let τ := C.tau x a b t i
            let τ' := d⁻¹ * τ + u
            AtlasInChart C.O (C.Q x a b t) i ∧
            (∃ c b' Z, r4Sees T (h.1 x) c b' Z j ∧ r4Coord T (h.1 x) c b' Z j = w ∧
                AtlasInChart D.O (D.Q (h.1 x) c b' Z) j ∧ D.tau (h.1 x) c b' Z j = τ') ∧
            ∀ σ : ℂ, σ ≠ 0 →
              let Xs := X (σ * τ,σ)
              let Ys := Y (σ * τ',σ)
              J.mulVec Xs = Ys ∧ J⁻¹.mulVec Ys = Xs ∧
              bundleForm (r4H S i z) (r4I S i z) Xs = σ ∧
              bundleForm (r4H T j w) (r4I T j w) Ys = σ ∧
              σ⁻¹ • Xs = X (τ,1) ∧ σ⁻¹ • Ys = Y (τ',1) ∧
              J.mulVec (σ⁻¹ • Xs) = σ⁻¹ • Ys ∧
              bundleForm (r4H S i z) (r4I S i z) (σ⁻¹ • Xs) = 1 ∧
              bundleForm (r4H T j w) (r4I T j w) (σ⁻¹ • Ys) = 1

end ProjectiveTwistorEinsteinGerms.Cards
end
