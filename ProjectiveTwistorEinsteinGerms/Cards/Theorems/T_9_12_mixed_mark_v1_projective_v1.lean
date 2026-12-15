module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Matrix

/-- H.1 and J.6. Read the prescribed transverse hit of each retained
model direction in an original rooted chart. Every valid such reading
extends to a joint holomorphic angular reading on a product about the
mark. The actual contact coordinate, sky frame, relative root, passive
frame and all nonzero module heights use that same chart. Every endpoint
root retaining the atlas gives precisely those readings. -/
def T_9_12_mixed_mark_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    HasH1FaithfulSeparatedGermAtV3Projective F →
    Thm912ComplexSkyChartV1 O Ω R T G A φ γ center δ r H τH →
    (∀ s ∈ ball center δ, φ (s,0) = 0) →
    let B := H1PassiveParameterV1 k
    let K := a.retained ×ˢ closedBall (0 : ℂ) Rrad
    let Q := fun s : B => O s.1 s.2
    let J := F.base.rootAtlas
    (∀ s ∈ K, ∃ old : H4OriginalRootAtEndpointV1 (α := α) (Q s) 0,
      h4EndpointKeepsRootAtlasV1 J (s,0) old) ∧
    ∀ s₀ ∈ K, s₀ ∈ ball center δ →
    ∀ (P : GenerationPresentation) (I : K5Chart) (z₀ : P9Pt), CompactModelSky z₀ →
    let u₀ := (![z₀ 2,z₀ 4] : H3ModQ)
    let Z := fun u : H3ModQ => (![0,0,u 0,0,u 1] : P9Pt)
    let W := fun p : B × H3ModQ => H p.1 (P.physicalChart I) (generationFlatToPhysical (Z p.2))
    let read := fun (c : α) (q : H3ModQ) =>
      let j := J.index c
      let m := H s₀ (P.physicalChart I) (generationFlatToPhysical z₀)
      AtlasInChart (Q s₀).OY m j ∧
      h912LegCoordV1 (Q s₀) j (q 0,q 1) = atlasCoord (Q s₀).phiY m j
    Z u₀ = z₀ ∧
    (∃ (c : α) (q₀ : H3ModQ), ((s₀,0),q₀) ∈ F.base.rootCore c ∧
      (s₀,0) ∈ J.X c ∧ q₀ ∈ J.V c ∧ read c q₀) ∧
    ∀ (c : α) (q₀ : H3ModQ), (s₀,0) ∈ J.X c → q₀ ∈ J.V c → read c q₀ →
    let j := J.index c
    let σ := (Q s₀).modPatch j
    let Rf := (J.line c).frame
    ∃ (Δ : Set B) (V₀ : Set H3ModQ) (q : B × H3ModQ → H3ModQ),
      let l := fun p : B × H3ModQ => ((p.1,(0 : MPt)),q p)
      let v := fun p => (q p 0,q p 1)
      IsOpen Δ ∧ s₀ ∈ Δ ∧ Δ ⊆ ball center δ ∧
      IsOpen V₀ ∧ u₀ ∈ V₀ ∧ (∀ u ∈ V₀, ‖u 0‖ < 5/4 ∧ ‖u 1‖ < 5/4) ∧
      q (s₀,u₀) = q₀ ∧ AnalyticOnNhd ℂ q (Δ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => h912LegCoordV1 (Q p.1) j (v p)) (Δ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => (Q p.1).skyFrame 0 j (v p)) (Δ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.line (l p) 1) (Δ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.relativeSquare (l p)) (Δ ×ˢ V₀) ∧
      AnalyticOnNhd ℂ (fun p => Rf.baseFrame (l p).1) (Δ ×ˢ V₀) ∧
      ∀ p ∈ Δ ×ˢ V₀,
        let M := Q p.1
        let y := h912LegCoordV1 M j (v p)
        let t := M.Q 0 σ.1 σ.2 (v p)
        (p.1,0) ∈ J.X c ∧ q p ∈ J.V c ∧ M.modPatch j = σ ∧
        AtlasSame M.OY M.phiY (W p) t ∧
        AtlasInChart M.OY (W p) j ∧ AtlasInChart M.OY t j ∧
        y = atlasCoord M.phiY (W p) j ∧
        (∀ b d z, AtlasSame M.OY M.phiY (W p) (M.Q 0 b d z) ↔
          P1P1Same b d z σ.1 σ.2 (v p)) ∧
        (∀ h : ℂ, h ≠ 0 → (v p,h) ∈ M.modDom 0 j) ∧
        M.skyFrame 0 j (v p) ≠ 0 ∧ Rf.line (l p) 1 ≠ 0 ∧
        Rf.relativeSquare (l p) ≠ 0 ∧ Rf.baseFrame (l p).1 ≠ 0 ∧
        ∀ old : H4OriginalRootAtEndpointV1 (α := α) M 0,
          h4EndpointKeepsRootAtlasV1 J (p.1,0) old →
          old.atlas.index c = j ∧ 0 ∈ old.atlas.X c ∧ q p ∈ old.atlas.V c ∧
          old.atlas.standard c 0 = J.standard c (p.1,0) ∧
          (old.atlas.line c).frame.line (0,q p) = Rf.line (l p) ∧
          (old.atlas.line c).frame.relativeSquare (0,q p) = Rf.relativeSquare (l p) ∧
          (old.atlas.line c).frame.baseFrame 0 = Rf.baseFrame (l p).1 ∧
          h912LegCoordV1 M (old.atlas.index c) (v p) = atlasCoord M.phiY (W p) j

end ProjectiveTwistorEinsteinGerms.Cards
end
