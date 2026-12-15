module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/-- J.6, mixed comparison in the original charts. At every retained
central direction the actual affine map and the prescribed hit map
agree as germs, with the same old sky and inverse incidence. At every
admissible pair of labels at the centre the hit readout has injective
derivative and the indicated contact multiplier. Only the fibrewise
germ is identified. No common lower bound for these germ radii is used. -/
def T_9_12_mixed_sky_germ_v1 : Prop :=
  ∀ {m k : ℕ} {ι : Type} {P : GenerationPresentation} {a : GenerationInput m}
    {W : CartanGenerationWitness m} {B : AnalyticGenerationNormalization m}
    {ℓ ℓMax K Cc : ℝ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    Thm912ComplexSkyChartV1 O Ω R T G A φ γ center δ r H τH →
    ∀ p ∈ B.nearby, ∀ s ∈ ball center δ,
    let D := opToCalibratedAffine (O s.1 s.2)
    let S := B.ray p 1
    let Y := B.Y p 1
    let E := storedEval Y true
    let ψ := fun x => φ (s,x)
    ∀ (C : CalibratedAffineTuple K5Chart) (h : CalibratedAffineHom K5Chart ι),
      IsCalibratedAffineObject (a.label p) C →
      (∀ i j, C.O i j ⊆ S.2.1 i j) → HasH5StoredSkyRestriction C S →
      IsSkyIncidence D.U D.O D.phi D.alpha D.c D.Q → h4IsDarbouxCalibratedAffine D →
      IsCalibratedAffineSkyLift D.O D.phi D.c D.Q D.a D.tau →
      IsFixedMarkIsometryVia ψ (W.metric p 1) (fun x => G (s,x)) →
      W.frame p 1 =ᶠ[𝓝 (0 : Point)] (fun x => A (s,x)) →
      IsCalibratedAffineComparison C D h → h.base =ᶠ[𝓝 (0 : MPt)] ψ ∘ E →
      ∀ (I : K5Chart) (z₀ : P9Pt), CompactModelSky z₀ →
      let c := P.physicalChart I
      let M := storedMoser Y I false
      let X := launchRayStart P Y I
      let q := fun z => (-M z 3,-M z 4)
      let Q := fun z => C.Q (X z) I.2 I.1 (q z)
      let U := fun z => H s c (M z)
      let F := fun (j : ι) z => atlasCoord D.phi (U z) j
      let y := fun (l : K5Chart) z => storedPoint Y I l z
      let b := fun (l : K5Chart) (j : ι) z =>
        h.unit l j (y l z) * Y (.multiplier I l false) z
      let Valid := fun (l : K5Chart) (j : ι) z =>
        AtlasInChart C.O (Q z) l ∧ atlasCoord C.phi (Q z) l ∈ h.Vsrc l ∧
        AtlasInChart D.O (U z) j
      X z₀ = 0 ∧ M z₀ = generationFlatToPhysical z₀ ∧ q z₀ = (z₀ 2,z₀ 4) ∧
      (∃ (i l : K5Chart) (j : ι), Valid l j z₀ ∧
        ∀ᶠ z in 𝓝 z₀,
          E (X z) = hitBase c (M z) ∧ h.base (X z) = ψ (hitBase c (M z)) ∧
          Thm912SliceMatchV1 C D h I.2 I.1 i l j (X z) (q z) ∧
          AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (Q z) (U z) ∧
          AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv (U z) (Q z)) ∧
      ∀ l j, Valid l j z₀ →
        Function.Injective (fderiv ℂ (F j) z₀) ∧
        ∀ᶠ z in 𝓝 z₀, Valid l j z ∧
          z ∈ S.2.1 I l ∧ S.2.2.1 I l z = y l z ∧
          atlasCoord C.phi (Q z) l = y l z ∧ y l z ∈ h.Vsrc l ∧
          AtlasSame D.O D.phi (h.f (l,y l z)) (U z) ∧
          AtlasInChart D.O (h.f (l,y l z)) j ∧
          atlasCoord D.phi (h.f (l,y l z)) j = F j z ∧
          τH s c (M z) j = (h.unit l j (y l z))⁻¹ * C.tau (X z) I.2 I.1 (q z) l +
            h.shift l j (y l z) ∧
          b l j z ≠ 0 ∧ ∀ v : P9Pt,
            p81ContactForm (F j z) (fderiv ℂ (F j) z v) = b l j z * p81ContactForm z v

end ProjectiveTwistorEinsteinGerms.Cards
end
