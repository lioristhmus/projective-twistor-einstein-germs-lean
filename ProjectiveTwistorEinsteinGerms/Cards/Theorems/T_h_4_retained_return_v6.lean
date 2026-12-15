module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_moving_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxRecDepth 8500

/-- Every retained true source chart has a chart of the same regenerated
root through its prescribed image. This is over the specified physical
comparison and its moving base map. Frame values are read from those
very two atlases, before choosing the angular square root. -/
def T_h_4_retained_return_v6 : Prop :=
  ∀ {k : ℕ} {κ V E U C α β : Type}
    [Fintype κ] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {Y : GenerationParam k → ℂ → IndependentOperatorTuple κ}
    {sites : Set (H1PassivePointV1 k)}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L Y sites)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {ι σ τ : Type} (M : H3OriginAtlasV6 B ι σ τ) (O : B → IndependentOperatorTuple ι)
    (Rs : ∀ b, H3GeometricRootV4 (O b)) {G : Set (B × MPt)} {K : Set B} {r η t : ℝ}
    (u : B → H1PassiveParameterV1 k) (F : B × MPt → MPt)
    (h : B → CalibratedAffineHom ι κ) (L₀ : B → ℂ)
    {Ω : Set B} {P : Set (B × MPt)} {X : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)}
    (b : B),
    let Z := fun y => Y (u y).1 (u y).2
    let p := (b,(0 : MPt))
    let s := (u b,(0 : MPt))
    let C := fun y => opToCalibratedAffine (O y)
    let T := fun y => opToCalibratedAffine (Z y)
    let A := H.base.rootAtlas
    M.valid O Rs G K r η t →
    H1RelativeContactSkyCoordinatesV1 Ω P C X → p ∈ P → b ∈ K →
    AnalyticAt ℂ u b → AnalyticAt ℂ F p → s ∈ H.base.pointCore →
    (∀ i, ∀ᶠ q in 𝓝 b, (O q).modPatch i = (O b).modPatch i) →
    (∀ᶠ q in 𝓝 b, IsCalibratedAffineObject (L₀ q) (C q) ∧ H3OriginAlgebraV4 (L₀ q) (O q) ∧
      IsCalibratedAffineComparison (C q) (T q) (h q) ∧
      (h q).base =ᶠ[𝓝 (0 : MPt)] (fun x => F (q,x))) →
    ∀ (l : Fin M.M) (v : H3ModQ), (p,v) ∈ M.core l →
    let i := M.lab (M.slot l)
    let a := M.N (M.slot l)
    let φ := (O b).modPatch i
    ∃ (c : α) (w : H3ModQ) (m : H3JointVertexV5 (B × MPt)),
      let j := A.index c
      let ψ := (Z b).modPatch j
      let ct := fun y => M.g (M.slot l) y v
      let cs := fun y : B × MPt => (A.line c).frame.line ((u y.1,F y),w) 1
      (s,w) ∈ H.base.rootCore c ∧
      AtlasMapsTo (O b).OY (O b).phiY (Z b).OY (Z b).phiY (h b).Vsrc (h b).f
        ((O b).Q 0 φ.1 φ.2 (v 0,v 1)) ((Z b).Q 0 ψ.1 ψ.2 (w 0,w 1)) ∧
      m.V ⊆ A.V c ∧ (∀ y ∈ m.W, (u y.1,F y) ∈ A.X c ∩ H.skyParent) ∧
      H4MovingReturnAtV6 O Z F h i j a m b v w ct cs

end ProjectiveTwistorEinsteinGerms.Cards

end
