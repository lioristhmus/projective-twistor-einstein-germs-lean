module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- H.3–H.4. At every retained central root, straighten the actual moving
sky jointly with an analytic passive parameter, keeping the chosen angle
and original label. Both phase and operator directions are on the same
vertex over the old root window. The passive map may be the identity
or the amplitude-one section of the generated family. -/
def T_h_4_return_vertex_v6 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {Y : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L Y sites)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (f : B → H1PassiveParameterV1 k) (c : α) (b : B) (u : H3ModQ),
    let A := H.base.rootAtlas
    let O := fun b => Y (f b).1 (f b).2
    let ξ := fun p : B × MPt => (f p.1,p.2)
    AnalyticAt ℂ f b → ((f b,(0 : MPt)),u) ∈ H.base.rootCore c →
    ∃ n : H3JointVertexV5 (B × MPt),
      H3VertexRealizesV5 O (A.index c) n ∧ (b,(0 : MPt)) ∈ n.W ∧ u ∈ n.V ∧
      n.V ⊆ A.V c ∧ MapsTo ξ n.W (A.X c ∩ H.skyParent) ∧
      ∀ p ∈ n.W, (O p.1).modPatch (A.index c) = (O b).modPatch (A.index c)

end ProjectiveTwistorEinsteinGerms.Cards
end
