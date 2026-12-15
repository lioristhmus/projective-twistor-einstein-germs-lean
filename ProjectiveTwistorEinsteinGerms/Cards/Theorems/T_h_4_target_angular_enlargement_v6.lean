module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A simultaneous open enlargement of the angular root cores at a
fixed passive point. On every incident pair in the enlargement
one still has a joint edge of the given operator family. -/
def T_h_4_target_angular_enlargement_v6 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (π : B → H1PassiveParameterV1 k) (b : B) (x : MPt),
    AnalyticAt ℂ π b →
    ∃ W : α → Set H3ModQ,
      (∀ c, IsOpen (W c) ∧ ∀ q, ((π b,x),q) ∈ F.base.rootCore c → q ∈ W c) ∧
      ∀ (c d : α) (q w : H3ModQ), q ∈ W c → w ∈ W d →
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let Q (u : B) := O (π u).1 (π u).2
    let σ := (Q b).modPatch i
    let τ := (Q b).modPatch j
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (w 0,w 1) →
    ∀ t : ℂ, t ≠ 0 →
    let z := f1ContactToPhase (atlasCoord (Q b).phiY ((Q b).Q x σ.1 σ.2 (q 0,q 1)) i) t
    let Φ (u : B) := f1ContactSymplect ((Q u).phiY i j) ((Q u).cY i j)
    ∃ (Δ : Set B) (S T : Set F1PhasePt),
      h912ForwardEdgeV1 Δ S T Φ (fun u => (Q u).phiOp i j) ∧
      b ∈ Δ ∧ z ∈ T ∧ Φ b z ∈ S ∧
      (∀ p ∈ Δ, T ⊆ (Q p).OOp i j ∧ S ⊆ (Q p).UOp j) ∧
      AnalyticAt ℂ (fun y : B × F1PhasePt => Φ y.1 y.2) (b,z)

end ProjectiveTwistorEinsteinGerms.Cards
end
