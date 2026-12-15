module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1 and H.4 on an old ordered pair. Any given local inverse on the
actual old double works after analytic parameter change, with the same
four cones and the same operator values. The second part supplies these
data from the original tag at a prescribed point. In both directions
the input symbol may depend on all the new parameters. -/
def T_9_12_pulled_original_edge_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let Φ (i j : ι) (p : H1PassiveParameterV1 k) :=
      f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let tag (i j : ι) (p : H1PassiveParameterV1 k) (q : F1PhasePt) :=
      ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        p ∈ (F.base.opParent b).param ∧ q ∈ (F.base.opParent b).U_i
    let actual (i j : ι) (Ω : Set (H1PassiveParameterV1 k)) (S T V : Set F1PhasePt) :=
      ∀ p ∈ Ω, S ⊆ (Q p).UOp j ∧ T ⊆ (Q p).OOp i j ∧ V ⊆ (Q p).OOp j i
    let pulled (i j : ι) (Ω : Set (H1PassiveParameterV1 k)) (S T V W : Set F1PhasePt)
        (r : H1PassiveParameterV1 k → F1ZSym → F1ZSym) :=
      ∀ {ℓ : ℕ} (π : H1PassiveParameterV1 ℓ → H1PassiveParameterV1 k)
          (Δ : Set (H1PassiveParameterV1 ℓ)),
        IsOpen Δ → AnalyticOnNhd ℂ π Δ → Δ ⊆ π ⁻¹' Ω →
        Δ ⊆ π ⁻¹' F.param ∧
        (∀ μ ∈ Δ, S ⊆ (Q (π μ)).UOp j ∧ T ⊆ (Q (π μ)).OOp i j ∧ V ⊆ (Q (π μ)).OOp j i) ∧
        h912InverseEdgeV1 Δ S T V W (fun μ => Φ i j (π μ)) (fun μ => Φ j i (π μ))
          (fun μ => (Q (π μ)).phiOp i j) (fun μ => r (π μ))
    (∀ i j Ω S T V W r, Set.Nonempty Ω → Ω ⊆ F.param → actual i j Ω S T V →
      h912InverseEdgeV1 Ω S T V W (Φ i j) (Φ j i) (fun p => (Q p).phiOp i j) r →
      pulled i j Ω S T V W r) ∧
    ∀ i j p₀ q₀, p₀ ∈ F.param → tag i j p₀ q₀ →
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (S T V W : Set F1PhasePt)
          (r : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ F.param ∧ q₀ ∈ W ∧ actual i j Ω S T V ∧
        h912InverseEdgeV1 Ω S T V W (Φ i j) (Φ j i) (fun p => (Q p).phiOp i j) r ∧
        pulled i j Ω S T V W r

end ProjectiveTwistorEinsteinGerms.Cards
end
