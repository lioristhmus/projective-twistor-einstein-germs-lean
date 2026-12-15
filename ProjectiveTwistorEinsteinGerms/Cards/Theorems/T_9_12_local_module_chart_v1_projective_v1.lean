module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- A single independent recentering at the specified point of a root chart
suffices for common phase and operator straightening in the full moving
parameters. Its fibrewise module isomorphisms agree
with the prescribed symbols, also for the inverse, on every smaller open
angular domain. -/
def T_9_12_local_module_chart_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt),
    let i := F.base.rootAtlas.index c
    let σ₀ := (O p₀.1.1 p₀.1.2).modPatch i
    (∃ e : MPt ≃L[ℂ] MPt,
      let P := thm912MarkInV1 p₀.2 e
      P 0 = p₀.2 ∧
      IsIndependentOperatorObjectV2 (L p₀.1.1 p₀.1.2) (h4ReindexPointV1 (O p₀.1.1 p₀.1.2) P)) →
    p₀ ∈ F.base.rootAtlas.X c →
    q₀ ∈ F.base.rootAtlas.V c →
    IsOpen Ω_in → p₀ ∈ Ω_in → Ω_in ⊆ F.skyParent →
    IsOpen U_parent → f1IsConic U_parent →
    (∀ p ∈ Ω_in, U_parent ⊆ (O p.1.1 p.1.2).UOp i) →
    f1ContactToPhase
      (atlasCoord (O p₀.1.1 p₀.1.2).phiY ((O p₀.1.1 p₀.1.2).Q p₀.2 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i) 1 ∈ U_parent →
    Nonempty (Thm912MovingModuleChartV1Projective F c p₀ q₀ Ω_in U_parent)

end ProjectiveTwistorEinsteinGerms.Cards
end
