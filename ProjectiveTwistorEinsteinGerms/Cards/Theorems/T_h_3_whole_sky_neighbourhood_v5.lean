module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- The same finite charts work on a tube about the entire retained
point set. Every active angular direction keeps its actual module
domain and nondegenerate relative half-density on that tube. -/
def T_h_3_whole_sky_neighbourhood_v5 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let A := H.base.rootAtlas
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧
      ∀ s ∈ H.base.pointCore, ∀ t : H1PassivePointV1 k, dist t s < δ →
        let Y := O t.1.1 t.1.2
        t ∈ H.base.pointParent ∧ OpIsLocallyStandardModuleAtV2 Y t.2 ∧
        ∀ l m (q : ℂ × ℂ), ∃ (c : α) (u : H3ModQ),
          let i := A.index c
          let Z := (A.line c).frame
          (s,u) ∈ H.base.rootCore c ∧
          (Y.modPatch i = (O s.1.1 s.1.2).modPatch i) ∧
          P1P1Same l m q (Y.modPatch i).1 (Y.modPatch i).2 (u 0,u 1) ∧
          t ∈ A.X c ∧ u ∈ A.V c ∧ ((u 0,u 1),(1 : ℂ)) ∈ Y.modDom t.2 i ∧
          opModPrincipal 0 (A.standard c t (H.base.localGenerator c t)) (u 0,u 1) 1 ≠ 0 ∧
          lo ≤ ‖Z.line (t,u) 1‖ ∧ ‖Z.line (t,u) 1‖ ≤ hi ∧
          lo ≤ ‖Z.relativeSquare (t,u)‖ ∧ ‖Z.relativeSquare (t,u)‖ ≤ hi ∧
          lo ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi

end ProjectiveTwistorEinsteinGerms.Cards
end
