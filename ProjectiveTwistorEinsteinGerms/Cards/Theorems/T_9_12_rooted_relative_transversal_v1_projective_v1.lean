module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- H.1, H.4 and J.6. At every retained incidence choose an original
root and a coordinate transverse to the ray. The actual generator gives
the five coordinates in the old chart. The augmented incidence map has
a two-sided inverse jointly analytic in the parameter, old ray and slice
level. The same open window carries the Kodaira rows and the intrinsic
affine lift, agreeing with the supplied clock wherever it is a sky lift. -/
def T_9_12_rooted_relative_transversal_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let B := H1PassiveParameterV1 k
    let N := MPt × (ℂ × ℂ)
    let C₀ := fun u : H1PassivePointV1 k => opToCalibratedAffine (O u.1.1 u.1.2)
    (∀ s ∈ F.base.pointCore, ∀ a b z, ∃ (c : α) (q : H3ModQ),
      let σ := (O s.1.1 s.1.2).modPatch (F.base.rootAtlas.index c)
      (s,q) ∈ F.base.rootCore c ∧ P1P1Same a b z σ.1 σ.2 (q 0,q 1)) ∧
    ∀ (c : α) (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ F.base.rootCore c →
      let i := F.base.rootAtlas.index c
      let σ := (O s.1.1 s.1.2).modPatch i
      let y := fun r : B × N =>
        let Z := O r.1.1 r.1.2
        atlasCoord Z.phiY (Z.Q r.2.1 σ.1 σ.2 r.2.2) i
      let r₀ : B × N := (s.1,s.2,(q 0,q 1))
      ∃ (j : Index) (J : B × P9Pt × ℂ → N)
        (T : Bool → Bool → ι → (B × MPt) × (ℂ × ℂ) → ℂ),
        let A := fun r : B × N => (r.1, y r, r.2.1 j)
        AnalyticAt ℂ y r₀ ∧ AnalyticAt ℂ J (A r₀) ∧
        J (A r₀) = r₀.2 ∧
        (∀ᶠ r in 𝓝 r₀, J (A r) = r.2) ∧
        (∀ᶠ t in 𝓝 (A r₀), y (t.1,J t) = t.2.1 ∧ (J t).1 j = t.2.2) ∧
        (∀ᶠ r in 𝓝 r₀,
          let u := (r.1,r.2.1)
          let v := (![r.2.2.1,r.2.2.2] : H3ModQ)
          let Z := O r.1.1 r.1.2
          let den := opModPrincipal 0
            (F.base.rootAtlas.standard c u (F.base.localGenerator c u)) r.2.2 1
          u ∈ F.skyParent ∧ u ∈ F.base.rootAtlas.X c ∧ v ∈ F.base.rootAtlas.V c ∧
          Z.modPatch i = σ ∧ AtlasInChart Z.OY (Z.Q u.2 σ.1 σ.2 r.2.2) i ∧
          den ≠ 0 ∧ (∀ l, h1CoordSymbolActionReadV2 F.base c l (u,v) / den = y r l) ∧
          (∀ t : ℂ, t ≠ 0 → (r.2.2,t) ∈ Z.modDom u.2 i ∧ f1ContactToPhase (y r) t ∈ Z.UOp i) ∧
          (∀ l, AnalyticAt ℂ (fun z => h1SkyKodRowV1 C₀ Prod.snd σ.1 σ.2 i z l) (u,r.2.2)) ∧
          AnalyticAt ℂ (T σ.1 σ.2 i) (u,r.2.2) ∧
          H1ActualAffineSkyLiftAtV1 (C₀ u) u.2 (fun a b z m => T a b m (u,z)) ∧
          (H1ActualAffineSkyLiftAtV1 (C₀ u) u.2 (Z.tau u.2) →
            T σ.1 σ.2 i (u,r.2.2) = Z.tau u.2 σ.1 σ.2 r.2.2 i))

end ProjectiveTwistorEinsteinGerms.Cards
end
