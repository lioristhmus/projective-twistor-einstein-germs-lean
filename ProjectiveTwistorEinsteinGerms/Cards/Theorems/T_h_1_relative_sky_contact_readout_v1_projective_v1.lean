module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Read precisely the old contact coordinates on the retained sky cover.
The direct route uses a relative incidence evaluation, its classifying map
and its angular comparison with the old sky. The operator route uses the
coordinate symbols of the same straightening, then computes the five
coordinate actions on the original generator in its selected module frame. -/
def T_h_1_relative_sky_contact_readout_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (sites : Set (H1PassivePointV1 k))
    (A : H1BoundedIndependentFamilyV2 (α := α) (β := β) a Tin R D L O sites),
  let B := H1PassivePointV1 k
  let old := fun p : B × H3ModQ =>
    let o := O p.1.1.1 p.1.1.2
    let i := A.rootAtlas.index
    fun c : α =>
      atlasCoord o.phiY
        (o.Q p.1.2 (o.modPatch (i c)).1 (o.modPatch (i c)).2 (p.2 0, p.2 1)) (i c)
  let e := fun (c : α) (p : B × H3ModQ) (u : OpModSec) =>
    opModPrincipal 0 (A.rootAtlas.standard c p.1 u) (p.2 0, p.2 1) 1
  let P := fun j : Fin 5 => f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)
  (∀ s ∈ A.pointCore, ∀ l m (q : ℂ × ℂ),
    ∃ (c : α) (v : H3ModQ), (s,v) ∈ A.rootCore c ∧
      P1P1Same l m q ((O s.1.1 s.1.2).modPatch (A.rootAtlas.index c)).1
        ((O s.1.1 s.1.2).modPatch (A.rootAtlas.index c)).2 (v 0,v 1)) ∧
  ∀ c : α,
    let X := A.rootAtlas.X c
    let W := A.rootAtlas.V c
    let i := A.rootAtlas.index c
    let den := fun p : B × H3ModQ => e c p (A.localGenerator c p.1)
    let num := fun j (p : B × H3ModQ) =>
      e c p ((O p.1.1.1 p.1.1.2).modAct p.1.2 i (P j) (A.localGenerator c p.1))
    ((∀ (S : Set B) (J : Set H3ModQ) (classify : B → B)
        (angle : B × H3ModQ → H3ModQ) (eval : B × H3ModQ → P9Pt),
      AnalyticOnNhd ℂ classify X → AnalyticOnNhd ℂ angle (X ×ˢ W) →
      AnalyticOnNhd ℂ eval (S ×ˢ J) →
      MapsTo (fun p => (classify p.1, angle p)) (X ×ˢ W) (S ×ˢ J) →
      (∀ p ∈ X ×ˢ W, eval (classify p.1, angle p) = old p c) →
      AnalyticOnNhd ℂ (fun p => old p c) (X ×ˢ W)) ∧
    (AnalyticOnNhd ℂ den (X ×ˢ W) ∧
      ∀ p ∈ X ×ˢ W, den p ≠ 0 ∧ ∀ j, num j p / den p = old p c j) ∧
    (∀ (T : Set F1PhasePt) (straight : B → F1ZSym → F1ZSym),
      (∀ q ∈ W, h1SymbolAxis q ∈ T) →
      h1CoordinateSymbolFamilyV1 X T straight →
      (∀ s ∈ X, ∃ q₀ rZ rTheta phase inv,
        H1ChosenStraighteningV1 (O s.1.1 s.1.2) s.2 i q₀ W rZ rTheta phase
          (straight s) (A.rootAtlas.standard c s) inv ∧ T ⊆ h3Tube W rZ rTheta) →
      AnalyticOnNhd ℂ (fun p => old p c) (X ×ˢ W) ∧
        ∀ j, AnalyticOnNhd ℂ (num j) (X ×ˢ W)))

end ProjectiveTwistorEinsteinGerms.Cards

end
