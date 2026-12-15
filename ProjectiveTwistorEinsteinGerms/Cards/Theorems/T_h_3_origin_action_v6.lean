module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_action_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3 and H.4. The actual realized charts carry joint modules for the
original algebra. A standard intertwiner for a conjugated algebra map is
semilinear for the original map on the actual open images. The two charts
and the two base points may belong to different presentations. -/
def T_h_3_origin_action_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι) (a : H3JointVertexV5 (D × MPt)),
    H3VertexRealizesV5 O i a →
    H3OriginActionLawsV6 a ∧
    ∀ {D' κ : Type} [NormedAddCommGroup D'] [NormedSpace ℂ D']
      (O' : D' → IndependentOperatorTuple κ) (j : κ) (b : H3JointVertexV5 (D' × MPt)),
      H3VertexRealizesV5 O' j b → ∀ p ∈ a.W, ∀ q ∈ b.W,
      ∀ (Vi Vj : Set H3ModQ) (zi ti zj tj : ℝ)
        (Y Z : Set F1PhasePt) (Ξ : F1PhasePt → F1PhasePt)
        (φ : F1ZSym → F1ZSym) (T : OpModSec → OpModSec),
        let Ui := h3Tube Vi zi ti
        let Uj := h3Tube Vj zj tj
        IsOpen Vi → 0 < zi → 0 < ti → Ui ⊆ h3Tube a.V a.z a.θ →
        IsOpen Vj → 0 < zj → 0 < tj → Uj ⊆ h3Tube b.V b.z b.θ →
        MapsTo (a.f p) Ui Y → MapsTo (b.f q) Uj Z →
        MapsTo Ξ (a.f p '' Ui) (b.f q '' Uj) → f1IsSheafLocalOpMap Z Y φ Ξ →
        h4IsOpModSemiOn Uj (h1SymbolCone Vj) (h1SymbolCone Vi)
          h4GermStdModAct h4GermStdModAct (fun P => a.up p (φ (b.down q P))) T →
        H3OriginSemilinearV6 a p b q Vi Vj zi ti zj tj Ξ φ T

end ProjectiveTwistorEinsteinGerms.Cards
end
