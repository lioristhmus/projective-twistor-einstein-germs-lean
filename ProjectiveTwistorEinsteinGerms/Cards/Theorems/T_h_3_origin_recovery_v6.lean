module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_recovery_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3. Recover the given marked module in both directions from the
realized coordinate and its nonzero normalization. A comparison in
standard coordinates on the marked sky gives both actual descent
squares, for the same representative on each overlap. -/
def T_h_3_origin_recovery_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : D × MPt),
    let Y := O p.1
    OpIsLocallyStandardModuleAtV2 Y p.2 →
    ∀ i a A c, H3FibreWindowFitsV5 O p i a A → c ≠ 0 →
    H3OriginRecoveryV6 O p i a A c ∧
    ∀ j a' B b, H3FibreWindowFitsV5 O p j a' B → b ≠ 0 →
    ∀ (Q : OpModSec → OpModSec) (X V : Set H3ModQ),
      let Wi := h1SymbolCone X
      let Wj := h1SymbolCone V
      IsOpen X → X ⊆ A.V → IsOpen V → V ⊆ B.V → OpModOvPair Y p.2 i j Wj Wi →
      (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q v)) →
      (∀ d v, opModIsAnalytic d Wj v →
        opModEqOn Wi (opModSmul c (A.read (Y.tauMod p.2 i j (B.back v))))
          (Q (opModSmul b v))) →
      H3OriginDescentSquaresV6 Y p.2 i j A B c b Q X V

end ProjectiveTwistorEinsteinGerms.Cards
end
