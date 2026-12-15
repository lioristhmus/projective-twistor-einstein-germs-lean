module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_drop_jet_locality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Both sides of π product comparison only use the indicated finite
Fréchet jet of the right factor of the actual F.1 product. -/
def T_h_5_pi_drop_jet_locality_v1 : Prop :=
  (∀ k q P Q R, (∀ r ≤ k, AnalyticAt ℂ (f1Piece P r) q) →
    h5DropJetEq k q Q R →
    h5DropJetEq k q (f1DropProd P Q) (f1DropProd P R)) ∧
  (∀ k q m P Q, q.1 2 ≠ 0 → h5DropJetEq k (h5PiRefPhase q) P Q →
    h5DropJetEq k q (h5PiRefDrop m P) (h5PiRefDrop m Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
