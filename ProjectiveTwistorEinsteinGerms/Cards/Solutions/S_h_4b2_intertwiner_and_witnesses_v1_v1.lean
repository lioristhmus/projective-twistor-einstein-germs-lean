module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d_flat_and_witnesses_v1

/-!
# Proof of Appendix H.4 Block B2 (`S_h_4b2_intertwiner_and_witnesses_v1_v1`)

Thin assembly of `T_h_4b2_intertwiner_and_witnesses_v1` from:
1. `T_h_4b2a_linear_and_sheaf_mod_v1` — Part (1) (linear/translation module pullbacks and
   order-shift invariance) and Part (2b) (uniqueness on connected domains);
2. `T_h_4b2b_universal_intertwiner_v1` — Part (2a) (universal sheaf-local `Λ_0`-preserving
   module intertwiner);
3. `T_h_4b2d_flat_and_witnesses_v1` — Part (3) (concrete nontrivial anti-vacuity witnesses).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proof of Appendix H.4 Block B2 (`T_h_4b2_intertwiner_and_witnesses_v1`). -/
theorem S_h_4b2_intertwiner_and_witnesses_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB : T_h_4b2b_universal_intertwiner_v1)
    (hD : T_h_4b2d_flat_and_witnesses_v1) :
    T_h_4b2_intertwiner_and_witnesses_v1 :=
  ⟨hA.1, ⟨hB, hA.2.1⟩, hD⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
