module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Two selected operator straightenings are compared on their actual common
physical window. The two local algebra maps are each other's inverse on every
compatible conic pair in these windows. -/
def T_h_1_chosen_straightening_operator_v1 : Prop :=
  ∀ {Vs Vt : Set H3ModQ} {rs rθs rt rθt : ℝ}
    {phiS phiT : F1PhasePt → F1PhasePt} {stS stT : F1ZSym → F1ZSym}
    (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
    (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT)
    (s : H1ChosenStraighteningOperatorInverseV1 S stS)
    (t : H1ChosenStraighteningOperatorInverseV1 T stT),
    let D_s := h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U
    let D_t := h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U
    let Φ := fun p => S.inv (phiT p)
    let ΦInv := fun p => T.inv (phiS p)
    let ψ := fun p => stT (s.inv p)
    let ψInv := fun p => stS (t.inv p)
    f1IsSheafLocalOpMap D_s D_t ψ Φ ∧ f1IsSheafLocalOpMap D_t D_s ψInv ΦInv ∧
    (∀ Us Ut, IsOpen Us → f1IsConic Us → Us ⊆ D_s → IsOpen Ut → f1IsConic Ut → Ut ⊆ D_t →
      Set.MapsTo Φ Ut Us → Set.MapsTo ΦInv Us Ut →
      (∀ m a, f1ZIsAnalytic m Us a → f1ZEqOn Us (ψInv (ψ a)) a) ∧
      (∀ m b, f1ZIsAnalytic m Ut b → f1ZEqOn Ut (ψ (ψInv b)) b))

end ProjectiveTwistorEinsteinGerms.Cards

end
