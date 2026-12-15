module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped BigOperators

/-- Two specified straightenings of the same physical sky have the identity
angular map. Their phase comparison uses their original inverse maps and the
inverse images of the same physical overlap. -/
def T_h_1_chosen_straightening_phase_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (i : ι) (q0 : ℂ × ℂ) (Vs Vt : Set H3ModQ) (rs rθs rt rθt : ℝ)
    (phiS phiT : F1PhasePt → F1PhasePt) (stS stT : F1ZSym → F1ZSym)
    (isoS isoSInv isoT isoTInv : OpModSec → OpModSec),
    H1ChosenStraighteningV1 O x i q0 Vs rs rθs phiS stS isoS isoSInv →
    H1ChosenStraighteningV1 O x i q0 Vt rt rθt phiT stT isoT isoTInv →
    ∀ (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
      (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT),
    let D_s := h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U
    let D_t := h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U
    let Φ := fun p => S.inv (phiT p)
    let ΦInv := fun p => T.inv (phiS p)
    let lam := fun q => (Φ (h1ChosenStraighteningAxisV1 q 1)).2 0
    IsOpen D_s ∧ IsOpen D_t ∧ f1IsConic D_s ∧ f1IsConic D_t ∧
    Set.MapsTo Φ D_t D_s ∧ Set.MapsTo ΦInv D_s D_t ∧
    (∀ p ∈ D_t, ΦInv (Φ p) = p) ∧ (∀ p ∈ D_s, Φ (ΦInv p) = p) ∧
    AnalyticOnNhd ℂ Φ D_t ∧ AnalyticOnNhd ℂ ΦInv D_s ∧
    h1ChosenStraighteningLiouvilleV1 Φ D_t ∧ h1ChosenStraighteningLiouvilleV1 ΦInv D_s ∧
    (∀ p ∈ D_t, ∀ c : ℂ, c ≠ 0 → Φ (p.1, c • p.2) = ((Φ p).1, c • (Φ p).2)) ∧
    AnalyticOnNhd ℂ lam (Vt ∩ Vs) ∧
    (∀ q ∈ Vt ∩ Vs, lam q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      h1ChosenStraighteningAxisV1 q t ∈ D_t ∧
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (lam q * t)) ∧
    (∀ q ∈ Vt ∩ Vs, ∃ r > 0, Metric.ball q r ⊆ Vt ∩ Vs ∧
      h3Tube (Metric.ball q r) r r ⊆ D_t)

end ProjectiveTwistorEinsteinGerms.Cards

end
