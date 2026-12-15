module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The leading coefficient of the given central edge is constant on its
connected angular window. The operator and module inverses may be given
on different compatible phase collars. -/
def T_h_3_shared_central_edge_constant_leading_v1 : Prop :=
  ∀ (S T Uold : Set F1PhasePt) (A₀ : Set H3ModQ) (Φ Ψ : F1PhasePt → F1PhasePt)
    (φ φInv : F1ZSym → F1ZSym) (k : H3ModQ → ℂ) (M MI : OpModSec → OpModSec),
    let Z := h1SymbolCone A₀
    IsOpen S → f1IsConic S → S ⊆ f1ConicSector → IsOpen T → f1IsConic T →
    IsOpen Uold → f1IsConic Uold → Uold ⊆ f1ConicSector →
    IsOpen A₀ → IsPreconnected A₀ → (0 : H3ModQ) ∈ A₀ →
    h1ChosenStraighteningAxisV1 0 1 ∈ T →
    MapsTo Φ T S → LeftInvOn Ψ Φ T → AnalyticOnNhd ℂ Φ T → AnalyticOnNhd ℂ Ψ S →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2)) →
    (∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Ψ (p.1,c • p.2) = ((Ψ p).1,c • (Ψ p).2)) →
    h1ChosenStraighteningLiouvilleV1 Φ T → AnalyticOnNhd ℂ k A₀ →
    (∀ q ∈ A₀, k q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (k q * t)) →
    f1IsSheafLocalOpMap S T φ Φ → f1IsSheafLocalOpMap T S φInv Ψ →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ S → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φInv (φ P)) P) →
    (∀ U, IsOpen U → f1IsConic U → U ⊆ T → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φ (φInv P)) P) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Φ V U →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D U P → h2FamilyIsAnalytic m D V (fun a => φ (P a))) →
    (∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Ψ U V →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D V P → h2FamilyIsAnalytic m D U (fun a => φInv (P a))) →
    h4IsOpModSemiOn Uold Z Z h4GermStdModAct h4GermStdModAct φ M →
    (∀ A, IsOpen A → A ⊆ A₀ →
      let W := h1SymbolCone A
      (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d W (M v) ∧ opModEqOn W (MI (M v)) v) ∧
      ∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w → opModEqOn W v w →
        opModEqOn W (MI v) (MI w)) →
    let c := M opModGen0 0 (0,0) 1
    c ≠ 0 ∧ ∀ q ∈ A₀, M opModGen0 0 (q 0,q 1) 1 = c

end ProjectiveTwistorEinsteinGerms.Cards
