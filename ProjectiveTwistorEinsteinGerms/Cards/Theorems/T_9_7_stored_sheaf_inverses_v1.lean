module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Exact oriented inverse on each local source window from the same
prescribed sheaf representatives and the parent inverse law. -/
def T_9_7_stored_sheaf_inverses_v1 : Prop :=
  ∀ (U D V : Set F1PhasePt) (F G : F1ZSym → F1ZSym)
    (A AInv : F1PhasePt → F1PhasePt) (Fm Gm : ℤ → F1ZSym → F1ZSym),
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    IsOpen D → f1IsConic D → IsOpen V → f1IsConic V → V ⊆ U →
    ContinuousOn A D →
    (∀ q ∈ D, ∀ c : ℂ, c ≠ 0 → A (q.1, c • q.2) = ((A q).1, c • (A q).2)) →
    MapsTo A D U → MapsTo AInv V D → (∀ q ∈ V, A (AInv q) = q) →
    f1IsSheafLocalOpMap U D F A → f1IsSheafLocalOpMap D V G AInv →
    (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn D (F P) (Fm m P)) →
    (∀ m P, f1ZIsAnalytic m D P → f1ZEqOn V (G P) (Gm m P)) →
    (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn V (Gm m (Fm m P)) P) →
    ∀ (X Y : Set F1PhasePt), IsOpen X → f1IsConic X → X ⊆ U →
      IsOpen Y → f1IsConic Y → Y ⊆ V → Y ⊆ X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (G (F P)) P

end ProjectiveTwistorEinsteinGerms.Cards

end
