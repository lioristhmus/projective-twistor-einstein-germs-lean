module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.3, lines 4681–4689. The flattened transition and its reverse
are sheaf-local and cancel on every matched pair of open conic windows.
The phase paths through the original charts A and B are needed only
where the composite takes values in the opposite outer window. No
surjectivity onto a whole outer window is required. -/
def T_h_3_quantized_transition_v5 : Prop :=
  let edge := fun (X Y : Set F1PhasePt) (K R : F1ZSym → F1ZSym)
      (φ ψ : F1PhasePt → F1PhasePt) =>
    f1IsSheafLocalOpMap X Y K φ ∧ f1IsSheafLocalOpMap Y X R ψ ∧
    ∀ V W, IsOpen V → f1IsConic V → V ⊆ X →
      IsOpen W → f1IsConic W → W ⊆ Y → MapsTo φ W V → MapsTo ψ V W →
      (∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (R (K P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W (K (R Q)) Q)
  let regular := fun (D : Set F1PhasePt) (p : F1PhasePt → F1PhasePt) =>
    ContinuousOn p D ∧ ∀ x ∈ D, ∀ c : ℂ, c ≠ 0 → p (x.1, c • x.2) = ((p x).1, c • (p x).2)
  ∀ (S U A B : Set F1PhasePt) (liftI lowerI old back lowerK liftK : F1ZSym → F1ZSym)
    (f r g s h t Φ ΦInv : F1PhasePt → F1PhasePt),
    IsOpen A → f1IsConic A → IsOpen B → f1IsConic B →
    regular A r → regular A g → regular B s → regular B h →
    (∀ q ∈ U, Φ q ∈ S → f q ∈ A ∧ g (f q) ∈ B ∧ Φ q = h (g (f q)) ∧ r (f q) = q) →
    (∀ q ∈ S, ΦInv q ∈ U → t q ∈ B ∧ s (t q) ∈ A ∧ ΦInv q = r (s (t q)) ∧ h (t q) = q) →
    (∀ a ∈ A, g a ∈ B → s (g a) = a) →
    (∀ b ∈ B, s b ∈ A → g (s b) = b) →
    edge A U liftI lowerI f r →
    edge B A old back g s →
    edge S B lowerK liftK h t →
    edge S U (fun P => liftI (old (lowerK P))) (fun Q => liftK (back (lowerI Q))) Φ ΦInv

end ProjectiveTwistorEinsteinGerms.Cards
end
