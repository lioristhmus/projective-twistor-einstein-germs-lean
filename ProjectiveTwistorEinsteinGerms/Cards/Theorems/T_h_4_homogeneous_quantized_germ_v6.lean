module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.2, G.5 and H.4. The actual homogeneous phases of joint coordinate
tests are jointly analytic, even with varying source charts. Where a
joint homogeneous inverse returns to the first window, the original
operator has a contact germ and the lift preserves the Liouville form. -/
def T_h_4_homogeneous_quantized_germ_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Ω : Set D) (A B : Set F1PhasePt) (Q : D → Set F1PhasePt)
    (g : D → F1PhasePt → F1PhasePt) (k : D → F1ZSym → F1ZSym),
    IsOpen Ω → IsOpen A → f1IsConic A → A ⊆ f1ConicSector →
    IsOpen B → f1IsConic B → B ⊆ f1ConicSector →
    (∀ p ∈ Ω, IsOpen (Q p) ∧ f1IsConic (Q p) ∧ B ⊆ Q p ∧
      MapsTo (g p) A (Q p) ∧ f1IsSheafLocalOpMap (Q p) A (k p) (g p)) →
    (∀ p ∈ Ω, ∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → g p (q.1,t • q.2) = ((g p q).1,t • (g p q).2)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω A (fun p => k p (f1ZCoordY l)) ∧
      f4FamilyIsAnalytic 1 Ω A (fun p => k p (f1ZCoordP l))) →
    AnalyticOnNhd ℂ (fun t : D × F1PhasePt => g t.1 t.2) (Ω ×ˢ A) ∧
    ∀ s : D → F1PhasePt → F1PhasePt,
      AnalyticOnNhd ℂ (fun t : D × F1PhasePt => s t.1 t.2) (Ω ×ˢ B) →
      (∀ p ∈ Ω, ∀ q ∈ B, ∀ t : ℂ, t ≠ 0 → s p (q.1,t • q.2) = ((s p q).1,t • (s p q).2)) →
      (∀ p ∈ Ω, LeftInvOn (s p) (g p) A) →
      (∀ p ∈ Ω, LeftInvOn (g p) (s p) B) →
      ∀ p ∈ Ω, ∀ q ∈ A, g p q ∈ B →
        H3LocalOperatorGermV5 p q (g p q) k ∧
        ∀ v : F1PhasePt, ∑ a : Fin 3, (g p q).2 a * (fderiv ℂ (g p) q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a

end ProjectiveTwistorEinsteinGerms.Cards
end
