module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Evaluation of the actual forward and reverse F.4 formulas on symbols depending
on the endpoint as well as on the passive parameters. The domain and bounds are
those of the same classical flow and the same generator. -/
def T_9_7_actual_f4_moving_input_family_v1 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D : Set ℂ) (Ω Θ : Set E) (Src Big X W : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
      f4IsClassicalTubeFlow D Ω Src ∅ Big H Φ Ψ →
      (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ Big, Φ a μ q ∈ Src → Ψ a μ (Φ a μ q) = q) →
      f4FamilyIsAnalytic 1 (D ×ˢ Ω) Big (fun x : ℂ × E => B x.1 x.2) →
      (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ Big, f1Principal 1 (B a μ) q = H a μ q) →
      IsOpen Θ → Θ ⊆ Ω → IsOpen X → f1IsConic X → X ⊆ Src →
      IsOpen W → f1IsConic W → W ⊆ Big →
      (∀ a ∈ D, ∀ μ ∈ Θ, MapsTo (Φ a μ) W X) →
      ∀ (m : ℤ) (P : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D ×ˢ Θ) X P →
        f4FamilyIsAnalytic m (D ×ˢ Θ) W (fun x : ℂ × E =>
          f4NormalTransportZ (fun s => B s x.2) (fun s => Φ s x.2) (fun s => Ψ s x.2) m (P x) x.1)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (Ω Θ : Set E) (Big Src Rev Tgt Inv W : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym),
      let D := Metric.ball (0 : ℂ) R
      f4IsClassicalTubeFlow D Ω Src Tgt Big H Φ Ψ →
      f4IsClassicalTubeFlow D Ω Rev Inv Big H Φ Ψ →
      (∀ a ∈ D, ∀ μ ∈ Ω, MapsTo (Ψ a μ) Rev Tgt ∧ MapsTo (Φ a μ) Inv Rev) →
      Inv ⊆ Tgt →
      f4FamilyIsAnalytic 1 (D ×ˢ Ω) Big (fun x : ℂ × E => B x.1 x.2) →
      (∀ a ∈ D, ∀ μ ∈ Ω, ∀ q ∈ Big, f1Principal 1 (B a μ) q = H a μ q) →
      IsOpen Θ → Θ ⊆ Ω → IsOpen W → f1IsConic W → W ⊆ Tgt →
      (∀ a ∈ D, ∀ μ ∈ Θ, MapsTo (Ψ a μ) W Inv) →
      ∀ (m : ℤ) (P : ℂ × E → F1ZSym), f4FamilyIsAnalytic m (D ×ˢ Θ) Inv P →
        f4FamilyIsAnalytic m (D ×ˢ Θ) W (fun x : ℂ × E =>
          f4NormalTransportZ (fun s => f1ZSmul (-1) (B (x.1-s) x.2))
            (f4RevPhi (fun s => Φ s x.2) (fun s => Ψ s x.2) x.1)
            (f4RevPsi (fun s => Φ s x.2) (fun s => Ψ s x.2) x.1) m (P x) x.1))

end ProjectiveTwistorEinsteinGerms.Cards
