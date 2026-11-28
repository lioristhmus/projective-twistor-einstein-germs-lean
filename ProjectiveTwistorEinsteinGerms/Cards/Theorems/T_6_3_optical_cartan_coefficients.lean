module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The analytic optical equation on the Cartan side of Theorem 6.3 gives
both the identity initialization and the coefficientwise optical equations
for the amplitude truncation, with the truncated actual potential. -/
def T_6_3_optical_cartan_coefficients : Prop :=
  ∀ (N : ℕ) (D : Set ℂ) (r : ℝ) (K : ℂ × ℂ → ℂ)
    (H : ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    IsOpen D → 0 < r →
    AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) r ×ˢ D) →
    (∀ i j, AnalyticOnNhd ℂ (fun p => H p i j) (Metric.ball (0 : ℂ) r ×ˢ D)) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r,
      IsOpticalFundamentalOn D (fun t => K (ε, t)) (fun t => H (ε, t))) →
    let Kf := fun t => jetTrunc N (fun ε => K (ε, t))
    let F := fun t i j => jetTrunc N (fun ε => H (ε, t) i j)
    F 0 = (1 : Matrix (Fin 2) (Fin 2) (JetAlgebra N)) ∧
    ∀ t ∈ D, ∀ (j : Fin 2) (k : ℕ), k ≤ N →
      HasDerivAt (fun s => jetCoeff N (F s 0 j) k) (jetCoeff N (F t 1 j) k) t ∧
      HasDerivAt (fun s => jetCoeff N (F s 1 j) k) (-(jetCoeff N (Kf t * F t 0 j) k)) t

end ProjectiveTwistorEinsteinGerms.Cards
