module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude Filter FixedTangent PlaneWaves
open scoped Topology

/-- The transverse hit time on the chosen canonical target slice commutes with
amplitude truncation. Read the defining coordinate of the target hyperplane
from the analytic path and from the finite path in the same marked coordinates.
At the central hit the analytic time derivative of this coordinate is nonzero.
The finite time has the same residue and its substitution in the finite path
satisfies the slice equation in the finite algebra. -/
def T_6_3_canonical_transverse_hit_jet : Prop :=
  ∀ (N : ℕ) (c : Bool × Bool) (γ : ℂ × ℂ → Point)
    (γN : ℂ → Index → JetAlgebra N) (τ : ℂ → ℂ) (τN : JetAlgebra N),
    let ν := (p1Hat c.1, p1Hat c.2)
    let G := fun p : ℂ × ℂ => γ p ν
    AnalyticAt ℂ γ (0, τ 0) →
    deriv (fun t => G (0, t)) (τ 0) ≠ 0 →
    AnalyticAt ℂ τ 0 →
    (∀ᶠ ε in 𝓝 (0 : ℂ), G (ε, τ ε) = 0) →
    residue N τN = τ 0 →
    (∀ᶠ t in 𝓝 (τ 0), γN t ν = jetTrunc N (fun ε => G (ε, t))) →
    jetTrunc N (fun ε => jetLift N (γN (jetLift N τN ε) ν) ε) = 0 →
    jetTrunc N τ = τN

end ProjectiveTwistorEinsteinGerms.Cards
