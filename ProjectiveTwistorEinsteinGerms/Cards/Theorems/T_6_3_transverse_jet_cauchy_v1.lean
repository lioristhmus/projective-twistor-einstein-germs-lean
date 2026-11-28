module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

/-!
# Theorem 6.3 Helper H3: Transverse-Jet Interior Cauchy Bounds (Manuscript L1307)

Derives `HasTransverseJetCauchyBounds a B X` across all fourteen stored component families
(both all finite-order pure spatial derivatives on `B.D.core s` and all finite-order joint
parameter-and-space derivatives on every compact `K ⊆ B.D.core s`) from
`IsLaunchAnalyticNormalization P a W B` and `X N p s x = jetTrunc N (fun ε => B.Y p ε s x)`
on an open neighborhood `U` of `a.retained` inside `B.nearby`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.3 proof L1307.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- L1307 interior Cauchy bounds and `ε = 1` geometric tail convergence for all finite-order
spatial and joint parameter-and-space transverse derivatives across all fourteen stored component
families. -/
def T_6_3_transverse_jet_cauchy_v1 : Prop :=
  ∀ (k : ℕ) (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (U : Set (GenerationParam k))
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)),
    IsGenerationInput a →
    IsLaunchAnalyticNormalization P a W B →
    IsOpen U → a.retained ⊆ U → U ⊆ B.nearby →
    (∀ N p, p ∈ U → ∀ s x, x ∈ B.D.core s →
      X N p s x = jetTrunc N (fun ε => B.Y p ε s x)) →
    HasTransverseJetCauchyBounds a B X

end ProjectiveTwistorEinsteinGerms.Cards

end
