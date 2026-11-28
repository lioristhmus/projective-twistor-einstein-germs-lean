module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields FixedTangent Amplitude Filter Metric
open scoped Topology

/-- Combined nine-direction density readout (`ft5_nine_density`, `ft5_raw_flat`) and polynomial
representative lift (`ft4_point_clause`, `ft4_sourceReadout_of_core`, `ft4_liftedDensity`)
package. -/
def T_5_ft5_nine_density_v1 : Prop :=
  (∀ (f : ℂ → MPt → K5Dir → ℂ) (d : ℂ → MPt → ℂ),
    (∀ j i, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0)) →
    (∀ j i, nineSpinEntries (nineGraphCovectors (f 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) →
    AnalyticAt ℂ (fun b : ℂ × MPt => d b.1 b.2) (0, 0) → d 0 0 ≠ 0 →
    0 < ft5NineRadius f d ∧ ∀ ρ : ℝ, ρ ≤ ft5NineRadius f d →
      (∀ᶠ e in 𝓝 (0 : ℂ), IsNineDirectionMetric ρ (f e) (trialMetricOfGraph f e)) ∧
      (∀ x ∈ ball (0 : MPt) ρ, ∀ (M : ℕ) (a b : Index),
        jetTrunc M (fun ε => trialMetricOfGraph f ε x a b) =
          jetTrunc M (fun ε => d ε x ^ 2 * ft5RawOfAux f d ε x a b)) ∧
      (∀ x ∈ ball (0 : MPt) ρ, ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => ft5RawOfAux f d p.1 p.2 a b) (0, x)) ∧
      ∀ (ε : ℂ) (x : MPt) (a b : Index),
        ft5RawOfAux f d ε x a b = ft5RawOfAux f d ε x b a) ∧
  (∀ (f : ℂ → MPt → K5Dir → ℂ) (d : ℂ → MPt → ℂ),
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ j i, nineSpinEntries (nineGraphCovectors (f 0) x j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) →
    (∀ᶠ x in 𝓝 (0 : MPt), d 0 x ^ 2 = 1) →
    ∀ᶠ x in 𝓝 (0 : MPt), ft5RawOfAux f d 0 x = FixedTangent.metric) ∧
  (∀ {M : ℕ} (C : GenerationStage M),
    (∀ i j, IsOpen (C.overlap i j)) →
    (∀ i j q, JetHolomorphicOn M (fun z => C.point i j z q) (C.overlap i j)) →
    ∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
      AnalyticAt ℂ (fun p : ℂ × P9Pt => jetLift M (C.point i j p.2 q) p.1) (0, z) ∧
      C.point i j z q = jetTrunc M (fun ε => jetLift M (C.point i j z q) ε)) ∧
  (∀ {M : ℕ} (C : GenerationStage M),
    (∀ i j, IsOpen (C.overlap i j)) →
    (∀ i j q, JetHolomorphicOn M (fun z => C.point i j z q) (C.overlap i j)) →
    ∀ (R : SourceStageReadout), FT4ReadoutCore C (ft4PolyReadout C.point R) →
      IsSourceStageReadout C (ft4PolyReadout C.point R)) ∧
  (∀ {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout},
    IsSourceStageReadout C R → ∀ x ∈ Metric.ball (0 : MPt) R.pointRadius,
      AnalyticAt ℂ (fun p : ℂ × MPt => ft4LiftedDensity C p.1 p.2) (0, x) ∧
      jetTrunc (N + 1) (fun ε => ft4LiftedDensity C ε x) = jetCoeffLift N (C.density x))

end ProjectiveTwistorEinsteinGerms.Cards
