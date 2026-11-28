module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section FNCCartanAssembly

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Parts (b)(c) of the metric transport for the lift `L`, on every point radius `t ≤ r`
(text of `IsLaunchFiniteMetricTransport` with `D.pointRadius` replaced by `t`). -/
def FNCRawDevelopment (N : ℕ) (r : ℝ) (L : FiniteSourceMetricLift) : Prop :=
  ∀ t : ℝ, t ≤ r →
  (∃ ρ K T : ℝ, 0 < ρ ∧ t ≤ K ∧ 1 < T ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (L.rawMetric ε) ρ K T (L.rawGeodesic ε)) ∧
    (∀ x ∈ Metric.ball (0 : MPt) t, ∀ q : Index,
      jetTrunc N (fun ε => L.fromNormal ε x q) =
        jetTrunc N (fun ε => L.rawGeodesic ε 0 x 1 q) ∧
      jetTrunc N (fun ε => L.toNormal ε (L.fromNormal ε x) q) = algebraMap ℂ _ (x q) ∧
      jetTrunc N (fun ε => L.fromNormal ε (L.toNormal ε x) q) = algebraMap ℂ _ (x q)) ∧
    (∀ q : Index, jetTrunc N (fun ε => L.fromNormal ε 0 q) = 0 ∧
      jetTrunc N (fun ε => L.toNormal ε 0 q) = 0) ∧
    ∀ v : MPt, ∀ q : Index,
      jetTrunc N (fun ε => fderiv ℂ (L.fromNormal ε) 0 v q) = algebraMap ℂ _ (v q) ∧
      jetTrunc N (fun ε => fderiv ℂ (L.toNormal ε) 0 v q) = algebraMap ℂ _ (v q)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) t, ∀ a b : Index,
    jetTrunc N (fun ε => L.rawMetric ε x a b) =
      jetTrunc N (fun ε => ActualNonlinearMetricPullback.pullback
        (L.toNormal ε) (L.metric ε) x a b))

/-- Interface (to be proved): for every order `N` and parameter `p`, a lift whose raw part is the
readout lift and whose metric is the Cartan metric, with (b)(c) on some positive radius. -/
def FNCTransportBCSupply {k : ℕ} (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (W : CartanGenerationWitness k) : Prop :=
  ∀ N p, p ∈ a.base → ∃ r : ℝ, 0 < r ∧ ∃ L : FiniteSourceMetricLift,
    L.toRawSourceOpticalLift = (E.readout N p).lift ∧ L.metric = W.metric p ∧
    FNCRawDevelopment N r L

/-- Interface (to be proved on the analytic side): the fresh optics of `B` also hold on the
domains with a smaller positive point radius and the same affine radius. Only the sixteenth
conjunct (confinement of the optical ray in the retained ball) depends on the point radius. -/
def FNCFreshOpticsShrinkable {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ D : GenerationDomains,
    D.affineRadius = B.D.affineRadius → 0 < D.pointRadius → D.pointRadius ≤ B.D.pointRadius →
    IsLaunchFreshStoredOptics P D (B.Y p ε) (B.ray p ε) (W.metric p ε)

end FNCCartanAssembly

section GFTranscriptFormalMetric

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- Supplementary clause on the §5 transcript, not contained in
`HasSec5ExecutionTranscript`: the raw metric of every stage readout is symmetric
near `(ε, x) = (0, 0)` and has the marked flat Gram matrix at the mark modulo
`ε^{N+1}`.

Manuscript basis: the inverse conformal metric is the quadratic form `G^{ab}`
solving the nine-direction system with `η_{ab} G^{ab} = 4` and `g_aux = G^{-1}`
(Proposition 5.2, lines 815–825); the selected scale keeps its value and gradient
at the mark through every correction (lines 1065–1076); Theorem 6.3 compares the
"selected normal geometry" at the fixed mark (lines 1299–1300). The marked Gram
of the nine-direction reconstruction divided by the selected density squared is
the scalar-section construction; the bridge from
that reconstruction to `rawMetric` of the readout is not proved here. Symmetry
off the retained jet is a convention for the analytic representative. -/
def HasMarkedReadoutMetrics {k : ℕ} (a : GenerationInput k) (E : Sec5ExecutionTranscript k) :
    Prop :=
  ∀ p ∈ a.base, ∀ N : ℕ,
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      (E.readout N p).lift.rawMetric q.1 q.2 a₁ b₁ = (E.readout N p).lift.rawMetric q.1 q.2 b₁ a₁) ∧
    ∀ a₁ b₁ : Index, jetTrunc N (fun ε => (E.readout N p).lift.rawMetric ε 0 a₁ b₁) =
      metricOver (JetAlgebra N) a₁ b₁

end GFTranscriptFormalMetric

section FNCSourceConstruction


/-- Interface: the execution transcript with marked readout metrics, on one fixed presentation. -/
def FNCTranscriptSupply : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ E : Sec5ExecutionTranscript k, HasSec5ExecutionTranscript P a E ∧ HasMarkedReadoutMetrics a E

/-- Interface: the analytic side (`LaunchDirectAnalyticNormalization`) with fresh optics on every
smaller point radius. -/
def FNCAnalyticSupply : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
        IsCartanGenerationWitness P a W ∧ IsLaunchAnalyticNormalization P a W B ∧
        FNCFreshOpticsShrinkable P W B

/-- Interface: parts (b)(c) of the metric transport with the Cartan metric. -/
def FNCTransportBCFromTranscript : Prop :=
  ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k),
    HasSec5ExecutionTranscript P a E → HasMarkedReadoutMetrics a E →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J → FNCTransportBCSupply a E W

end FNCSourceConstruction

section FNCTransportBC

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- A geodesic flow of the raw metrics whose time-one map from the mark is `χ`. -/
def FNCRawGeodesicFlow (g : ℂ → MetricField) (χ : ℂ × Point → Point) : Prop :=
  ∃ (γ : ℂ → Point → Point → ℂ → Point) (ρ K T : ℝ), 0 < ρ ∧ 0 < K ∧ 1 < T ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (g ε) ρ K T (γ ε)) ∧
    ∀ x ∈ Metric.ball (0 : Point) K, ∀ᶠ ε in 𝓝 (0 : ℂ), γ ε 0 x 1 = χ (ε, x)

/-- Interface (to be proved): the normal development of a marked raw metric is the time-one map
of a geodesic flow (Theorem 4.1 flow, Lemma 4.2 uniqueness). The hypotheses are the outputs of
`transcriptReadoutFormalMetric` and the readout clauses. -/
def FNCExpFlowSupply : Prop :=
  ∀ (N : ℕ) (g : ℂ → MetricField) (χ ψ : ℂ × Point → Point),
    (∀ a b, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 a b) (0, 0)) →
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : Point)), ∀ a b : Index, g q.1 q.2 a b = g q.1 q.2 b a) →
    (∀ a b : Index, jetTrunc N (fun ε => g ε 0 a b) = metricOver (JetAlgebra N) a b) →
    AnalyticAt ℂ χ (0, 0) → AnalyticAt ℂ ψ (0, 0) →
    (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
      HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) →
    (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) →
    (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      let γ := fun t : ℂ => χ (z.1, t • z.2)
      HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
        connection (g z.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g z.1))
          (χ z) a b m * deriv γ 1 a * deriv γ 1 b)) 1) →
    FNCRawGeodesicFlow g χ

end FNCTransportBC

end ProjectiveTwistorEinsteinGerms.Cards
