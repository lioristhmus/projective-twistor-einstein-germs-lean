module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude PlaneWaves
open scoped Topology

/-- Fix one actual cochain rule before the original input, execute §5 and
normalize its very same finite source stage. Both construction witnesses are
chosen here and their comparison with the Cartan witness is a separate premise. -/
def FiniteSourceConstruction : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasSec5ExecutionTranscript P a E ∧ IsFiniteSourceNormalization P a E F

/-- The direct Cartan witness is constructed in the same fixed marked charts,
then those specific charts are normalized on the common buffered family domains.
The analytical witness has the original input as its argument. -/
def DirectAnalyticNormalization : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
        IsCartanGenerationWitness P a W ∧ IsAnalyticGenerationNormalization P a W B

abbrev CartanMetricJets (k : ℕ) :=
  (N : ℕ) → GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)

/-- The formal spatial Taylor matrices of the direct witness at finite amplitude
order. This links both its formal record and every Taylor coefficient to W. -/
def IsCartanMetricJets {k : ℕ} (a : GenerationInput k) (W : CartanGenerationWitness k)
    (J : CartanMetricJets k) : Prop :=
  ∀ N p, p ∈ a.base →
    IsFiniteGenerationMetric N (a.label p) (a.input p) (J N p) ∧
    ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (W.metric p ε) h) ∧
      ∀ i j d, MvPowerSeries.coeff d (J N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))

/-- Construction debt in the initial formal comparison of §6.3. -/
def DirectCartanTaylorConstruction : Prop :=
  ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k) (W : CartanGenerationWitness k),
    IsCartanGenerationWitness P a W → ∃ J : CartanMetricJets k, IsCartanMetricJets a W J

/-- Construction debt in §6.3 after formal metric comparison. This promotes
the coefficient identity of the marked normal metrics to fixed-parameter spatial germs of the
two normalized tuples, including inverse transitions. The germs contain the
whole marked compact sky for each parameter in the common open neighborhood. -/
def NormalizedJetComparison (P : GenerationPresentation) : Prop :=
  ∀ (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (W : CartanGenerationWitness k) (F : FiniteGenerationNormalization k)
    (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    HasSec5ExecutionTranscript P a E → IsCartanGenerationWitness P a W →
    IsFiniteSourceNormalization P a E F → IsAnalyticGenerationNormalization P a W B →
    IsCartanMetricJets a W J →
    (∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
      MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) →
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y)

/-- The analytic value of the generated family shares the original complete
records, the normalized ray objects, and the marked canonical comparisons.
The joint representatives are defined on the common open family neighborhood
and uniform tail estimates hold on the retained compact family. -/
def GeneratedFamilyConclusion {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) : Prop :=
  ∃ (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)),
    HasSec5ExecutionTranscript P a E ∧ IsCartanGenerationWitness P a W ∧
    IsFiniteSourceNormalization P a E F ∧ IsAnalyticGenerationNormalization P a W B ∧
    IsOpen (storedJetComparisonBase F B) ∧ a.retained ⊆ storedJetComparisonBase F B ∧
    IsStoredJetExtension F B X ∧
    (∀ n m (h : n ≤ m) p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ B.D.core s →
      truncate h (X m p s x) = X n p s x) ∧
    (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc → ∀ p ∈ a.retained, ∀ s x, x ∈ B.D.core s →
      HasSum (ampTaylorCoeff (fun ε => B.Y p ε s x)) (B.Y p 1 s x) ∧
      ∀ N : ℕ, ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
        B.bound * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
    ∀ p ∈ storedJetComparisonBase F B,
      IsRayObjectT (a.label p) (B.ray p 1) ∧
      IsRayComparisonT (B.ray p 1) (W.ray p 1) (B.comparison p 1) ∧
      (RayHom.base (B.comparison p 1)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p 1) true ∧
      ∃ g : MetricField, RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
        FixedMarkIsometric g (W.metric p 1) ∧
        germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
        germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
        (∃ δ ρ : ℝ, IsOriginalInput (germInput (a.label p) g δ ρ) ∧
          OriginalInputEquiv (germInput (a.label p) g δ ρ) (a.input p)) ∧
        ∀ g' : MetricField, IsMarkedEinsteinGerm (a.label p) g' →
          germPlusRecord (a.label p) g' = generationPlus (a.input p) →
          germMinusRecord (a.label p) g' = generationMinus (a.input p) →
          FixedMarkIsometric g g'

/-- Every individual original pair is a zero-dimensional parameter test case. -/
def singleGenerationInput (Λ : ℂ) (a : OriginalInputRep) : GenerationInput 0 where
  base := Set.univ
  retained := {0}
  label := fun _ => Λ
  input := fun _ => a
  spin := fun _ _ => 1
  spinInv := fun _ _ => 1

end ProjectiveTwistorEinsteinGerms.Cards
