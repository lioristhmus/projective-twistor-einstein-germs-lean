module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_strict_v2_interfaces_v1
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Theorem 6.3 Milestone Interfaces (Plan 6.3-2 Part B / Option B-1)

Pure definition card (zero proof terms) defining the Part B interfaces for the Theorem 6.3
milestone candidate `T_6_3_coefficient_comparison_convergence_v1`, extending the registered Part A
definitions (`D_6_3_strict_v2_interfaces_v1`):

* `componentTransverseJetBounds`: manuscript L1307 interior Cauchy bounds and `ε = 1` geometric
  tail convergence for a scalar component `Y` / `X`, covering BOTH:
  1. all finite-order pure spatial transverse derivatives `iteratedFDeriv ℂ m` uniformly over
     `a.retained × closedBall 0 Tc × core`, and
  2. all finite-order joint parameter-and-space transverse derivatives
     `iteratedFDeriv ℂ m` on `GenerationParam k × E` uniformly over
     `a.retained × closedBall 0 Tc × K` for every compact `K ⊆ core` (handling all `k : ℕ`,
     including `k = 0`, uniformly and non-vacuously).
* `storedAffine`: chart-to-chart affine transition `(z, t) ↦ (φ_ij(z), c_ij(z)⁻¹ t + a_ij(z))`
  read from the six scalar `.affine` components.
* `IsLaunchFiniteSourceNormalizationWithSection`: strengthens v10
  `IsLaunchFiniteSourceNormalization` within the same single existential witness
  `(L, A, normalized, Y)` by restoring `IsStoredCauchySection (Y ε) (normalized ε)` inside
  `∀ᶠ ε in 𝓝 0` (manuscript L1283: finite normalization retains the selected whole section).
* `HasStoredTwoSidedInversesAndCocycles`: explicit two-sided inverse identities
  (`M_i ∘ M_i⁻¹ = id` on a uniform physical sky open neighborhood `V i`, `E_4⁻¹ ∘ E_4 = id` on a
  uniform ball `ball 0 rE`, `affine_ji ∘ affine_ij = id` on nested fiber domains with a uniform
  non-vacuous central fiber radius `rAff > 0`, plus multiplicative and matrix inverses) and exact
  triple-overlap cocycles (contact, multiplier, optical, affine) across `‖ε‖ ≤ B.Tc` (in particular
  at `ε = 1` and hence for every truncation `N`).
* `HasTransverseJetCauchyBounds`: applies `componentTransverseJetBounds` across all fourteen
  stored component families (`StoredRayComponent`), mirroring `StoredRayAnalyticOn`.
* `StoredTupleAgreementStrictV2`: unified Theorem 6.3 conclusion bundle combining
  `IsStoredJetExtension`, projective truncation compatibility, `ε = 1` series convergence, Q9
  conditional and uniform Cauchy tail estimates (eq. (42)), `HasStoredTwoSidedInversesAndCocycles`,
  and `HasTransverseJetCauchyBounds`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 (L1226–1276), §6.3 Theorem 6.3 (L1281–1309).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology BigOperators

/-- Manuscript L1307 transverse-jet interior Cauchy bounds and `ε = 1` geometric tail convergence
for a single scalar component on its concrete coordinate space `E`, covering both:
1. all finite-order pure spatial derivatives `iteratedFDeriv ℂ m` uniformly over `retained × core`,
2. all finite-order joint parameter-and-space derivatives `iteratedFDeriv ℂ m` on
   `GenerationParam k × E` uniformly over `retained × K` for every compact `K ⊆ core` (for all
   `k : ℕ`, including `k = 0`). -/
def componentTransverseJetBounds {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (retained : Set (GenerationParam k)) (Tc : ℝ) (core : Set E)
    (Y : GenerationParam k → ℂ → E → ℂ)
    (X : (N : ℕ) → GenerationParam k → E → JetAlgebra N) : Prop :=
  -- (1) Pure spatial transverse jets uniformly on the whole `core`
  (∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧
    (∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ core,
      ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
        ‖iteratedFDeriv ℂ m (fun y => Y p ε y) x v‖ ≤ Cm) ∧
    ∀ Tstar : ℝ, 1 < Tstar → Tstar < Tc →
      ∀ p ∈ retained, ∀ x ∈ core,
        ∀ v : Fin m → E, (∀ j, ‖v j‖ ≤ 1) →
          HasSum
            (ampTaylorCoeff (fun ε => iteratedFDeriv ℂ m (fun y => Y p ε y) x v))
            (iteratedFDeriv ℂ m (fun y => Y p 1 y) x v) ∧
          ∀ N : ℕ,
            ‖iteratedFDeriv ℂ m (fun y => Y p 1 y) x v -
              iteratedFDeriv ℂ m (fun y => polynomialValueAtOne N (X N p y)) x v‖ ≤
              Cm * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
  -- (2) Joint parameter-and-space transverse jets uniformly on every compact `K ⊆ core`
  ∀ K : Set E, IsCompact K → K ⊆ core →
    ∀ m : ℕ, ∃ CKm : ℝ, 0 ≤ CKm ∧
      (∀ p ∈ retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ K,
        ∀ v : Fin m → GenerationParam k × E, (∀ j, ‖v j‖ ≤ 1) →
          ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v‖ ≤ CKm) ∧
      ∀ Tstar : ℝ, 1 < Tstar → Tstar < Tc →
        ∀ p ∈ retained, ∀ x ∈ K,
          ∀ v : Fin m → GenerationParam k × E, (∀ j, ‖v j‖ ≤ 1) →
            HasSum
              (ampTaylorCoeff (fun ε =>
                iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 ε u.2) (p, x) v))
              (iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 1 u.2) (p, x) v) ∧
            ∀ N : ℕ,
              ‖iteratedFDeriv ℂ m (fun u : GenerationParam k × E => Y u.1 1 u.2) (p, x) v -
                iteratedFDeriv ℂ m
                  (fun u : GenerationParam k × E => polynomialValueAtOne N (X N u.1 u.2))
                  (p, x) v‖ ≤
                CKm * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)

/-- Stored affine transition map `(z, t) ↦ (φ_{ij}(z), c_{ij}(z)⁻¹ t + a_{ij}(z))` read from
the six scalar `.affine` slots of `Y`. -/
def storedAffine (Y : StoredRayTuple ℂ) (i j : K5Chart) (p : P9Pt × ℂ) : P9Pt × ℂ :=
  (fun q : Fin 5 => Y (.affine i j q.castSucc) p, Y (.affine i j (Fin.last 5)) p)

/-- Strengthened finite-side normalization restoring `IsStoredCauchySection (Y ε) (normalized ε)`
inside the same single existential witness `(L, A, normalized, Y)` as v10
`IsLaunchFiniteSourceNormalization` (manuscript L1283: finite normalization retains the selected
whole section). Dropping the single added conjunct recovers `IsLaunchFiniteSourceNormalization`. -/
def IsLaunchFiniteSourceNormalizationWithSection {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) : Prop :=
  (IsOpen F.nearby ∧ a.retained ⊆ F.nearby ∧ F.nearby ⊆ a.base) ∧
  (∀ N s, IsOpen (F.jointCore N s) ∧ F.nearby ×ˢ StoredSkyCore s ⊆ F.jointCore N s ∧
    ∀ z ∈ F.jointCore N s, z.1 ∈ F.nearby ∧ z.2 ∈ (F.domain N z.1).core s) ∧
  ∀ N p, p ∈ F.nearby →
    HasCommonSkyBuffer (F.domain N p) ∧
    IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p) ∧
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (normalized : ℂ → RayTuple K5Chart)
      (Y : ℂ → StoredRayTuple ℂ),
      let physical := generationPhysicalRay P (a.label p) L A
      L.toRawSourceOpticalLift = (E.readout N p).lift ∧
      (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius ∧
      (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius ∧
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A ∧
      IsActualCentralStorage (F.domain N p) (Y 0) (normalized 0) ∧
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
        (fun _ => Y) s) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
        IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
        IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
        IsStoredCauchySection (Y ε) (normalized ε) ∧
        IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε) ∧
        IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) ∧
        IsPushedForwardSkies (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        IsConjugateNormalizedOverlaps (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        CentralDirectionStorage (Y ε) ∧
        CentralHitTimeStorage (F.domain N p) (Y ε)) ∧
      (∀ i j d,
        ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
          (∀ᶠ ε in 𝓝 (0 : ℂ),
            ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
          MvPowerSeries.coeff d (F.formalMetric N p i j) =
            jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) ∧
      ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)

/-- Explicit two-sided inverse identities and exact cocycles for the stored normalized tuple `B.Y`
across the entire amplitude disc `‖ε‖ ≤ B.Tc` (in particular at `ε = 1` and for every finite
truncation `N`; manuscript L1290, L1305, Prop 5.7 L1119, App D.9 L3540). -/
def HasStoredTwoSidedInversesAndCocycles {k : ℕ} (a : GenerationInput k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  -- (1) Two-sided Moser point inverses (left inverse on `B.D.chart`, right inverse on a uniform
  --     open neighborhood `V i` of the physical central sky core `StoredSkyCore (.moser i true 0)`)
  --     and Moser multiplier inverses
  (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i, ∀ z ∈ B.D.chart i,
    storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false z) = z ∧
    B.Y p ε (.moserMultiplier i false) z * B.Y p ε (.moserMultiplier i true) z = 1 ∧
    B.Y p ε (.moserMultiplier i true) z * B.Y p ε (.moserMultiplier i false) z = 1) ∧
  (∃ V : K5Chart → Set P9Pt,
    (∀ i, IsOpen (V i) ∧ StoredSkyCore (.moser i true 0) ⊆ V i ∧
      ∀ q : Fin 5, V i ⊆ B.D.core (.moser i true q)) ∧
    ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i, ∀ w ∈ V i,
      storedMoser (B.Y p ε) i true w ∈ B.D.chart i ∧
      storedMoser (B.Y p ε) i false (storedMoser (B.Y p ε) i true w) = w) ∧
  -- (2) Two-sided four-point evaluation inverses (`E_4 ∘ E_4⁻¹ = id` on `ball 0 B.D.pointRadius`,
  --     `E_4⁻¹ ∘ E_4 = id` on a uniform ball `ball 0 rE`) and two-sided density inverses
  (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
    storedEval (B.Y p ε) false (storedEval (B.Y p ε) true x) = x ∧
    B.Y p ε (.density false) x * B.Y p ε (.density true) x = 1 ∧
    B.Y p ε (.density true) x * B.Y p ε (.density false) x = 1) ∧
  (∃ rE : ℝ, 0 < rE ∧ rE ≤ B.D.pointRadius ∧
    ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rE,
      storedEval (B.Y p ε) false x ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧
      storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x) = x) ∧
  -- (3) Contact transitions, contact multipliers, optical matrices, and affine transitions:
  --     identities, two-sided inverses, and triple-overlap cocycles on the normalized overlaps
  (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    let O := (B.ray p ε).2.1
    -- Chart identities
    (∀ i, ∀ z ∈ B.D.chart i,
      storedPoint (B.Y p ε) i i z = z ∧
      B.Y p ε (.multiplier i i false) z = 1 ∧
      storedOptical (B.Y p ε) i i false z = 1 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
        storedAffine (B.Y p ε) i i (z, t) = (z, t)) ∧
    -- Overlap inverses (contact, multiplier, optical, and nested affine)
    (∀ i j, ∀ z ∈ O i j,
      let w := storedPoint (B.Y p ε) i j z
      w ∈ O j i ∧
      storedPoint (B.Y p ε) j i w = z ∧
      B.Y p ε (.multiplier i j false) z * B.Y p ε (.multiplier i j true) z = 1 ∧
      B.Y p ε (.multiplier j i false) w * B.Y p ε (.multiplier i j false) z = 1 ∧
      storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) i j true z = 1 ∧
      storedOptical (B.Y p ε) i j true z * storedOptical (B.Y p ε) i j false z = 1 ∧
      storedOptical (B.Y p ε) j i false w * storedOptical (B.Y p ε) i j false z = 1 ∧
      storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) j i false w = 1 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
        (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
        storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t)) = (z, t)) ∧
    -- Triple-overlap cocycles (contact, multiplier, optical, and nested affine)
    ∀ i j l, ∀ z ∈ O i j, storedPoint (B.Y p ε) i j z ∈ O j l →
      let w := storedPoint (B.Y p ε) i j z
      z ∈ O i l ∧
      storedPoint (B.Y p ε) j l w = storedPoint (B.Y p ε) i l z ∧
      B.Y p ε (.multiplier j l false) w * B.Y p ε (.multiplier i j false) z =
        B.Y p ε (.multiplier i l false) z ∧
      storedOptical (B.Y p ε) j l false w * storedOptical (B.Y p ε) i j false z =
        storedOptical (B.Y p ε) i l false z ∧
      ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
        (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
        storedAffine (B.Y p ε) j l (storedAffine (B.Y p ε) i j (z, t)) =
          storedAffine (B.Y p ε) i l (z, t)) ∧
  -- (4) Uniform non-vacuous nested fiber radius near the compact central sky overlaps
  (∃ rAff : ℝ, 0 < rAff ∧ rAff ≤ B.D.affineRadius ∧
    ∃ W : K5Chart → K5Chart → Set P9Pt,
      (∀ i j, IsOpen (W i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ W i j) ∧
      ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i j,
        ∀ z ∈ W i j ∩ (B.ray p ε).2.1 i j, ∀ t ∈ Metric.ball (0 : ℂ) rAff,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius)

/-- Manuscript L1307 transverse-jet interior Cauchy estimates and geometric tail convergence at
`ε = 1` across all fourteen stored component families (both spatial on `B.D.core s` and joint
parameter-and-space on every compact `K ⊆ B.D.core s`), mirroring `StoredRayAnalyticOn`. -/
def HasTransverseJetCauchyBounds {k : ℕ} (a : GenerationInput k)
    (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)) : Prop :=
  ∀ s : StoredRayComponent,
    match s with
    | .moser i inv q => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.moser i inv q)) (fun p ε => B.Y p ε (.moser i inv q))
        (fun N p => X N p (.moser i inv q))
    | .moserMultiplier i inv => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.moserMultiplier i inv)) (fun p ε => B.Y p ε (.moserMultiplier i inv))
        (fun N p => X N p (.moserMultiplier i inv))
    | .contact i j q => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.contact i j q)) (fun p ε => B.Y p ε (.contact i j q))
        (fun N p => X N p (.contact i j q))
    | .multiplier i j inv => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.multiplier i j inv)) (fun p ε => B.Y p ε (.multiplier i j inv))
        (fun N p => X N p (.multiplier i j inv))
    | .graph i => componentTransverseJetBounds (E := MPt × K5Dir) a.retained B.Tc
        (B.D.core (.graph i)) (fun p ε => B.Y p ε (.graph i))
        (fun N p => X N p (.graph i))
    | .graphBeforeEvaluation i => componentTransverseJetBounds (E := MPt × K5Dir) a.retained B.Tc
        (B.D.core (.graphBeforeEvaluation i)) (fun p ε => B.Y p ε (.graphBeforeEvaluation i))
        (fun N p => X N p (.graphBeforeEvaluation i))
    | .graphDirectionInverse i q => componentTransverseJetBounds (E := MPt × K5Dir) a.retained B.Tc
        (B.D.core (.graphDirectionInverse i q)) (fun p ε => B.Y p ε (.graphDirectionInverse i q))
        (fun N p => X N p (.graphDirectionInverse i q))
    | .evaluation inv q => componentTransverseJetBounds (E := MPt) a.retained B.Tc
        (B.D.core (.evaluation inv q)) (fun p ε => B.Y p ε (.evaluation inv q))
        (fun N p => X N p (.evaluation inv q))
    | .density inv => componentTransverseJetBounds (E := MPt) a.retained B.Tc
        (B.D.core (.density inv)) (fun p ε => B.Y p ε (.density inv))
        (fun N p => X N p (.density inv))
    | .cauchy i q => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.cauchy i q)) (fun p ε => B.Y p ε (.cauchy i q))
        (fun N p => X N p (.cauchy i q))
    | .hit i j q => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.hit i j q)) (fun p ε => B.Y p ε (.hit i j q))
        (fun N p => X N p (.hit i j q))
    | .hitTime i j => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.hitTime i j)) (fun p ε => B.Y p ε (.hitTime i j))
        (fun N p => X N p (.hitTime i j))
    | .optical i j inv b c => componentTransverseJetBounds (E := P9Pt) a.retained B.Tc
        (B.D.core (.optical i j inv b c)) (fun p ε => B.Y p ε (.optical i j inv b c))
        (fun N p => X N p (.optical i j inv b c))
    | .affine i j q => componentTransverseJetBounds (E := P9Pt × ℂ) a.retained B.Tc
        (B.D.core (.affine i j q)) (fun p ε => B.Y p ε (.affine i j q))
        (fun N p => X N p (.affine i j q))

/-- Full Theorem 6.3 agreement bundle for a pair `(F, B)` of finite and analytic normalizations:
`IsStoredJetExtension`, projective truncation compatibility, `ε = 1` series convergence, Q9
conditional and uniform Cauchy tail estimates (eq. (42)), explicit two-sided inverses and
cocycles, and L1307 spatial + joint `(p, x)` transverse-jet interior Cauchy bounds. -/
def StoredTupleAgreementStrictV2 {k : ℕ} (a : GenerationInput k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k) : Prop :=
  ∃ X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N),
    IsOpen (storedJetComparisonBase F B) ∧
    a.retained ⊆ storedJetComparisonBase F B ∧
    IsStoredJetExtension F B X ∧
    (∀ n m (h : n ≤ m) p, p ∈ storedJetComparisonBase F B →
      ∀ s x, x ∈ B.D.core s → truncate h (X m p s x) = X n p s x) ∧
    (∀ p ∈ storedJetComparisonBase F B, ∀ s x, x ∈ B.D.core s →
      HasSum (ampTaylorCoeff (fun ε => B.Y p ε s x)) (B.Y p 1 s x)) ∧
    (∀ p ∈ storedJetComparisonBase F B, ∀ s x, x ∈ B.D.core s →
      ∀ MC : ℝ, (∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ MC) →
      ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc → ∀ N : ℕ,
        ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
          MC * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
    (∃ MC : ℝ,
      (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
        ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ MC) ∧
      ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
        ∀ p ∈ a.retained, ∀ s x, x ∈ B.D.core s → ∀ N : ℕ,
          ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
            MC * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
    HasStoredTwoSidedInversesAndCocycles a B ∧
    HasTransverseJetCauchyBounds a B X

end ProjectiveTwistorEinsteinGerms.Cards

end
