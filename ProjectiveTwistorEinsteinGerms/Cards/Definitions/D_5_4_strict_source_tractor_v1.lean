module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_analytic_transcript_v1

/-!
# Strict Source Contact Multiplier and Canonical Standard Tractor Predicates (Section 5, v1)

Versioned successor definitions resolving the two audit weakenings (M1 and M2) without modifying
any existing registered card or definition (`D_2_4_generation_interfaces_v2`,
`D_6_2_launch_analytic_transcript_v1`, `D_5_ft14_step_defs_v1`):

* `IsStrictSourceContactMultiplier` (M2-1..3): joint analyticity of `c`, flat-multiplier matching
  `c 0 i j z = k5Multiplier i j z`, finite-jet contact pullback law
  `φ_{ij}^* α_j ≡ c_{ij} α_i (mod ε^(N+1))`, and multiplier cocycle (`c_{ii} ≡ 1`,
  `c_{jk}(φ_{ij}) c_{ij} ≡ c_{ik}`).
* `IsStrictSourceSelectedTractor` (M1-1..5 + canonical standard tractor binding): strengthens
  `IsSourceSelectedTractor` with symmetry and nondegeneracy of `H`, nullity/orthogonality of
  `(Y, T)` with `T 0 ≠ 0`, and modulo-`ε^(N+1)` identification of `(H, I, Y, T)` with
  `(trFormMatAt (g_phys y_i), trI (ε * Λ), trX, trTheta (σ(y_i)^2 • x_i'(0)))`.
* `IsSourceRayTractorTransport` and `IsStrictSourceAffineOverlap` (M1-6a, M1-6b, M1-7 + parallel
  transport binding): strengthens `IsSourceAffineOverlap` with metric preservation
  `Gᵀ (H ∘ φ) G ≡ H`, section preservation `G I ≡ I ∘ φ`, bundle identity/cocycle
  (`G_{ii} ≡ 1`, `G_{jk}(φ_{ij}) G_{ij} ≡ G_{ik}`), and identification of `G_{ij}` with parallel
  transport of the canonical standard tractor connection `trConn (ε * Λ) (g_phys ε)` along the
  source ray `R.lift.rayPoint ε i z` at landing time `R.lift.hitTime ε i j z`.
* `IsStrictCorrectedSourceStage`, `HasStrictSec5ExecutionTranscript`, `FNCTranscriptSupplyStrictA`:
  strict counterparts of `IsCorrectedSourceStage`, `HasSec5ExecutionTranscript`, and
  `FNCTranscriptSupplyA`.

Pure definitions only; zero proof terms.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- M2-1..3: The raw multiplier `c` of a finite stage readout is jointly analytic, agrees with
`k5Multiplier` at `ε = 0`, satisfies the contact pullback law
`φ_{ij}^* α_j ≡ c_{ij} α_i (mod ε^(N+1))`, and obeys the line-bundle cocycle modulo `ε^(N+1)`. -/
def IsStrictSourceContactMultiplier {N : ℕ} (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  let φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε i j z => match R.lift.raw ε with
    | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
  let c : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε i j z => match R.lift.raw ε with
    | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
  (∀ i j, ∀ z ∈ C.overlap i j,
    AnalyticAt ℂ (fun v : ℂ × P9Pt => c v.1 i j v.2) (0, z) ∧
    c 0 i j z = k5Multiplier i j z) ∧
  (∀ i j, ∀ z ∈ C.overlap i j, ∀ v : P9Pt,
    jetTrunc N (fun ε => k5Alpha (φ ε i j z) (fderiv ℂ (fun w => φ ε i j w) z v)) =
      jetTrunc N (fun ε => c ε i j z * k5Alpha z v)) ∧
  (∀ i, ∀ z ∈ C.chart i, jetTrunc N (fun ε => c ε i i z) = 1) ∧
  ∀ i j l, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l → k5Transition i j z ∈ C.overlap j l →
    jetTrunc N (fun ε => c ε j l (φ ε i j z) * c ε i j z) =
      jetTrunc N (fun ε => c ε i l z)

/-- M1-1..5 + canonical standard tractor binding: strengthens `IsSourceSelectedTractor` with
symmetry and nondegeneracy of `H`, nullity/orthogonality of `(Y, T)` with `T 0 ≠ 0`, and
modulo-`ε^(N+1)` agreement of `(H, I, Y, T)` with the canonical standard tractor bundle of
`R.lift.rawMetric` at the ray basepoint `y_i = R.lift.rayPoint ε i z 0`. -/
def IsStrictSourceSelectedTractor {N : ℕ} (Λ : ℂ) (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  IsSourceSelectedTractor Λ C R ∧
  ∀ i, ∀ z ∈ C.chart i,
    let H : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, H, _, _, _) => H i z
    let I : ℂ → Fin 6 → ℂ := fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, I, _, _) => I i z
    let Y : ℂ → Fin 6 → ℂ := fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, _, Y, _) => Y i z
    let T : ℂ → Fin 6 → ℂ := fun ε => match R.lift.raw ε with
      | (_, _, _, _, _, _, _, _, _, _, T) => T i z
    (∀ a b : Fin 6, jetTrunc N (fun ε => H ε a b) = jetTrunc N (fun ε => H ε b a)) ∧
    (H 0).det ≠ 0 ∧
    jetTrunc N (fun ε => bundleForm (H ε) (Y ε) (Y ε)) = 0 ∧
    jetTrunc N (fun ε => bundleForm (H ε) (Y ε) (T ε)) = 0 ∧
    T 0 ≠ 0 ∧
    jetTrunc N (fun ε => bundleForm (H ε) (T ε) (T ε)) = 0 ∧
    (∀ a b : Fin 6,
      jetTrunc N (fun ε => H ε a b) =
        jetTrunc N (fun ε => trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z 0)) a b)) ∧
    (∀ q : Fin 6,
      jetTrunc N (fun ε => I ε q) = jetTrunc N (fun ε => trI (ε * Λ) q)) ∧
    (∀ q : Fin 6,
      jetTrunc N (fun ε => Y ε q) = jetTrunc N (fun _ => trX q)) ∧
    ∀ q : Fin 6,
      jetTrunc N (fun ε => T ε q) =
        jetTrunc N (fun ε =>
          trTheta (R.lift.density ε (R.lift.rayPoint ε i z 0) ^ 2 •
            deriv (R.lift.rayPoint ε i z) 0) q)

/-- `U ε t` is the parallel transport matrix of the canonical standard tractor connection
`trConn (ε * Λ) (R.lift.rawMetric ε)` along the source ray `t ↦ R.lift.rayPoint ε i z t`
on `R.rayDomain i z`. Because `trConn` is linear in the tangent vector, this ODE is
reparametrization-invariant and agrees with parallel transport along the physical-scale
affine geodesic at the corresponding affine displacement `α(t)`. -/
def IsSourceRayTractorTransport (Λ : ℂ) (R : SourceStageReadout) (i : K5Chart) (z : P9Pt)
    (U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ t ∈ R.rayDomain i z, ∀ a b : Fin 6,
    AnalyticAt ℂ (fun v : ℂ × ℂ => U v.1 v.2 a b) (0, t)) ∧
  (∀ᶠ ε in 𝓝 (0 : ℂ), U ε 0 = 1) ∧
  ∀ t ∈ R.rayDomain i z, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
    HasDerivAt (fun s => (U p.1 s).mulVec u)
      (-trConn (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) ((U p.1 p.2).mulVec u)) p.2

/-- M1-6a, M1-6b, M1-7 + canonical tractor parallel transport binding: strengthens
`IsSourceAffineOverlap` with metric preservation, section preservation, identity/cocycle laws,
and modulo-`ε^(N+1)` agreement of `G_{ij}` with canonical standard tractor parallel transport
along the source ray at the landing time `R.lift.hitTime ε i j z`. -/
def IsStrictSourceAffineOverlap {N : ℕ} (Λ : ℂ) (C : GenerationStage N)
    (R : SourceStageReadout) : Prop :=
  IsSourceAffineOverlap C R ∧
  let φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε i j z => match R.lift.raw ε with
    | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
  let G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε i j z =>
    match R.lift.raw ε with
    | (_, _, _, _, _, _, G, _, _, _, _) => G i j z
  let H : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε i z =>
    match R.lift.raw ε with
    | (_, _, _, _, _, _, _, H, _, _, _) => H i z
  let I : ℂ → K5Chart → P9Pt → Fin 6 → ℂ := fun ε i z => match R.lift.raw ε with
    | (_, _, _, _, _, _, _, _, I, _, _) => I i z
  (∀ i j, ∀ z ∈ C.overlap i j,
    (∀ a b : Fin 6,
      jetTrunc N (fun ε => ((G ε i j z).transpose * H ε j (φ ε i j z) * G ε i j z) a b) =
        jetTrunc N (fun ε => H ε i z a b)) ∧
    (∀ q : Fin 6,
      jetTrunc N (fun ε => ((G ε i j z).mulVec (I ε i z)) q) =
        jetTrunc N (fun ε => I ε j (φ ε i j z) q)) ∧
    ∃ U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      IsSourceRayTractorTransport Λ R i z U ∧
      ∀ a b : Fin 6,
        jetTrunc N (fun ε => G ε i j z a b) =
          jetTrunc N (fun ε => U ε (R.lift.hitTime ε i j z) a b)) ∧
  (∀ i, ∀ z ∈ C.chart i, ∀ a b : Fin 6,
    jetTrunc N (fun ε => G ε i i z a b) =
      jetTrunc N (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b)) ∧
  ∀ i j l, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l → k5Transition i j z ∈ C.overlap j l →
    ∀ a b : Fin 6,
      jetTrunc N (fun ε => (G ε j l (φ ε i j z) * G ε i j z) a b) =
        jetTrunc N (fun ε => G ε i l z a b)

/-- Strict corrected source stage: `IsCorrectedSourceStage` together with the strict contact
multiplier (M2) and strict canonical standard tractor bundle/parallel-transport clauses (M1). -/
def IsStrictCorrectedSourceStage {N : ℕ} (Λ : ℂ) (a : OriginalInputRep)
    (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  IsCorrectedSourceStage Λ a C R ∧
  IsStrictSourceContactMultiplier C R ∧
  IsStrictSourceSelectedTractor Λ C R ∧
  IsStrictSourceAffineOverlap Λ C R

/-- Strict §5 execution transcript: `HasSec5ExecutionTranscript` together with
`IsStrictCorrectedSourceStage` at every stage `N` and `IsStrictSourceContactMultiplier` on every
pre-constant stage `beforeConstant`. -/
def HasStrictSec5ExecutionTranscript {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k) : Prop :=
  HasSec5ExecutionTranscript P a E ∧
  ∀ p ∈ a.base, ∀ N : ℕ,
    IsStrictCorrectedSourceStage (a.label p) (a.input p) (E.stage N p) (E.readout N p) ∧
    IsStrictSourceContactMultiplier (E.beforeConstant N p) (E.beforeConstantReadout N p)

/-- Strict version of `FNCTranscriptSupplyA` using `HasStrictSec5ExecutionTranscript`. -/
def FNCTranscriptSupplyStrictA : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ E : Sec5ExecutionTranscript k, HasStrictSec5ExecutionTranscript P a E ∧
        HasAnalyticSec5Readouts a E ∧ HasMarkedReadoutMetrics a E

end ProjectiveTwistorEinsteinGerms.Cards

end
