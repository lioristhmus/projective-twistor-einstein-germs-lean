module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proposition 6.2 Plan B Interfaces (Universal `∀ W`, N3 Uniform Ray Length `ℓ`, `I_ε` Preservation)

Pure definition card (zero proof terms) defining the Part II (Proposition 6.2 Plan B) interfaces
for `T_6_2_prescribed_stored_representative_v1`, directly reusing `HasStoredTwoSidedInversesAndCocycles`
and `storedAffine` from registered `D_6_3_milestone_interfaces_v1` with zero duplication:

* `IsProp61AnalyticWitness`: universal input interface matching conjunct (3) of Proposition 6.1
  Plan B (`T_6_1_cartan_family_uniform_geometry_v1`) and every single-`(P, k, a)` fiber of
  `IsOriginalPhysicalFamily`.
* `p57OpNorm`: fixed `ℓ∞`-induced `2 × 2` matrix operator norm matching manuscript L1272.
* `IsUniformLaunchFreshStoredOptics`: N3 upgrade of `IsLaunchFreshStoredOptics` exposing a
  `(p, ε, i, j, z)`-uniform ray disc margin `ℓ > 0` (`∀ s ∈ Icc 0 1, ball (s * τ) ℓ ⊆ U`),
  uniform disc bound `U ⊆ ball 0 ℓMax`, uniform optical potential bound `‖opticalPotential G u‖ ≤ K`,
  and induced-norm fundamental matrix / inverse bounds `exp (ℓMax * (1 + K))` (manuscript L1271–1273).
* `HasCanonicalSectionPreservation`: explicit retention of `I_ε = (1, 0, -εΛ/6)`, `X = (0, 0, 1)`,
  scale-plane Gram determinant `-1`, preservation under `B.comparison`, density branch bounds
  `‖σ - 1‖ ≤ 1/2`, `‖σ⁻¹‖ ≤ 2`, and `IsStoredCauchySection` (manuscript L1251, L1269, L1274–1275).
* `IsUniformAnalyticNormalization`: full Proposition 6.2 Plan B output bundle combining
  `IsLaunchAnalyticNormalization`, N3 `IsUniformLaunchFreshStoredOptics`, optical matrix bounds
  `Cc * exp (ℓMax * (1 + K))`, `HasCanonicalSectionPreservation`, and registered
  `HasStoredTwoSidedInversesAndCocycles`.
* `FNCUniformFreshOpticsShrinkable`: N3 uniform-length shrinkability in `D.pointRadius`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude

/-- Universal Proposition 6.1 witness interface accepted by Proposition 6.2 Plan B. Matches
conjunct (3) of `T_6_1_cartan_family_uniform_geometry_v1` (Proposition 6.1 Plan B) and every
single-`(P, k, a)` fiber of `IsOriginalPhysicalFamily Wfn Tb Tin`
(`D_6_2_an_original_family_defs_v2`). -/
def IsProp61AnalyticWitness {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (Tb Tin : ℝ) (W : CartanGenerationWitness k) : Prop :=
  1 < Tb ∧ Tb < Tin ∧ W.Tb = Tb ∧ W.Tin = Tin ∧
  IsCartanGenerationWitness P a W ∧
  (∀ t : ℝ, 1 < t → t < Tin → IsCartanGenerationWitness P a {W with Tb := t}) ∧
  AnalyticOnNhd ℂ
    (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
    ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ
      flowDom W.chartRadius W.velocityBound W.timeRadius) ∧
  ∀ l m, AnalyticOnNhd ℂ
    (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.parallelTractor q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 l m)
    ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ
      flowDom W.chartRadius W.velocityBound W.timeRadius)

/-- Fixed `ℓ∞`-induced operator norm on `2 × 2` optical matrices `P57Matrix ℂ`. In this induced
matrix norm, `p57OpNorm !![0, 1; -κ, 0] = max 1 ‖κ‖ ≤ 1 + K`, giving the literal Grönwall bound
`p57OpNorm (F u) ≤ Real.exp (ℓMax * (1 + K))` and `p57OpNorm (F u)⁻¹ ≤ Real.exp (ℓMax * (1 + K))`
of manuscript L1272. -/
def p57OpNorm (M : P57Matrix ℂ) : ℝ :=
  max (‖M 0 0‖ + ‖M 0 1‖) (‖M 1 0‖ + ‖M 1 1‖)

/-- **N3: Uniform-length fresh stored optics** (manuscript L1271–1273). Strengthens
`IsLaunchFreshStoredOptics` by fixing a single `(p, ε, i, j, z)`-uniform ray disc margin `ℓ > 0`,
outer disc bound `ℓMax ≥ ℓ`, and optical potential bound `K ≥ 0` such that:
1. the ray parameter domain `U` contains the entire `ℓ`-tubular neighborhood of the segment
   `[0, τ]` (`∀ s ∈ Set.Icc (0 : ℝ) 1, Metric.ball ((s : ℂ) * τ) ℓ ⊆ U`, in particular both
   `Metric.ball 0 ℓ` and `Metric.ball τ ℓ`),
2. `U ⊆ Metric.ball (0 : ℂ) ℓMax`,
3. `‖opticalPotential G u‖ ≤ K` for all `u ∈ U`, and
4. `p57OpNorm (F u) ≤ Real.exp (ℓMax * (1 + K))` and
   `p57OpNorm (F u)⁻¹ ≤ Real.exp (ℓMax * (1 + K))` for all `u ∈ U`. -/
def IsUniformLaunchFreshStoredOptics (P : GenerationPresentation) (D : GenerationDomains)
    (ℓ ℓMax K : ℝ) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (physicalMetric : MetricField) : Prop :=
  match S with
  | (_, O, φ, α, c, Q, _, _, _, _, _) =>
    0 < ℓ ∧ ℓ ≤ ℓMax ∧ 0 ≤ K ∧
    ∀ i j, ∀ z ∈ O i j,
      ∃ (A B : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ)
        (e f : Fin 2 → P9Pt) (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
        (F : ℂ → P57Matrix ℂ) (unit : ℂˣ)
        (si sj : P9Pt → P57State ℂ),
        let τ := Y (.hitTime i j) z
        let σ := Y (.density false)
        let gAux := generationAuxMetric Y physicalMetric
        IsTangentSkyGraph O φ α Q i z A B x w e f U G ∧
        τ ∈ U ∧ IsPreconnected U ∧ IsOpticalFundamentalOn U (opticalPotential G) F ∧
        storedEval Y true (x 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        storedEval Y true (x τ) =
          hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
        (∀ t ∈ U, ∀ v : MPt,
          metricPair (gAux (x t)) (deriv x t) v = skyKod φ α Q (x t) v A B (w t) i) ∧
        (unit : ℂ) = c i j z ∧
        (∀ s, Y (.hit i j s) z = atlasCoord φ (Q (x τ) A B (w τ)) j s) ∧
        storedOptical Y i j false z = opticalHitMatrix (fun _ : P9Pt => unit)
          (fun _ => τ) (fun t _ => F t) z ∧
        p57Column (si z) = opticalCauchyJet (σ ∘ x) 0 ∧
        p57Column (si z) = (fun q => Y (.cauchy i q) z) ∧
        p57Column (sj (φ i j z)) = (fun q => Y (.cauchy j q) (φ i j z)) ∧
        (p57Adapt (φ i j) sj si (storedOptical Y i j false) z) 0 1 =
          generationAffineDisplacement (F τ) (si z).1 (sj (φ i j z)).1 ∧
        (∀ t ∈ Metric.ball (0 : ℂ) D.affineRadius,
          let M := p57Adapt (φ i j) sj si (storedOptical Y i j false) z
          let affine := p57AffineMap (φ i j) (fun _ => unit)
            (fun _ => p57Translation (M 0 1) unit) (z, t)
          (∀ q : Fin 5, Y (.affine i j q.castSucc) (z, t) = affine.1 q) ∧
          Y (.affine i j (Fin.last 5)) (z, t) = affine.2) ∧
        (‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
            D.pointRadius / 2 →
          ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)))‖ <
            D.pointRadius / 2 →
          Convex ℝ U ∧ ∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Metric.ball ((s : ℂ) * τ) ℓ ⊆ U) ∧
        U ⊆ Metric.ball (0 : ℂ) ℓMax ∧
        (∀ u ∈ U, ‖opticalPotential G u‖ ≤ K) ∧
        (∀ u ∈ U,
          p57OpNorm (F u) ≤ Real.exp (ℓMax * (1 + K)) ∧
          p57OpNorm (F u)⁻¹ ≤ Real.exp (ℓMax * (1 + K)))

/-- Explicit preservation of the canonical tractor section `I_ε = (1, 0, -εΛ/6)`, position
`X = (0, 0, 1)`, scale-plane Gram determinant `-1`, density branch `‖σ - 1‖ ≤ 1/2` and
`‖σ⁻¹‖ ≤ 2`, and stored Cauchy section under the prescribed normalizer comparison `B.comparison`
(manuscript L1251, L1269, L1274–1275). -/
def HasCanonicalSectionPreservation {k : ℕ} (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) : Prop :=
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    let Λ := ε * a.label p
    let Iε : Fin 6 → ℂ := trVec 1 0 (-Λ / 6)
    let X₀ : Fin 6 → ℂ := trVec 0 0 1
    (∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
      ‖B.Y p ε (.density false) x - 1‖ ≤ (1 / 2 : ℝ) ∧
      ‖B.Y p ε (.density true) x‖ ≤ 2) ∧
    (match B.ray p ε, W.ray p ε, B.comparison p ε with
    | (_, _, _, _, _, _, _, H, I, Y, _), (_, O', φ', _, _, _, _, H', I', Y', T'),
      (_, V, _, f, _, Bmat) =>
      (∀ i, ∀ z ∈ B.D.chart i,
        I i z = Iε ∧ Y i z = X₀ ∧
        bundleForm (H i z) Iε Iε = -Λ / 3 ∧
        bundleForm (H i z) Iε X₀ = 1 ∧
        bundleForm (H i z) X₀ X₀ = 0 ∧
        bundleForm (H i z) Iε Iε * bundleForm (H i z) X₀ X₀ -
          bundleForm (H i z) Iε X₀ * bundleForm (H i z) X₀ Iε = -1) ∧
      (∀ i j, ∀ z ∈ V i, AtlasInChart O' (f (i, z)) j →
        let z' := atlasCoord φ' (f (i, z)) j
        (Bmat i j z).transpose * H' j z' * Bmat i j z = H i z ∧
        (Bmat i j z).det ≠ 0 ∧
        (Bmat i j z).mulVec (I i z) = I' j z' ∧
        I' j z' = Iε ∧
        ∃ t : ℂ, (Bmat i j z).mulVec (Y i z) = Y' j z' + t • T' j z')) ∧
    IsStoredCauchySection (B.Y p ε) (B.ray p ε)

/-- Full Proposition 6.2 Plan B output bundle combining `IsLaunchAnalyticNormalization`, N3
uniform ray length `ℓ`, `ℓMax`, `K`, optical matrix bounds `Cc * exp (ℓMax * (1 + K))`, explicit
canonical section `I_ε` preservation, and registered `HasStoredTwoSidedInversesAndCocycles`. -/
def IsUniformAnalyticNormalization {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (ℓ ℓMax K Cc : ℝ) : Prop :=
  IsLaunchAnalyticNormalization P a W B ∧
  0 < ℓ ∧ ℓ ≤ ℓMax ∧ 0 ≤ K ∧ 0 ≤ Cc ∧
  (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    IsUniformLaunchFreshStoredOptics P B.D ℓ ℓMax K (B.Y p ε) (B.ray p ε) (W.metric p ε)) ∧
  (∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i j,
    ∀ z ∈ (B.ray p ε).2.1 i j,
      p57OpNorm (storedOptical (B.Y p ε) i j false z) ≤ Cc * Real.exp (ℓMax * (1 + K)) ∧
      p57OpNorm (storedOptical (B.Y p ε) i j true z) ≤ Cc * Real.exp (ℓMax * (1 + K))) ∧
  HasCanonicalSectionPreservation a W B ∧
  HasStoredTwoSidedInversesAndCocycles a B

/-- N3 uniform-length shrinkability in `D.pointRadius`: for every smaller positive
`rPt ≤ B.D.pointRadius`, there is a `(p, ε, i, j, z)`-uniform ray length `ℓ' > 0` with
`IsUniformLaunchFreshStoredOptics` on any `D` with `D.affineRadius = B.D.affineRadius` and
`D.pointRadius = rPt`. -/
def FNCUniformFreshOpticsShrinkable {k : ℕ} (P : GenerationPresentation)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (ℓMax K : ℝ) : Prop :=
  ∀ rPt : ℝ, 0 < rPt → rPt ≤ B.D.pointRadius →
    ∃ ℓ' : ℝ, 0 < ℓ' ∧ ℓ' ≤ ℓMax ∧
      ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ D : GenerationDomains,
        D.affineRadius = B.D.affineRadius → D.pointRadius = rPt →
        IsUniformLaunchFreshStoredOptics P D ℓ' ℓMax K (B.Y p ε) (B.ray p ε) (W.metric p ε)

end ProjectiveTwistorEinsteinGerms.Cards

end
