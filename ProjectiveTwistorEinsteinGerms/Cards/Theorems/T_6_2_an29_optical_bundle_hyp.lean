module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1

/-!
# Statement card: A5 and A6 optical bundle and Cauchy section for hyperplane hit time (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §5.3, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- A5 (`IsHoloBundle` + matrix reversal) and A6 (`IsBundleSectionOn` for `opticalCauchyJet`)
for the hyperplane hit time `an49HypHitTime` with ray radius `ρX = 4 * r`. -/
def T_6_2_an29_optical_bundle_hyp : Prop :=
  ∀ {g : MetricField} {Fr : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ}, IsHitFlowData g Fr γ ρ₀ R K T →
  ∀ {r Tm ρ ρX : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → 4 * r ≤ T → ρ ≤ T →
    5 / 4 * r ≤ ρ → ρX = 4 * r →
  ∀ (e : K5Chart ≃ Bool × Bool) (Y : StoredRayTuple ℂ) {U : K5Chart → Set P9Pt}
    {O : K5Chart → K5Chart → Set P9Pt} {φ : K5Chart → K5Chart → P9Pt → P9Pt},
    IsHoloAtlas 5 U O φ →
    (∀ i j, ∀ z ∈ O i j, φ i j z = storedPoint Y i j z) →
    (∀ i, ∀ z ∈ U i, storedMoser Y i false z ∈ canonChart r (e i)) →
    (∀ i j, ∀ z ∈ O i j, ∃ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ) →
    (∀ i, ∀ z ∈ U i,
      DifferentiableOn ℂ (an20Rate Y (an20PhysRay e Fr γ Y i z)) (ball (0 : ℂ) ρX) ∧
      ∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y (an20PhysRay e Fr γ Y i z) t - 1‖ ≤ 1 / 2) →
    (∀ i, ∀ z ∈ U i, an20ChartUnit Y i z ≠ 0) →
  ∀ (c : K5Chart → K5Chart → P9Pt → ℂ),
    (∀ i j, ∀ z ∈ O i j, ∀ s τ : ℂ,
      canonHitAt Fr γ Tm (hitBase (e i) (storedMoser Y i false z))
        (canonDir Fr (e i) (storedMoser Y i false z)) (e j)
        (storedMoser Y j false (storedPoint Y i j z)) s τ →
      c i j z = an20ChartUnit Y i z / (s * an20ChartUnit Y j (storedPoint Y i j z))) →
  ∀ (Rd : K5Chart → P9Pt → Set ℂ) (κ : K5Chart → P9Pt → ℂ → ℂ)
    (Fu : K5Chart → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, ∀ z ∈ U i, IsOpticalFundamentalOn (Rd i z) (κ i z) (Fu i z) ∧ Convex ℝ (Rd i z)) →
    (∀ i j, ∀ z ∈ O i j, an49HypHitTime e Fr γ ρ Y i j z ∈ Rd i z) →
    (∀ i, ∀ z ∈ U i, ∀ u ∈ Rd i z,
      opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u =
        (Fu i z u).mulVec
          (opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0)) →
    (∀ i, ∀ z ∈ U i, ∀ u ∈ Rd i z,
      AnalyticAt ℂ (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) u) →
    (∀ i, ∀ z ∈ U i, ∀ u ∈ Rd i z,
      Y (.density false) (an20Ray e Fr γ Y ρX i z u) ≠ 0) →
    (∀ i, DifferentiableOn ℂ
      (fun z => opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0)
      (U i)) →
    (∀ i j a b, DifferentiableOn ℂ
      (fun z => (!![(1 : ℂ), 0; 0, c i j z] * Fu i z (an49HypHitTime e Fr γ ρ Y i j z)) a b)
      (O i j)) →
    (IsHoloBundle U O φ 2
        (fun i j z => !![(1 : ℂ), 0; 0, c i j z] * Fu i z (an49HypHitTime e Fr γ ρ Y i j z)) ∧
      ∀ i j, ∀ z ∈ O i j,
        (!![(1 : ℂ), 0; 0, c i j z] * Fu i z (an49HypHitTime e Fr γ ρ Y i j z))⁻¹ =
        !![(1 : ℂ), 0; 0, c j i (φ i j z)] *
          Fu j (φ i j z) (an49HypHitTime e Fr γ ρ Y j i (φ i j z))) ∧
    IsBundleSectionOn O φ
      (fun i j z => !![(1 : ℂ), 0; 0, c i j z] * Fu i z (an49HypHitTime e Fr γ ρ Y i j z)) U
      (fun i z => opticalCauchyJet
        (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0)

end ProjectiveTwistorEinsteinGerms.Cards
