module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

/-!
# Statement card: concrete A5 optical bundle and A6 Cauchy section (Section 6.2, Supplier #8)

Manuscript: `source/paper-v1.0/manuscript.md`, §5.3, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Supplier #8: concrete A5 (`IsHoloBundle` + matrix reversal) and A6 (`IsBundleSectionOn`
for `opticalCauchyJet`) for `an49Fu` and `an49HypHitTime`. -/
def T_6_2_an49_a5a6 : Prop :=
  ∀ {g : MetricField} {Fr : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ}, IsHitFlowData g Fr γ ρ₀ R K T →
  ∀ {r Tm Rh ρ ρX : ℝ}, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → 4 * r ≤ T → 0 < ρ →
    ρ ≤ T → 5 / 4 * r ≤ ρ → 3 * ρ ≤ ρX → ρX = 4 * r →
  ∀ (e : K5Chart ≃ Bool × Bool)
    (φ₀ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitTransition Fr γ Tm Rh e φ₀ →
  ∀ (Y : StoredRayTuple ℂ) {U : K5Chart → Set P9Pt}
    {O : K5Chart → K5Chart → Set P9Pt} {φ : K5Chart → K5Chart → P9Pt → P9Pt},
    IsHoloAtlas 5 U O φ →
    (∀ i j, ∀ z ∈ O i j,
      z ∈ U i ∧ storedMoser Y i false z ∈ hitOverlap Fr γ Tm Rh (e i) (e j) ∧
        φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' U j) →
    (∀ i j, ∀ z ∈ O i j, φ i j z = storedPoint Y i j z) →
    (∀ i j, ∀ z ∈ O i j,
      storedPoint Y i j z = storedMoser Y j true (φ₀ i j (storedMoser Y i false z))) →
    (∀ j, ∀ v ∈ U j, storedMoser Y j true (storedMoser Y j false v) = v) →
    (∀ i, ∀ z ∈ U i, storedMoser Y i false z ∈ canonChart r (e i)) →
    (∀ j, ∀ v ∈ U j, Y (.moserMultiplier j false) v * Y (.moserMultiplier j true) v = 1) →
  ∀ (c : K5Chart → K5Chart → P9Pt → ℂ),
    (∀ i j, ∀ z ∈ O i j, c i j z =
      (generationHilbertFrameSign j / generationHilbertFrameSign i) *
        hitContactScale Fr γ Tm e φ₀ i j (storedMoser Y i false z) *
        Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) (storedPoint Y i j z)) →
    (∀ i, ∀ z ∈ U i, ∀ t ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z s)))
        t ∧
      ‖Y (.density false) (storedEval Y false (an20PhysRay e Fr γ Y i z t)) ^ 2 - 1‖ ≤ 1 / 2) →
    (∀ i, DifferentiableOn ℂ
      (fun z => opticalCauchyJet (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0)
      (U i)) →
    (∀ i j a b, DifferentiableOn ℂ
      (fun z => (!![(1 : ℂ), 0; 0, c i j z] *
        an49Fu e Fr γ ρX Y i z (an49HypHitTime e Fr γ ρ Y i j z)) a b)
      (O i j)) →
    (IsHoloBundle U O φ 2
        (fun i j z => !![(1 : ℂ), 0; 0, c i j z] *
          an49Fu e Fr γ ρX Y i z (an49HypHitTime e Fr γ ρ Y i j z)) ∧
      ∀ i j, ∀ z ∈ O i j,
        (!![(1 : ℂ), 0; 0, c i j z] *
          an49Fu e Fr γ ρX Y i z (an49HypHitTime e Fr γ ρ Y i j z))⁻¹ =
        !![(1 : ℂ), 0; 0, c j i (φ i j z)] *
          an49Fu e Fr γ ρX Y j (φ i j z) (an49HypHitTime e Fr γ ρ Y j i (φ i j z))) ∧
    IsBundleSectionOn O φ
      (fun i j z => !![(1 : ℂ), 0; 0, c i j z] *
        an49Fu e Fr γ ρX Y i z (an49HypHitTime e Fr γ ρ Y i j z)) U
      (fun i z => opticalCauchyJet
        (fun s => Y (.density false) (an20Ray e Fr γ Y ρX i z s)) 0)

end ProjectiveTwistorEinsteinGerms.Cards
