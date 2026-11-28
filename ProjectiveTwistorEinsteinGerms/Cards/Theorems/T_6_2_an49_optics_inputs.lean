module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an12_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1

/-!
# Statement card: concrete optics `StoredRayAnalyticOn` and slice differentiability (Section 6.2, Supplier #7)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- Supplier #7: all stored components of `an17Optics` are `StoredRayAnalyticOn`, plus the
Cauchy-jet and optical-matrix slice differentiability required by Supplier #8 (`T_6_2_an49_a5a6`). -/
def T_6_2_an49_optics_inputs : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
  ∀ {a : GenerationInput k}, IsGenerationInput a →
  ∀ {W : CartanGenerationWitness k}, IsCartanGenerationWitness P a W → W.Tb = 2 →
  AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
    W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
    ((a.base ×ˢ ball (0 : ℂ) 3) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) →
  ∀ (E4 : (GenerationParam k × ℂ) × MPt → MPt) (ρE : ℝ)
    {S : Set ((GenerationParam k × ℂ) × MPt)}, IsOpen S →
  ∀ (dens tr : (GenerationParam k × ℂ) × MPt → ℂ),
    AnalyticOnNhd ℂ dens S → (∀ w ∈ S, 4 * dens w ^ 2 = tr w) →
    (∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2) →
  ∀ {N : Set (GenerationParam k)}, N ⊆ a.base →
  ∀ {δ Rd r' rg aff δ₁ R₁ η m' m nJ dJ : ℝ},
    0 < δ → 1 < Rd → 0 < η → η < 1 → 0 < m' → m' ≤ m → 0 < δ₁ → R₁ ≤ 65 / 64 →
    40 * δ₁ < W.chartRadius → 600 * δ₁ < W.timeRadius → 5084 * δ₁ < ρE →
  ∀ (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ),
    (∀ p ε (x : MPt), storedEval (Yd p ε) false x = E4 ((p, ε), x)) →
    (∀ p ε (x : MPt), Yd p ε (.density false) x = dens ((p, ε), x)) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ E4 ((p, ε), y)) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ y : MPt,
      ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S) →
    (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i,
      ∀ z ∈ thickening m (k5Tube δ Rd), storedMoser (Yd p ε) i false z ∈ launchPhysicalTube δ₁ R₁) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i j,
      ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      (i.2 ≠ j.2 → 1 / 2 < ‖storedMoser (Yd p ε) i false z 3‖) ∧
      (i.1 ≠ j.1 → 1 / 2 < ‖storedMoser (Yd p ε) i false z 4‖)) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i,
      ∀ z ∈ thickening m (k5Tube δ Rd), Yd p ε (.moserMultiplier i false) z ≠ 0) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i j,
      ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      storedPoint (Yd p ε) i j z ∈ k5Tube nJ dJ ∧
      storedMoser (Yd p ε) j false (storedPoint (Yd p ε) i j z) =
        hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart i j (storedMoser (Yd p ε) i false z)) →
    (∀ i q, componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
      (fun p ε => Yd p ε (.moser i false q))) →
    (∀ i, componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
      (fun p ε => Yd p ε (.moserMultiplier i false))) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i, ∀ z ∈ k5Tube nJ dJ,
      Yd p ε (.moserMultiplier i false) z ≠ 0) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i, ∀ z ∈ k5Tube δ Rd,
      ModelSkyIn (an11Domains δ Rd r' rg aff δ₁ R₁ η m') z →
      storedMoser (Yd p ε) i false z = generationFlatToPhysical z) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i j z,
      ModelSkyOverlap (an11Domains δ Rd r' rg aff δ₁ R₁ η m') i j z →
      generationFlatToPhysical z ∈
        hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          (P.physicalChart i) (P.physicalChart j) ∧
      hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart i j (generationFlatToPhysical z) =
        generationFlatToPhysical (k5Transition i j z)) →
    (∀ i inv s, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.moser i inv s)) →
    (∀ i inv, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.moserMultiplier i inv)) →
    (∀ i j s, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.contact i j s)) →
    (∀ i j inv, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.multiplier i j inv)) →
    (∀ i, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.graph i)) →
    (∀ i, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.graphBeforeEvaluation i)) →
    (∀ i s, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.graphDirectionInverse i s)) →
    (∀ inv s, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.evaluation inv s)) →
    (∀ inv, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd (.density inv)) →
    ∀ (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ),
    (∀ p ε i j (z : P9Pt), Yd p ε (.multiplier i j false) z ≠ 0 →
      ((cu p ε i j z : ℂˣ) : ℂ) = Yd p ε (.multiplier i j false) z) →
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i j,
      ∀ z : P9Pt, z ∈ ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) : Set P9Pt) →
      Yd p ε (.multiplier i j false) z ≠ 0) →
    (∀ s, StoredRayAnalyticOn N (3 / 2) (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
      (fun p ε => an17Optics (Yd p ε)
        (fun i' z s => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε)
          (600 * δ₁) i' z s)
        (fun i' j' z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε)
          (200 * δ₁) (Yd p ε) i' j' z)
        (fun i' _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε)
          (600 * δ₁) (Yd p ε) i' z) (cu p ε)) s) ∧
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i,
      DifferentiableOn ℂ (fun z : P9Pt => opticalCauchyJet
        (fun s => Yd p ε (.density false)
          (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) (600 * δ₁) i z s)) 0)
        ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').chart i)) ∧
    (∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ i j a' b',
      DifferentiableOn ℂ (fun z : P9Pt =>
        (!![(1 : ℂ), 0; 0, Yd p ε (.multiplier i j false) z] *
          an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd p ε) i z
            (an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁)
              (Yd p ε) i j z)) a' b')
        (((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.optical i j false 0 1) : Set P9Pt)))

end ProjectiveTwistorEinsteinGerms.Cards
