module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_core_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an21_fundamental_v1

/-!
# Statement card: normalized tangent-sky graph and fundamental matrix for replaced skies (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §5.3, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- First optics clause (normalized tangent-sky graph and closed-form fundamental matrix)
for the replaced skies `an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep ...)`. -/
def T_6_2_an49_optics_first : Prop :=
  ∀ {P : GenerationPresentation}
    {α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ},
    IsPrescribedMoser P α₀ D Y →
  ∀ (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt), IsHoloAtlas 5 U₀ O₀ φ₀ →
  ∀ (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (j : K5Chart) (z : P9Pt) (a b : Bool)
    (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (Dp : Set ℂ)
    (M : ℂ → Fin 2 → Fin 2 → ℂ),
    IsTangentSkyGraph O₀ φ₀ α₀ Q₀ j (storedMoser Y j false z) (!a) (!b) x₀ w₀ e₀ f₀ Dp M →
    (∀ s ∈ Dp, opticalPotential M s = 0) →
  ∀ (time : ℂ → ℂ) (U : Set ℂ), IsOpen U → (0 : ℂ) ∈ U →
    Set.MapsTo time U Dp →
    DifferentiableOn ℂ time U → (∀ u ∈ U, deriv time u ≠ 0) →
  ∀ (σX : ℂ → ℂ) {m : ℂ}, m ≠ 0 → time 0 = 0 → σX 0 ≠ 0 →
    (∀ u ∈ U, AnalyticAt ℂ time u ∧ AnalyticAt ℂ σX u ∧ σX u ≠ 0 ∧
      ∀ᶠ s in 𝓝 u, HasDerivAt time ((m * σX s ^ 2)⁻¹) s) →
  ∀ (x : ℂ → MPt) (w : ℂ → ℂ × ℂ),
    z ∈ D.chart j → IsOpen (D.chart j) →
    AnalyticAt ℂ (storedMoser Y j false) z →
    AnalyticAt ℂ (storedMoser Y j true) (storedMoser Y j false z) →
    DifferentiableAt ℂ (fun z' : P9Pt => Y (.moserMultiplier j false) z') z →
    DifferentiableAt ℂ (α₀ j) (storedMoser Y j false z) →
    DifferentiableOn ℂ x U → DifferentiableOn ℂ w U →
    (∀ u ∈ U, storedEval Y true (x u) = x₀ (time u)) →
    (∀ u ∈ U, w₀ (time u) = -w u) →
    (∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius → ∀ w' : ℂ × ℂ,
      (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2 ∈
        storedMoser Y (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 false ''
          D.chart (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1) →
    (∀ u ∈ U, ∀ᶠ w' in 𝓝 (w u),
      (Q₀ (x₀ (time u)) (!a) (!b) (-w')).2 ∈ O₀ (Q₀ (x₀ (time u)) (!a) (!b) (-w')).1 j) →
    IsTangentSkyGraph (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
      (fun _ z' => k5AlphaCLM z')
      (an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀))
      j z a b x w
      (fun k => fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z) (e₀ k))
      (fun k => fderiv ℂ (storedMoser Y j true) (storedMoser Y j false z) (f₀ k)) U
      (M ∘ time) ∧
    IsOpticalFundamentalOn U (opticalPotential (M ∘ time)) (an21Fund σX time m)

end ProjectiveTwistorEinsteinGerms.Cards
