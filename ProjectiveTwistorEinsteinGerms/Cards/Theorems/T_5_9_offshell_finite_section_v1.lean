module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1

/-!
# Block I-B Card B5c: Off-Shell Modulo-`ε^(N+1)` Cauchy Section (`T_5_9_offshell_finite_section_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Proves `IsFiniteStoredCauchySection N Y normalized` (the approved v9 modulo-`ε^(N+1)` finite-side
Cauchy section condition) for the `W`-free off-shell normalized ray tuple constructed in B5b2,
using only the stage-`N` off-shell Ricci congruence `generationRicci (g ε) x ≡ (ε * Λ) * g ε x`
modulo `ε^(N+1)` (from B1), nullity of physical null geodesics and exact Ricci potential identity
(from B5a/B5b2), `T_5_3_density_residual_of_physical_potential`, `T_5_3_density_at_selected_rehit`,
`T_6_jet_multivariate_comp_congruent`, and `T_5_ft14_step_jet_calculus_v1`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- Off-shell modulo-`ε^(N+1)` Cauchy section theorem (Block I-B Card B5c). -/
def T_5_9_offshell_finite_section_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (N : ℕ) (Λ : ℂ)
      (η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η m ρ ρX ρ_jac r_ode ρE : ℝ)
      (g : ℂ → MetricField)
      (F : ℂ × Point → Matrix Index Index ℂ)
      (γ : ℂ × (Point × Point × ℂ) → Point)
      (E4 : ℂ × MPt → MPt)
      (dens : ℂ × MPt → ℂ)
      (M : K5Chart → ℂ × P9Pt → P9Pt)
      (Y_j Z_j F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (Y_base : ℂ → StoredRayTuple ℂ),
      0 < η_5b → 0 < R_hit → 3 * R_hit ≤ T_hit → R_hit < ρ₀ →
      0 < δ → 1 < Rd → 0 < r → 0 < aff → 0 < m →
      0 < δ₁ → 1 < R₁ → R₁ ≤ 65 / 64 → 0 < η → η < 1 →
      0 < ρE → 0 < ρ_jac → ρ_jac ≤ T_hit → 0 < r_ode → r_ode ≤ ρ_jac / 2 →
      ρ = 200 * δ₁ → ρX = 600 * δ₁ → ρX ≤ ρ_jac → 300 * δ₁ ≤ r_ode →
      δ₁ ≤ R_hit → 18 * δ₁ < R_hit / 5 → 600 * δ₁ < T_hit → 5084 * δ₁ < ρE →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      (∀ a b, AnalyticOnNhd ℂ (fun v : ℂ × Point => g v.1 v.2 a b)
        (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀)) →
      (∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
        jetTrunc N (fun ε => generationRicci (g ε) x a b) =
          jetTrunc N (fun ε => (ε * Λ) * g ε x a b)) →
      (∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1) →
      (∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
        γ (0, x, v, t) = x + t • v) →
      (∀ a b, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
        (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit)) →
      AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit) →
      (∀ ε ∈ ball (0 : ℂ) η_5b,
        IsHitFlowData (g ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
        IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
          (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart)) →
      AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE) →
      AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE) →
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => ((Y_j i v)⁻¹ * Z_j i v) a' b')
        ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) ρ_jac)) →
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => F_0 i v a' b')
        ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode)) →
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
      let X : ℂ → K5Chart → P9Pt → ℂ → MPt := fun ε =>
        an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX
      let τ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
        an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε)
      let Fu : ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun ε i _ z u =>
        !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z]
      let cu : ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun ε i j z =>
        if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
      let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε) (X ε) (τ ε) (Fu ε) (cu ε)
      let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε i j =>
        hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit
          (P.physicalChart i) (P.physicalChart j)
      let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
        hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
        hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
      let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
        skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : ℂ → RayTuple K5Chart := fun ε =>
        (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε),
          launchConjugateTransition (Y ε) (φ₀ ε), fun _ z => k5AlphaCLM z,
          an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
          an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε))
            (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      let η_phys : K5Chart → (ℂ × P9Pt) → ℂ → Point := fun i q t =>
        γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)
      let Φ_phys : K5Chart → (ℂ × P9Pt) → ℂ → ℂ := fun i q t =>
        dens (q.1, E4 (q.1, η_phys i q t))
      let M_jac : K5Chart → (ℂ × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ :=
        fun i q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
      (∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
        (∀ t ∈ ball (0 : ℂ) ρ_jac,
          ‖η_phys i q t‖ < ρ₀ ∧ ‖η_phys i q t‖ < ρE ∧ ‖E4 (q.1, η_phys i q t)‖ < ρE ∧
          AnalyticAt ℂ (Φ_phys i q) t ∧ ‖(Φ_phys i q t) ^ 2 - 1‖ ≤ 1 / 2 ∧
          (Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
          metricPair (g q.1 (η_phys i q t)) (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 ∧
          opticalPotential (M_jac i q) t =
            (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g q.1)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g q.1))
              (η_phys i q t))) (deriv (η_phys i q) t) (deriv (η_phys i q) t)) ∧
        (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ),
          0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
          IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
            (opticalPotential (fun u => M_jac i q (an32Time (Φ_phys i q) ρX a_u u)))
            (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u]))) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
        storedMoser (Y_base ε) i false z = M i (ε, z) ∧
        storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
        Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
        Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
        storedEval (Y_base ε) false x = E4 (ε, x) ∧ Y_base ε (.density false) x = dens (ε, x)) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
        (i.2 ≠ j.2 → 1 / 2 < ‖M i (ε, z) 3‖) ∧
        (i.1 ≠ j.1 → 1 / 2 < ‖M i (ε, z) 4‖) ∧
        Y_base ε (.multiplier i j false) z ≠ 0 ∧
        Y_base ε (.multiplier i j false) z * Y_base ε (.multiplier i j true) z = 1 ∧
        storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j z) =
          φ₀ ε i j (storedMoser (Y_base ε) i false z)) →
      (∀ ε ∈ ball (0 : ℂ) η_5b,
        IsHoloAtlas 5 D.chart (launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε))
          (launchConjugateTransition (Y ε) (φ₀ ε)) ∧
        (∀ i j, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j ⊆
          launchOverlapCore δ Rd η i j) ∧
        (∀ i j, ∀ z ∈ launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j,
          launchConjugateTransition (Y ε) (φ₀ ε) i j z = storedPoint (Y ε) i j z ∧
          an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε) i j z = Y ε (.multiplier i j false) z)) →
      IsFiniteStoredCauchySection N Y normalized

end ProjectiveTwistorEinsteinGerms.Cards

end
