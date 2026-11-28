module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1

/-!
# Block I-B Card B5b1: `W`-Free Off-Shell Fresh Stored Optics & Central Hit-Time (`T_5_9_offshell_fresh_optics_v1`)

Combines B4b2 (`T_5_9_offshell_launch_core_v1`) and B5a (`T_5_9_offshell_physical_jacobi_v1`)
at a single uniform small cap `cap` to build the concrete off-shell normalized rays `X`,
hyperplane hit times `τ`, rescaled nonzero-potential optical fundamental matrices `Fu` (from `F_0`),
units `cu`, stored ray tuple `Y = an17Optics Y_base X τ Fu cu`, and replaced-sky `normalized`
over `U₀ ×ˢ ball 0 η_5b`, proving:
1. All non-optical B4b2 launch clauses on the shrunk `r ≤ ρE / 100` domains `D`;
2. Exact off-shell `IsLaunchFreshStoredOptics P D (Y p ε) (normalized p ε) (g_off p ε)`
   (normalized tangent-sky graph, nonzero-potential fundamental matrix, `h7` ray equation,
   `h9` hit contact, and thin-convex ray confinement);
3. Exact `CentralHitTimeStorage D (Y p ε)`;
4. All jointly analytic physical Jacobi, optical fundamental `F_0`, `k5Tube nR dR` Moser/overlap,
   and evaluation/density witnesses needed by B5b2 (exact off-shell `IsStoredRayGeometry` and full
   `StoredRayAnalyticOn`) and B5c (mod-`ε^(N+1)` `IsFiniteStoredCauchySection N`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- `W`-free off-shell fresh stored optics and central hit-time package (Block I-B Card B5b1). -/
def T_5_9_offshell_fresh_optics_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (a : GenerationInput k), IsGenerationInput a →
    ∀ (U₀ U_mid U₁ : Set (GenerationParam k)),
      IsOpen U₀ → a.retained ⊆ U₀ → closure U₀ ⊆ U_mid → IsCompact (closure U₀) →
      IsOpen U_mid → closure U_mid ⊆ U₁ → IsCompact (closure U_mid) →
    ∀ (η₁ ρ₀ R_hit T_hit : ℝ)
      (g_off : GenerationParam k → ℂ → MetricField)
      (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
      (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
      (A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
      IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr →
      (∀ i j, AnalyticOnNhd ℂ
        (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
        ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) ρ₀)) →
      (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η₁, g_off p ε 0 = FixedTangent.metric) →
    ∀ (Ω_m : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
      (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
      (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
      Ω_m ⊆ U₁ ×ˢ ball (0 : ℂ) η₁ →
      IsOffshellMoserSupply P Ω_m (closure U_mid ×ˢ {(0 : ℂ)}) (fun q => g_off q.1 q.2) F_hit
        nR dR M μ →
    ∀ rPt_cap rDir_cap : ℝ, 0 < rPt_cap → 1 < rDir_cap →
    ∃ (η_5b δ Rd r rg aff δ₁ R₁ η m ρ ρX ρ_jac r_ode ρE : ℝ)
      (I E4 : (GenerationParam k × ℂ) × MPt → MPt)
      (dens : (GenerationParam k × ℂ) × MPt → ℂ)
      (Y_j Z_j F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ),
      0 < η_5b ∧ η_5b ≤ η₁ ∧ U₀ ×ˢ ball (0 : ℂ) η_5b ⊆ Ω_m ∧
      0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ Rd ≤ rDir_cap ∧
      0 < r ∧ r ≤ rg ∧ r ≤ ρE / 100 ∧ r ≤ rPt_cap ∧ r + m ≤ ρE ∧
      0 < aff ∧ 0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ R₁ ≤ 65 / 64 ∧ 0 < η ∧ η < 1 ∧ 3 / 4 < η - m ∧
      0 < ρE ∧ 0 < ρ_jac ∧ ρ_jac ≤ T_hit ∧ 0 < r_ode ∧ r_ode ≤ ρ_jac / 2 ∧
      ρ = 200 * δ₁ ∧ ρX = 600 * δ₁ ∧ ρX ≤ ρ_jac ∧ 300 * δ₁ ≤ r_ode ∧
      δ₁ ≤ R_hit ∧ 18 * δ₁ < R_hit / 5 ∧ 40 * δ₁ < R_hit ∧
      600 * δ₁ < T_hit ∧ 5076 * δ₁ ≤ T_hit ∧ 5084 * δ₁ < ρE ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
      let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt := fun p ε =>
        an20Ray P.physicalChart (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) (Y_base p ε) ρX
      let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun p ε =>
        an49HypHitTime P.physicalChart (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) ρ (Y_base p ε)
      let Fu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
        fun p ε i _ z u =>
          !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base p ε) i z)⁻¹] *
            F_0 i (((p, ε), M i ((p, ε), z)), u / an20ChartUnit (Y_base p ε) i z) *
            !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base p ε) i z]
      let cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun p ε i j z =>
        if h : Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
      let Y : GenerationParam k → ℂ → StoredRayTuple ℂ := fun p ε =>
        an17Optics (Y_base p ε) (X p ε) (τ p ε) (Fu p ε) (cu p ε)
      let O₀ : GenerationParam k → ℂ → K5Chart → K5Chart → Set P9Pt := fun p ε i j =>
        hitOverlap (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun p ε =>
        hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit P.physicalChart
      let c₀ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun p ε =>
        hitContactScale (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit P.physicalChart (φ₀ p ε)
      let Q₀ : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun p ε =>
        skyFamily (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit P.physicalChart
      let normalized : GenerationParam k → ℂ → RayTuple K5Chart := fun p ε =>
        (D.chart, launchConjugateOverlap (Y p ε) D.chart (O₀ p ε) (φ₀ p ε),
          launchConjugateTransition (Y p ε) (φ₀ p ε), fun _ z => k5AlphaCLM z,
          an49NormalizedMultiplier (Y p ε) (φ₀ p ε) (c₀ p ε),
          an49MixSky D.pointRadius (launchPulledSky (Y p ε) (Q₀ p ε))
            (an49PulledSkyRep (Y p ε) D.chart (O₀ p ε) (φ₀ p ε) (Q₀ p ε)),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      let Ω_tube : Set ((GenerationParam k × ℂ) × P9Pt) :=
        (U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ launchPhysicalTube δ₁ R₁
      let η_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Point := fun i q t =>
        γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
      let Φ_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ := fun i q t =>
        dens (q.1, E4 (q.1, η_phys i q t))
      let M_jac : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ :=
        fun i q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)
      HasCommonSkyBuffer D ∧
      (∀ s, StoredSkyCore s ⊆ D.core s) ∧
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        M_jac i v.1 v.2 a' b') (Ω_tube ×ˢ ball (0 : ℂ) ρ_jac)) ∧
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        F_0 i v a' b') (Ω_tube ×ˢ ball (0 : ℂ) r_ode)) ∧
      AnalyticOnNhd ℂ E4 ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE) ∧
      AnalyticOnNhd ℂ dens ((U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : MPt) ρE) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
        I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y ∧
        ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2) ∧
      (∀ i inv q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moser i inv q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.moser i inv q)))) ∧
      (∀ i inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.moserMultiplier i inv)))) ∧
      (∀ i j q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.contact i j q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.contact i j q)))) ∧
      (∀ i j inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.multiplier i j inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.multiplier i j inv)))) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => Y_base v.1 v.2.1 (.graph i) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.graph i)))) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
          Y_base v.1 v.2.1 (.graphBeforeEvaluation i) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.graphBeforeEvaluation i)))) ∧
      (∀ i q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
          Y_base v.1 v.2.1 (.graphDirectionInverse i q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.graphDirectionInverse i q)))) ∧
      (∀ inv q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.evaluation inv q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.evaluation inv q)))) ∧
      (∀ inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.density inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_5b ×ˢ D.parent (.density inv)))) ∧
      (∀ i, ∀ q ∈ Ω_tube,
        (∀ t ∈ ball (0 : ℂ) ρ_jac,
          ‖η_phys i q t‖ < ρ₀ ∧ ‖η_phys i q t‖ < ρE ∧ ‖E4 (q.1, η_phys i q t)‖ < ρE ∧
          AnalyticAt ℂ (Φ_phys i q) t ∧ ‖(Φ_phys i q t) ^ 2 - 1‖ ≤ 1 / 2 ∧
          (Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
          metricPair (g_off q.1.1 q.1.2 (η_phys i q t))
            (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 ∧
          opticalPotential (M_jac i q) t =
            (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1.1 q.1.2)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1.1 q.1.2))
              (η_phys i q t))) (deriv (η_phys i q) t) (deriv (η_phys i q) t)) ∧
        (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ),
          0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
          IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
            (opticalPotential (fun u => M_jac i q (an32Time (Φ_phys i q) ρX a_u u)))
            (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u]))) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ k5Tube nR dR,
        storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
        Y_base p ε (.moserMultiplier i false) z = μ i ((p, ε), z) ∧
        Y_base p ε (.moserMultiplier i false) z ≠ 0) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
        storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
        storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
        Y_base p ε (.moserMultiplier i false) z ≠ 0 ∧
        Y_base p ε (.moserMultiplier i false) z * Y_base p ε (.moserMultiplier i true) z = 1) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
        storedEval (Y_base p ε) true x = I ((p, ε), x) ∧
        storedEval (Y_base p ε) false x = E4 ((p, ε), x) ∧
        Y_base p ε (.density false) x = dens ((p, ε), x) ∧
        Y_base p ε (.density true) x = (dens ((p, ε), x))⁻¹) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
        (i.2 ≠ j.2 → 1 / 2 < ‖M i ((p, ε), z) 3‖) ∧
        (i.1 ≠ j.1 → 1 / 2 < ‖M i ((p, ε), z) 4‖) ∧
        storedPoint (Y_base p ε) i j z ∈ k5Tube nR dR ∧
        Y_base p ε (.multiplier i j false) z ≠ 0 ∧
        Y_base p ε (.multiplier i j false) z * Y_base p ε (.multiplier i j true) z = 1 ∧
        storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j z) =
          φ₀ p ε i j (storedMoser (Y_base p ε) i false z)) ∧
      ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_5b,
        let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
          (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
        IsHoloAtlas 5 D.chart (launchConjugateOverlap (Y p ε) D.chart (O₀ p ε) (φ₀ p ε))
          (launchConjugateTransition (Y p ε) (φ₀ p ε)) ∧
        (∀ i j, launchConjugateOverlap (Y p ε) D.chart (O₀ p ε) (φ₀ p ε) i j ⊆
          launchOverlapCore δ Rd η i j) ∧
        (∀ i j, ∀ z ∈ launchConjugateOverlap (Y p ε) D.chart (O₀ p ε) (φ₀ p ε) i j,
          launchConjugateTransition (Y p ε) (φ₀ p ε) i j z = storedPoint (Y p ε) i j z ∧
          an49NormalizedMultiplier (Y p ε) (φ₀ p ε) (c₀ p ε) i j z = Y p ε (.multiplier i j false) z) ∧
        IsPrescribedMoser P (generationRayForms physical) D (Y p ε) ∧
        IsLaunchChartNormalization P D (Y p ε) physical (normalized p ε) ∧
        IsPrescribedAuxiliaryMetric D (Y p ε) (g_off p ε) ∧
        IsLaunchFreshStoredOptics P D (Y p ε) (normalized p ε) (g_off p ε) ∧
        IsActualCentralStorage D (Y p ε) (normalized p ε) ∧
        IsPushedForwardSkies D (Y p ε) physical (normalized p ε) ∧
        IsConjugateNormalizedOverlaps D (Y p ε) physical (normalized p ε) ∧
        CentralDirectionStorage (Y p ε) ∧
        CentralHitTimeStorage D (Y p ε)

end ProjectiveTwistorEinsteinGerms.Cards

end
