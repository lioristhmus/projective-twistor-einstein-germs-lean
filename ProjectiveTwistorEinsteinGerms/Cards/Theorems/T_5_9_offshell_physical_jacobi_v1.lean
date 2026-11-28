module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Block I-B Card B5a: `W`-Free Cap-Independent Physical Jacobi, Optical Fundamental, and TSG (`T_5_9_offshell_physical_jacobi_v1`)

General-metric, `W`-free, cap-independent physical ray optics package over `closure U₀ ×ˢ {0} ×ˢ physSkySet (5/4)`:
given `IsOffshellHitFlow` on `U_mid ×ˢ ball 0 η₁` (with `closure U₀ ⊆ U_mid`) and the cap-independent
evaluation/density pair `(E4, dens)` on `(U_mid ×ˢ ball 0 η_e) ×ˢ ball 0 ρE`, constructs:
1. Jointly analytic normalized screen Jacobi pairs `(Y_j, Z_j)` and Jacobi graphs `M_jac = Y_j⁻¹ Z_j`
   on `Ω_phys ×ˢ ball 0 ρ_jac` where `Ω_phys = (U₀ ×ˢ ball 0 η_5a) ×ˢ launchPhysicalTube δ_phys (5/4)`,
   with `metricPair (g_off (η t)) (η' t) (η' t) = 0` and exact Ricci potential identity
   `opticalPotential (M_jac i q) t = (1/2) * metricPair (ricci (g_off) (η t)) (η' t) (η' t)`;
2. Jointly analytic **nonzero-potential** unscaled optical fundamental matrices `F_0 i` on
   `Ω_phys ×ˢ ball 0 r_ode` solving `IsOpticalFundamentalOn (ball 0 r_ode) (opticalPotential (M_jac ∘ T_0))`,
   together with clock-inverse radius independence and exact rescaling to `an32Time (Φ_phys i q) ρX a_u`;
3. Pointwise physical `IsTangentSkyGraph` along `η_phys i q` on `ball 0 (4 * δ₁)` for any sufficiently
   small `δ₁`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- Cap-independent `W`-free physical Jacobi graph, nonzero-potential optical fundamental matrix
`F_0`, Ricci potential formula, and physical tangent-sky graph on `Ω_phys`. -/
def T_5_9_offshell_physical_jacobi_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (a : GenerationInput k), IsGenerationInput a →
    ∀ (U₀ U_mid : Set (GenerationParam k)),
      IsOpen U₀ → IsOpen U_mid → closure U₀ ⊆ U_mid → IsCompact (closure U₀) →
    ∀ (η₁ ρ₀ R_hit T_hit : ℝ)
      (g_off : GenerationParam k → ℂ → MetricField)
      (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
      (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
      (A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
      IsOffshellHitFlow P a U_mid η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr →
      (∀ i j, AnalyticOnNhd ℂ
        (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
        ((U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) ρ₀)) →
    ∀ (η_e ρE : ℝ)
      (E4 : (GenerationParam k × ℂ) × MPt → MPt)
      (dens : (GenerationParam k × ℂ) × MPt → ℂ),
      0 < η_e → η_e ≤ η₁ → 0 < ρE →
      AnalyticOnNhd ℂ E4 ((U_mid ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE) →
      AnalyticOnNhd ℂ dens ((U_mid ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE) →
      (∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
        ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2) →
    ∃ (η_5a δ_phys ρ_jac r_ode : ℝ)
      (Y_j Z_j F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      0 < η_5a ∧ η_5a ≤ η_e ∧ 0 < δ_phys ∧ 0 < ρ_jac ∧ ρ_jac ≤ T_hit ∧
      0 < r_ode ∧ r_ode ≤ ρ_jac / 2 ∧
      (∀ c, launchPhysicalTube δ_phys (5 / 4) ⊆ canonChart R_hit c) ∧
      let Ω_phys : Set ((GenerationParam k × ℂ) × P9Pt) :=
        (U₀ ×ˢ ball (0 : ℂ) η_5a) ×ˢ launchPhysicalTube δ_phys (5 / 4)
      let η_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Point :=
        fun i q t => γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
      let Φ_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ :=
        fun i q t => dens (q.1, E4 (q.1, η_phys i q t))
      let rate_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ :=
        fun i q t => (Φ_phys i q t) ^ 2
      let M_jac : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ :=
        fun i q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        M_jac i v.1 v.2 a' b') (Ω_phys ×ˢ ball (0 : ℂ) ρ_jac)) ∧
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        F_0 i v a' b') (Ω_phys ×ˢ ball (0 : ℂ) r_ode)) ∧
      ∀ i, ∀ q ∈ Ω_phys,
        (∀ t ∈ ball (0 : ℂ) ρ_jac,
          ‖η_phys i q t‖ < ρ₀ ∧ ‖η_phys i q t‖ < ρE ∧ ‖E4 (q.1, η_phys i q t)‖ < ρE ∧
          AnalyticAt ℂ (Φ_phys i q) t ∧ ‖rate_phys i q t - 1‖ ≤ 1 / 2 ∧
          (Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
          metricPair (g_off q.1.1 q.1.2 (η_phys i q t))
            (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 ∧
          opticalPotential (M_jac i q) t =
            (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1.1 q.1.2)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1.1 q.1.2))
              (η_phys i q t))) (deriv (η_phys i q) t) (deriv (η_phys i q) t)) ∧
        (∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
          an20ClockInv1 (rate_phys i q) ρX v = an20ClockInv1 (rate_phys i q) ρ_jac v) ∧
        IsOpticalFundamentalOn (ball (0 : ℂ) r_ode)
          (opticalPotential (fun v => M_jac i q (an20ClockInv1 (rate_phys i q) ρ_jac v)))
          (fun v => F_0 i (q, v)) ∧
        (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (ρX r_u : ℝ),
          0 < ρX → ρX ≤ ρ_jac → 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 → r_u ≤ ‖a_u‖ * r_ode →
          IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
            (opticalPotential (fun u => M_jac i q (an32Time (Φ_phys i q) ρX a_u u)))
            (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])) ∧
        ∀ δ₁ : ℝ, 0 < δ₁ → 4 * δ₁ ≤ ρ_jac → 18 * δ₁ < R_hit / 5 →
          ‖hitBase (P.physicalChart i) q.2‖ < δ₁ → ‖q.2 3‖ ≤ 65 / 64 → ‖q.2 4‖ ≤ 65 / 64 →
          ∃ ef fr : Fin 2 → P9Pt,
            IsTangentSkyGraph
              (fun l m => hitOverlap (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
                T_hit R_hit (P.physicalChart l) (P.physicalChart m))
              (hitTransition (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
                T_hit R_hit P.physicalChart)
              (hilbertForm (g_off q.1.1 q.1.2) (fun x => F_hit (q.1, x)) P.physicalChart)
              (skyFamily (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
                T_hit R_hit P.physicalChart)
              i q.2 (P.physicalChart i).1 (P.physicalChart i).2 (η_phys i q)
              (an49Lab (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
                (P.physicalChart i) q.2)
              ef fr (ball (0 : ℂ) (4 * δ₁)) (M_jac i q)

end ProjectiveTwistorEinsteinGerms.Cards

end
