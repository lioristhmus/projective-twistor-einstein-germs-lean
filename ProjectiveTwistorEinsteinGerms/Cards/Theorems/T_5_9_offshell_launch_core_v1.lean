module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B4b2: `W`-Free Off-Shell Launch Core & Auxiliary Metric (`T_5_9_offshell_launch_core_v1`)

General-metric, `W`-free counterpart of `T_6_2_an38_stored_supply_v2` + `T_6_2_an49_core_construction_v2`:
given a precompact open parameter neighborhood `U₀` with `closure U₀ ⊆ U₁`, off-shell hit flow
`IsOffshellHitFlow`, jointly analytic off-shell metric `g_off` with `g_off p ε 0 = FixedTangent.metric`,
and Moser supply `IsOffshellMoserSupply`, constructs the cap-independent evaluation/density package
`(η_e, I, E4, dens, ρE)` with quantitative nearness/quadratic bounds, and for every `cap > 0`
produces `an11Domains` parameters (capped by `cap`, `rPt_cap`, `rDir_cap`) and base tuple `Y_base`
satisfying joint analyticity on `U₀ ×ˢ (ball 0 η_4 ×ˢ D.parent s)` for all non-optical components,
`IsHoloAtlas 5 D.chart O_conj φ_conj`, `O_conj ⊆ launchOverlapCore`, `IsPrescribedMoser`,
`IsLaunchChartNormalization`, `IsPrescribedAuxiliaryMetric`, `IsActualCentralStorage`,
`IsPushedForwardSkies`, `IsConjugateNormalizedOverlaps`, and `CentralDirectionStorage` (invariant
under arbitrary `an49WithOptics` and outer-sky `an49MixSky` replacement).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology

/-- `W`-free off-shell launch-core supply with auxiliary density, quantitative nearness,
conjugated holomorphic atlas, and all non-optical stage clauses. -/
def T_5_9_offshell_launch_core_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (a : GenerationInput k), IsGenerationInput a →
    ∀ (U₀ U₁ : Set (GenerationParam k)),
      IsOpen U₀ → a.retained ⊆ U₀ → closure U₀ ⊆ U₁ → IsCompact (closure U₀) →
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
      IsOffshellMoserSupply P Ω_m (closure U₀ ×ˢ {(0 : ℂ)}) (fun q => g_off q.1 q.2) F_hit
        nR dR M μ →
    ∀ rPt_cap rDir_cap : ℝ, 0 < rPt_cap → 1 < rDir_cap →
    ∃ (η_e : ℝ) (I E4 : (GenerationParam k × ℂ) × MPt → MPt)
      (dens : (GenerationParam k × ℂ) × MPt → ℂ) (ρE : ℝ),
      0 < η_e ∧ η_e ≤ η₁ ∧ 0 < ρE ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
        AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
        AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
        I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_e,
        I ((p, ε), 0) = 0 ∧ E4 ((p, ε), 0) = 0 ∧
        HasFDerivAt (fun x => I ((p, ε), x)) (ContinuousLinearMap.id ℂ MPt) 0 ∧
        HasFDerivAt (fun x => E4 ((p, ε), x)) (ContinuousLinearMap.id ℂ MPt) 0) ∧
      AnalyticOnNhd ℂ dens ((U₀ ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE) ∧
      (∀ q x, dens (q, x) ≠ 0) ∧ (∀ q, dens (q, 0) = 1) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
        ‖I ((p, ε), y)‖ < R_hit / 5 ∧ ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧
        ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
        ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2 ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ ≤ ‖y‖ / ρE) ∧
      ∀ cap : ℝ, 0 < cap →
      ∃ (η_4 δ Rd r rg aff δ₁ R₁ η m : ℝ)
        (Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ),
        0 < η_4 ∧ η_4 ≤ η_e ∧
        0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ Rd ≤ rDir_cap ∧
        0 < r ∧ r ≤ rg ∧ r ≤ ρE / 2 ∧ r ≤ rPt_cap ∧ r + m ≤ ρE ∧
        0 < aff ∧ 0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
        δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ R_hit ∧ R₁ ≤ 1 + cap ∧
        δ + m < nR ∧ Rd + m < dR ∧
        (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) ∧
        (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
        let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
        HasCommonSkyBuffer D ∧
        (∀ s, StoredSkyCore s ⊆ D.core s) ∧
        (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ k5Tube nR dR,
          storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
          Y_base p ε (.moserMultiplier i false) z = μ i ((p, ε), z) ∧
          Y_base p ε (.moserMultiplier i false) z ≠ 0) ∧
        (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
          storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
          storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
          AnalyticAt ℂ (storedMoser (Y_base p ε) i false) z ∧
          AnalyticAt ℂ (storedMoser (Y_base p ε) i true) (storedMoser (Y_base p ε) i false z) ∧
          Y_base p ε (.moserMultiplier i false) z ≠ 0 ∧
          Y_base p ε (.moserMultiplier i false) z * Y_base p ε (.moserMultiplier i true) z = 1) ∧
        (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ x,
          storedEval (Y_base p ε) true x = I ((p, ε), x) ∧
          storedEval (Y_base p ε) false x = E4 ((p, ε), x) ∧
          Y_base p ε (.density false) x = dens ((p, ε), x) ∧
          Y_base p ε (.density true) x = (dens ((p, ε), x))⁻¹) ∧
        (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
          (i.2 ≠ j.2 → 1 / 2 < ‖M i ((p, ε), z) 3‖) ∧
          (i.1 ≠ j.1 → 1 / 2 < ‖M i ((p, ε), z) 4‖) ∧
          storedPoint (Y_base p ε) i j z ∈ k5Tube nR dR ∧
          Y_base p ε (.multiplier i j false) z ≠ 0 ∧
          Y_base p ε (.multiplier i j false) z * Y_base p ε (.multiplier i j true) z = 1 ∧
          storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j z) =
            hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
              T_hit R_hit P.physicalChart i j (storedMoser (Y_base p ε) i false z)) ∧
        (∀ i inv q, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moser i inv q) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moser i inv q)))) ∧
        (∀ i inv, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moserMultiplier i inv)))) ∧
        (∀ i j q, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.contact i j q) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.contact i j q)))) ∧
        (∀ i j inv, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.multiplier i j inv) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.multiplier i j inv)))) ∧
        (∀ i, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => Y_base v.1 v.2.1 (.graph i) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graph i)))) ∧
        (∀ i, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
            Y_base v.1 v.2.1 (.graphBeforeEvaluation i) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphBeforeEvaluation i)))) ∧
        (∀ i q, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
            Y_base v.1 v.2.1 (.graphDirectionInverse i q) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphDirectionInverse i q)))) ∧
        (∀ inv q, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.evaluation inv q) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.evaluation inv q)))) ∧
        (∀ inv, AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.density inv) v.2.2)
          (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.density inv)))) ∧
        (∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ)
           (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
           (G_t : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
           (H_t : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
           (I_t X_t T_t : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ)),
          ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4,
            let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
              (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
              (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
            let Y := an49WithOptics (Y_base p ε) (opt p ε)
            let O₀ := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
              (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit
              (P.physicalChart i) (P.physicalChart j)
            let φ₀ := hitTransition (fun x => F_hit ((p, ε), x))
              (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
            let c₀ := hitContactScale (fun x => F_hit ((p, ε), x))
              (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀
            let Q₀ := skyFamily (fun x => F_hit ((p, ε), x))
              (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
            let normalized : RayTuple K5Chart :=
              (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀,
                launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
                an49NormalizedMultiplier Y φ₀ c₀,
                an49MixSky D.pointRadius (launchPulledSky Y Q₀) (Qout p ε),
                G_t p ε, H_t p ε, I_t p ε, X_t p ε, T_t p ε)
            IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀)
              (launchConjugateTransition Y φ₀) ∧
            (∀ i j, launchConjugateOverlap Y D.chart O₀ φ₀ i j ⊆ launchOverlapCore δ Rd η i j) ∧
            (∀ i j, ∀ z ∈ launchConjugateOverlap Y D.chart O₀ φ₀ i j,
              launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
              an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z) ∧
            IsPrescribedMoser P (generationRayForms physical) D Y ∧
            IsLaunchChartNormalization P D Y physical normalized ∧
            IsPrescribedAuxiliaryMetric D Y (g_off p ε) ∧
            IsActualCentralStorage D Y normalized ∧
            IsPushedForwardSkies D Y physical normalized ∧
            IsConjugateNormalizedOverlaps D Y physical normalized ∧
            CentralDirectionStorage Y)

end ProjectiveTwistorEinsteinGerms.Cards

end
