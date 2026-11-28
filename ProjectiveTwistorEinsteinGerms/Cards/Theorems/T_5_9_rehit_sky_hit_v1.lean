module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Block I-C Card C4a1: Single-Point `an20Ray` Sky Read and Joint Sky-Hit Map (`T_5_9_rehit_sky_hit_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

def T_5_9_rehit_sky_hit_v1 : Prop :=
  (∀ {P : GenerationPresentation}
    (_hP : IsGenerationPresentation P)
    {Λ' : ℂ}
    {P_tr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {g : MetricField}
    {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit ρX δ₁ R₁ ρE δ Rd : ℝ}
    (_hflow : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (_htrans : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    {D : GenerationDomains}
    {Y : StoredRayTuple ℂ}
    (_hDch : ∀ l, D.chart l = k5Tube δ Rd)
    (_hPres : IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y)
    (_hPush : IsPushedForwardSkies D Y
      (generationRayTupleWithFrame P Λ' g F γ P_tr R_hit T_hit)
      (D.chart, launchConjugateOverlap Y D.chart
          (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
          (hitTransition F γ T_hit R_hit P.physicalChart),
        launchConjugateTransition Y (hitTransition F γ T_hit R_hit P.physicalChart),
        fun _ z' => k5AlphaCLM z',
        an49NormalizedMultiplier Y (hitTransition F γ T_hit R_hit P.physicalChart)
          (hitContactScale F γ T_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart)),
        an49MixSky D.pointRadius (launchPulledSky Y (skyFamily F γ T_hit R_hit P.physicalChart))
          (an49PulledSkyRep Y D.chart
            (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
            (hitTransition F γ T_hit R_hit P.physicalChart) (skyFamily F γ T_hit R_hit P.physicalChart)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0))
    (_hEvA : ∀ y ∈ ball (0 : MPt) ρE, DifferentiableAt ℂ (storedEval Y false) y ∧
      storedEval Y true (storedEval Y false y) = y)
    (_hσne : ∀ x ∈ ball (0 : MPt) ρE, Y (.density false) x ≠ 0)
    (_hV : ∀ l, ∀ y ∈ D.chart l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁)
    (_hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (_hδ : 0 < δ₁)
    (_h4 : 4 * δ₁ ≤ ρX)
    (_hδR : δ₁ ≤ R_hit)
    (_hR₁ : R₁ ≤ 65 / 64)
    (_h18 : 18 * δ₁ < R_hit / 5)
    (_h18E : 18 * δ₁ ≤ ρE)
    (_h5076 : 5076 * δ₁ ≤ T_hit)
    (_hE4le : ∀ y ∈ ball (0 : MPt) ρE, ‖storedEval Y false y‖ ≤ 2 * ‖y‖)
    (_h36E : 36 * δ₁ ≤ ρE)
    {i : K5Chart}
    {z : P9Pt}
    (_hzV : z ∈ D.chart i)
    (_hMfA : AnalyticAt ℂ (storedMoser Y i false) z)
    (_hMiA : AnalyticAt ℂ (storedMoser Y i true) (storedMoser Y i false z))
    (_hMRight : ∀ᶠ y in 𝓝 (storedMoser Y i false z),
      storedMoser Y i true y ∈ D.chart i ∧ storedMoser Y i false (storedMoser Y i true y) = y)
    (_hdens : ∀ s ∈ ball (0 : ℂ) ρX,
      AnalyticAt ℂ (fun s' => Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s'))) s ∧
      ‖Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart F γ Y i z s)) ^ 2 - 1‖ ≤ 1 / 2)
    {u : ℂ}
    (_hu : u ∈ ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁))
    (_hIdAt : DifferentiableAt ℂ (storedEval Y true) (an20Ray P.physicalChart F γ Y ρX i z u)),
    let O₀ := fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m)
    let φ₀ := hitTransition F γ T_hit R_hit P.physicalChart
    let Q₀ := skyFamily F γ T_hit R_hit P.physicalChart
    let Q := an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀)
    let τ := an32Time (fun s => Y (.density false) (storedEval Y false
      (an20PhysRay P.physicalChart F γ Y i z s))) ρX (an20ChartUnit Y i z) u
    let ang := -an49Lab F γ (P.physicalChart i) (storedMoser Y i false z) τ
    atlasCoord (launchConjugateTransition Y φ₀) (Q (an20Ray P.physicalChart F γ Y ρX i z u) i.2 i.1 ang) i = z ∧
    ∀ v : MPt,
      metricPair (generationAuxMetric Y g (an20Ray P.physicalChart F γ Y ρX i z u))
        (deriv (an20Ray P.physicalChart F γ Y ρX i z) u) v =
        skyKod (launchConjugateTransition Y φ₀) (fun _ z' => k5AlphaCLM z') Q
          (an20Ray P.physicalChart F γ Y ρX i z u) v i.2 i.1 ang i) ∧
  (∀ {P : GenerationPresentation}
    {η ρ₀ R_hit T_hit δ₁ R₁ : ℝ}
    {g : ℂ → MetricField}
    {F : ℂ × Point → Matrix Index Index ℂ}
    {γ : ℂ × (Point × Point × ℂ) → Point}
    (_hη : 0 < η)
    (_hR_hit : 0 < R_hit)
    (_h3RT : 3 * R_hit ≤ T_hit)
    (_hδ₁R : δ₁ ≤ R_hit)
    (_h18 : 18 * δ₁ < R_hit / 5)
    (_h600 : 600 * δ₁ < T_hit)
    (_hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (_hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (_hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
      γ (0, x, v, t) = x + t • v)
    (_hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) R_hit))
    (_hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (_hHitAt : ∀ ε ∈ ball (0 : ℂ) η,
      IsHitFlowData (g ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (i : K5Chart)
    {w₀ : P9Pt}
    (_hw₀ : w₀ ∈ launchPhysicalTube δ₁ R₁)
    (_hR₁ : R₁ ≤ 65 / 64)
    {s₀ : ℂ}
    (_hs₀ : ‖s₀‖ < δ₁ / 2),
    let c := P.physicalChart i
    let ζ₀ := hitDir w₀
    let y₀ := hitBase c w₀ + s₀ • nullDir c ζ₀
    ∃ w_hit : ℂ × MPt × (ℂ × ℂ) → P9Pt,
      AnalyticAt ℂ w_hit (0, y₀, ζ₀) ∧
      w_hit (0, y₀, ζ₀) = w₀ ∧
      ∀ᶠ p : ℂ × MPt × (ℂ × ℂ) in 𝓝 (0, y₀, ζ₀),
        atlasCoord (hitTransition (fun x => F (p.1, x)) (fun x v t => γ (p.1, x, v, t)) T_hit R_hit P.physicalChart)
          (skyFamily (fun x => F (p.1, x)) (fun x v t => γ (p.1, x, v, t)) T_hit R_hit P.physicalChart
            p.2.1 c.1 c.2 p.2.2) i = w_hit p)

end ProjectiveTwistorEinsteinGerms.Cards

end
