module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B2: Family-Uniform Off-Shell Hit Flow, Tractor Transport, and Material Skies (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Given a jointly `(p, ε, x)`-analytic exact-marked radial-normal off-shell metric family `g_off` flat
at `ε = 0`, constructs `p`-uniform hit-flow radii `(ρ₀, R_hit, T_hit)` and jointly analytic radial
frame `F_hit`, geodesic flow `γ_hit`, initialized tractor transport `A_tr`, hit transitions, and
joint material sky branches over `U₂ ×ˢ ball 0 η₂` with flat `ε = 0` limits `F_hit = 1` and
`γ_hit(x, v, t) = x + t • v`, without Cartan witness `W` or nonlinear Einstein solvers.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

def T_5_9_offshell_hit_flow_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₁ U₂ : Set (GenerationParam k)} {η₁ r₁ : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField},
    IsGenerationPresentation P →
    IsGenerationInput a →
    IsOpen U₁ → IsOpen U₂ → IsCompact (closure U₂) → closure U₂ ⊆ U₁ → U₁ ⊆ a.base →
    0 < η₁ → 0 < r₁ →
    (∀ i j, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
      ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁)) →
    (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) r₁, g_off p 0 x = FixedTangent.metric) →
    (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η₁, IsMarkedRadialNormalOn (g_off p ε) r₁) →
    ∃ (η₂ ρ₀ R_hit T_hit : ℝ)
      (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
      (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
      (A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
      0 < η₂ ∧ η₂ ≤ η₁ ∧ 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧
      IsOffshellHitFlow P a U₂ η₂ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr

end ProjectiveTwistorEinsteinGerms.Cards

end
