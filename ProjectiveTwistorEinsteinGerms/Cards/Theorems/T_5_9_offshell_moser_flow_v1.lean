module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B3: General-Metric W-Free Real-Time Moser Contact Flow Supply (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Accepts any jointly analytic family `(g, F)` of marked radial-geodesic-normal metrics and radial
orthonormal frames on `Ω_in ×ˢ ball 0 ρ` / `Ω_in ×ˢ ball 0 R` around a compact parameter set
`C ⊆ Ω_in` (with ZERO Einstein equation and ZERO Cartan witness `W`), and produces an open
neighborhood `Ω ⊇ C`, tube radii `(δ, D)`, and jointly analytic forward Moser maps `M` and contact
multipliers `μ` satisfying `IsOffshellMoserSupply`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

def T_5_9_offshell_moser_flow_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (P : GenerationPresentation) (Ω_in C : Set E) (ρ R : ℝ)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ),
    IsGenerationPresentation P →
    IsOpen Ω_in → IsCompact C → C ⊆ Ω_in → 0 < ρ → 0 < R →
    (∀ p ∈ Ω_in, IsMarkedRadialNormalOn (g p) ρ ∧ IsRadialFrameOn (g p) R (fun x => F (p, x))) →
    (∀ a b, AnalyticOnNhd ℂ (fun q : E × Point => g q.1 q.2 a b) (Ω_in ×ˢ ball (0 : Point) ρ)) →
    (∀ a b, AnalyticOnNhd ℂ (fun q : E × Point => F q a b) (Ω_in ×ˢ ball (0 : Point) R)) →
    ∃ (Ω : Set E) (δ D : ℝ) (M : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ),
      Ω ⊆ Ω_in ∧ IsOffshellMoserSupply P Ω C g F δ D M μ

end ProjectiveTwistorEinsteinGerms.Cards

end
