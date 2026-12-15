module

public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Nonzero local squared readings whose ratios are constant germs on a
cover of the full sky have locally constant readings on every parent. -/
def T_h_1_root_square_log_descent_v1 : Prop :=
  ∀ {ι : Type} (patch : ι → P1P1Chart)
    (V : ι → Set (ℂ × ℂ)) (d : ι → ℂ × ℂ → ℂ),
    (∀ i, IsOpen (V i)) →
    (∀ i, AnalyticOnNhd ℂ (d i) (V i)) →
    (∀ i p, p ∈ V i → d i p ≠ 0) →
    (∀ a : P1P1Chart, ∀ p : ℂ × ℂ, ∃ i,
      (a.1 ≠ (patch i).1 → p.1 ≠ 0) ∧ (a.2 ≠ (patch i).2 → p.2 ≠ 0) ∧
        p1p1Coord a (patch i) p ∈ V i) →
    (∀ i j (p : ℂ × ℂ),
      ((patch i).1 ≠ (patch j).1 → p.1 ≠ 0) →
      ((patch i).2 ≠ (patch j).2 → p.2 ≠ 0) →
      p ∈ V i → p1p1Coord (patch i) (patch j) p ∈ V j →
      ∃ c : ℂ, c ≠ 0 ∧
        d i =ᶠ[𝓝 p] fun z => c * d j (p1p1Coord (patch i) (patch j) z)) →
    ∀ i p, p ∈ V i → d i =ᶠ[𝓝 p] fun _ => d i p

end ProjectiveTwistorEinsteinGerms.Cards

end
