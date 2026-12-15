module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The stored inverse Moser map applied to the same physical re-hit takes
the marked raw point back to its normalized chart. The forward map then
recovers the physical re-hit on a joint neighborhood of the zero section. -/
def T_9_7_stored_rehit_moser_inverse_window_v1 : Prop :=
  ∀ (P : GenerationPresentation) (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (α : ℂ → K5Chart → P9Pt → P9Pt →L[ℂ] ℂ)
    (H : ℂ → K5Chart → P9Pt → P9Pt) (i : K5Chart) (z : P9Pt),
    let M := fun ε => storedMoser (Y ε) i false
    let I := fun ε => storedMoser (Y ε) i true
    let Z := fun ε w => I ε (H ε i w)
    IsOpen (D.chart i) → z ∈ D.chart i → H 0 i z = M 0 z →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => H p.1 i p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => M p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => I p.1 p.2) (0, M 0 z) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (α ε) D (Y ε)) →
    Z 0 z = z ∧ AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ), Z ε z ∈ D.chart i ∧
      ∀ᶠ w in 𝓝 z, H ε i w = M ε (Z ε w)

end ProjectiveTwistorEinsteinGerms.Cards

end
