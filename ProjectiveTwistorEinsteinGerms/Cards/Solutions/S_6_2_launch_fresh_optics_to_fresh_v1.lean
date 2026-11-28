module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_fresh_optics_to_fresh

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Proof of `IsLaunchFreshStoredOptics.toFresh` by dropping the sixteenth conjunct. -/
theorem S_6_2_launch_fresh_optics_to_fresh_v1.main {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (h : IsLaunchFreshStoredOptics P D Y S g) : IsFreshStoredOptics P D Y S g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  unfold IsFreshStoredOptics
  intro i j z hz
  obtain ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, -⟩ := h i j z hz
  exact ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15⟩

theorem S_6_2_launch_fresh_optics_to_fresh_v1 : T_6_2_launch_fresh_optics_to_fresh := by
  unfold T_6_2_launch_fresh_optics_to_fresh
  exact fun h => S_6_2_launch_fresh_optics_to_fresh_v1.main h

end ProjectiveTwistorEinsteinGerms.Cards
