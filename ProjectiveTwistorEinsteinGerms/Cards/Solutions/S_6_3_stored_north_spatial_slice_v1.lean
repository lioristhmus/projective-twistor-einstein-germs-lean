module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_north_spatial_slice
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

open scoped Topology

private theorem componentSpatialSlice {k : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Y : GenerationParam k → ℂ → E → ℂ}
    (analytic : componentAnalyticOn base Tc parent Y)
    {p : GenerationParam k} (hp : p ∈ base) {ε : ℂ} (he : ε ∈ Metric.closedBall (0 : ℂ) Tc) :
    AnalyticOnNhd ℂ (Y p ε) parent := by
  intro x hx
  let j : E → GenerationParam k × ℂ × E := fun y => (p, ε, y)
  have jd : AnalyticAt ℂ j x := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (analytic (j x) ⟨hp, he, hx⟩).comp (f := j) jd

/-- Fixing the parameters of the stored tuple leaves the same spatial analytic maps. -/
private theorem storedNorthSpatialSlice {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (analytic : ∀ s, StoredRayAnalyticOn base Tc D Y s)
    {p : GenerationParam k} (hp : p ∈ base) {ε : ℂ} (he : ε ∈ Metric.closedBall (0 : ℂ) Tc) :
    IsNorthStorageAnalytic D (Y p ε) := by
  refine ⟨?_, ?_, ?_⟩
  · let s := StoredRayComponent.graph storedNorthChart
    let field := fun p ε (z : MPt × K5Dir) => Y p ε s z
    have h : componentAnalyticOn (E := MPt × K5Dir) base Tc (D.parent s) field := analytic s
    exact componentSpatialSlice (E := MPt × K5Dir) h hp he
  · intro i
    let s := StoredRayComponent.graphDirectionInverse storedNorthChart i
    let field := fun p ε (z : MPt × K5Dir) => Y p ε s z
    have h : componentAnalyticOn (E := MPt × K5Dir) base Tc (D.parent s) field := analytic s
    exact componentSpatialSlice (E := MPt × K5Dir) h hp he
  · intro i
    let s := StoredRayComponent.moser storedNorthChart false i
    let field := fun p ε (z : P9Pt) => Y p ε s z
    have h : componentAnalyticOn (E := P9Pt) base Tc (D.parent s) field := analytic s
    exact componentSpatialSlice (E := P9Pt) h hp he

/-- The card `T_6_3_stored_north_spatial_slice`. -/
theorem S_6_3_stored_north_spatial_slice_v1 :
    T_6_3_stored_north_spatial_slice := by
  unfold T_6_3_stored_north_spatial_slice
  intro k base Tc D Y analytic p hp ε he
  exact @storedNorthSpatialSlice k base Tc D Y analytic p hp ε he

end ProjectiveTwistorEinsteinGerms.Cards
