module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_sky_eventual
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_incidence_patch_cores
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter Set
open scoped Topology

private theorem nearby_sky_normal (a : Bool) (z : ℂ) :
    P1Same a z (p1Normal a z).1 (p1Normal a z).2 ∧ ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl,rfl⟩,h⟩
  · have hz : z ≠ 0 := fun hz => h (by simp [hz])
    refine ⟨Or.inr ⟨by change a ≠ !a; cases a <;> decide,hz,rfl⟩,?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp h).le

theorem S_4_3_compact_sky_eventual_v1 (hcore : T_4_3_compact_incidence_patch_cores) :
    T_4_3_compact_sky_eventual := by
  intro good hlocal hinv
  classical
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have localPatch (d : Bool × Bool) (z : K) : ∃ N : Set (MPt × (ℂ × ℂ)),
      IsOpen N ∧ ((0 : MPt),z.val) ∈ N ∧ ∀ u ∈ N, good d u := by
    obtain ⟨N,hN,hNo,hpt⟩ := eventually_nhds_iff.mp (hlocal d z.val)
    exact ⟨N,hNo,hpt,fun u hu => hN u hu⟩
  choose N hNo hNm hN using localPatch
  have core (d : Bool × Bool) := hcore K hK (N d) (fun _ _ => (0 : Fin 5 → ℂ))
    fun z => ⟨hNo d z,hNm d z,continuousOn_const⟩
  choose t r W hWo hWz cover piece using core
  have nearAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ d, x ∈ W d := by
    exact (eventually_all).mpr fun d => (hWo d).mem_nhds (hWz d)
  filter_upwards [nearAll,hinv] with x hx hchange
  rintro ⟨a,b⟩ z
  let d := ((p1Normal a z.1).1,(p1Normal b z.2).1)
  let w := ((p1Normal a z.1).2,(p1Normal b z.2).2)
  obtain ⟨ha₁,na⟩ := nearby_sky_normal a z.1
  obtain ⟨hb₁,nb⟩ := nearby_sky_normal b z.2
  have hw : w ∈ K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using na,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using nb⟩
  obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.mp (cover d hw)
  exact hchange (a,b) d z w ⟨ha₁,hb₁⟩
    (hN d i (x,w) ((piece d i hi).2.1 ⟨hx d,Metric.ball_subset_closedBall hw'⟩))

end ProjectiveTwistorEinsteinGerms.Cards
