module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_finite_comparison_cores
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_domains
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_incidence_patch_cores
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology

private theorem comparison_core_normal (a : Bool) (z : ℂ) :
    P1Same a z (p1Normal a z).1 (p1Normal a z).2 ∧ ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl,rfl⟩,h⟩
  · have hz : z ≠ 0 := fun hz => h (by simp [hz])
    refine ⟨Or.inr ⟨by change a ≠ !a; cases a <;> decide,hz,rfl⟩,?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp h).le

theorem S_4_3_finite_comparison_cores_v1 (hdom : T_4_3_incidence_patch_domains)
    (hcore : T_4_3_compact_incidence_patch_cores) : T_4_3_finite_comparison_cores := by
  intro ι κ g U O φ α Q U' O' φ' α' Q' F lab hall
  classical
  let K₀ := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K₀ := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have base (s : Bool × Bool) (v : K₀) := hall s v.val
  choose P hs hp using base
  let q := fun s (v : K₀) (u : MPt × (ℂ × ℂ)) =>
    atlasCoord φ (Q u.1 (P s v).sourceSpin.1 (P s v).sourceSpin.2 u.2) (P s v).sourceChart
  have loc (s : Bool × Bool) (v : K₀) := hdom ι κ g U O φ α Q U' O' φ' α' Q' F lab (P s v) v.val (hp s v)
  choose D N Do Du Dd Dg No Nm Nc Ng using loc
  have finiteCover (s : Bool × Bool) := hcore K₀ hK (N s) (q s) fun v =>
    ⟨No s v,Nm s v,Nc s v⟩
  choose t r W _hWo Wm cover pieces using finiteCover
  let A := Σ s : Bool × Bool, ↥(t s)
  let patch := fun a : A => P a.1 a.2.val
  let domain := fun a : A => D a.1 a.2.val
  let labelSet := fun a : A => (fun w : ℂ × ℂ => q a.1 a.2.val (0,w)) ''
    Metric.closedBall a.2.val.val (r a.1 a.2.val)
  have inc (a : A) (w : ℂ × ℂ) (hw : w ∈ Metric.closedBall a.2.val.val (r a.1 a.2.val)) :
      ((0 : MPt),w) ∈ N a.1 a.2.val :=
    (pieces a.1 a.2.val a.2.property).2.1 ⟨Wm a.1,hw⟩
  refine ⟨A,inferInstance,patch,labelSet,domain,?_,?_,?_⟩
  · intro a
    refine ⟨(pieces a.1 a.2.val a.2.property).2.2,Do a.1 a.2.val,?_,Du a.1 a.2.val,
      Dd a.1 a.2.val,Dg a.1 a.2.val⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (Ng a.1 a.2.val (0,w) (inc a w hw)).1
  · rintro a _ ⟨w,hw,rfl⟩
    exact ⟨w,(Ng a.1 a.2.val (0,w) (inc a w hw)).2.2,rfl⟩
  · intro s z
    let c := ((p1Normal s.1 z.1).1,(p1Normal s.2 z.2).1)
    let w := ((p1Normal s.1 z.1).2,(p1Normal s.2 z.2).2)
    obtain ⟨h₁,n₁⟩ := comparison_core_normal s.1 z.1
    obtain ⟨h₂,n₂⟩ := comparison_core_normal s.2 z.2
    have hw : w ∈ K₀ := ⟨by simpa only [mem_closedBall,dist_zero_right] using n₁,
      by simpa only [mem_closedBall,dist_zero_right] using n₂⟩
    obtain ⟨v,ht,hwv⟩ := mem_iUnion₂.mp (cover c hw)
    let a : A := ⟨c,⟨v,ht⟩⟩
    have closed : w ∈ Metric.closedBall a.2.val.val (r a.1 a.2.val) := Metric.ball_subset_closedBall hwv
    refine ⟨a,w,?_,(Ng a.1 a.2.val (0,w) (inc a w closed)).2.2,⟨w,closed,rfl⟩⟩
    change P1P1Same s.1 s.2 z (P c v).sourceSpin.1 (P c v).sourceSpin.2 w
    rw [hs c v]
    exact ⟨h₁,h₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
