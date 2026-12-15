module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_incidence_patch_cores
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter Set
open scoped Topology

private theorem nearby_sky_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem nearby_sky_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem nearby_sky_normal (a : Bool) (z : ℂ) :
    P1Same a z (p1Normal a z).1 (p1Normal a z).2 ∧ ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl,rfl⟩,h⟩
  · have hz : z ≠ 0 := fun hz => h (by simp [hz])
    refine ⟨Or.inr ⟨by change a ≠ !a; cases a <;> decide,hz,rfl⟩,?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp h).le

theorem S_4_3_whole_sky_atlas_neighbourhood_v1 (hcore : T_4_3_compact_incidence_patch_cores) :
    T_4_3_whole_sky_atlas_neighbourhood := by
  intro ι U O φ α c Q V hinc hV
  classical
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have ha := hinc.1
  obtain ⟨W₀,hW₀,hhol⟩ := hinc.2.2.1
  have localPatch (d : Bool × Bool) (z : K) : ∃ N : Set (MPt × (ℂ × ℂ)),
      IsOpen N ∧ ((0 : MPt),z.val) ∈ N ∧ ∀ u ∈ N, AtlasIn O φ V (Q u.1 d.1 d.2 u.2) := by
    let u₀ := ((0 : MPt),z.val)
    let q := fun u : MPt × (ℂ × ℂ) => Q u.1 d.1 d.2 u.2
    obtain ⟨⟨j,y⟩,hs,hy⟩ := hV.2 (q u₀) ⟨d.1,d.2,z.val,rfl⟩
    obtain ⟨l,hl,der⟩ := hhol d.1 d.2 u₀ ⟨mem_of_mem_nhds hW₀,mem_univ _⟩
    let ql := fun u => atlasCoord φ (q u) l
    have atCenter : AtlasSame O φ (q u₀) (l,ql u₀) := ⟨hl.self_of_nhds,rfl⟩
    have atTarget := nearby_sky_trans ha (nearby_sky_symm ha atCenter) hs
    have hOver : ql u₀ ∈ O l j := atTarget.1
    have hVal : φ l j (ql u₀) ∈ V j := by
      have hφ : φ l j (ql u₀) = y := atTarget.2
      rwa [hφ]
    have dql : DifferentiableAt ℂ ql u₀ := der
    have dp : DifferentiableAt ℂ (φ l j) (ql u₀) :=
      (ha.2.2.2.1 l j).differentiableAt ((ha.2.1 l j).1.mem_nhds hOver)
    have nearOverlap : ∀ᶠ u in 𝓝 u₀, ql u ∈ O l j :=
      dql.continuousAt.tendsto.eventually ((ha.2.1 l j).1.mem_nhds hOver)
    have nearDomain : ∀ᶠ u in 𝓝 u₀, φ l j (ql u) ∈ V j :=
      (dp.comp u₀ dql).continuousAt.tendsto.eventually ((hV.1 j).1.mem_nhds hVal)
    have H : ∀ᶠ u in 𝓝 u₀, AtlasIn O φ V (q u) := by
      filter_upwards [hl,nearOverlap,nearDomain] with u h₁ h₂ h₃
      have hq : AtlasSame O φ (q u) (l,ql u) := ⟨h₁,rfl⟩
      have htarget : AtlasSame O φ (l,ql u) (j,φ l j (ql u)) := ⟨h₂,rfl⟩
      exact ⟨(j,φ l j (ql u)),nearby_sky_trans ha hq htarget,h₃⟩
    obtain ⟨N,hN,hNo,hpt⟩ := eventually_nhds_iff.mp H
    exact ⟨N,hNo,hpt,fun u hu => hN u hu⟩
  choose N hNo hNm hN using localPatch
  have core (d : Bool × Bool) := hcore K hK (N d) (fun _ _ => (0 : Fin 5 → ℂ))
    fun z => ⟨hNo d z,hNm d z,continuousOn_const⟩
  choose t r W hWo hWz cover piece using core
  have nearAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ d, x ∈ W d := by
    exact (eventually_all).mpr fun d => (hWo d).mem_nhds (hWz d)
  filter_upwards [nearAll,hinc.2.2.2] with x hx hsky
  intro a b z
  let d := ((p1Normal a z.1).1,(p1Normal b z.2).1)
  let w := ((p1Normal a z.1).2,(p1Normal b z.2).2)
  obtain ⟨ha₁,na⟩ := nearby_sky_normal a z.1
  obtain ⟨hb₁,nb⟩ := nearby_sky_normal b z.2
  have hw : w ∈ K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using na,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using nb⟩
  obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.mp (cover d hw)
  obtain ⟨p,hqp,hpv⟩ := hN d i (x,w)
    ((piece d i hi).2.1 ⟨hx d,Metric.ball_subset_closedBall hw'⟩)
  have hsame : AtlasSame O φ (Q x a b z) (Q x d.1 d.2 w) :=
    hsky.1 a b z d.1 d.2 w ⟨ha₁,hb₁⟩
  exact ⟨p,nearby_sky_trans ha hsame hqp,hpv⟩

end ProjectiveTwistorEinsteinGerms.Cards
