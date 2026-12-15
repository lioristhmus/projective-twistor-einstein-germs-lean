module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_curve_velocity

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_4_3_fiber_curve_transport_v1 (hchart : T_4_3_sky_coord_chart)
    (hframe : T_4_3_fiber_frame_velocity) (haff : T_4_3_affine_curve_velocity) :
    T_4_3_fiber_curve_transport := by
  intro Λ ι U O φ α c Q G H I Y T hdata E A ιI ξ Hm hE
  filter_upwards [hE.eventually_nhds, hdata.1.2.2.2, hchart _ _ _ _ _ _ _ hdata.1]
    with x hx hsky hchartx
  intro a b i γ z s v w hγx hmem hγ hz hconst
  subst x
  let p := (γ s,z s)
  let q := fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i
  have hpath := hγ.prodMk hz
  obtain ⟨hopen, hreg⟩ := hchartx a b (z s) i hmem
  have hdq : HasFDerivAt q (fderiv ℂ q p) p := (hreg.differentiableAt (by decide)).hasFDerivAt
  have hdpath : HasDerivAt (fun r => q (γ r,z r)) (fderiv ℂ q p (v,w)) s :=
    HasFDerivAt.comp_hasDerivAt (l := q) (l' := fderiv ℂ q p)
      (f := fun r : ℂ => (γ r,z r)) s hdq hpath
  have hcpath : HasDerivAt (fun r => q (γ r,z r)) 0 s :=
    (hasDerivAt_const s (q p)).congr_of_eventuallyEq hconst
  have hzero := hdpath.unique hcpath
  have hv : (v,w) ≠ 0 → v ≠ 0 := by
    intro hn hv
    subst v
    have hz0 : w = 0 := by
      apply hsky.2.1.2 a b (z s) i hmem
      rw [map_zero]
      change fderiv ℂ (q ∘ (fun t : ℂ × ℂ => (γ s,t))) (z s) w = 0
      rw [(hdq.comp (z s) (hasFDerivAt_prodMk_right (γ s) (z s))).fderiv]
      exact hzero
    exact hn (Prod.ext rfl hz0)
  have hr := hx.self_of_nhds
  have hj := hr.2.2.2 a b (z s) i hmem
  have he : ∀ k, HasDerivAt (fun r => E (γ r) k a b (z r) i)
      (∑ l, A (γ s) l k v • E (γ s) l a b (z s) i) s := by
    intro k
    rw [← hj.2.2.2.2.2 v w hzero k]
    exact (hj.2.1 k).hasFDerivAt.comp_hasDerivAt s hpath
  refine ⟨hv, he, ?_⟩
  have hXi : HasDerivAt (fun r => ξ (γ r)) (fderiv ℂ ξ (γ s) v) s :=
    hr.2.1.hasFDerivAt.comp_hasDerivAt s hγ
  have hX := hframe (fun k r => E (γ r) k a b (z r) i) _ _ _ s hXi he
  have hU : q p ∈ U i := by
    exact (hdata.1.1.2.1 i _).2 (hdata.1.1.2.2.2.2.1 _ i hmem)
  apply haff _ (Y i (q p)) _ _ s (hdata.2.2.2.2.1.2.1 i _ hU) _ hX
  filter_upwards [hγ.continuousAt.tendsto.eventually hx, hpath.continuousAt.tendsto.eventually hopen,
    hconst] with r hfr hmr her
  obtain ⟨u,hu⟩ := (hfr.2.2.2 a b (z r) i hmr).2.2.2.1
  exact ⟨u, by simpa only [her] using hu⟩

end ProjectiveTwistorEinsteinGerms.Cards
