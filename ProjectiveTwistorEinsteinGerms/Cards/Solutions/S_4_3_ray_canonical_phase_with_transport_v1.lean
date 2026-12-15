module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_canonical_phase_with_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_recovered_phase_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_sided_ray_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_hilbert_polar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hilbert_contact_descent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_canonical_family_tractor_data
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

theorem S_4_3_ray_canonical_phase_with_transport_v1 (hphase : T_4_3_recovered_phase_chart)
    (hcut : T_4_3_two_sided_ray_slice) (hpolar : T_4_3_incidence_hilbert_polar)
    (hdesc : T_4_3_hilbert_contact_descent)
    (hsky : T_4_3_canonical_family_tractor_data) : T_4_3_ray_canonical_phase_with_transport := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec κ U' O' φ' α' c' Q' G' H' I' Y' T' hobj' hcan
  obtain ⟨lab,F,γ,transport,ρ,r,r₁,K,Tm,hr₁,h5,h3,hrρ,hK,hF,hflow,hg,hbound,hU,hHil,hstay,hQ,hover,
    hTractor,hself⟩ :=
    hsky Λ g κ U' O' φ' α' c' Q' G' H' I' Y' T' hcan
  have hr : 0 < r := by linarith
  refine ⟨lab,F,γ,transport,ρ,r,r₁,K,Tm,hr₁,h5,h3,hrρ,hK,hF,hflow,hg,hbound,hU,hstay,hQ,hover,hTractor,?_⟩
  intro a b z₀
  obtain ⟨i,c₀,e,h,D,s,he₀,he,heC,heiC,hh₀,hh,hhC,hhiC,hz₁,hz₂,hnear⟩ :=
    hphase Λ ι U O φ α c Q G H I Y T hobj g hrec r F hr hF a b z₀
  let j := lab.symm c₀
  have hj : lab j = c₀ := lab.apply_symm_apply _
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let u₀ := ((0 : MPt),z₀)
  let y₀ := q u₀
  let S := fun y : Fin 5 → ℂ => e.symm (y,0)
  have e₀ : e u₀ = (y₀,0) := he _
  have h₀ : h u₀ = (0,D u₀) := hh _
  have hei : ContDiffAt ℂ 1 e.symm (e u₀) := by
    rw [e₀]
    exact heiC.of_le (by decide)
  have hhi : ContDiffAt ℂ 1 h.symm (h u₀) := h₀ ▸ hhiC
  have epart (u : MPt × (ℂ × ℂ)) : (e u).2 = u.1 (p1Hat c₀.1,p1Hat c₀.2) := by
    have heval := congrArg (fun v : (Fin 5 → ℂ) × ℂ => v.2) (he u)
    exact heval
  have hpart (u : MPt × (ℂ × ℂ)) : (h u).1 = u.1 := by
    have heval := congrArg (fun v : MPt × (ℂ × ℂ) => v.1) (hh u)
    exact heval
  have hb₁ : ‖(h u₀).2.1‖ ≤ 1 := by rw [h₀]; exact hz₁
  have hb₂ : ‖(h u₀).2.2‖ ≤ 1 := by rw [h₀]; exact hz₂
  obtain ⟨f,bk,hl,hrk⟩ := hcut c₀ z₀ r e h hr he₀ hh₀ epart hpart
    (heC.of_le (by decide)) hei hhC hhi hb₁ hb₂
  have hleft : (e u₀).1 = y₀ := congrArg Prod.fst e₀
  rw [hleft] at hl hrk
  have ht : Tendsto (fun y : Fin 5 → ℂ => (y,(0:ℂ))) (𝓝 y₀) (𝓝 (e u₀)) :=
    e₀ ▸ (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hs : Tendsto S (𝓝 y₀) (𝓝 u₀) := by
    have hcomp := hei.continuousAt.tendsto.comp ht
    change Tendsto S (𝓝 y₀) (𝓝 (e.symm (e u₀))) at hcomp
    rwa [e.left_inv he₀] at hcomp
  have htar := ht.eventually (e.open_target.mem_nhds (e.map_source he₀))
  let p := (p1Hat c₀.1,p1Hat c₀.2)
  let V := fun u : MPt × (ℂ × ℂ) => deriv (fun t : ℂ => (e.symm (q u,t)).1) (u.1 p)
  have hbase0 : Tendsto (fun y => (S y).1) (𝓝 y₀) (𝓝 (0 : MPt)) :=
    (continuous_fst.continuousAt (x := u₀)).tendsto.comp hs
  have hpol := hpolar ι U O φ α c Q hobj.1.1
  have hbld : ∀ᶠ y in 𝓝 y₀, (S y).1 ∈ Metric.ball (0 : MPt) ρ :=
    hbase0.eventually (Metric.ball_mem_nhds _ (lt_trans hr hrρ))
  have hsmall : ∀ᶠ y in 𝓝 y₀, (S y).1 ∈ Metric.ball (0 : MPt) r₁ :=
    hbase0.eventually (Metric.ball_mem_nhds _ hr₁)
  have hiden : ∀ᶠ y in 𝓝 y₀, q (S y) = y ∧ hitBase c₀ (f y) = (S y).1 := by
    filter_upwards [hl,htar] with y hy ht'
    have heq := (he (S y)).symm.trans (e.right_inv ht')
    exact ⟨congrArg Prod.fst heq,congrArg Prod.fst (hy.2.2.2.trans (hh (S y)))⟩
  have dc : ContDiffAt ℂ 1 D u₀ := by
    have eq : D = fun u => (h u).2 := funext fun u => (congrArg Prod.snd (hh u)).symm
    rw [eq]
    exact hhC.snd
  have cen : D u₀ = hitDir (f y₀) := by
    have back : S y₀ = u₀ := by
      change e.symm (y₀,0) = u₀
      rw [← e₀,e.left_inv he₀]
    have hit : (hitBase c₀ (f y₀),hitDir (f y₀)) = h (S y₀) := hl.self_of_nhds.2.2.2
    rw [back,hh u₀] at hit
    exact (congrArg Prod.snd hit).symm
  have realPolar : ∀ᶠ u in 𝓝 u₀, ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt,
      metricPair (g u.1) (V u) v = ν * skyKod φ α Q u.1 v a b u.2 i := by
    have baseTendsto : Tendsto (fun u : MPt × (ℂ × ℂ) => u.1) (𝓝 u₀) (𝓝 (0 : MPt)) :=
      continuous_fst.continuousAt.tendsto
    have radius : ∀ᶠ u in 𝓝 u₀, u.1 ∈ Metric.ball (0 : MPt) ρ :=
      baseTendsto.eventually (Metric.ball_mem_nhds _ (lt_trans hr hrρ))
    filter_upwards [hnear.eventually_nhds,baseTendsto.eventually hpol,radius] with u hu hpy hb
    have hph := hu.self_of_nhds
    have hslice : Tendsto (fun z : ℂ × ℂ => (u.1,z)) (𝓝 u.2) (𝓝 u) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have dvel := hph.2.2.2.2.2.1.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).differentiableAt
    have hmet := hg u.1 (mem_ball_zero_iff.mp hb)
    obtain ⟨ν,hν,heq⟩ := hpy a b u.2 i (hu.mono fun _ h => h.1)
      hph.2.2.2.2.1 (g u.1) (fun z => V (u.1,z)) p hmet.2.1 hmet.2.2 dvel
      ((hslice.eventually hu).mono fun _ h => ⟨h.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩)
    refine ⟨ν,hν,?_⟩
    intro v
    have hdx : HasFDerivAt (fun t : MPt => q (t,u.2))
        ((fderiv ℂ q u).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) u.1 :=
      HasFDerivAt.comp (g := q) (f := fun t : MPt => (t,u.2)) u.1
        (show HasFDerivAt q (fderiv ℂ q u) u from
          (hph.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt)
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) u.1 u.2)
    change metricPair (g u.1) (V u) v = ν * α i (q u) (fderiv ℂ (fun t => q (t,u.2)) u.1 v)
    rw [hdx.fderiv]
    exact heq (v,0)
  have phaseWitness : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ V u ∧ V u p = 1 ∧ s u ≠ 0 ∧
      V u = s u • (F u.1).mulVec (nullDir (lab j) (D u)) ∧
      ∃ ν : ℂ, ν ≠ 0 ∧ ∀ v : MPt, metricPair (g u.1) (V u) v = ν * skyKod φ α Q u.1 v a b u.2 i := by
    filter_upwards [hnear,realPolar] with u hu hpol'
    refine ⟨hu.2.2.2.2.2.1,hu.2.2.1,hu.2.1,?_,hpol'⟩
    simpa only [hj] using hu.2.2.2.1
  refine ⟨⟨(a,b),i,j,e,f,bk⟩,D,s,rfl,?_,dc,cen,hz₁,hz₂,?_⟩
  · refine ⟨he₀,by simpa only [hj] using he,heC,heiC,hnear.mono (fun _ h => h.1),?_,?_⟩
    · filter_upwards [hl,hs.eventually hnear.eventually_nhds,htar,hbase0.eventually hpol,hbld,
        hiden.eventually_nhds,ht.eventually (hei.eventually (by decide)),hsmall]
        with y hy hlph ht' hpy hb hyid hei' hsm
      have hph := hlph.self_of_nhds
      have eread : e (S y) = (y,0) := e.right_inv ht'
      have hxy := (he (S y)).symm.trans eread
      have hq : q (S y) = y := congrArg Prod.fst hxy
      have hp : (S y).1 (p1Hat c₀.1,p1Hat c₀.2) = 0 := congrArg Prod.snd hxy
      have hbase := hy.2.2.2.trans (hh (S y))
      have hx : hitBase c₀ (f y) = (S y).1 := by
        have heval := congrArg (fun v : MPt × (ℂ × ℂ) => v.1) hbase
        exact heval
      have hz : hitDir (f y) = D (S y) := by
        have heval := congrArg (fun v : MPt × (ℂ × ℂ) => v.2) hbase
        exact heval
      have hA := hobj.1.1.1
      have hUmem : y ∈ U i := by
        rw [← hq]
        exact (hA.2.1 i (Q (S y).1 a b (S y).2).1).2
          (hA.2.2.2.2.1 (Q (S y).1 a b (S y).2).1 i hph.1)
      refine ⟨hUmem,⟨hph.1,hq⟩,hy.1,hy.2.1,?_,?_,?_,⟨s (S y),hph.2.1,?_⟩,?_⟩
      · simpa only [hU,hj] using hy.2.2.1
      · simpa only [hj] using hx
      · have hw' : f y ∈ U' j := by simpa only [hU,hj] using hy.2.2.1
        have hbx : hitBase (lab j) (f y) = (S y).1 := by simpa only [hj] using hx
        have he' := hself j (f y) hw' (hbx ▸ mem_ball_zero_iff.mp hsm)
        simpa only [hbx] using he'
      · have hline := hph.2.2.2.1
        change deriv (fun t : ℂ => (e.symm (q (S y),t)).1) ((S y).1 (p1Hat c₀.1,p1Hat c₀.2)) =
          s (S y) • (F (S y).1).mulVec (nullDir c₀ (D (S y))) at hline
        rw [hq,hp] at hline
        simpa only [hj,canonDir,hx,hz] using hline
      · let u := S y
        have hslice : Tendsto (fun z : ℂ × ℂ => (u.1,z)) (𝓝 u.2) (𝓝 u) :=
          (continuous_const.prodMk continuous_id).continuousAt.tendsto
        have dvel := hph.2.2.2.2.2.1.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).differentiableAt
        have hmet := hg u.1 (mem_ball_zero_iff.mp hb)
        obtain ⟨μ,hμ,heq⟩ := hpy a b u.2 i (hlph.mono fun _ h => h.1)
          hph.2.2.2.2.1 (g u.1) (fun z => V (u.1,z)) p hmet.2.1 hmet.2.2 dvel
          ((hslice.eventually hlph).mono fun w hw => ⟨hw.2.2.1,hw.2.2.2.2.2.2.1,hw.2.2.2.2.2.2.2⟩)
        have dcut : DifferentiableAt ℂ (fun w : Fin 5 → ℂ => (w,(0 : ℂ))) y :=
          differentiableAt_id.prodMk (differentiableAt_const _)
        have de : DifferentiableAt ℂ e.symm (y,0) := hei'.differentiableAt (by decide)
        have dS : DifferentiableAt ℂ S y := de.comp y dcut
        have hE : V u = s u • canonDir F c₀ (f y) := by
          rw [canonDir,hx,hz]
          exact hph.2.2.2.1
        have hc' (δ : Fin 5 → ℂ) : α' j (f y) δ =
            metricPair (g (hitBase c₀ (f y))) (canonDir F c₀ (f y)) (hitBase c₀ δ) := by
          have hjw : f y ∈ U' j := by simpa only [hU,hj] using hy.2.2.1
          simpa only [hj] using hHil j (f y) hjw δ
        have hpair (v : MPt × (ℂ × ℂ)) : metricPair (g u.1) (V u) v.1 = μ * α i y (fderiv ℂ q u v) := by
          have he' := heq v
          change metricPair (g u.1) (V u) v.1 = μ * α i (q u) (fderiv ℂ q u v) at he'
          rw [show q u = y from hq] at he'
          exact he'
        refine ⟨⟨μ / s u,div_ne_zero hμ hph.2.1,hdesc c₀ g F q S f y (α i y) (α' j (f y))
          (V u) (s u) μ (hph.2.2.2.2.1.differentiableAt (by decide)) dS hy.1 hyid hph.2.1 hμ hE hpair hc'⟩,
          μ,hμ,?_⟩
        intro v
        have hlaunch : V u = deriv (fun t : ℂ => (e.symm (y,t)).1) 0 := by
          change deriv (fun t : ℂ => (e.symm (q (S y),t)).1) ((S y).1 (p1Hat c₀.1,p1Hat c₀.2)) = _
          rw [hq,hp]
        have hdx : HasFDerivAt (fun t : MPt => q (t,u.2))
            ((fderiv ℂ q u).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) u.1 :=
          HasFDerivAt.comp (g := q) (f := fun t : MPt => (t,u.2)) u.1
            (show HasFDerivAt q (fderiv ℂ q u) u from
              (hph.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt)
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) u.1 u.2)
        change metricPair (g u.1) (deriv (fun t : ℂ => (e.symm (y,t)).1) 0) v =
          μ * α i (q u) (fderiv ℂ (fun x' => q (x',u.2)) u.1 v)
        rw [← hlaunch,hdx.fderiv]
        change metricPair (g u.1) (V u) v = μ * α i (q u) (fderiv ℂ q u (v,0))
        rw [show q u = y from hq]
        exact hpair (v,0)
    · filter_upwards [hrk] with w hw
      exact ⟨hw.1,hw.2.1,by simpa only [hU,hj] using hw.2.2.1⟩

  · simpa only [hj] using phaseWitness

end ProjectiveTwistorEinsteinGerms.Cards
