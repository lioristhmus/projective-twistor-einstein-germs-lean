module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_incidence_cuts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_source_plaque_rechart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_common_plaque_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

theorem S_4_3_two_incidence_cuts_v1 (hchart : T_4_3_source_plaque_rechart)
    (hvel : T_4_3_common_plaque_velocity) (hbox : T_4_3_box_normalized_velocity) :
    T_4_3_two_incidence_cuts := by
  intro ι U O φ α c Q hinc a b a' b' z z' i j p p' e e' q q' y₀ y₀' X X' hsame hi hj hs hs' he he' hd hd' s
  let u₀ := ((0 : MPt),z)
  let u₀' := ((0 : MPt),z')
  let w₀ := (y₀,(0 : ℂ))
  let w₀' := (y₀',(0 : ℂ))
  have ez : e u₀ = w₀ := he _
  have ez' : e' u₀' = w₀' := he' _
  have tar : w₀' ∈ e'.target := ez' ▸ e'.map_source hs'
  have eback : e'.symm w₀' = u₀' := by rw [← ez',e'.left_inv hs']
  let ev : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj p
  let L := fun y : Fin 5 → ℂ => (y,(0 : ℂ))
  have dL : DifferentiableAt ℂ L y₀' := differentiableAt_id.prodMk (differentiableAt_const _)
  have dX : DifferentiableAt ℂ (fun y : Fin 5 → ℂ => X' y 0) y₀' := by
    change DifferentiableAt ℂ ((fun u : (Fin 5 → ℂ) × ℂ => (e'.symm u).1) ∘ L) y₀'
    exact (hd'.fst.differentiableAt (by decide)).comp y₀' dL
  have ds : DifferentiableAt ℂ s y₀' := ev.differentiableAt.comp y₀' dX
  have sz : s y₀' = 0 := congrArg (fun u : MPt × (ℂ × ℂ) => u.1 p) eback
  obtain ⟨H,_,_,hr,hm⟩ := hchart ι U O φ α c Q hinc a b a' b' z z' i j p' e' hsame hi hj hs' he'
  let B := fun w : (Fin 5 → ℂ) × ℂ => ((e'.symm w).1,H (e'.symm w).2)
  have htime : Tendsto (fun w => e (B w)) (𝓝 w₀') (𝓝 w₀) :=
    ez ▸ (e.continuousAt hs).tendsto.comp hr
  have hpair : ∀ᶠ w in 𝓝 w₀', B w ∈ e.source ∧ q (B w) = φ j i w.1 ∧
      DifferentiableAt ℂ e.symm (φ j i w.1,(B w).1 p) := by
    filter_upwards [hr.eventually (e.open_source.mem_nhds hs),hm,htime.eventually (hd.eventually (by decide))]
      with w hw hs₁ hs₂
    have heq : q (B w) = φ j i w.1 := hs₁.2
    have der := hs₂.differentiableAt (by decide)
    rw [he (B w),heq] at der
    exact ⟨hw,heq,der⟩
  have hdX := hbox q' p' e' y₀' 0 tar he' hd'
  refine ⟨ds,sz,?_⟩
  filter_upwards [dL.continuousAt.tendsto.eventually hpair.eventually_nhds,
    dL.continuousAt.tendsto.eventually hdX] with y hy hX
  have ht : Tendsto (fun t : ℂ => (y,t)) (𝓝 (0 : ℂ)) (𝓝 (L y)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have reg : deriv (X' y) 0 ≠ 0 := by
    intro hzero
    exact one_ne_zero (hX.2.1.symm.trans (congrFun hzero p'))
  obtain ⟨hx,hne,hv⟩ := hvel q p e he (X' y) (fun t => H (e'.symm (y,t)).2) 0 (φ j i y)
    hX.2.2.1.differentiableAt reg ((ht.eventually hy).mono fun _ h => ⟨h.1,h.2.1⟩)
    hy.self_of_nhds.2.2
  exact ⟨hx.symm,_,inv_ne_zero hne,hv⟩

end ProjectiveTwistorEinsteinGerms.Cards

