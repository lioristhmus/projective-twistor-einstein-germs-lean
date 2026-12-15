module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_plaque_canonical_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_incidence_plaque
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_in_plaque
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_component
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

private theorem plaque_hitBase_diff (c : Bool × Bool) (w : Fin 5 → ℂ) :
    DifferentiableAt ℂ (hitBase c) w := by
  rw [differentiableAt_pi]
  intro p
  change DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1,p1Hat c.2) then 0
    else if p = (p1Other c.1,p1Hat c.2) then w 0
    else if p = (p1Hat c.1,p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const _
  all_goals exact differentiableAt_pi.mp differentiableAt_id _

private theorem plaque_dir_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hs (a : Bool) (s : SpinIndex) (z : ℂ) : DifferentiableAt ℂ (fun t => p1Spinor a t s) z := by
    unfold p1Spinor
    split_ifs <;> fun_prop
  have dz (i : Fin 5) : DifferentiableAt ℂ (fun z : Fin 5 → ℂ => z i) w :=
    differentiableAt_pi.mp differentiableAt_id i
  rw [differentiableAt_pi]
  intro m
  change DifferentiableAt ℂ (fun u => ∑ b, F (hitBase c u) m b *
    (p1Spinor c.1 (u 3) b.1 * p1Spinor c.2 (u 4) b.2)) w
  apply DifferentiableAt.fun_sum
  intro b _
  exact (((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (plaque_hitBase_diff c w)).mul (((hs _ _ _).comp w (dz 3)).mul ((hs _ _ _).comp w (dz 4)))

theorem S_4_3_incidence_plaque_canonical_flow_v1 (hbox : T_4_3_fixed_incidence_plaque)
    (hfam : T_4_3_family_flow_in_plaque) (hc : T_4_3_family_flow_component) :
    T_4_3_incidence_plaque_canonical_flow := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec F γ ρ R K Tm hR hρ hT hF hflow hg hbound
    a b z₀ i d w e p q y₀ X hs he hec hin hw f h
  let k := fun y => canonDir F d (w y)
  let x := fun y => hitBase d (w y)
  have hfix := hbox Λ ι U O φ α c Q G H I Y T hobj g hrec a b z₀ i p e hs he hec hin
  let u₀ := ((0 : MPt),z₀)
  have ez : e u₀ = (y₀,0) := he _
  have eb : e.symm (y₀,0) = u₀ := by rw [← ez,e.left_inv hs]
  have hx₀ : X y₀ 0 = 0 := congrArg Prod.fst eb
  have hpair : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ x y ∧ DifferentiableAt ℂ k y := by
    filter_upwards [hw] with y hy
    exact ⟨(plaque_hitBase_diff d _).comp y hy.1,(plaque_dir_diff g F R hF d _ hy.2.1.1).comp y hy.1⟩
  have hxs : x =ᶠ[𝓝 y₀] fun y => X y 0 := hw.mono fun _ hy => hy.2.2.1
  have hxsmall : x y₀ = 0 := hxs.self_of_nhds.trans hx₀
  have launch (y : Fin 5 → ℂ) (hy : w y ∈ canonChart R d) : ‖k y‖ < K :=
    hbound d (hitBase d (w y)) (hitDir (w y)) hy.1 hy.2.1 hy.2.2
  have ht := hc g γ R K Tm hflow hT x k y₀ p hw.self_of_nhds.2.1.1 (launch _ hw.self_of_nhds.2.1) hpair
  have curl := hfix.self_of_nhds.2.2.2.1
  obtain ⟨b₀,_,hv₀⟩ := hw.self_of_nhds.2.2.2
  have hk₀ : k y₀ p ≠ 0 := by
    intro hzero
    have val := congrFun hv₀ p
    change deriv (X y₀) 0 p = b₀ * k y₀ p at val
    rw [hzero,mul_zero] at val
    exact one_ne_zero (curl.symm.trans val)
  refine ⟨ht.1,ht.2.1.trans (congrFun hxsmall p),by rw [ht.2.2]; exact hk₀,?_⟩
  have hxt : ContinuousAt (fun y => X y 0) y₀ :=
    hpair.self_of_nhds.1.continuousAt.congr_of_eventuallyEq hxs.symm
  have hpl : ∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), AnalyticAt ℂ (X u.1) u.2 ∧ X u.1 u.2 p = u.2 ∧
      ∃ b : ℂ, deriv (deriv (X u.1)) u.2 +
        christoffelAction g (X u.1 u.2) (deriv (X u.1) u.2) (deriv (X u.1) u.2) =
          b • deriv (X u.1) u.2 := hfix.mono fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.2.2.2⟩
  have ht₀ : Tendsto (fun y : Fin 5 → ℂ => (y,(0 : ℂ))) (𝓝 y₀) (𝓝 (y₀,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hl : ∀ᶠ y in 𝓝 y₀, ‖X y 0‖ < ρ ∧ ‖X y 0‖ < R ∧ ‖k y‖ < K ∧
      deriv (X y) 0 ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ k y = a • deriv (X y) 0 := by
    filter_upwards [hw,ht₀.eventually hfix] with y hy hu
    have xR : ‖X y 0‖ < R := by rw [← hy.2.2.1]; exact hy.2.1.1
    obtain ⟨b,hb,hbk⟩ := hy.2.2.2
    refine ⟨xR.trans hρ,xR,launch _ hy.2.1,?_,b⁻¹,inv_ne_zero hb,?_⟩
    · exact fun hzero => one_ne_zero (hu.2.2.2.1.symm.trans (congrFun hzero p))
    · rw [hbk,smul_smul,inv_mul_cancel₀ hb,one_smul]
  obtain ⟨δ,hδ,hall⟩ := hfam g γ ρ R K Tm hg hflow hT X k p y₀ hxt hpair.self_of_nhds.2.continuousAt hpl hl
  have hne : ∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), u.1 ∈ ball y₀ δ ∧ u.2 ∈ ball (0 : ℂ) δ :=
    prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  filter_upwards [hne,(continuous_fst.continuousAt (x := (y₀,(0 : ℂ)))).tendsto.eventually hxs] with u hu heq
  have hstart : f u.1 = γ (X u.1 0) (k u.1) := by
    change γ (x u.1) (k u.1) = γ (X u.1 0) (k u.1)
    rw [heq]
  change f u.1 u.2 = X u.1 (f u.1 u.2 p) ∧
    deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (f u.1 u.2 p)
  rw [hstart]
  exact hall u.1 hu.1 u.2 hu.2

end ProjectiveTwistorEinsteinGerms.Cards

