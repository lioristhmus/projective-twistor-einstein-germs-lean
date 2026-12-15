module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_incidence_flight
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_plaque_canonical_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_transverse_time

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_moving_incidence_flight_v1 (hfamily : T_4_3_incidence_plaque_canonical_flow)
    (hclock : T_4_3_plaque_transverse_time) : T_4_3_moving_incidence_flight := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec F γ ρ R K Tm hR hρ hT hF hflow hg hbound
    a b z₀ i d w e p q y₀ X hs he hed hec hin hw f
  let h := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
  obtain ⟨dh,hz,ht,hpl⟩ := hfamily Λ ι U O φ α c Q G H I Y T hobj g hrec F γ ρ R K Tm
    hR hρ hT hF hflow hg hbound a b z₀ i d w e hs he hec hin hw
  obtain ⟨ec,hec₀,hecEq,dic,hcoords⟩ := hclock y₀ h dh ht
  let u₀ := ((0 : MPt),z₀)
  let v₀ := (y₀,(0 : ℂ))
  have ez : e u₀ = v₀ := he u₀
  have ecz : ec v₀ = v₀ := by rw [hecEq]; exact congrArg (Prod.mk y₀) hz
  have ecback : ec.symm v₀ = v₀ := by
    calc
      _ = ec.symm (ec v₀) := congrArg (fun v => ec.symm v) ecz.symm
      _ = _ := ec.left_inv hec₀
  have hv₀ : (y₀,h (y₀,0)) = v₀ := congrArg (Prod.mk y₀) hz
  rw [hv₀] at dic hcoords
  have di : DifferentiableAt ℂ ec.symm (e u₀) := by
    rw [ez]
    exact dic.differentiableAt (by decide)
  let B := fun u : MPt × (ℂ × ℂ) => ec.symm (e u)
  let τ := fun u => (B u).2
  have de : DifferentiableAt ℂ e u₀ := hed.differentiableAt (by decide)
  have dB : DifferentiableAt ℂ B u₀ := di.comp u₀ de
  have B₀ : B u₀ = v₀ := by change ec.symm (e u₀) = v₀; rw [ez,ecback]
  have τ₀ : τ u₀ = 0 := congrArg Prod.snd B₀
  have hB : Tendsto B (𝓝 u₀) (𝓝 v₀) := by rw [← B₀]; exact dB.continuousAt.tendsto
  have heN : Tendsto e (𝓝 u₀) (𝓝 v₀) := by rw [← ez]; exact de.continuousAt.tendsto
  have htime : ∀ᶠ u in 𝓝 u₀, ‖τ u‖ < Tm := by
    have hball : Metric.ball (0 : ℂ) Tm ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hT
    have hτ : Tendsto τ (𝓝 u₀) (𝓝 (τ u₀)) := dB.snd.continuousAt.tendsto
    rw [τ₀] at hτ
    exact (hτ.eventually hball).mono fun _ hb => mem_ball_zero_iff.mp hb
  refine ⟨τ,dB.snd,τ₀,?_⟩
  filter_upwards [htime,hB.eventually hpl,heN.eventually hcoords,e.open_source.mem_nhds hs]
    with u huTime huFlow huCut huSource
  have hy : (B u).1 = q u := huCut.1.trans (congrArg Prod.fst (he u))
  have hm : h (q u,τ u) = u.1 p := by
    have heq := (huCut.2).trans (congrArg Prod.snd (he u))
    change h ((e u).1,τ u) = u.1 p at heq
    rw [he u] at heq
    exact heq
  have hb : X (q u) (u.1 p) = u.1 := by
    have hleft := e.left_inv huSource
    rw [he u] at hleft
    exact congrArg Prod.fst hleft
  have hf : f (B u).1 (B u).2 = X (B u).1 (h (B u)) ∧
      deriv (f (B u).1) (B u).2 = (deriv (f (B u).1) (B u).2 p) • deriv (X (B u).1) (h (B u)) :=
    huFlow
  have hBu : B u = (q u,τ u) := Prod.ext hy rfl
  rw [hBu] at hf
  exact ⟨huTime,by simpa only [hm,hb] using hf.1,by simpa only [hm] using hf.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
