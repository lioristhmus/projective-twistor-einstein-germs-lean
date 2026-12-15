module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_second_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_transverse_time
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_plaque_second_hit_v1 (htime : T_4_3_plaque_transverse_time) : T_4_3_plaque_second_hit := by
  intro F γ T c c' p y₀ w w' X s f H hT hH hH₀ hv hs hs₀ hpl hcut
  obtain ⟨e,he,hef,hed,hei⟩ := htime y₀ H hH hv
  let A := fun y : Fin 5 → ℂ => (y,s y)
  let a := fun y => e.symm (A y)
  let τ := fun y => (a y).2
  have hA : A y₀ = (y₀,H (y₀,0)) := Prod.ext rfl (hs₀.trans hH₀.symm)
  have hzero : a y₀ = (y₀,0) := by
    change e.symm (A y₀) = (y₀,0)
    rw [hA,← hef (y₀,0),e.left_inv he]
  have dA : DifferentiableAt ℂ A y₀ := differentiableAt_id.prodMk hs
  have da : DifferentiableAt ℂ a y₀ := ((hA ▸ hed).differentiableAt (by decide)).comp y₀ dA
  have aa : Tendsto a (𝓝 y₀) (𝓝 (y₀,(0 : ℂ))) := hzero ▸ da.continuousAt.tendsto
  have dτ : DifferentiableAt ℂ τ y₀ := da.snd
  have hτ : τ y₀ = 0 := congrArg Prod.snd hzero
  have hsmall : ∀ᶠ y in 𝓝 y₀, ‖τ y‖ < T :=
    dτ.continuousAt.norm.eventually_lt_const (by simpa only [hτ,norm_zero] using hT)
  have hAt : Tendsto A (𝓝 y₀) (𝓝 (y₀,H (y₀,0))) := hA ▸ dA.continuousAt.tendsto
  refine ⟨τ,dτ,hτ,?_⟩
  filter_upwards [hAt.eventually hei,aa.eventually hpl,hcut,hsmall] with y hy hfv hx hty
  have hp : (a y).1 = y := hy.1
  have et : H (y,τ y) = s y := hy.2
  have ea : a y = (y,τ y) := Prod.ext hp rfl
  rw [ea] at hfv
  change f y (τ y) = X y (H (y,τ y)) ∧ deriv (f y) (τ y) =
    (deriv (f y) (τ y) p) • deriv (X y) (H (y,τ y)) at hfv
  rw [et] at hfv
  obtain ⟨b,hb⟩ := hx.2
  refine ⟨deriv (f y) (τ y) p * b,hty,hfv.1.trans hx.1,?_⟩
  rw [← smul_smul,← hb]
  exact hfv.2

end ProjectiveTwistorEinsteinGerms.Cards

