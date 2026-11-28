module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_half_density_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards

private theorem productRules {a b : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) :
    deriv (fun t => a t*b t) x = deriv a x*b x + a x*deriv b x ∧
    deriv (deriv (fun t => a t*b t)) x =
      deriv (deriv a) x*b x + 2*deriv a x*deriv b x + a x*deriv (deriv b) x := by
  constructor
  · exact (ha.differentiableAt.hasDerivAt.fun_mul hb.differentiableAt.hasDerivAt).deriv
  · have e : deriv (fun t => a t*b t) =ᶠ[𝓝 x] fun t => deriv a t*b t + a t*deriv b t := by
      filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with t ht ht'
      exact (ht.differentiableAt.hasDerivAt.fun_mul ht'.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    have H := (ha.deriv.differentiableAt.hasDerivAt.fun_mul hb.differentiableAt.hasDerivAt).fun_add
      (ha.differentiableAt.hasDerivAt.fun_mul hb.deriv.differentiableAt.hasDerivAt)
    refine H.deriv.trans ?_
    ring

private theorem composeRules {a b : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ a (b x))
    (hb : AnalyticAt ℂ b x) :
    deriv (fun t => a (b t)) x = deriv a (b x)*deriv b x ∧
    deriv (deriv (fun t => a (b t))) x =
      deriv (deriv a) (b x)*(deriv b x)^2 + deriv a (b x)*deriv (deriv b) x := by
  constructor
  · exact (ha.differentiableAt.hasDerivAt.comp x hb.differentiableAt.hasDerivAt).deriv
  · have e : deriv (fun t => a (b t)) =ᶠ[𝓝 x] fun t => deriv a (b t)*deriv b t := by
      filter_upwards [hb.eventually_analyticAt, hb.continuousAt ha.eventually_analyticAt] with t ht ht'
      exact (ht'.differentiableAt.hasDerivAt.comp t ht.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    have H := (ha.deriv.differentiableAt.hasDerivAt.comp x hb.differentiableAt.hasDerivAt).fun_mul
      hb.deriv.differentiableAt.hasDerivAt
    simp only [Function.comp_def] at H
    refine H.deriv.trans ?_
    ring

private theorem scalarOperator (p q r h w w₁ w₂ y y₁ y₂ z z₁ z₂ ku kv : ℂ) (hp : p ≠ 0)
    (hh : h ≠ 0) (hpw : p=h*w^2) (hqw : q=2*h*w*w₁) (hrw : r=2*h*(w₁^2+w*w₂))
    (hz : z=w*y) (hz₁ : z₁*p=w₁*y+w*y₁)
    (hz₂ : z₂*p^2+z₁*q=w₂*y+2*w₁*y₁+w*y₂)
    (hk : kv=(p^2)⁻¹*(ku-(1/2 : ℂ)*(r/p-(3/2 : ℂ)*(q/p)^2))) :
    z₂+kv*z=(w/p^2)*(y₂+ku*y) := by
  have hw : w ≠ 0 := by
    intro hw
    simp [hw] at hpw
    exact hp hpw
  have hv₁ : z₁=(w₁*y+w*y₁)/p := (eq_div_iff hp).mpr hz₁
  have hv₂ : z₂=(w₂*y+2*w₁*y₁+w*y₂-z₁*q)/p^2 :=
    (eq_div_iff (pow_ne_zero 2 hp)).mpr (eq_sub_of_add_eq hz₂)
  rw [hv₂, hv₁, hk, hz, hqw, hrw, hpw]
  field_simp
  ring

theorem S_5_3_half_density_change_v1 (cov : T_5_3_projective_covariance) :
    T_5_3_half_density_change := by
  intro S f w yu yv u h hS hf hw hy hz hp hA hh he
  have he₁ : deriv f =ᶠ[𝓝 u] fun t => h * (w t*w t) := by
    filter_upwards [he] with t ht
    simpa only [pow_two] using ht.1
  have he₂ : (fun t => yv (f t)) =ᶠ[𝓝 u] fun t => w t*yu t := he.mono fun _ ht => ht.2
  have mulw := productRules hw hw
  have hc : AnalyticAt ℂ (fun t => w t*w t) u := hw.mul hw
  have e₁ : deriv (fun t => h * (w t*w t)) =ᶠ[𝓝 u] fun t => h * deriv (fun s => w s*w s) t := by
    filter_upwards [hc.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt.const_mul h).deriv
  have eqQ : deriv (deriv f) u = 2*h*w u*deriv w u := by
    rw [he₁.deriv_eq, e₁.self_of_nhds]
    change h * deriv (fun t => w t*w t) u = _
    rw [mulw.1]
    ring
  have eqR : deriv (deriv (deriv f)) u = 2*h*((deriv w u)^2+w u*deriv (deriv w) u) := by
    rw [he₁.deriv.deriv_eq, e₁.deriv_eq, (hc.deriv.differentiableAt.hasDerivAt.const_mul h).deriv, mulw.2]
    ring
  have muly := productRules hw hy
  have cmp := composeRules hz hf
  have hy₁ := cmp.1.symm.trans (he₂.deriv_eq.trans muly.1)
  have hy₂ := cmp.2.symm.trans (he₂.deriv.deriv_eq.trans muly.2)
  have hk := (cov S f u hS hf hp hA).2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hk ⊢
  exact scalarOperator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hh he.self_of_nhds.1
    eqQ eqR he.self_of_nhds.2 hy₁ hy₂ hk

end ProjectiveTwistorEinsteinGerms.Cards
