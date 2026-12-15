module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_segment_cauchy_differentiable
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Apply `T_holo_interval_integral_fderiv` on `E × ℂ` to `(γ s - ζ)⁻¹ g(x, γ s)`. -/
theorem S_cousin_segment_cauchy_differentiable_v1 (hI : T_holo_interval_integral_fderiv) :
    T_cousin_segment_cauchy_differentiable := by
  intro E _ _ _ g O V γ α β _hO hV hαβ hγ hg hVγ
  have hcont : ContinuousOn (fun q : (E × ℂ) × ℝ => (γ q.2 - q.1.2)⁻¹ * g (q.1.1, γ q.2))
      (V ×ˢ Set.Icc α β) := by
    apply ContinuousOn.mul
    · exact ((hγ.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).continuousOn.inv₀
        (fun q hq => sub_ne_zero.2 (hVγ q.1 hq.1 q.2 hq.2).1)
    · exact hg.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk (hγ.comp continuous_snd)).continuousOn
        (fun q hq => (hVγ q.1 hq.1 q.2 hq.2).2)
  have hdiff : ∀ s ∈ Set.Icc α β,
      DifferentiableOn ℂ (fun p : E × ℂ => (γ s - p.2)⁻¹ * g (p.1, γ s)) V := by
    intro s hs
    apply DifferentiableOn.mul
    · exact (differentiable_snd.differentiableOn.const_sub (γ s)).inv
        (fun p hp => sub_ne_zero.2 (hVγ p hp s hs).1)
    · exact hg.comp (differentiable_fst.prodMk (differentiable_const (γ s))).differentiableOn
        (fun p hp => (hVγ p hp s hs).2)
  exact (hI (E × ℂ) V (fun p s => (γ s - p.2)⁻¹ * g (p.1, γ s)) α β hV hαβ hcont hdiff).1

end ProjectiveTwistorEinsteinGerms.Cards
