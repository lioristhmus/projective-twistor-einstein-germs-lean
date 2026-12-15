module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_vertical_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_horizontal_split
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set

theorem S_cousin_horizontal_split_v1.rot (w : ℂ) : I * (-I * w) = w := by
  linear_combination (-w) * I_sq

/-- Rotate by `w = -I z`: the horizontal segment becomes vertical, the lower half-strip
becomes the left half-strip. -/
theorem S_cousin_horizontal_split_v1 (hV : T_cousin_vertical_split) :
    T_cousin_horizontal_split := by
  intro E _ _ _ g O x₀ m a₁ a₂ hO hg ha hseg
  have hρc : Continuous (fun q : E × ℂ => (q.1, I * q.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hρd : Differentiable ℂ (fun q : E × ℂ => (q.1, I * q.2)) :=
    differentiable_fst.prodMk (differentiable_snd.const_mul I)
  have hσc : Continuous (fun q : E × ℂ => (q.1, -I * q.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hσd : Differentiable ℂ (fun q : E × ℂ => (q.1, -I * q.2)) :=
    differentiable_fst.prodMk (differentiable_snd.const_mul (-I))
  have hO' : IsOpen ((fun q : E × ℂ => (q.1, I * q.2)) ⁻¹' O) := hO.preimage hρc
  have hg' : DifferentiableOn ℂ (fun q : E × ℂ => g (q.1, I * q.2))
      ((fun q : E × ℂ => (q.1, I * q.2)) ⁻¹' O) :=
    hg.comp hρd.differentiableOn (fun q hq => hq)
  obtain ⟨V₁, V₂, B, h₁, h₂, hV₁, hV₂, hB, hK₁, hK₂, hKB, hd₁, hd₂, hsp⟩ :=
    hV E (fun q => g (q.1, I * q.2)) _ x₀ m (-a₂) (-a₁) hO' hg' (by linarith)
      (fun y hy => by
        show (x₀, I * ((m : ℂ) + (y : ℂ) * I)) ∈ O
        have e : I * ((m : ℂ) + (y : ℂ) * I) = ((-y : ℝ) : ℂ) + (m : ℂ) * I := by
          push_cast
          linear_combination (y : ℂ) * I_sq
        rw [e]
        exact hseg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hre : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp
  have him : ∀ z : ℂ, (-I * z).im = -z.re := fun z => by simp
  refine ⟨(fun q : E × ℂ => (q.1, -I * q.2)) ⁻¹' V₁, (fun q : E × ℂ => (q.1, -I * q.2)) ⁻¹' V₂,
    (fun q : E × ℂ => (q.1, -I * q.2)) ⁻¹' B, fun q => h₁ (q.1, -I * q.2),
    fun q => h₂ (q.1, -I * q.2), hV₁.preimage hσc, hV₂.preimage hσc, hB.preimage hσc,
    fun z hz hzr => ?_, fun z hz hzr => ?_, fun z hzr => ?_,
    hd₁.comp hσd.differentiableOn (fun q hq => hq), hd₂.comp hσd.differentiableOn (fun q hq => hq),
    fun p hp => ?_⟩
  · exact hK₁ (-I * z) (by rw [hre]; exact hz)
      (by rw [him]; exact ⟨by linarith [hzr.2], by linarith [hzr.1]⟩)
  · exact hK₂ (-I * z) (by rw [hre]; exact hz)
      (by rw [him]; exact ⟨by linarith [hzr.2], by linarith [hzr.1]⟩)
  · exact hKB (-I * z) (by rw [him]; exact ⟨by linarith [hzr.2], by linarith [hzr.1]⟩)
  · have e := hsp (p.1, -I * p.2) hp
    simp only [S_cousin_horizontal_split_v1.rot] at e
    exact e

end ProjectiveTwistorEinsteinGerms.Cards
