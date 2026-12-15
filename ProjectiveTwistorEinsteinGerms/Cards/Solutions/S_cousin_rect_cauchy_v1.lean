module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_winding
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_rect_cauchy
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set

/-- One side: `(γ - ζ)⁻¹ f(γ) = dslope f ζ (γ) + (γ - ζ)⁻¹ f(ζ)` off `ζ`. -/
theorem S_cousin_rect_cauchy_v1.side (f : ℂ → ℂ) (ζ : ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : Continuous γ) (hne : ∀ s ∈ uIcc a b, γ s ≠ ζ)
    (hF : ContinuousOn (dslope f ζ) (γ '' uIcc a b)) :
    ∫ s in a..b, (γ s - ζ)⁻¹ * f (γ s) =
      (∫ s in a..b, dslope f ζ (γ s)) + (∫ s in a..b, (γ s - ζ)⁻¹) * f ζ := by
  have e : EqOn (fun s => (γ s - ζ)⁻¹ * f (γ s))
      (fun s => dslope f ζ (γ s) + (γ s - ζ)⁻¹ * f ζ) (uIcc a b) := by
    intro s hs
    show (γ s - ζ)⁻¹ * f (γ s) = dslope f ζ (γ s) + (γ s - ζ)⁻¹ * f ζ
    rw [dslope_of_ne _ (hne s hs), slope_def_field, div_eq_inv_mul]
    ring
  have i1 : IntervalIntegrable (fun s => dslope f ζ (γ s)) MeasureTheory.volume a b :=
    (hF.comp hγ.continuousOn (mapsTo_image γ _)).intervalIntegrable
  have hc : ContinuousOn (fun s => (γ s - ζ)⁻¹) (uIcc a b) :=
    (hγ.sub continuous_const).continuousOn.inv₀ (fun s hs => sub_ne_zero.2 (hne s hs))
  have i2 : IntervalIntegrable (fun s => (γ s - ζ)⁻¹ * f ζ) MeasureTheory.volume a b :=
    (hc.mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_mul_const]

theorem S_cousin_rect_cauchy_v1 (hW : T_cousin_rect_winding) : T_cousin_rect_cauchy := by
  intro f z w ζ h1 h2 h3 h4 hf
  set R : Set ℂ := {t : ℂ | t.re ∈ Icc z.re w.re ∧ t.im ∈ Icc z.im w.im}
  have hzw1 : z.re ≤ w.re := by linarith
  have hzw2 : z.im ≤ w.im := by linarith
  set Box : Set ℂ := re ⁻¹' Ioo z.re w.re ∩ im ⁻¹' Ioo z.im w.im
  have hBoxo : IsOpen Box := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_Ioo.preimage continuous_im)
  have hBoxR : Box ⊆ R := fun t ht =>
    ⟨⟨ht.1.1.le, ht.1.2.le⟩, ⟨ht.2.1.le, ht.2.2.le⟩⟩
  have hnhds : ∀ t ∈ Box, R ∈ nhds t := fun t ht =>
    Filter.mem_of_superset (hBoxo.mem_nhds ht) hBoxR
  have hζ : ζ ∈ Box := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hcF : ContinuousOn (dslope f ζ) R :=
    (continuousOn_dslope (hnhds ζ hζ)).2 ⟨hf.continuousOn, hf.differentiableAt (hnhds ζ hζ)⟩
  have hrect : (uIcc z.re w.re ×ℂ uIcc z.im w.im) = R := by
    ext t
    simp only [mem_reProdIm, uIcc_of_le hzw1, uIcc_of_le hzw2]
    exact Iff.rfl
  have HI := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope f ζ) z w {ζ}
    (countable_singleton ζ) (by rw [hrect]; exact hcF) (fun t ht => by
      have htB : t ∈ Box := by
        rw [min_eq_left hzw1, max_eq_right hzw1, min_eq_left hzw2, max_eq_right hzw2] at ht
        exact ht.1
      have hne : t ≠ ζ := ht.2
      exact (differentiableAt_dslope_of_ne hne).2 (hf.differentiableAt (hnhds t htB)))
  simp only [smul_eq_mul] at HI
  have sub : ∀ (γ : ℝ → ℂ) (a b : ℝ), (∀ s ∈ uIcc a b, γ s ∈ R) → γ '' uIcc a b ⊆ R :=
    fun γ a b h => by
      rintro _ ⟨s, hs, rfl⟩
      exact h s hs
  have hb := S_cousin_rect_cauchy_v1.side f ζ (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * I) z.re w.re
    (continuous_ofReal.add continuous_const)
    (fun s _ h => by
      have := congrArg Complex.im h
      simp at this
      linarith)
    (hcF.mono (sub _ _ _ (fun s hs => by
      rw [uIcc_of_le hzw1] at hs
      exact ⟨by simpa using hs, by simpa using hzw2⟩)))
  have ht := S_cousin_rect_cauchy_v1.side f ζ (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) z.re w.re
    (continuous_ofReal.add continuous_const)
    (fun s _ h => by
      have := congrArg Complex.im h
      simp at this
      linarith)
    (hcF.mono (sub _ _ _ (fun s hs => by
      rw [uIcc_of_le hzw1] at hs
      exact ⟨by simpa using hs, by simpa using hzw2⟩)))
  have hr := S_cousin_rect_cauchy_v1.side f ζ (fun y : ℝ => (w.re : ℂ) + (y : ℂ) * I) z.im w.im
    (continuous_const.add (continuous_ofReal.mul continuous_const))
    (fun s _ h => by
      have := congrArg Complex.re h
      simp at this
      linarith)
    (hcF.mono (sub _ _ _ (fun s hs => by
      rw [uIcc_of_le hzw2] at hs
      exact ⟨by simpa using hzw1, by simpa using hs⟩)))
  have hl := S_cousin_rect_cauchy_v1.side f ζ (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * I) z.im w.im
    (continuous_const.add (continuous_ofReal.mul continuous_const))
    (fun s _ h => by
      have := congrArg Complex.re h
      simp at this
      linarith)
    (hcF.mono (sub _ _ _ (fun s hs => by
      rw [uIcc_of_le hzw2] at hs
      exact ⟨by simpa using hzw1, by simpa using hs⟩)))
  have hw := hW z w ζ h1 h2 h3 h4
  rw [hb, ht, hr, hl]
  linear_combination HI + f ζ * hw

end ProjectiveTwistorEinsteinGerms.Cards
