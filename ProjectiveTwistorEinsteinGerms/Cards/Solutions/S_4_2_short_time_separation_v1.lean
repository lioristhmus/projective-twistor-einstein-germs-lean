module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric WithLp

theorem S_4_2_short_time_separation_v1 (est : T_4_2_hit_estimates) :
    T_4_2_short_time_separation := by
  intro g F γ ρ₀ R K T hf c w hw
  let x := hitBase c w
  let k := canonDir F c w
  let p := (p1Hat c.1,p1Hat c.2)
  let f := γ x k
  obtain ⟨_,hnear,hk⟩ := (est g F γ ρ₀ R K T hf).1 c w hw.1 hw.2.1 hw.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,hvel,_⟩ := hf
  let E := fun t : ℂ => f t p - t
  have hd (t : ℂ) (ht : t ∈ ball 0 T) : HasDerivAt E (deriv f t p - 1) t := by
    have hm : (x,k,t) ∈ flowDom R K T := ⟨hw.1,hk,mem_ball_zero_iff.mp ht⟩
    have hargs : DifferentiableAt ℂ (fun u : ℂ => (x,k,u)) t :=
      (differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk differentiableAt_id)
    have composed := (ha _ hm).differentiableAt.comp t hargs
    have h : DifferentiableAt ℂ f t := composed
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p
    exact (proj.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).sub (hasDerivAt_id t)
  have hb (t : ℂ) (ht : t ∈ ball 0 T) : ‖deriv E t‖ ≤ 1/2 := by
    rw [(hd t ht).deriv]
    have hv := (norm_le_pi_norm (deriv f t-k) p).trans
      (hvel x k t hw.1 hk (mem_ball_zero_iff.mp ht)).1
    change ‖deriv f t p-k p‖ ≤ _ at hv
    change ‖k p-1‖ ≤ _ at hnear
    linarith [norm_sub_le_norm_sub_add_norm_sub (deriv f t p) (k p) 1]
  dsimp only
  intro s t hs ht
  have hE := (convex_ball (0:ℂ) T).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hb
    (mem_ball_zero_iff.mpr hs) (mem_ball_zero_iff.mpr ht)
  have htri := norm_sub_le (f t p - f s p) (E t - E s)
  have heq : (f t p - f s p) - (E t - E s) = t - s := by dsimp [E]; ring
  rw [heq] at htri
  have bound : ‖t-s‖ ≤ 2*‖f t p-f s p‖ := by linarith
  refine ⟨bound,?_⟩
  intro r hsr htr
  have h₁ : ‖f t p‖ < r := (PiLp.norm_apply_le (toLp 2 (f t) : EuclideanSpace ℂ Index) p).trans_lt htr
  have h₂ : ‖f s p‖ < r := (PiLp.norm_apply_le (toLp 2 (f s) : EuclideanSpace ℂ Index) p).trans_lt hsr
  linarith [norm_sub_le (f t p) (f s p)]
end ProjectiveTwistorEinsteinGerms.Cards
