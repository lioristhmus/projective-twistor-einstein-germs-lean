module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp

/-- Restart at the actual hit, using the inverse velocity scale. The estimates
put the reverse time in the original buffer; component injectivity identifies it. -/
theorem S_4_2_short_hit_return_v1 (hFR : T_4_2_flow_reparam) (hE : T_4_2_hit_estimates)
    (hSE : T_4_2_sky_branch_estimates) : T_4_2_short_hit_return := by
  intro g F γ ρ₀ R K T hf δ r hδ hδR hr x c z hx hz1 hz2 w s τ hhit
  dsimp only
  intro θ hθ
  let k := (F x).mulVec (nullDir c z)
  let p := (p1Hat c.1,p1Hat c.2)
  let f := γ (hitBase c w) (canonDir F c w)
  have hsx : ‖x‖ < r := ((pi_norm_le_iff_of_nonneg (norm_nonneg
    (toLp 2 x : EuclideanSpace ℂ Index))).2 (PiLp.norm_apply_le _)).trans_lt hx
  have hxδ : ‖x‖ < δ/5 := hsx.trans_le hr
  have hxR : ‖x‖ < R := by linarith
  have hu : x p ∈ ball 0 δ := mem_ball_zero_iff.mpr (by linarith [norm_le_pi_norm x p])
  have h3 : 3*δ ≤ T := by linarith [hf.2.1]
  obtain ⟨_,hkK,_,hall⟩ := hSE g F γ ρ₀ R K T δ T hf hδ hδR h3 le_rfl x c z hxδ
    (by linarith) (by linarith)
  obtain ⟨hτx,_,_,hsmax,_⟩ := hall w s τ hhit
  obtain ⟨⟨hw,h3w,h4w⟩,hs,ht,hpos,hvel⟩ := hhit
  have hwR := hw.trans_le hδR
  obtain ⟨_,hnear,hk'⟩ := (hE g F γ ρ₀ R K T hf).1 c w hwR h3w h4w
  have hkp : 1/50 < ‖canonDir F c w p‖ := by
    have h := norm_sub_le (canonDir F c w p) (canonDir F c w p - 1)
    rw [sub_sub_cancel,norm_one] at h
    change ‖canonDir F c w p - 1‖ ≤ _ at hnear
    linarith
  have hrev : ‖-(s*τ)‖ < T := by
    rw [norm_neg,norm_mul]
    have hmul := mul_le_mul_of_nonneg_right hsmax (norm_nonneg τ)
    linarith
  obtain ⟨_,_,_,_,hg,_,hgeo,_,hstay,_,_,_,hinj⟩ := hf
  have hscale : s⁻¹ • deriv (γ x k) τ = canonDir F c w := by
    change deriv (γ x k) τ = s • canonDir F c w at hvel
    rw [hvel,smul_smul,inv_mul_cancel₀ hs,one_smul]
  have hcomp : τ + s⁻¹ * (-(s*τ)) = 0 := by rw [mul_neg,← mul_assoc,inv_mul_cancel₀ hs,one_mul,add_neg_cancel]
  have ht0 : ‖(0:ℂ)‖ < T := by rw [norm_zero]; linarith
  have hrestart := hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1,(hg y hy).2.2⟩)
    hgeo hstay x k τ s⁻¹ hxR hkK ht (hpos ▸ hwR) (by rw [hscale]; exact hk') (-(s*τ)) hrev
    (by rw [hcomp]; exact ht0)
  change γ x k τ = hitBase c w at hpos
  rw [hscale,hpos,hcomp,(hgeo.2 x k hxR hkK).1,(hgeo.2 x k hxR hkK).2.1] at hrestart
  have hident : θ (x p) = -(s*τ) := hinj p _ _ hwR hk' hkp _ _ (by linarith [(hθ _ hu).1])
    hrev ((hθ _ hu).2.trans (congrFun hrestart.1 p).symm)
  refine ⟨hu,hident,?_,?_,?_⟩
  · rw [hident]; exact hrestart.1
  · rw [hident,hrestart.2,smul_smul,mul_inv_cancel₀ hs,one_smul]
  · rw [hident,hrestart.1]; exact hx

end ProjectiveTwistorEinsteinGerms.Cards
