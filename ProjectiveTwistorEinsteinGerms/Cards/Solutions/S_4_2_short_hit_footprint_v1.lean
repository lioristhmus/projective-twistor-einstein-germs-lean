module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_footprint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp

theorem S_4_2_short_hit_footprint_v1 (sep : T_4_2_short_time_separation) (est : T_4_2_hit_estimates) :
    T_4_2_short_hit_footprint := by
  intro g F γ ρ₀ R K T hf r c w hw A hA
  obtain ⟨t,P,ht,⟨q,_,hpos,_⟩,_⟩ := hA
  let x := hitBase c w
  let k := canonDir F c w
  let f := γ x k
  let p := (p1Hat c.1,p1Hat c.2)
  change q.val.1 = f t at hpos
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  have small := q.property.1
  rw [hpos] at small
  have hfsmall : ‖f t‖ < r := ((pi_norm_le_iff_of_nonneg (norm_nonneg
    (toLp 2 (f t) : EuclideanSpace ℂ Index))).2 (PiLp.norm_apply_le (toLp 2 (f t) :
    EuclideanSpace ℂ Index))).trans_lt small
  have bounds := est g F γ ρ₀ R K T hf
  obtain ⟨hk5,_,hk⟩ := bounds.1 c w hw.1 hw.2.1 hw.2.2
  obtain ⟨_,_,_,_,_,_,flow,_⟩ := id hf
  have st := (sep g F γ ρ₀ R K T hf c w hw 0 t (by simpa using hT) (by linarith)).1
  change ‖t-0‖ ≤ 2*‖f t p - f 0 p‖ at st
  rw [sub_zero,show f 0 = x from (flow.2 _ _ hw.1 hk).1,show x p = 0 by simp [x,p,hitBase],sub_zero] at st
  have tsmall : ‖t‖ < 2*r := st.trans_lt (mul_lt_mul_of_pos_left
    ((norm_le_pi_norm (f t) p).trans_lt hfsmall) (by norm_num))
  have ev : ‖f t - x - t • k‖ ≤ ‖t‖/100 := bounds.2.1 x k t hw.1 hk (by linarith)
  have h1 := norm_add_le (f t - x - t • k) (t • k)
  rw [sub_add_cancel,norm_smul] at h1
  have h2 := norm_sub_le (f t) (f t - x)
  rw [sub_sub_cancel] at h2
  change ‖x‖ < 11*r
  change ‖k‖ ≤ 104/25 at hk5
  have prod := mul_le_mul_of_nonneg_left hk5 (norm_nonneg t)
  have piece : ‖f t - x‖ ≤ 5*‖t‖ := by linarith only [h1,ev,prod,norm_nonneg t]
  linarith only [h2,hfsmall,piece,tsmall]
end ProjectiveTwistorEinsteinGerms.Cards
