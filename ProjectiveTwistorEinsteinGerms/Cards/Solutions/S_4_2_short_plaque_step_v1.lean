module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set

/-- Use the connected inverse-time image of the sublevel; half-speed at any of
its points keeps the restart admissible on that entire buffered time set. -/
theorem S_4_2_short_plaque_step_v1 : T_4_2_short_plaque_step := by
  intro g F γ ρ₀ R K T hf x k p hx hk hkp hnull δ r θ hr hcont hcoord hpre P Q hP hQ
  let f := γ x k
  let S := {u ∈ ball 0 δ | ‖(toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r}
  let D := θ '' S
  have hball {P' : ShortDirection g r} {u : ℂ} (hp : shortRep P' (f (θ u)) (deriv f (θ u))) :
      ‖(toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r := by
    obtain ⟨q,_,hq,_⟩ := hp
    rw [← hq]
    exact q.property.1
  obtain ⟨u,hu,hPu⟩ := hP
  obtain ⟨w,hw,hQw⟩ := hQ
  have huS : u ∈ S := ⟨hu,hball hPu⟩
  have hwS : w ∈ S := ⟨hw,hball hQw⟩
  have hD : IsPreconnected D := hpre.image θ (hcont.mono fun _ hz => hz.1)
  have htime (t : ℂ) (ht : t ∈ D) : ‖t‖ < 4*r := by
    obtain ⟨z,hz,rfl⟩ := ht
    have hzp := hcoord z hz.1
    have hp' := PiLp.norm_apply_le (toLp 2 (f (θ z)) : EuclideanSpace ℂ Index) p
    change ‖γ x k (θ z) p‖ ≤ _ at hp'
    rw [hzp.2] at hp'
    linarith [hzp.1,hp'.trans_lt hz.2]
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  refine ⟨x,k,D,θ u,θ w,hx,hk,hD,⟨u,huS,rfl⟩,⟨w,hwS,rfl⟩,?_,hPu,hQw⟩
  intro t ht
  have ht4 := htime t ht
  have htT : ‖t‖ < T := by linarith
  have hb : ‖(toLp 2 (f t) : EuclideanSpace ℂ Index)‖ < r := by
    obtain ⟨z,hz,rfl⟩ := ht
    exact hz.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hvel,_⟩ := hf
  obtain ⟨hv,hn⟩ := hvel x k t hx hk htT
  have hnonzero : deriv f t ≠ 0 := by
    intro hh
    change ‖deriv f t - k‖ ≤ _ at hv
    simp only [hh,zero_sub,norm_neg] at hv
    linarith [norm_le_pi_norm k p]
  have hvb : ‖deriv f t‖ < K + 1/100 := by
    have hh := norm_add_le (deriv f t-k) k
    rw [sub_add_cancel] at hh
    change ‖deriv f t-k‖ ≤ _ at hv
    linarith
  let b : ℂˣ := Units.mk0 (1/2 : ℂ) (by norm_num)
  refine ⟨htT,hb,hnonzero,hn.trans hnull,b,?_,?_⟩
  · rw [norm_smul]
    change ‖(1/2 : ℂ)‖ * ‖deriv f t‖ < K
    norm_num
    linarith [norm_le_pi_norm k p]
  · intro t' ht'
    have ht'4 := htime t' ht'
    change ‖(1/2 : ℂ)⁻¹*(t'-t)‖ < T
    rw [norm_mul,norm_inv]
    norm_num
    linarith [norm_sub_le t' t]

end ProjectiveTwistorEinsteinGerms.Cards
