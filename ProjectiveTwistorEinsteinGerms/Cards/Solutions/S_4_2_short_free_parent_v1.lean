module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Apply the uniform implicit hit theorem to the moving coordinate hyperplane
xᵖ = u. The available initial coordinate speed is at least one half. -/
theorem S_4_2_short_free_parent_v1 (hI : T_4_2_hit_implicit) (hE : T_4_2_hit_estimates) :
    T_4_2_short_free_parent := by
  intro g F γ ρ₀ R K T hf c w hw
  let x := hitBase c w
  let k := canonDir F c w
  let p := (p1Hat c.1, p1Hat c.2)
  obtain ⟨hx, h3, h4⟩ := hw
  obtain ⟨_, hnear, hk⟩ := (hE g F γ ρ₀ R K T hf).1 c w hx h3 h4
  obtain ⟨hR, hRT, _, _, _, _, hgeo, _, _, hγa, _, hvel, hinj⟩ := hf
  have hT : 0 < T := by linarith
  have hklo : (1/2 : ℝ) ≤ ‖k p‖ := by
    have htri := norm_sub_le (k p) (k p - 1)
    rw [sub_sub_cancel] at htri
    simp only [norm_one] at htri
    change ‖k p - 1‖ ≤ 4 / 25 at hnear
    linarith
  have hx0 : γ x k 0 p = 0 := by rw [(hgeo.2 x k hx hk).1]; simp [x, p, hitBase]
  let W : Set ℂ := ball 0 (T / 8)
  let Φ : ℂ × ℂ → ℂ := fun z => γ x k z.2 p - z.1
  have hgam (t : ℂ) (ht : ‖t‖ < T) : DifferentiableAt ℂ (γ x k) t := by
    have hm : (x,k,t) ∈ flowDom R K T := ⟨hx,hk,ht⟩
    have hargs : DifferentiableAt ℂ (fun s : ℂ => (x,k,s)) t :=
      (differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk differentiableAt_id)
    have hcomp := (hγa _ hm).differentiableAt.comp t hargs
    exact hcomp
  let pr := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p
  have hΦ (u : ℂ) (_hu : u ∈ W) (t : ℂ) (ht : ‖t‖ < T) :
      DifferentiableAt ℂ Φ (u,t) := by
    exact (pr.differentiableAt.comp (u,t) ((hgam t ht).comp (u,t) differentiableAt_snd)).sub
      differentiableAt_fst
  have hder (u : ℂ) (_hu : u ∈ W) (t : ℂ) (ht : ‖t‖ < T) :
      ‖deriv (fun s => Φ (u,s)) t - k p‖ ≤ ‖k p‖ / 2 := by
    have hd : HasDerivAt (fun s => Φ (u,s)) (deriv (γ x k) t p) t :=
      (pr.hasFDerivAt.comp_hasDerivAt t (hgam t ht).hasDerivAt).sub_const u
    rw [hd.deriv]
    have hcomp := (norm_le_pi_norm (deriv (γ x k) t - k) p).trans ((hvel x k t hx hk ht).1)
    change ‖deriv (γ x k) t p - k p‖ ≤ 1 / 100 at hcomp
    linarith
  have hstart (u : ℂ) (hu : u ∈ W) : 2 * ‖Φ (u,0)‖ < ‖k p‖ * T := by
    have hu' := mem_ball_zero_iff.mp hu
    simp only [Φ, hx0, zero_sub, norm_neg]
    nlinarith only [hu', hT, mul_le_mul_of_nonneg_right hklo hT.le]
  obtain ⟨θ,hθ,heq⟩ := (hI ℂ W Φ (fun _ => k p) T (1/2) isOpen_ball (by norm_num)
    hΦ (fun _ _ => hklo) hder).2 hstart
  have hall (u : ℂ) (hu : u ∈ W) : ‖θ u‖ ≤ 4 * ‖u‖ ∧ ‖θ u‖ < T / 2 ∧
      γ x k (θ u) p = u ∧ (∀ t : ℂ, ‖t‖ < T → γ x k t p = u → t = θ u) := by
    obtain ⟨hsize,hroot⟩ := heq u hu
    simp only [Φ, hx0, zero_sub, norm_neg] at hsize
    have hsize' := (le_div_iff₀ (by linarith : 0 < ‖k p‖)).1 hsize
    have hu' := mem_ball_zero_iff.mp hu
    have ht : ‖θ u‖ ≤ 4 * ‖u‖ := by
      nlinarith only [hsize', mul_le_mul_of_nonneg_left hklo (norm_nonneg (θ u))]
    have ht' : ‖θ u‖ < T / 2 := by linarith
    have hvalue : γ x k (θ u) p = u := sub_eq_zero.mp hroot
    refine ⟨ht, ht', hvalue, ?_⟩
    intro t ht0 he
    exact hinj p x k hx hk (by linarith) t (θ u) ht0 (by linarith) (he.trans hvalue.symm)
  refine ⟨θ,hθ,?_,hall⟩
  have hz := (hall 0 (mem_ball_zero_iff.mpr (by simpa using (div_pos hT (by norm_num : (0:ℝ)<8))))).1
  simpa using hz

end ProjectiveTwistorEinsteinGerms.Cards
