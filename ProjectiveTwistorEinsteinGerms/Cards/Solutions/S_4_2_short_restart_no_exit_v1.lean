module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_restart_no_exit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set WithLp

/-- Reparametrization identifies the two flows below the parent time bound.
Coordinate injectivity then forces composite time below half the buffer, so a
connected continuation from zero cannot cross the intervening threshold. -/
theorem S_4_2_short_restart_no_exit_v1 (hflow : T_4_2_flow_reparam) :
    T_4_2_short_restart_no_exit := by
  intro g F γ ρ₀ R K T hf x k p hx hk hkp δ r θ hrδ hrR hθ u₀ hu₀
  dsimp only
  intro hyinner a ha D hD hz hinside
  let f := γ x k
  let y := f (θ u₀)
  let v := (a:ℂ) • deriv f (θ u₀)
  let h := γ y v
  let σ := fun t : ℂ => θ u₀ + (a:ℂ)*t
  obtain ⟨hR,hRT,_,_,hg,_,hgeo,_,hstay,_,_,_,hinj⟩ := hf
  have hT : 0 < T := by linarith
  have hτ := (hθ u₀ hu₀).1
  have hmem (t : ℂ) (ht : t ∈ D) : h t p ∈ ball 0 δ :=
    mem_ball_zero_iff.mpr (((PiLp.norm_apply_le (toLp 2 (h t) : EuclideanSpace ℂ Index) p).trans_lt
      (hinside t ht).2).trans_le hrδ)
  have hy : ‖y‖ < R := ((pi_norm_le_iff_of_nonneg (norm_nonneg
    (toLp 2 y : EuclideanSpace ℂ Index))).2 (PiLp.norm_apply_le (toLp 2 y :
    EuclideanSpace ℂ Index))).trans_lt (hyinner.trans_le hrR)
  have hh := hflow g γ ρ₀ R K T (fun z hzr => ⟨(hg z hzr).1,(hg z hzr).2.2⟩)
    hgeo hstay x k (θ u₀) (a:ℂ) hx hk (by linarith) hy ha
  have heq (t : ℂ) (ht : t ∈ D) (hs : ‖σ t‖ < T) :
      σ t = θ (h t p) ∧ h t = f (σ t) ∧ deriv h t = (a:ℂ) • deriv f (σ t) := by
    obtain ⟨hpos,hvel⟩ := hh t (hinside t ht).1 hs
    have hp : f (σ t) p = h t p := congrFun hpos.symm p
    have hp' := hθ _ (hmem t ht)
    exact ⟨hinj p x k hx hk hkp _ _ hs (by linarith [hp'.1]) (hp.trans hp'.2.symm),
      hpos,hvel⟩
  have havoid (t : ℂ) (ht : t ∈ D) : ‖σ t‖ ≠ 3*T/4 := by
    intro hbad
    have he := (heq t ht (by linarith)).1
    have hlt := (hθ _ (hmem t ht)).1
    rw [← he] at hlt
    linarith
  have hc : Continuous (fun t : ℂ => ‖σ t‖) :=
    (continuous_const.add (continuous_const.mul continuous_id)).norm
  have hall {t : ℂ} (ht : t ∈ D) : ‖σ t‖ < 3*T/4 := hD.gt_of_ne hc.continuousOn havoid
    (show ∃ t ∈ D, ‖σ t‖ < 3*T/4 from ⟨0,hz,by simp only [σ,mul_zero,add_zero]; linarith⟩) ht
  intro t ht
  obtain ⟨htime,hpos,hvel⟩ := heq t ht (by linarith [hall ht])
  exact ⟨hmem t ht,htime,hpos.trans (congrArg f htime),hvel.trans (congrArg (fun z => (a:ℂ) • deriv f z) htime)⟩

end ProjectiveTwistorEinsteinGerms.Cards
