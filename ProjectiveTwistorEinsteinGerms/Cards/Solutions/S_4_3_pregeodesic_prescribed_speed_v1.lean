module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_prescribed_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_flow_germ
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem quad_time_scale (g : MetricField) (x v : Point) (a : ℂ) :
    christoffelAction g x (a • v) (a • v) = (a * a) • christoffelAction g x v v := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem S_4_3_pregeodesic_prescribed_speed_v1 (h : T_4_3_pregeodesic_flow_germ) :
    T_4_3_pregeodesic_prescribed_speed := by
  intro g γ ρ R K T c s hg hf hρ hR hT hc hv hp a ha hsmall
  let L := fun t : ℂ => s + a * t
  let P := fun r : ℂ => (r - s) * a⁻¹
  have hL0 : L 0 = s := by simp [L]
  have hPs : P s = 0 := by simp [P]
  have hLP (r : ℂ) : L (P r) = r := by
    dsimp [L,P]
    field_simp [ha]
    ring
  have hPL (t : ℂ) : P (L t) = t := by simp [L,P, mul_comm a t, ha]
  have hL (t : ℂ) : HasDerivAt L a t := by
    simpa [L] using ((hasDerivAt_id' t).const_mul a).const_add s
  have hP (r : ℂ) : HasDerivAt P a⁻¹ r := by
    simpa [P] using ((hasDerivAt_id' r).sub_const s).mul_const a⁻¹
  have hLa (t : ℂ) : AnalyticAt ℂ L t := by dsimp [L]; fun_prop
  have hPa (r : ℂ) : AnalyticAt ℂ P r := by dsimp [P]; fun_prop
  have hLt : Tendsto L (𝓝 0) (𝓝 s) := hL0 ▸ (hL 0).continuousAt.tendsto
  have hPt : Tendsto P (𝓝 s) (𝓝 0) := hPs ▸ (hP s).continuousAt.tendsto
  let b := c ∘ L
  have hb : AnalyticAt ℂ b 0 := (hL0 ▸ hc : AnalyticAt ℂ c (L 0)) |>.comp (hLa 0)
  have hb0 : b 0 = c s := by simp [b, hL0]
  have db : deriv b =ᶠ[𝓝 0] fun t => a • deriv c (L t) := by
    filter_upwards [hLt.eventually hc.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt.scomp t (hL t)).deriv
  have db0 : deriv b 0 = a • deriv c s := by simpa [hL0] using db.self_of_nhds
  have bg : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ k : ℂ, deriv (deriv b) t +
      christoffelAction g (b t) (deriv b t) (deriv b t) = k • deriv b t := by
    filter_upwards [hLt.eventually hp, hLt.eventually hc.eventually_analyticAt, db, db.deriv]
      with t hgeom hca dv da
    obtain ⟨k, he⟩ := hgeom
    have d2 : deriv (deriv b) t = (a * a) • deriv (deriv c) (L t) := by
      simpa [smul_smul] using da.trans
        (((hca.deriv.differentiableAt.hasDerivAt.scomp t (hL t)).const_smul a).deriv)
    refine ⟨a * k, ?_⟩
    change deriv (deriv b) t + christoffelAction g (c (L t)) (deriv b t) (deriv b t) = _
    rw [dv, d2, quad_time_scale, ← smul_add, he, smul_smul, smul_smul]
    ring_nf
  obtain ⟨_, τ, σ, _, ht, hs, ht0, dt0, hs0, hl, hr⟩ :=
    h g γ ρ R K T b 0 hg hf (by simpa only [hb0] using hρ)
      (by simpa only [hb0] using hR) (by simpa only [db0] using hsmall) hT hb
      (by rw [db0]; exact smul_ne_zero ha hv) bg
  let f := γ (c s) (a • deriv c s)
  rw [hb0, db0] at hl hr
  let τ' := τ ∘ P
  let σ' := L ∘ σ
  have ht' : AnalyticAt ℂ τ' s := (hPs ▸ ht : AnalyticAt ℂ τ (P s)) |>.comp (hPa s)
  have hs' : AnalyticAt ℂ σ' 0 := (hLa _).comp hs
  have dτ (r : ℂ) (hd : AnalyticAt ℂ τ (P r)) :
      deriv τ' r = deriv τ (P r) * a⁻¹ :=
    (hd.differentiableAt.hasDerivAt.comp r (hP r)).deriv
  have dτ0 : deriv τ' s = a⁻¹ := by
    rw [dτ s (hPs ▸ ht), hPs, dt0, one_mul]
  refine ⟨τ', σ', ht', hs', ?_, dτ0, ?_, ?_, ?_⟩
  · simp [τ', hPs, ht0]
  · simp [σ', hs0, hL0]
  · filter_upwards [hPt.eventually hl, hPt.eventually ht.eventually_analyticAt,
      hPt.eventually db] with r hrh htr hdr
    obtain ⟨hinv, htime, hnon, _, _, hpos, hvel⟩ := hrh
    have hpos' : c r = f (τ' r) := by simpa [b, hLP, τ', f] using hpos
    have hv' : a • deriv c r = deriv τ (P r) • deriv f (τ' r) := by
      rw [hdr, hLP] at hvel
      exact hvel
    refine ⟨?_, htime, ?_, hpos', ?_⟩
    · simpa [σ', τ', hinv] using hLP r
    · rw [dτ r htr]
      exact mul_ne_zero hnon (inv_ne_zero ha)
    · rw [dτ r htr, mul_comm, ← smul_smul, ← hv', smul_smul, inv_mul_cancel₀ ha, one_smul]
  · filter_upwards [hr] with t hr'
    exact ⟨by simpa [τ', σ', hPL] using hr'.1, hr'.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
