module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_space_coeff_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_taylor_in_angles
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Filter

theorem S_5_5_marked_space_coeff_analytic_v1.appendixCSpatialHomogeneousCoeff (m : ℕ)
    (F : MvPowerSeries Index ℂ) (d : Index →₀ ℕ) :
    (appendixCSpatialHomogeneous m F).coeff d = if d.degree = m then MvPowerSeries.coeff d F else 0 := by
  rw [appendixCSpatialHomogeneous, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  rcases lt_trichotomy d.degree m with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), ne_of_lt h]
  · simp [h]
  · simp [not_lt.mpr (Nat.succ_le_of_lt h), not_lt.mpr h.le, ne_of_gt h]

end

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter Set MarkedTrial
open scoped Topology BigOperators

theorem S_5_5_marked_space_coeff_analytic_v1.spaceSeries_eq (F : Family) (e : ℂ)
    (h : AnalyticAt ℂ (fun x : Point => F (e,x)) 0) :
    spaceSeries F e = taylor (fun x : Point => F (e,x)) h := by simp [spaceSeries,h]

theorem S_5_5_marked_space_coeff_analytic_v1.slice_near {F : Family} (h : Joint F) :
    ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ (fun x : Point => F (e,x)) 0 := by
  have near : ∀ᶠ e : ℂ in 𝓝 0, AnalyticAt ℂ F (e,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually h.eventually_analyticAt
  filter_upwards [near] with e he
  exact he.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

/-- Each spatial monomial coefficient of the same jointly holomorphic germ
depends analytically on amplitude. The existing angular-family result is
applied to (amplitude,0). -/
theorem S_5_5_marked_space_coeff_analytic_v1.space_coeff_analytic
    (appendixCSpatialTaylorInAngles : T_c_1_spatial_taylor_in_angles)
    {F : Family} (h : Joint F) (α : Index →₀ ℕ) :
    AnalyticAt ℂ (fun e => coeff α (spaceSeries F e)) 0 := by
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let U := Metric.ball (0 : ℂ) r ×ˢ (Set.univ : Set ℂ)
  let H : Point × (ℂ × ℂ) → ℂ := fun p => F (p.2.1,p.1)
  have openU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  have ah (q : ℂ × ℂ) (hq : q ∈ U) : AnalyticAt ℂ H (0,q) := by
    have hh : AnalyticAt ℂ F (q.1,0) := by
      apply near
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hq.1, by simpa using hr⟩
    exact hh.comp_of_eq ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst) rfl
  obtain ⟨v, _, av, hv⟩ := appendixCSpatialTaylorInAngles α.degree U openU H ah
  have mem (e : ℂ) (he : e ∈ Metric.ball (0 : ℂ) r) : (e,0) ∈ U := ⟨he, Set.mem_univ _⟩
  have hol : DifferentiableOn ℂ (fun e : ℂ => (v (e,0)).coeff α) (Metric.ball 0 r) :=
    (av α).comp (differentiableOn_id.prodMk (differentiableOn_const 0)) mem
  have eq : (fun e => coeff α (spaceSeries F e)) =ᶠ[𝓝 (0 : ℂ)] fun e => (v (e,0)).coeff α := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr, slice_near h] with e he hs
    rw [hv (e,0) (mem e he) hs, appendixCSpatialHomogeneousCoeff, spaceSeries_eq F e hs]
    simp [H]
  exact (hol.analyticAt (Metric.ball_mem_nhds _ hr)).congr eq.symm

end

/-- Proof: apply the angular-family homogeneous Taylor polynomials (C.1) to the slice family
`(amplitude, 0)`; its coefficients are holomorphic near zero and agree with the spatial
coefficients of the slices. -/
theorem S_5_5_marked_space_coeff_analytic_v1 (h₁ : T_c_1_spatial_taylor_in_angles) :
    T_5_5_marked_space_coeff_analytic := by
  unfold T_5_5_marked_space_coeff_analytic
  exact S_5_5_marked_space_coeff_analytic_v1.space_coeff_analytic h₁

end ProjectiveTwistorEinsteinGerms.Cards
