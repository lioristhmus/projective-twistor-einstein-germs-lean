module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarCharacteristicBounds
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarCharacteristicField

open ActualScalarCharacteristicBounds NormalizedQGroupedCoefficientBounds

abbrev PhaseSpace := ℂ × ℂ

def vectorField (A a b : ℝ) (p : PhaseSpace) : PhaseSpace :=
  (-(A : ℂ)*(1+p.1*partialW a b p.1 p.2),(A : ℂ)*p.1*partialZ a b p.1 p.2)

def rescale (rho W : ℝ) (p : PhaseSpace) : PhaseSpace := ((rho : ℂ)*p.1,(W : ℂ)*p.2)

def scaledField (A a b rho W : ℝ) (p : PhaseSpace) : PhaseSpace :=
  ((vectorField A a b (rescale rho W p)).1/(rho : ℂ),
    (vectorField A a b (rescale rho W p)).2/(W : ℂ))

def polydisc (r s : ℝ) : Set PhaseSpace := Metric.closedBall 0 r ×ˢ Metric.closedBall 0 s

theorem polydisc_mem (r s : ℝ) (p : PhaseSpace) : p ∈ polydisc r s ↔ ‖p.1‖ ≤ r ∧ ‖p.2‖ ≤ s := by
  simp only [polydisc,Set.mem_prod,Metric.mem_closedBall,dist_zero_right]

theorem polydisc_compact (r s : ℝ) : IsCompact (polydisc r s) :=
  (isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) s)

theorem analytic_denominator (b : ℝ) (p : PhaseSpace) :
    AnalyticAt ℂ (fun q : PhaseSpace => denominator b q.1 q.2) p := by
  exact analyticAt_const.sub ((analyticAt_const.mul (analyticAt_fst.pow 2)).mul analyticAt_snd)

theorem analytic_partialW (a b : ℝ) (p : PhaseSpace) (hd : denominator b p.1 p.2 ≠ 0) :
    AnalyticAt ℂ (fun q : PhaseSpace => partialW a b q.1 q.2) p := by
  have hx : AnalyticAt ℂ (fun q : PhaseSpace => q.1) p := analyticAt_fst
  have hy : AnalyticAt ℂ (fun q : PhaseSpace => q.2) p := analyticAt_snd
  have hu : AnalyticAt ℂ (fun q : PhaseSpace => (b : ℂ)*q.1^2*q.2) p :=
    (analyticAt_const.mul (hx.pow 2)).mul hy
  exact (((analyticAt_const.mul hx).mul hy).mul (analyticAt_const.sub hu)).div
    ((analytic_denominator b p).pow 2) (pow_ne_zero 2 hd)

theorem analytic_partialZ (a b : ℝ) (p : PhaseSpace) (hd : denominator b p.1 p.2 ≠ 0) :
    AnalyticAt ℂ (fun q : PhaseSpace => partialZ a b q.1 q.2) p := by
  have hx : AnalyticAt ℂ (fun q : PhaseSpace => q.1) p := analyticAt_fst
  have hy : AnalyticAt ℂ (fun q : PhaseSpace => q.2) p := analyticAt_snd
  have hu : AnalyticAt ℂ (fun q : PhaseSpace => (b : ℂ)*q.1^2*q.2) p :=
    (analyticAt_const.mul (hx.pow 2)).mul hy
  exact ((analyticAt_const.mul (hy.pow 2)).mul (analyticAt_const.add hu)).div
    ((analytic_denominator b p).pow 2) (pow_ne_zero 2 hd)

theorem analytic_vectorField (A a b : ℝ) (p : PhaseSpace) (hd : denominator b p.1 p.2 ≠ 0) :
    AnalyticAt ℂ (vectorField A a b) p := by
  exact (analyticAt_const.mul (analyticAt_const.add
    (analyticAt_fst.mul (analytic_partialW a b p hd)))).prod
      ((analyticAt_const.mul analyticAt_fst).mul (analytic_partialZ a b p hd))

theorem analytic_rescale (rho W : ℝ) (p : PhaseSpace) : AnalyticAt ℂ (rescale rho W) p :=
  (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)

theorem analytic_scaledField (A a b rho W : ℝ) (p : PhaseSpace)
    (hd : denominator b (rescale rho W p).1 (rescale rho W p).2 ≠ 0) :
    AnalyticAt ℂ (scaledField A a b rho W) p := by
  have h := (analytic_vectorField A a b _ hd).comp (analytic_rescale rho W p)
  exact ((analyticAt_fst.comp h).div_const).prod ((analyticAt_snd.comp h).div_const)

theorem rescale_mem (rho W : ℝ) (hrho : 0 ≤ rho) (hW : 0 ≤ W) (p : PhaseSpace)
    (hp : p ∈ polydisc 2 1) : rescale rho W p ∈ polydisc (2*rho) W := by
  rw [polydisc_mem] at hp ⊢
  simp only [rescale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hrho,abs_of_nonneg hW]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hp.1 hrho]
  · nlinarith [mul_le_mul_of_nonneg_left hp.2 hW]

theorem rescale_scaledField (A a b rho W : ℝ) (hrho : rho ≠ 0) (hW : W ≠ 0)
    (p : PhaseSpace) : rescale rho W (scaledField A a b rho W p) = vectorField A a b (rescale rho W p) := by
  have hr : (rho : ℂ) ≠ 0 := by exact_mod_cast hrho
  have hw : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  apply Prod.ext
  · simp [rescale,scaledField,mul_div_cancel₀,hr]
  · simp [rescale,scaledField,mul_div_cancel₀,hw]

theorem vectorField_analytic_on (A a b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho)
    (hW : 0 ≤ W) (hs : 16*b*rho^2*W ≤ 1) :
    AnalyticOnNhd ℂ (vectorField A a b) (polydisc (2*rho) W) := by
  intro p hp
  rw [polydisc_mem] at hp
  exact analytic_vectorField A a b p (denominator_ne_zero b rho W hb hrho hW hs p.1 p.2 hp.1 hp.2)

theorem scaledField_analytic_on (A a b rho W : ℝ) (hb : 0 ≤ b) (hrho : 0 ≤ rho)
    (hW : 0 ≤ W) (hs : 16*b*rho^2*W ≤ 1) :
    AnalyticOnNhd ℂ (scaledField A a b rho W) (polydisc 2 1) := by
  intro p hp
  have hq := rescale_mem rho W hrho hW p hp
  rw [polydisc_mem] at hq
  exact analytic_scaledField A a b rho W p
    (denominator_ne_zero b rho W hb hrho hW hs _ _ hq.1 hq.2)

/-- Compactness bounds the actual field and its actual complex Fréchet derivative. -/
theorem compact_analytic_bounds (f : PhaseSpace → PhaseSpace) (K : Set PhaseSpace)
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ‖f p‖ ≤ C ∧ ‖fderiv ℂ f p‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hf.fderiv.continuousOn
  refine ⟨max (max C D) 1,by positivity,fun p hp => ?_⟩
  exact ⟨(hC p hp).trans ((le_max_left C D).trans (le_max_left _ _)),
    (hD p hp).trans ((le_max_right C D).trans (le_max_left _ _))⟩

theorem original_scaled_field_analytic_and_bounded (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    AnalyticOnNhd ℂ (scaledField A groupedA groupedB (originalRadius M R) (scalarCeiling M))
      (polydisc 2 1) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ polydisc 2 1,
      ‖scaledField A groupedA groupedB (originalRadius M R) (scalarCeiling M) p‖ ≤ C ∧
      ‖fderiv ℂ (scaledField A groupedA groupedB (originalRadius M R) (scalarCeiling M)) p‖ ≤ C := by
  rcases original_radius_reserve M R hM hR with ⟨hp,_,hs⟩
  have hf := scaledField_analytic_on A groupedA groupedB _ _ groupedB_pos.le hp.le
    (scalarCeiling_positive M hM).le hs
  exact ⟨hf,compact_analytic_bounds _ _ (polydisc_compact 2 1) hf⟩

theorem vectorField_zero (a b : ℝ) (p : PhaseSpace) : vectorField 0 a b p = 0 := by
  simp [vectorField]

theorem scaledField_zero (a b rho W : ℝ) (p : PhaseSpace) : scaledField 0 a b rho W p = 0 := by
  simp [scaledField,vectorField_zero]

end ProjectiveTwistorEinsteinGerms.ActualScalarCharacteristicField
