module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteCoordinateTaylor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualFiniteTaylor

open FiniteCoordinateTaylorCalculus FiniteCoordinateTaylorAlgebra
open FiniteCoordinateTaylorGermExtensionality Filter
open scoped BigOperators Topology

abbrev Point (N : ℕ) := Fin N → ℂ
abbrev Series (N : ℕ) := MvPowerSeries (Fin N) ℂ

/-- Existence is supplied by the actual analytic germ, not a Taylor interface premise. -/
theorem exists_canonical {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ C : Series N, IsCanonicalTaylor f C := by
  obtain ⟨C, _D, _E, _H, hC, _⟩ := exists_canonical_calculus N f f hf hf
  exact ⟨C, hC⟩

def taylor {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) : Series N :=
  Classical.choose (exists_canonical f hf)

theorem taylor_canonical {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) :
    IsCanonicalTaylor f (taylor f hf) := Classical.choose_spec (exists_canonical f hf)

theorem taylor_eq_of_canonical {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0)
    (C : Series N) (hC : IsCanonicalTaylor f C) : taylor f hf = C :=
  canonical_eq_of_eventuallyEq hf Filter.EventuallyEq.rfl (taylor_canonical f hf) hC

theorem taylor_germ_eq {N : ℕ} (f g : Point N → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hfg : f =ᶠ[𝓝 0] g) :
    taylor f hf = taylor g hg :=
  canonical_eq_of_eventuallyEq hf hfg (taylor_canonical f hf) (taylor_canonical g hg)

theorem taylor_value {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) :
    MvPowerSeries.constantCoeff (taylor f hf) = f 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact canonical_zero_coefficient hf (taylor_canonical f hf)

theorem taylor_constant {N : ℕ} (c : ℂ) :
    taylor (fun _ : Point N => c) analyticAt_const = MvPowerSeries.C c := by
  classical
  apply MvPowerSeries.ext
  intro a
  by_cases ha : a = 0
  · subst a
    rw [MvPowerSeries.coeff_zero_C]
    exact canonical_zero_coefficient analyticAt_const (taylor_canonical (fun _ : Point N => c) _)
  · rw [MvPowerSeries.coeff_C,ite_eq_right ha]
    have hp : HasFPowerSeriesAt (fun _ : Point N => c)
        (constFormalMultilinearSeries ℂ (Point N) c) 0 := hasFPowerSeriesAt_const
    rw [taylor_canonical (fun _ : Point N => c) analyticAt_const _ hp a]
    cases a.sum (fun _ k => k) with
    | zero =>
        have hne : (0 : Fin N →₀ ℕ) ≠ a := Ne.symm ha
        simp [hne]
    | succ n => simp

theorem taylor_add {N : ℕ} (f g : Point N → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f + g) (hf.add hg) = taylor f hf + taylor g hg :=
  taylor_eq_of_canonical (f + g) (hf.add hg) _
    (canonical_function_add hf hg (taylor_canonical f hf) (taylor_canonical g hg))

theorem taylor_mul {N : ℕ} (f g : Point N → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f * g) (hf.mul hg) = taylor f hf * taylor g hg :=
  taylor_eq_of_canonical (f * g) (hf.mul hg) _
    (canonical_function_mul hf hg (taylor_canonical f hf) (taylor_canonical g hg))

theorem taylor_neg {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) :
    taylor (-f) hf.neg = -taylor f hf := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [map_neg]
  have hfa : AnalyticAt ℂ f 0 := ⟨p,hp⟩
  have hpos := taylor_canonical f hfa p hp a
  have hneg := taylor_canonical (-f) hfa.neg (-p) hp.neg a
  change MvPowerSeries.coeff a (taylor (-f) hfa.neg) =
    ∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
      if (∑ j, Finsupp.single (w j) 1) = a then
        -(p (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ))) else 0 at hneg
  have hsum :
      (∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
        if (∑ j, Finsupp.single (w j) 1) = a then
          -(p (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ))) else 0) =
      -(∑ w : Fin (a.sum (fun _ k => k)) → Fin N,
        if (∑ j, Finsupp.single (w j) 1) = a then
          p (a.sum (fun _ k => k)) (fun j => Pi.single (w j) (1 : ℂ)) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  exact hneg.trans (hsum.trans (congrArg Neg.neg hpos.symm))

theorem taylor_sub {N : ℕ} (f g : Point N → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f - g) (hf.sub hg) = taylor f hf - taylor g hg := by
  calc
    _ = taylor (f + -g) (hf.add hg.neg) :=
      taylor_germ_eq (f - g) (f + -g) (hf.sub hg) (hf.add hg.neg)
        (Filter.Eventually.of_forall (fun x => sub_eq_add_neg (f x) (g x)))
    _ = taylor f hf + taylor (-g) hg.neg := taylor_add f (-g) hf hg.neg
    _ = taylor f hf + -taylor g hg := congrArg (fun z => taylor f hf + z) (taylor_neg g hg)
    _ = _ := (sub_eq_add_neg _ _).symm

theorem taylor_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Point N → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    taylor (fun x => ∑ i ∈ s, f i x) (s.analyticAt_fun_sum (fun i _ => hf i)) =
      ∑ i ∈ s, taylor (f i) (hf i) :=
  taylor_eq_of_canonical _ _ _ (canonical_function_finset_sum s f
    (fun i => taylor (f i) (hf i)) (fun i _ => hf i) (fun i _ => taylor_canonical (f i) (hf i)))

/-- Analyticity of the actual directional derivative is proved from the same convergent germ. -/
theorem analytic_direction {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) (v : Point N) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x v) 0 := by
  obtain ⟨p, r, hp⟩ := hf
  exact ((ContinuousLinearMap.apply ℂ ℂ v).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

theorem taylor_pderiv {N : ℕ} (f : Point N → ℂ) (hf : AnalyticAt ℂ f 0) (i : Fin N) :
    taylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (analytic_direction f hf (Pi.single i 1)) = MvPowerSeries.pderiv i (taylor f hf) := by
  apply MvPowerSeries.ext
  intro a
  rw [canonical_coordinate_derivative hf i (taylor_canonical f hf)
      (taylor_canonical _ (analytic_direction f hf (Pi.single i 1))),MvPowerSeries.coeff_pderiv]
  ring

end ProjectiveTwistorEinsteinGerms.ActualFiniteTaylor
