module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Analysis.CKFormalNormalRecursion
public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteCoordinateTaylor
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Analysis.Calculus.FDeriv.Linear

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity


public import Mathlib.RingTheory.MvPowerSeries.Trunc

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# An actual analytic scalar comparison function for CK

The inverse function theorem is applied to an explicit map on C x C.
It constructs the comparison function, rather than assuming a local inverse,
an analytic solution, or a convergence witness. The parameters are q=m,
k=d*m and lambda=q+k. The namespaces below prove coefficient positivity,
gradient-linear quasilinear domination, and actual analytic reconstruction.
The final endpoint constructs an actual zero-initial analytic PDE family for
gradient-linear systems and proves uniqueness of its analytic germ. The paper
applications, including the actual constraint and Einstein families, remain open.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKScalarMajorant

open scoped Topology
open Filter

abbrev Pair := ℂ × ℂ

def derivativeWeight (d m : Nat) : ℂ := ((d * m : Nat) : ℂ)

def stateWeight (d m : Nat) : ℂ := (m : ℂ) + derivativeWeight d m

def H (M R : ℝ) (q : Nat) (z : Pair) : ℂ :=
  ((R : ℂ) - z.2 + (q : ℂ) * (M : ℂ) * (R : ℂ)) *
    (1 - Complex.exp (-z.1 / ((M : ℂ) * (R : ℂ)))) - (q : ℂ) * z.1

def Hv (M R : ℝ) (q : Nat) (z : Pair) : ℂ :=
  (((R : ℂ) - z.2 + (q : ℂ) * (M : ℂ) * (R : ℂ)) *
    Complex.exp (-z.1 / ((M : ℂ) * (R : ℂ)))) / ((M : ℂ) * (R : ℂ)) - (q : ℂ)

def Hsigma (M R : ℝ) (z : Pair) : ℂ :=
  Complex.exp (-z.1 / ((M : ℂ) * (R : ℂ))) - 1

def Hderivative (M R : ℝ) (q : Nat) (z : Pair) : Pair →L[ℂ] ℂ :=
  Hv M R q z • ContinuousLinearMap.fst ℂ ℂ ℂ +
    Hsigma M R z • ContinuousLinearMap.snd ℂ ℂ ℂ

def shearInput (d m : Nat) : Pair →L[ℂ] Pair :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ +
      derivativeWeight d m • ContinuousLinearMap.fst ℂ ℂ ℂ)

def Phi (M R : ℝ) (d m : Nat) (z : Pair) : Pair :=
  (H M R m (shearInput d m z), z.2)

def denominator (R : ℝ) (d m : Nat) (x : Pair) (v : ℂ) : ℂ :=
  1 - (x.1 + x.2 + stateWeight d m * v) / (R : ℂ)

def G (M R : ℝ) (d m : Nat) (x : Pair) (v : ℂ) : ℂ :=
  (M : ℂ) / denominator R d m x v

def partialT (v : Pair → ℂ) (x : Pair) : ℂ := fderiv ℂ v x (1, 0)

def partialS (v : Pair → ℂ) (x : Pair) : ℂ := fderiv ℂ v x (0, 1)

theorem shearInput_apply (d m : Nat) (z : Pair) :
    shearInput d m z = (z.1, z.2 + derivativeWeight d m * z.1) := by
  rfl

theorem H_zero_first (M R : ℝ) (q : Nat) (s : ℂ) : H M R q (0, s) = 0 := by
  simp only [H, neg_zero, zero_div, Complex.exp_zero, sub_self, mul_zero]

theorem Phi_zero_first (M R : ℝ) (d m : Nat) (s : ℂ) :
    Phi M R d m (0, s) = (0, s) := by
  simp only [Phi, shearInput_apply, mul_zero, add_zero, H_zero_first]

theorem analyticAt_H (M R : ℝ) (q : Nat) (z : Pair) : AnalyticAt ℂ (H M R q) z := by
  have hf : AnalyticAt ℂ (fun y : Pair => y.1) z := analyticAt_fst
  have hs : AnalyticAt ℂ (fun y : Pair => y.2) z := analyticAt_snd
  have hdiv : AnalyticAt ℂ
      (fun y : Pair => -y.1 / ((M : ℂ) * (R : ℂ))) z := hf.neg.div_const
  have he := hdiv.cexp'
  exact (((analyticAt_const.fun_sub hs).fun_add analyticAt_const).fun_mul
    (analyticAt_const.fun_sub he)).fun_sub (analyticAt_const.fun_mul hf)

theorem hasFDerivAt_H (M R : ℝ) (q : Nat) (z : Pair) :
    HasFDerivAt (H M R q) (Hderivative M R q z) z := by
  have hf : HasFDerivAt (fun y : Pair => y.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : Pair => y.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have he := (hf.neg.mul_const (((M : ℂ) * (R : ℂ))⁻¹)).cexp
  have he' : HasFDerivAt
      (fun y : Pair => Complex.exp (-y.1 / ((M : ℂ) * (R : ℂ))))
      (Complex.exp (-z.1 / ((M : ℂ) * (R : ℂ))) •
        (((M : ℂ) * (R : ℂ))⁻¹ • -(ContinuousLinearMap.fst ℂ ℂ ℂ))) z := by
    simpa only [div_eq_mul_inv] using! he
  have ha := ((hasFDerivAt_const (R : ℂ) z).sub hs).add_const
    ((q : ℂ) * (M : ℂ) * (R : ℂ))
  have hb := (hasFDerivAt_const (1 : ℂ) z).sub he'
  have hh := (ha.mul hb).sub (hf.const_mul (q : ℂ))
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  simp [Hderivative, Hv, Hsigma, div_eq_mul_inv]
  ring

theorem Hsigma_zero (M R : ℝ) : Hsigma M R (0, 0) = 0 := by
  simp only [Hsigma, neg_zero, zero_div, Complex.exp_zero, sub_self]

theorem Hv_zero (M R : ℝ) (q : Nat) (hM : 0 < M) (hR : 0 < R) :
    Hv M R q (0, 0) = (M : ℂ)⁻¹ := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  simp only [Hv, sub_zero, neg_zero, zero_div, Complex.exp_zero, mul_one]
  field_simp [hMc, hRc]; ring

/-- The derivative equivalence is explicitly diag(1/M,1). -/
def originEquiv (M : ℝ) (hM : 0 < M) : Pair ≃L[ℂ] Pair where
  toFun z := (z.1 / (M : ℂ), z.2)
  invFun z := ((M : ℂ) * z.1, z.2)
  left_inv z := by
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
    apply Prod.ext
    · change (M : ℂ) * (z.1 / (M : ℂ)) = z.1
      calc
        _ = ((M : ℂ) * z.1) / (M : ℂ) := by ring
        _ = z.1 := mul_div_cancel_left₀ z.1 hMc
    · rfl
  right_inv z := by
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
    apply Prod.ext
    · change ((M : ℂ) * z.1) / (M : ℂ) = z.1
      exact mul_div_cancel_left₀ z.1 hMc
    · rfl
  map_add' z w := by
    apply Prod.ext
    · exact add_div z.1 w.1 (M : ℂ)
    · rfl
  map_smul' a z := by
    apply Prod.ext
    · change (a * z.1) / (M : ℂ) = a * (z.1 / (M : ℂ))
      ring
    · rfl
  continuous_toFun := (continuous_fst.div_const (M : ℂ)).prodMk continuous_snd
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd

theorem originEquiv_apply (M : ℝ) (hM : 0 < M) (z : Pair) :
    originEquiv M hM z = (z.1 / (M : ℂ), z.2) := rfl

theorem analyticAt_Phi (M R : ℝ) (d m : Nat) (z : Pair) :
    AnalyticAt ℂ (Phi M R d m) z := by
  have hh := (analyticAt_H M R m (shearInput d m z)).comp
    (f := shearInput d m) ((shearInput d m).analyticAt z)
  exact hh.prod analyticAt_snd

theorem hasFDerivAt_Phi_origin (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    HasFDerivAt (Phi M R d m) (originEquiv M hM : Pair →L[ℂ] Pair) 0 := by
  have hh := (hasFDerivAt_H M R m (shearInput d m 0)).comp (0 : Pair)
    (shearInput d m).hasFDerivAt
  have hp := hh.prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : Pair)))
  apply hp.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · change Hderivative M R m (shearInput d m 0) (shearInput d m w) = w.1 / (M : ℂ)
    rw [map_zero, shearInput_apply]
    change Hv M R m (0, 0) * w.1 +
      Hsigma M R (0, 0) * (w.2 + derivativeWeight d m * w.1) = w.1 / (M : ℂ)
    rw [Hv_zero M R m hM hR, Hsigma_zero]
    simp only [zero_mul, add_zero, div_eq_mul_inv]
    exact mul_comm _ _
  · rfl

theorem hasStrictFDerivAt_Phi_origin (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    HasStrictFDerivAt (Phi M R d m) (originEquiv M hM : Pair →L[ℂ] Pair) 0 := by
  have hd := hasFDerivAt_Phi_origin M R d m hM hR
  simpa only [hd.fderiv] using (analyticAt_Phi M R d m 0).hasStrictFDerivAt

/-- An actual analytic inverse constructs v and the zero Cauchy data. -/
theorem exists_analytic_implicit_majorant (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ v : Pair → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = 0 ∧
      (∀ᶠ s : ℂ in 𝓝 0, v (0, s) = 0) ∧
      ∀ᶠ x : Pair in 𝓝 0,
        H M R m (v x, x.2 + derivativeWeight d m * v x) = x.1 := by
  let f := Phi M R d m
  let i := originEquiv M hM
  have hd : HasStrictFDerivAt f (i : Pair →L[ℂ] Pair) 0 :=
    hasStrictFDerivAt_Phi_origin M R d m hM hR
  let e := hd.toOpenPartialHomeomorph f
  have hs : (0 : Pair) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hf : AnalyticAt ℂ e 0 := analyticAt_Phi M R d m 0
  have hdf : fderiv ℂ e 0 = (i : Pair →L[ℂ] Pair) := hd.hasFDerivAt.fderiv
  have hinv := e.analyticAt_symm' hs hf hdf
  have hb : e 0 = (0 : Pair) := Phi_zero_first M R d m 0
  have hinv' : AnalyticAt ℂ e.symm (0 : Pair) := by simpa only [hb] using hinv
  let v : Pair → ℂ := fun x => (e.symm x).1
  have hv : AnalyticAt ℂ v 0 := analyticAt_fst.comp (f := e.symm) hinv'
  have hv0 : v 0 = 0 := by
    have he : e.symm (0 : Pair) = 0 := by simpa only [hb] using e.left_inv hs
    exact congrArg Prod.fst he
  have hright : ∀ᶠ x : Pair in 𝓝 0, f (e.symm x) = x := by
    have he_coe : (e : Pair → Pair) = f := hd.toOpenPartialHomeomorph_coe
    have hevent : ∀ᶠ x : Pair in 𝓝 0, e (e.symm x) = x := by
      simpa only [hb] using e.eventually_right_inverse' hs
    simpa only [he_coe] using hevent
  have heq : ∀ᶠ x : Pair in 𝓝 0,
      H M R m (v x, x.2 + derivativeWeight d m * v x) = x.1 := by
    filter_upwards [hright] with x hx
    have hfirst := congrArg Prod.fst hx
    have hsecond := congrArg Prod.snd hx
    change (e.symm x).2 = x.2 at hsecond
    change H M R m (shearInput d m (e.symm x)) = x.1 at hfirst
    rw [shearInput_apply, hsecond] at hfirst
    exact hfirst
  have hleft : ∀ᶠ z : Pair in 𝓝 0, e.symm (f z) = z :=
    e.eventually_left_inverse hs
  have hline : Tendsto (fun s : ℂ => ((0 : ℂ), s)) (𝓝 0) (𝓝 (0 : Pair)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hinit : ∀ᶠ s : ℂ in 𝓝 0, v (0, s) = 0 := by
    filter_upwards [hline.eventually hleft] with s h
    change e.symm (Phi M R d m (0, s)) = (0, s) at h
    rw [Phi_zero_first] at h
    exact congrArg Prod.fst h
  exact ⟨v, hv, hv0, hinit, heq⟩

theorem Hv_identity (M R : ℝ) (q : Nat) (z : Pair)
    (hM : 0 < M) (hR : 0 < R) :
    Hv M R q z = ((R : ℂ) - z.2 - H M R q z - (q : ℂ) * z.1) /
      ((M : ℂ) * (R : ℂ)) := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  unfold Hv H
  field_simp [hMc, hRc]; ring

/-- The implicit identity is differentiated in the two ordinary complex directions. -/
theorem implicit_majorant_PDE_at (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) (v : Pair → ℂ) (x : Pair)
    (hv : AnalyticAt ℂ v x)
    (heq : ∀ᶠ y : Pair in 𝓝 x,
      H M R m (v y, y.2 + derivativeWeight d m * v y) = y.1)
    (hden : denominator R d m x (v x) ≠ 0) :
    partialT v x = G M R d m x (v x) *
      (1 + derivativeWeight d m * partialS v x) := by
  let k := derivativeWeight d m
  let w : Pair := (v x, x.2 + k * v x)
  have hvd := hv.differentiableAt.hasFDerivAt
  have hinput := hvd.prodMk
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := x)).add (hvd.const_mul k))
  have hc := (hasFDerivAt_H M R m w).comp x hinput
  have hf : HasFDerivAt
      (fun y : Pair => H M R m (v y, y.2 + k * v y))
      (ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
    (hasFDerivAt_fst (𝕜 := ℂ) (p := x)).congr_of_eventuallyEq heq
  have hd := hc.unique hf
  have ht := congrArg (fun L : Pair →L[ℂ] ℂ => L (1, 0)) hd
  have hs := congrArg (fun L : Pair →L[ℂ] ℂ => L (0, 1)) hd
  change Hv M R m w * partialT v x +
    Hsigma M R w * (0 + k * partialT v x) = 1 at ht
  change Hv M R m w * partialS v x +
    Hsigma M R w * (1 + k * partialS v x) = 0 at hs
  have ht' : (Hv M R m w + k * Hsigma M R w) * partialT v x = 1 := by
    calc
      _ = Hv M R m w * partialT v x +
          Hsigma M R w * (0 + k * partialT v x) := by ring
      _ = 1 := ht
  have hs' : (Hv M R m w + k * Hsigma M R w) * partialS v x + Hsigma M R w = 0 := by
    calc
      _ = Hv M R m w * partialS v x +
          Hsigma M R w * (1 + k * partialS v x) := by ring
      _ = 0 := hs
  have hcore : Hv M R m w * partialT v x = 1 + k * partialS v x := by
    calc
      _ = ((Hv M R m w + k * Hsigma M R w) * partialT v x) *
            (1 + k * partialS v x) - (k * partialT v x) *
              ((Hv M R m w + k * Hsigma M R w) * partialS v x + Hsigma M R w) := by ring
      _ = 1 + k * partialS v x := by rw [ht', hs']; ring
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hw : H M R m w = x.1 := heq.self_of_nhds
  have hcoeff : Hv M R m w = denominator R d m x (v x) / (M : ℂ) := by
    rw [Hv_identity M R m w hM hR, hw]
    dsimp only [w, denominator, stateWeight, k]
    field_simp [hMc, hRc]; ring
  calc
    partialT v x = (denominator R d m x (v x) / (M : ℂ) * partialT v x) *
        ((M : ℂ) / denominator R d m x (v x)) := by field_simp [hMc, hden]
    _ = (1 + k * partialS v x) * ((M : ℂ) / denominator R d m x (v x)) := by
      rw [← hcoeff, hcore]
    _ = G M R d m x (v x) * (1 + derivativeWeight d m * partialS v x) := by
      unfold G
      ring

/-- The explicit comparison PDE has an actual joint analytic initialized solution
on a positive common ball.  This does not assert coefficient positivity or CK. -/
theorem exists_analytic_majorant (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ (v : Pair → ℂ) (r : ℝ), 0 < r ∧ v 0 = 0 ∧
      AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      ∀ x ∈ Metric.ball (0 : Pair) r,
        denominator R d m x (v x) ≠ 0 ∧
        H M R m (v x, x.2 + derivativeWeight d m * v x) = x.1 ∧
        partialT v x = G M R d m x (v x) *
          (1 + derivativeWeight d m * partialS v x) := by
  obtain ⟨v, hv, hv0, hinit, heq⟩ := exists_analytic_implicit_majorant M R d m hM hR
  have hc : ContinuousAt (fun x : Pair => denominator R d m x (v x)) 0 := by
    exact continuousAt_const.sub
      (((continuousAt_fst.add continuousAt_snd).add
        (continuousAt_const.mul hv.continuousAt)).div_const (R : ℂ))
  have hden : ∀ᶠ x : Pair in 𝓝 0, denominator R d m x (v x) ≠ 0 :=
    hc.eventually_ne (by simp [denominator, hv0])
  have hgood : ∀ᶠ x : Pair in 𝓝 0,
      AnalyticAt ℂ v x ∧ denominator R d m x (v x) ≠ 0 ∧
        H M R m (v x, x.2 + derivativeWeight d m * v x) = x.1 ∧
        partialT v x = G M R d m x (v x) *
          (1 + derivativeWeight d m * partialS v x) := by
    filter_upwards [hv.eventually_analyticAt, hden, heq, heq.eventually_nhds] with x hx hd he hl
    exact ⟨hx, hd, he, implicit_majorant_PDE_at M R d m hM hR v x hx hl hd⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨r0, hr0, hball0⟩ := Metric.eventually_nhds_iff.mp hinit
  refine ⟨v, min r r0, lt_min hr hr0, hv0, ?_, ?_, ?_⟩
  · intro x hx
    exact (hball (Metric.ball_subset_ball (min_le_left r r0) hx)).1
  · intro s hs
    exact hball0 (Metric.ball_subset_ball (min_le_right r r0) hs)
  · intro x hx
    exact (hball (Metric.ball_subset_ball (min_le_left r r0) hx)).2

end ProjectiveTwistorEinsteinGerms.CKScalarMajorant

set_option autoImplicit false

/-!
# Literal scalar-majorant RHS and actual canonical multiplied-PDE data

The old weights q0=m0, k0=d0*m0 and lambda0=q0+k0 remain coefficients of
the scalar backend p=0,d=1,m=1.  The literal rational formal RHS has
nonnegative coefficients by the actual inverse coefficient recursion.

The actual analytic majorant is obtained from CKScalarMajorant, pulled back
to the original Fin 2 sup norm, and its multiplied PDE is transported to
canonical derivative/product coefficient data.  Identifying these data with
the backend's normal-time curried rational substitution remains a separate
bridge; no recurrence witness is an input here.

This result does not assert CK convergence or domination for general gradient
dependence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKScalarMajorantFormalBridge

open scoped BigOperators Topology ComplexOrder
open Filter
open CKFormalPositiveCoefficients FiniteCoordinateTaylorCalculus

private abbrev Variables :=
  (Fin 0 ⊕ Fin 1) ⊕ Option (Fin 1 ⊕ (Fin 1 × Fin 1))

/-- The scalar backend's literal denominator.  The normal time is the
`inr none` coordinate, s is `inl (inr 0)`, and V is the state coordinate.
The weight belongs to the original d0,m0 system. -/
def scalarDenominator (R : ℝ) (d0 m0 : Nat) :
    MvPowerSeries ((Fin 0 ⊕ Fin 1) ⊕ Option (Fin 1 ⊕ (Fin 1 × Fin 1))) ℂ :=
  1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
    (MvPowerSeries.X (Sum.inr none) +
      MvPowerSeries.X (Sum.inl (Sum.inr 0)) +
      MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) *
        MvPowerSeries.X (Sum.inr (some (Sum.inl 0))))

/-- The full-variable formal series for
M/(1-(T+S+lambda0*V)/R)*(1+k0*W), using the actual formal inverse. -/
def scalarRhs (M R : ℝ) (d0 m0 : Nat) :
    MvPowerSeries ((Fin 0 ⊕ Fin 1) ⊕ Option (Fin 1 ⊕ (Fin 1 × Fin 1))) ℂ :=
  MvPowerSeries.C (M : ℂ) * (scalarDenominator R d0 m0)⁻¹ *
    (1 + MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
      MvPowerSeries.X (Sum.inr (some (Sum.inr (0, 0)))))

private def CoeffNonneg {σ : Type*} (f : MvPowerSeries σ ℂ) : Prop :=
  ∀ a, 0 ≤ MvPowerSeries.coeff a f

private theorem coefficient_nonneg_iff (z : ℂ) : NonnegativeCoefficient z ↔ 0 ≤ z := by
  rw [Complex.nonneg_iff]
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

private theorem nonneg_C {σ : Type*} {c : ℂ} (hc : 0 ≤ c) :
    CoeffNonneg (MvPowerSeries.C c : MvPowerSeries σ ℂ) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact le_rfl

private theorem nonneg_X {σ : Type*} (i : σ) :
    CoeffNonneg (MvPowerSeries.X i : MvPowerSeries σ ℂ) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem nonneg_one {σ : Type*} : CoeffNonneg (1 : MvPowerSeries σ ℂ) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem nonneg_add {σ : Type*} {f g : MvPowerSeries σ ℂ}
    (hf : CoeffNonneg f) (hg : CoeffNonneg g) : CoeffNonneg (f + g) := by
  intro a
  rw [map_add]
  exact add_nonneg (hf a) (hg a)

private theorem nonneg_mul {σ : Type*} {f g : MvPowerSeries σ ℂ}
    (hf : CoeffNonneg f) (hg : CoeffNonneg g) : CoeffNonneg (f * g) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hf z.1) (hg z.2))

private theorem inverse_coefficient {σ : Type*} [DecidableEq σ] (A : MvPowerSeries σ ℂ)
    (h0 : MvPowerSeries.constantCoeff A = 0) (a : σ →₀ ℕ) (ha : a ≠ 0) :
    MvPowerSeries.coeff a ((1 - A)⁻¹) =
      ∑ z ∈ Finset.antidiagonal a,
        if z.2 < a then MvPowerSeries.coeff z.1 A *
          MvPowerSeries.coeff z.2 ((1 - A)⁻¹) else 0 := by
  classical
  have hD : MvPowerSeries.constantCoeff (1 - A) = 1 := by
    rw [map_sub, map_one, h0, sub_zero]
  rw [MvPowerSeries.coeff_inv, ite_eq_right ha, hD, inv_one, neg_one_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hza : z.2 < a
  · rw [ite_eq_left hza, ite_eq_left hza]
    have hzsum : z.1 + z.2 = a := Finset.mem_antidiagonal.mp hz
    have hz0 : z.1 ≠ 0 := by
      intro h
      have he : z.2 = a := by simpa only [h, zero_add] using hzsum
      exact (ne_of_lt hza) he
    rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right hz0, zero_sub, neg_mul, neg_neg]
  · simp only [ite_eq_right hza, neg_zero]

private theorem nonneg_inverse_one_sub {σ : Type*} (A : MvPowerSeries σ ℂ)
    (h0 : MvPowerSeries.constantCoeff A = 0) (hA : CoeffNonneg A) :
    CoeffNonneg ((1 - A)⁻¹) := by
  classical
  intro a
  apply WellFoundedLT.induction a
  intro b ih
  by_cases hb : b = 0
  · subst b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_inv, map_sub, map_one, h0, sub_zero, inv_one]
    exact zero_le_one
  · rw [inverse_coefficient A h0 b hb]
    apply Finset.sum_nonneg
    intro z _
    split_ifs with hzb
    · exact mul_nonneg (hA z.1) (ih z.2 hzb)
    · exact le_rfl

/-- Every literal coefficient of the rational majorant RHS is real and
nonnegative.  This is proved from the actual formal inverse recursion. -/
theorem scalarRhs_coeff_nonnegative (M R : ℝ) (d0 m0 : Nat)
    (hM : 0 < M) (hR : 0 < R)
    (a : ((Fin 0 ⊕ Fin 1) ⊕ Option (Fin 1 ⊕ (Fin 1 × Fin 1))) →₀ ℕ) :
    NonnegativeCoefficient (MvPowerSeries.coeff a (scalarRhs M R d0 m0)) := by
  have hMc : (0 : ℂ) ≤ (M : ℂ) := Complex.zero_le_real.mpr hM.le
  have hRc : (0 : ℂ) ≤ (R : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hR.le)
  have hk : (0 : ℂ) ≤ CKScalarMajorant.derivativeWeight d0 m0 := by
    exact Nat.cast_nonneg _
  have hl : (0 : ℂ) ≤ CKScalarMajorant.stateWeight d0 m0 :=
    add_nonneg (Nat.cast_nonneg _) hk
  let A : MvPowerSeries Variables ℂ := MvPowerSeries.C ((R : ℂ)⁻¹) *
    (MvPowerSeries.X (Sum.inr none) + MvPowerSeries.X (Sum.inl (Sum.inr 0)) +
      MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) *
        MvPowerSeries.X (Sum.inr (some (Sum.inl 0))))
  have hA : CoeffNonneg A := nonneg_mul (nonneg_C hRc)
    (nonneg_add (nonneg_add (nonneg_X _) (nonneg_X _))
      (nonneg_mul (nonneg_C hl) (nonneg_X _)))
  have hA0 : MvPowerSeries.constantCoeff A = 0 := by simp [A]
  have hInv : CoeffNonneg ((scalarDenominator R d0 m0)⁻¹) :=
    nonneg_inverse_one_sub A hA0 hA
  have hF : CoeffNonneg (scalarRhs M R d0 m0) :=
    nonneg_mul (nonneg_mul (nonneg_C hMc) hInv)
      (nonneg_add nonneg_one (nonneg_mul (nonneg_C hk) (nonneg_X _)))
  exact (coefficient_nonneg_iff _).mpr (hF a)

/-- The literal rational series satisfies the multiplied denominator identity. -/
theorem scalarRhs_denominator_identity (M R : ℝ) (d0 m0 : Nat) :
    scalarDenominator R d0 m0 * scalarRhs M R d0 m0 =
      MvPowerSeries.C (M : ℂ) *
        (1 + MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
          MvPowerSeries.X (Sum.inr (some (Sum.inr (0, 0))))) := by
  have h0 : MvPowerSeries.constantCoeff (scalarDenominator R d0 m0) ≠ 0 := by
    simp [scalarDenominator]
  have hi := MvPowerSeries.mul_inv_cancel (scalarDenominator R d0 m0) h0
  unfold scalarRhs
  calc
    _ = MvPowerSeries.C (M : ℂ) *
        (scalarDenominator R d0 m0 * (scalarDenominator R d0 m0)⁻¹) *
        (1 + MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
          MvPowerSeries.X (Sum.inr (some (Sum.inr (0, 0))))) := by ring
    _ = _ := by rw [hi, mul_one]

/-- The scalar formal backend uses d=1,m=1; the original k0 and lambda0
remain in scalarRhs and are not replaced by those backend dimensions. -/
theorem existsUnique_positive_scalar_formal_solution (M R : ℝ) (d0 m0 : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃! u : Fin 1 → PowerSeries (MvPowerSeries (Fin 0 ⊕ Fin 1) ℂ),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeries.derivative (u i) =
        CKFormalNormalRecursion.formalRhs (fun _ : Fin 1 => scalarRhs M R d0 m0) u i) ∧
      (∀ i n, PowerSeries.coeff (n + 1) (u i) =
        algebraMap ℂ (MvPowerSeries (Fin 0 ⊕ Fin 1) ℂ)
          (((n + 1 : Nat) : ℂ)⁻¹) * PowerSeries.coeff n
            (CKFormalNormalRecursion.formalRhs (fun _ : Fin 1 => scalarRhs M R d0 m0) u i)) ∧
      (∀ i n b, NonnegativeCoefficient
        (MvPowerSeries.coeff b (PowerSeries.coeff n (u i)))) := by
  exact existsUnique_nonnegative_formal_normal_solution 0 1 1
    (fun _ : Fin 1 => scalarRhs M R d0 m0)
    (fun _ a => scalarRhs_coeff_nonnegative M R d0 m0 hM hR a)

private abbrev Coordinate := Fin 2 → ℂ

private def pairCLM : Coordinate →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))

private def pullback (v : (ℂ × ℂ) → ℂ) : Coordinate → ℂ :=
  fun x => v (x 0, x 1)

private def coordDeriv (f : Coordinate → ℂ) (i : Fin 2) : Coordinate → ℂ :=
  fun x => fderiv ℂ f x (Pi.single i 1)

private def actualDen (R : ℝ) (d0 m0 : Nat) (v : (ℂ × ℂ) → ℂ) : Coordinate → ℂ :=
  fun x => CKScalarMajorant.denominator R d0 m0 (x 0, x 1) (pullback v x)

private def actualNum (M : ℝ) (d0 m0 : Nat) (v : (ℂ × ℂ) → ℂ) : Coordinate → ℂ :=
  fun x => (M : ℂ) * (1 + CKScalarMajorant.derivativeWeight d0 m0 *
    coordDeriv (pullback v) 1 x)

private theorem pair_basis_zero : pairCLM (Pi.single (0 : Fin 2) (1 : ℂ)) = (1, 0) := by
  change ((Pi.single (0 : Fin 2) (1 : ℂ) : Coordinate) 0,
    (Pi.single (0 : Fin 2) (1 : ℂ) : Coordinate) 1) = (1, 0)
  simp

private theorem pair_basis_one : pairCLM (Pi.single (1 : Fin 2) (1 : ℂ)) = (0, 1) := by
  change ((Pi.single (1 : Fin 2) (1 : ℂ) : Coordinate) 0,
    (Pi.single (1 : Fin 2) (1 : ℂ) : Coordinate) 1) = (0, 1)
  simp

private theorem pullback_derivative (v : (ℂ × ℂ) → ℂ) (x : Coordinate)
    (hv : DifferentiableAt ℂ v (pairCLM x)) (i : Fin 2) :
    coordDeriv (pullback v) i x =
      fderiv ℂ v (pairCLM x) (pairCLM (Pi.single i 1)) := by
  have h := (hv.hasFDerivAt.comp x pairCLM.hasFDerivAt).fderiv
  change fderiv ℂ (v ∘ pairCLM) x (Pi.single i 1) = _
  rw [h]
  rfl

private theorem pullback_analytic (v : (ℂ × ℂ) → ℂ) (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (pullback v) 0 := by
  change AnalyticAt ℂ (fun x : Coordinate => v (pairCLM x)) 0
  simpa only [map_zero] using!
    hv.comp (f := fun x : Coordinate => pairCLM x) (pairCLM.analyticAt 0)

private theorem coordDeriv_analytic {f : Coordinate → ℂ} (hf : AnalyticAt ℂ f 0)
    (i : Fin 2) : AnalyticAt ℂ (coordDeriv f i) 0 := by
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp
    (f := fun x : Coordinate => fderiv ℂ f x) hf.fderiv

private theorem actualDen_analytic (R : ℝ) (d0 m0 : Nat) (v : (ℂ × ℂ) → ℂ)
    (hv : AnalyticAt ℂ (pullback v) 0) : AnalyticAt ℂ (actualDen R d0 m0 v) 0 := by
  change AnalyticAt ℂ
    (fun x : Coordinate => 1 - (x 0 + x 1 + CKScalarMajorant.stateWeight d0 m0 * pullback v x) /
      (R : ℂ)) 0
  have hlin : AnalyticAt ℂ
      (fun x : Coordinate => CKScalarMajorant.stateWeight d0 m0 * pullback v x) 0 :=
    analyticAt_const.mul hv
  exact analyticAt_const.sub
    ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt 0).add
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt 0)).add hlin).div_const

private theorem actualNum_analytic (M : ℝ) (d0 m0 : Nat) (v : (ℂ × ℂ) → ℂ)
    (hv : AnalyticAt ℂ (pullback v) 0) : AnalyticAt ℂ (actualNum M d0 m0 v) 0 := by
  exact analyticAt_const.mul
    (analyticAt_const.add (analyticAt_const.mul (coordDeriv_analytic hv 1)))

private theorem canonical_exists (f : Coordinate → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ C, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hC, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor 2 1 (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun p hp a => hC 0 p hp a⟩

private theorem canonical_germ {f g : Coordinate → ℂ} (hf : AnalyticAt ℂ f 0)
    (heq : f =ᶠ[𝓝 0] g) {C D : MvPowerSeries (Fin 2) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) : C = D := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [hC p hp a, hD p (hp.congr heq) a]

private def spatialLine : ℂ →L[ℂ] Coordinate :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then 0 else ContinuousLinearMap.id ℂ ℂ

private theorem spatialLine_one : spatialLine 1 = Pi.single (1 : Fin 2) (1 : ℂ) := by
  funext i
  fin_cases i <;> simp [spatialLine, ContinuousLinearMap.coe_pi']

private theorem initial_slice_coeff_zero (v : (ℂ × ℂ) → ℂ) (r : ℝ) (hr : 0 < r)
    (hinit : ∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0)
    (hv : AnalyticAt ℂ (pullback v) 0) {C : MvPowerSeries (Fin 2) ℂ}
    (hC : IsCanonicalTaylor (pullback v) C) :
    ∀ a : Fin 2 →₀ ℕ, a 0 = 0 → MvPowerSeries.coeff a C = 0 := by
  classical
  obtain ⟨p, hp⟩ := hv
  have hslice : pullback v ∘ spatialLine =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    simpa [pullback, spatialLine, ContinuousLinearMap.coe_pi'] using! hinit s hs
  have hpLine : HasFPowerSeriesAt (pullback v ∘ spatialLine)
      (p.compContinuousLinearMap spatialLine) (0 : ℂ) := by
    apply HasFPowerSeriesAt.compContinuousLinearMap (u := spatialLine)
    simpa only [map_zero] using! hp
  have hz := hpLine.congr hslice
  have hdiag (n : Nat) :
      p n (fun _ => Pi.single (1 : Fin 2) (1 : ℂ)) = 0 := by
    simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,
      Function.comp_def, spatialLine_one] using! hz.apply_eq_zero n (1 : ℂ)
  intro a ha0
  rw [hC p hp a]
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with hw
  · have hs0 : (∑ j : Fin (a.sum (fun _ k => k)),
        if w j = 0 then (1 : Nat) else 0) = 0 := by
      simpa only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, ha0] using
        congrArg (fun b : Fin 2 →₀ ℕ => b 0) hw
    have hw1 (j : Fin (a.sum (fun _ k => k))) : w j = 1 := by
      have hle : (if w j = 0 then (1 : Nat) else 0) ≤
          ∑ k : Fin (a.sum (fun _ k => k)), if w k = 0 then (1 : Nat) else 0 :=
        Finset.single_le_sum
          (f := fun k : Fin (a.sum (fun _ k => k)) => if w k = 0 then (1 : Nat) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hs0] at hle
      have hne : w j ≠ 0 := by
        intro hj
        rw [ite_eq_left hj] at hle
        exact (Nat.not_succ_le_zero 0) hle
      generalize he : w j = l
      fin_cases l
      · exact (hne he).elim
      · rfl
    have htuple : (fun j => (Pi.single (w j) (1 : ℂ) : Coordinate)) =
        (fun _ : Fin (a.sum (fun _ k => k)) =>
          (Pi.single (1 : Fin 2) (1 : ℂ) : Coordinate)) := by
      funext j
      rw [hw1 j]
    rw [htuple]
    exact hdiag _
  · rfl

private theorem multiplied_pde_germ (M R : ℝ) (d0 m0 : Nat)
    (v : (ℂ × ℂ) → ℂ) (r : ℝ) (hr : 0 < r)
    (hv : AnalyticOnNhd ℂ v (Metric.ball 0 r))
    (hpde : ∀ z ∈ Metric.ball (0 : ℂ × ℂ) r,
      CKScalarMajorant.denominator R d0 m0 z (v z) ≠ 0 ∧
      CKScalarMajorant.H M R m0 (v z,
        z.2 + CKScalarMajorant.derivativeWeight d0 m0 * v z) = z.1 ∧
      CKScalarMajorant.partialT v z = CKScalarMajorant.G M R d0 m0 z (v z) *
        (1 + CKScalarMajorant.derivativeWeight d0 m0 * CKScalarMajorant.partialS v z)) :
    actualDen R d0 m0 v * coordDeriv (pullback v) 0 =ᶠ[𝓝 0] actualNum M d0 m0 v := by
  have hn : Metric.ball (0 : ℂ × ℂ) r ∈ 𝓝 (pairCLM (0 : Coordinate)) := by
    simpa only [map_zero] using Metric.ball_mem_nhds (0 : ℂ × ℂ) hr
  have hdom := (pairCLM.continuous.tendsto (0 : Coordinate)).eventually hn
  filter_upwards [hdom] with x hx
  have hd := (hpde (pairCLM x) hx).1
  have he := (hpde (pairCLM x) hx).2.2
  have hvd := (hv (pairCLM x) hx).differentiableAt
  have ht := pullback_derivative v x hvd 0
  have hs := pullback_derivative v x hvd 1
  dsimp only [CKScalarMajorant.partialT, CKScalarMajorant.partialS] at he
  rw [← pair_basis_zero, ← pair_basis_one, ← ht, ← hs] at he
  change actualDen R d0 m0 v x * coordDeriv (pullback v) 0 x = actualNum M d0 m0 v x
  change actualDen R d0 m0 v x ≠ 0 at hd
  change coordDeriv (pullback v) 0 x =
    (M : ℂ) / actualDen R d0 m0 v x *
      (1 + CKScalarMajorant.derivativeWeight d0 m0 * coordDeriv (pullback v) 1 x) at he
  rw [he]
  unfold actualNum
  calc
    _ = (M : ℂ) *
        (actualDen R d0 m0 v x * (actualDen R d0 m0 v x)⁻¹) *
        (1 + CKScalarMajorant.derivativeWeight d0 m0 * coordDeriv (pullback v) 1 x) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hd, mul_one]

/-- Actual analytic nu, its actual initial slice, and canonical derivative and
product data are constructed from the existing analytic majorant theorem.
The last identity is the finite coefficient equation of its multiplied PDE.
It is not yet identified with the normal-time curried rational recurrence. -/
theorem exists_actual_canonical_multiplied_majorant (M R : ℝ) (d0 m0 : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ (v : (ℂ × ℂ) → ℂ) (r : ℝ), 0 < r ∧ v 0 = 0 ∧
      AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      ∃ C Ct Cs Cd Cn : MvPowerSeries (Fin 2) ℂ,
        IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
        IsCanonicalTaylor
          (fun x : Fin 2 → ℂ => fderiv ℂ (fun y : Fin 2 → ℂ => v (y 0, y 1)) x
            (Pi.single 0 1)) Ct ∧
        IsCanonicalTaylor
          (fun x : Fin 2 → ℂ => fderiv ℂ (fun y : Fin 2 → ℂ => v (y 0, y 1)) x
            (Pi.single 1 1)) Cs ∧
        IsCanonicalTaylor
          (fun x : Fin 2 → ℂ => CKScalarMajorant.denominator R d0 m0 (x 0, x 1) (v (x 0, x 1))) Cd ∧
        IsCanonicalTaylor
          (fun x : Fin 2 → ℂ => (M : ℂ) * (1 + CKScalarMajorant.derivativeWeight d0 m0 *
            fderiv ℂ (fun y : Fin 2 → ℂ => v (y 0, y 1)) x (Pi.single 1 1))) Cn ∧
        (∀ a : Fin 2 →₀ ℕ, a 0 = 0 → MvPowerSeries.coeff a C = 0) ∧
        (∀ a, MvPowerSeries.coeff a Ct = (a 0 + 1 : ℂ) *
          MvPowerSeries.coeff (a + Finsupp.single 0 1) C) ∧
        (∀ a, MvPowerSeries.coeff a Cs = (a 1 + 1 : ℂ) *
          MvPowerSeries.coeff (a + Finsupp.single 1 1) C) ∧
        (∀ a, MvPowerSeries.coeff a Cn =
          ∑ z ∈ Finset.antidiagonal a,
            MvPowerSeries.coeff z.1 Cd * MvPowerSeries.coeff z.2 Ct) := by
  obtain ⟨v, r, hr, hv0, hv, hinit, hpde⟩ :=
    CKScalarMajorant.exists_analytic_majorant M R d0 m0 hM hR
  have hvAt : AnalyticAt ℂ v 0 := hv 0 (Metric.mem_ball_self hr)
  have hf : AnalyticAt ℂ (pullback v) 0 := pullback_analytic v hvAt
  obtain ⟨C, _, _, H, hC, _, _, hH, hDer, _⟩ :=
    exists_canonical_calculus 2 (pullback v) (pullback v) hf hf
  have hrow := initial_slice_coeff_zero v r hr hinit hf hC
  have hdt := coordDeriv_analytic hf 0
  have hd := actualDen_analytic R d0 m0 v hf
  have hn := actualNum_analytic M d0 m0 v hf
  obtain ⟨Cd, hCd⟩ := canonical_exists _ hd
  obtain ⟨Cn, hCn⟩ := canonical_exists _ hn
  obtain ⟨P, hP⟩ := canonical_exists _ (hd.mul hdt)
  have hEq : P = Cn := canonical_germ (hd.mul hdt)
    (multiplied_pde_germ M R d0 m0 v r hr hv hpde) hP hCn
  have hConv (a : Fin 2 →₀ ℕ) : MvPowerSeries.coeff a Cn =
      ∑ z ∈ Finset.antidiagonal a,
        MvPowerSeries.coeff z.1 Cd * MvPowerSeries.coeff z.2 (H 0) := by
    rw [← hEq]
    exact canonical_function_product hd hdt hCd (hH 0) hP a
  exact ⟨v, r, hr, hv0, hv, hinit, C, H 0, H 1, Cd, Cn,
    hC, hH 0, hH 1, hCd, hCn, hrow, hDer 0, hDer 1, hConv⟩

end ProjectiveTwistorEinsteinGerms.CKScalarMajorantFormalBridge

set_option autoImplicit false

/-!
# Canonical multiplied-majorant coefficients and actual normal currying

No convergence, recurrence, positivity or substitution witness is an input.
Normal time is the CK normal variable, not Gaussian chart time or physical E0.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKScalarMajorantRecurrenceIdentification

open scoped BigOperators Topology
open Filter FiniteCoordinateTaylorCalculus

private abbrev Coord (N : Nat) := Fin N → ℂ
private abbrev Base := Fin 0 ⊕ Fin 1
private abbrev Slots := Option (Fin 1 ⊕ (Fin 1 × Fin 1))
private abbrev SpatialRing := MvPowerSeries Base ℂ

private theorem canonical_exists {N : Nat} (f : Coord N → ℂ)
    (hf : AnalyticAt ℂ f 0) : ∃ C, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hc, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1 (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun p hp a => hc 0 p hp a⟩

private theorem canonical_unique {N : Nat} {f : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor f D) : C = D := by
  obtain ⟨p, hp⟩ := hf
  ext a
  rw [hC p hp a, hD p hp a]

private theorem canonical_const_eq {N : Nat} (c : ℂ)
    {C : MvPowerSeries (Fin N) ℂ} (hC : IsCanonicalTaylor (fun _ => c) C) :
    C = MvPowerSeries.C c := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    rw [canonical_zero_coefficient (analyticAt_const (v := c)) hC]
    simp
  · rw [hC (constFormalMultilinearSeries ℂ (Coord N) c) hasFPowerSeriesAt_const a]
    have hd : a.sum (fun _ k => k) ≠ 0 := by
      change a.degree ≠ 0
      exact (Finsupp.degree_eq_zero_iff a).not.mpr ha
    simp only [constFormalMultilinearSeries_apply_of_nonzero hd,
      zero_apply, ite_self, Finset.sum_const_zero,
      MvPowerSeries.coeff_C, ite_eq_right ha]

private theorem canonical_const {N : Nat} (c : ℂ) :
    IsCanonicalTaylor (fun _ : Coord N => c) (MvPowerSeries.C c) := by
  obtain ⟨C, hC⟩ := canonical_exists (fun _ : Coord N => c) analyticAt_const
  rw [← canonical_const_eq c hC]
  exact hC

private theorem canonical_add {N : Nat} {f g : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) :
    IsCanonicalTaylor (f + g) (C + D) := by
  classical
  obtain ⟨E, hE⟩ := canonical_exists (f + g) (hf.add hg)
  have he : E = C + D := by
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    ext a
    rw [hE (p + q) (hp.add hq) a, map_add, hC p hp a, hD q hq a,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp only [FormalMultilinearSeries.add_apply, _root_.add_apply, add_zero]
  rw [← he]
  exact hE

private theorem canonical_mul {N : Nat} {f g : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) :
    IsCanonicalTaylor (f * g) (C * D) := by
  obtain ⟨E, hE⟩ := canonical_exists (f * g) (hf.mul hg)
  have he : E = C * D := by
    ext a
    rw [canonical_function_product hf hg hC hD hE a, MvPowerSeries.coeff_mul]
  rw [← he]
  exact hE

private theorem canonical_sub {N : Nat} {f g : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) :
    IsCanonicalTaylor (f - g) (C - D) := by
  have hn := canonical_mul (analyticAt_const (v := (-1 : ℂ))) hg
    (canonical_const (-1)) hD
  have hh := canonical_add hf ((analyticAt_const (v := (-1 : ℂ))).mul hg) hC hn
  have hfun : f + (fun _ : Coord N => (-1 : ℂ)) * g = f - g := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, neg_one_mul, sub_eq_add_neg]
  have hseries : C + MvPowerSeries.C (-1 : ℂ) * D = C - D := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  rw [hfun, hseries] at hh
  exact hh

private theorem direction_analytic {N : Nat} {f : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) (i : Fin N) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x (Pi.single i 1)) 0 := by
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp
    (f := fun x : Coord N => fderiv ℂ f x) hf.fderiv

private theorem canonical_pderiv {N : Nat} {f : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (i : Fin N) :
    IsCanonicalTaylor (fun x => fderiv ℂ f x (Pi.single i 1))
      (MvPowerSeries.pderiv i C) := by
  obtain ⟨D, hD⟩ := canonical_exists _ (direction_analytic hf i)
  have he : D = MvPowerSeries.pderiv i C := by
    ext a
    rw [canonical_coordinate_derivative hf i hC hD a, MvPowerSeries.coeff_pderiv]
    exact mul_comm _ _
  rw [← he]
  exact hD

private theorem canonical_coordinate {N : Nat} (j : Fin N) :
    IsCanonicalTaylor (fun x : Coord N => x j) (MvPowerSeries.X j) := by
  classical
  let L : Coord N →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
  obtain ⟨C, hC⟩ := canonical_exists (fun x : Coord N => x j) (L.analyticAt 0)
  have he : C = MvPowerSeries.X j := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      have hd := canonical_pderiv (L.analyticAt 0) hC i
      have hfun : (fun x : Coord N => fderiv ℂ L x
          (Pi.single i (1 : ℂ) : Coord N)) =
          (fun _ : Coord N => (Pi.single i (1 : ℂ) : Coord N) j) := by
        funext x
        change fderiv ℂ L x (Pi.single i (1 : ℂ) : Coord N) =
          L (Pi.single i (1 : ℂ) : Coord N)
        rw [L.fderiv]
      rw [hfun] at hd
      rw [canonical_const_eq _ hd, MvPowerSeries.pderiv_X]
      by_cases hij : i = j
      · subst j
        simp
      · simp [Ne.symm hij]
    · have hc : MvPowerSeries.coeff 0 C = 0 := by
        have hval := canonical_zero_coefficient (L.analyticAt 0) hC
        simpa only [map_zero] using hval
      simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.constantCoeff_X] using hc
  rw [← he]
  exact hC

/-- The canonical denominator and numerator are the literal affine series,
with the original system weights. The actual derivative germ is used. -/
theorem canonical_denominator_numerator {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (M R : ℝ) (d0 m0 : Nat)
    {C Cd Cn : MvPowerSeries (Fin 2) ℂ}
    (hC : IsCanonicalTaylor f C)
    (hCd : IsCanonicalTaylor
      (fun x => CKScalarMajorant.denominator R d0 m0 (x 0, x 1) (f x)) Cd)
    (hCn : IsCanonicalTaylor
      (fun x => (M : ℂ) * (1 + CKScalarMajorant.derivativeWeight d0 m0 *
        fderiv ℂ f x (Pi.single 1 1))) Cn) :
    Cd = 1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) * C) ∧
    Cn = MvPowerSeries.C (M : ℂ) *
      (1 + MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
        MvPowerSeries.pderiv 1 C) := by
  let L0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 0
  let L1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 1
  have ha := canonical_add (L0.analyticAt 0) (L1.analyticAt 0)
    (canonical_coordinate 0) (canonical_coordinate 1)
  have hb := canonical_mul (analyticAt_const (v := CKScalarMajorant.stateWeight d0 m0))
    hf (canonical_const _) hC
  have hc := canonical_add ((L0.analyticAt 0).add (L1.analyticAt 0))
    ((analyticAt_const (v := CKScalarMajorant.stateWeight d0 m0)).mul hf) ha hb
  have hd := canonical_mul (analyticAt_const (v := (R : ℂ)⁻¹))
    (((L0.analyticAt 0).add (L1.analyticAt 0)).add
      ((analyticAt_const (v := CKScalarMajorant.stateWeight d0 m0)).mul hf))
    (canonical_const _) hc
  have he := canonical_sub (analyticAt_const (v := (1 : ℂ)))
    ((analyticAt_const (v := (R : ℂ)⁻¹)).mul
      (((L0.analyticAt 0).add (L1.analyticAt 0)).add
        ((analyticAt_const (v := CKScalarMajorant.stateWeight d0 m0)).mul hf)))
    (canonical_const 1) hd
  have hdFun : (fun x : Fin 2 → ℂ => CKScalarMajorant.denominator R d0 m0
      (x 0, x 1) (f x)) =
      (fun x => 1 - (R : ℂ)⁻¹ * (x 0 + x 1 + CKScalarMajorant.stateWeight d0 m0 * f x)) := by
    funext x
    dsimp only [CKScalarMajorant.denominator]
    rw [div_eq_mul_inv, mul_comm]
  have hdAna : AnalyticAt ℂ
      (fun x : Fin 2 → ℂ => CKScalarMajorant.denominator R d0 m0 (x 0, x 1) (f x)) 0 := by
    rw [hdFun]
    exact analyticAt_const.sub ((analyticAt_const (v := (R : ℂ)⁻¹)).mul
      (((L0.analyticAt 0).add (L1.analyticAt 0)).add
        ((analyticAt_const (v := CKScalarMajorant.stateWeight d0 m0)).mul hf)))
  have hdCanon : IsCanonicalTaylor
      (fun x : Fin 2 → ℂ => CKScalarMajorant.denominator R d0 m0 (x 0, x 1) (f x))
      (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
          MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) * C)) := by
    rw [hdFun]
    simpa only [map_one, Pi.sub_apply, Pi.mul_apply, Pi.add_apply] using! he
  have hs := canonical_pderiv hf hC (1 : Fin 2)
  have hn1 := canonical_mul (analyticAt_const (v := CKScalarMajorant.derivativeWeight d0 m0))
    (direction_analytic hf 1) (canonical_const _) hs
  have hn2 := canonical_add (analyticAt_const (v := (1 : ℂ)))
    ((analyticAt_const (v := CKScalarMajorant.derivativeWeight d0 m0)).mul
      (direction_analytic hf 1)) (canonical_const 1) hn1
  have hn3 := canonical_mul (analyticAt_const (v := (M : ℂ)))
    (analyticAt_const.add ((analyticAt_const (v := CKScalarMajorant.derivativeWeight d0 m0)).mul
      (direction_analytic hf 1))) (canonical_const (M : ℂ)) hn2
  constructor
  · exact canonical_unique hdAna hCd hdCanon
  · apply canonical_unique
      ((analyticAt_const (v := (M : ℂ))).mul
        (analyticAt_const.add ((analyticAt_const (v := CKScalarMajorant.derivativeWeight d0 m0)).mul
          (direction_analytic hf 1)))) hCn
    simpa only [map_one, Pi.mul_apply, Pi.add_apply] using! hn3

private def baseEquiv : Fin 1 ≃ (Fin 0 ⊕ Fin 1) where
  toFun := Sum.inr
  invFun := Sum.elim Fin.elim0 id
  left_inv _ := rfl
  right_inv b := by cases b with
    | inl b => exact Fin.elim0 b
    | inr b => rfl

/-- Actual coefficient currying: normal coordinate 0 is time and coordinate 1
is the unique spatial coordinate. All spatial coefficients are retained. -/
@[no_expose] def normalCurry : MvPowerSeries (Fin 2) ℂ →+*
    PowerSeries (MvPowerSeries (Fin 0 ⊕ Fin 1) ℂ) :=
  (PowerSeries.map (MvPowerSeries.renameEquiv ℂ baseEquiv).toRingHom).comp
    (MvPowerSeries.finSuccEquiv ℂ 1).toRingHom

private def spatialIndex (b : Base →₀ ℕ) : Fin 1 →₀ ℕ :=
  Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn

private theorem spatialIndex_apply (b : Base →₀ ℕ) (j : Fin 1) :
    spatialIndex b j = b (Sum.inr j) := by
  simp [spatialIndex]

private theorem spatialIndex_emb (b : Base →₀ ℕ) :
    Finsupp.embDomain baseEquiv.toEmbedding (spatialIndex b) = b := by
  have he : baseEquiv.toEmbedding =
      (Function.Embedding.inr : Fin 1 ↪ Base) := rfl
  rw [he, Finsupp.embDomain_inr]
  apply Finsupp.ext
  intro i
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i => exact spatialIndex_apply b i

/-- The concrete coefficient formula of the actual ring homomorphism. -/
theorem coeff_normalCurry (C : MvPowerSeries (Fin 2) ℂ) (n : Nat)
    (b : (Fin 0 ⊕ Fin 1) →₀ ℕ) :
    MvPowerSeries.coeff b (PowerSeries.coeff n (normalCurry C)) =
      MvPowerSeries.coeff (Finsupp.cons n
        (Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn)) C := by
  change MvPowerSeries.coeff b
    ((MvPowerSeries.renameEquiv ℂ baseEquiv)
      (PowerSeries.coeff n (MvPowerSeries.finSuccEquiv ℂ 1 C))) = _
  have hh := MvPowerSeries.coeff_embDomain_rename baseEquiv.toEmbedding
    (PowerSeries.coeff n (MvPowerSeries.finSuccEquiv ℂ 1 C)) (spatialIndex b)
  rw [spatialIndex_emb b] at hh
  exact hh.trans (MvPowerSeries.coeff_coeff_finSuccEquiv C)

private theorem cons_normal (n : Nat) (b : Fin 1 →₀ ℕ) :
    Finsupp.cons (n + 1) b = Finsupp.cons n b + Finsupp.single (0 : Fin 2) 1 := by
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Finsupp.add_apply, Finsupp.cons_zero, Finsupp.single_eq_same]
  · change b j = b j + (Finsupp.single (0 : Fin 2) (1 : Nat)) j.succ
    rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]

private theorem cons_spatial (n : Nat) (b : Fin 1 →₀ ℕ) :
    Finsupp.cons n (b + Finsupp.single 0 1) =
      Finsupp.cons n b + Finsupp.single (1 : Fin 2) 1 := by
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change n = n + (Finsupp.single (1 : Fin 2) (1 : Nat)) 0
    rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change ((b + Finsupp.single (0 : Fin 1) (1 : Nat) : Fin 1 →₀ Nat) 0) =
      b 0 + (Finsupp.single (Fin.succ (0 : Fin 1)) (1 : Nat)) (Fin.succ (0 : Fin 1))
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]

private theorem spatialIndex_add (b c : Base →₀ ℕ) :
    spatialIndex (b + c) = spatialIndex b + spatialIndex c := by
  apply Finsupp.ext
  intro i
  rfl

private theorem spatialIndex_single :
    spatialIndex (Finsupp.single (Sum.inr (0 : Fin 1)) 1) = Finsupp.single 0 1 := by
  exact Finsupp.comapDomain_single Sum.inr (0 : Fin 1) (1 : Nat)
    Sum.inr_injective.injOn

private theorem normalCurry_C (c : ℂ) :
    normalCurry (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c) := by
  change PowerSeries.map _ (MvPowerSeries.finSuccEquiv ℂ 1 (MvPowerSeries.C c)) = _
  rw [MvPowerSeries.finSuccEquiv_C, PowerSeries.map_C]
  apply congrArg (fun z : SpatialRing => PowerSeries.C z)
  change MvPowerSeries.rename (baseEquiv : Fin 1 → Base)
    (MvPowerSeries.C c) = (MvPowerSeries.C c : SpatialRing)
  exact MvPowerSeries.rename_C (baseEquiv : Fin 1 → Base) c

private theorem normalCurry_X_normal : normalCurry (MvPowerSeries.X 0) = PowerSeries.X := by
  change PowerSeries.map _ (MvPowerSeries.finSuccEquiv ℂ 1 (MvPowerSeries.X 0)) = _
  rw [MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

private theorem normalCurry_X_spatial : normalCurry (MvPowerSeries.X 1) =
    PowerSeries.C (MvPowerSeries.X (Sum.inr 0)) := by
  change PowerSeries.map _ (MvPowerSeries.finSuccEquiv ℂ 1 (MvPowerSeries.X (Fin.succ 0))) = _
  rw [MvPowerSeries.finSuccEquiv_X_succ, PowerSeries.map_C]
  apply congrArg (fun z : SpatialRing => PowerSeries.C z)
  change MvPowerSeries.rename (baseEquiv : Fin 1 → Base)
    (MvPowerSeries.X (0 : Fin 1)) = MvPowerSeries.X (baseEquiv (0 : Fin 1))
  exact MvPowerSeries.rename_X (baseEquiv : Fin 1 → Base) (0 : Fin 1)


/-- Actual normal/spatial coefficient derivatives commute with currying. -/
theorem normalCurry_derivatives (C : MvPowerSeries (Fin 2) ℂ) :
    normalCurry (MvPowerSeries.pderiv 0 C) = PowerSeries.derivative (normalCurry C) ∧
    normalCurry (MvPowerSeries.pderiv 1 C) =
      CKFormalNormalRecursion.spatialDerivative 0 (normalCurry C) := by
  constructor
  · ext n b
    rw [coeff_normalCurry, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative]
    have hn : (n + 1 : SpatialRing) = MvPowerSeries.C (n + 1 : ℂ) := by simp
    rw [hn, MvPowerSeries.coeff_mul_C, coeff_normalCurry, cons_normal]
    simp only [Finsupp.cons_zero]
  · ext n b
    rw [coeff_normalCurry, MvPowerSeries.coeff_pderiv]
    simp only [CKFormalNormalRecursion.spatialDerivative, PowerSeries.coeff_mk,
      MvPowerSeries.coeff_pderiv, coeff_normalCurry]
    change MvPowerSeries.coeff
        (Finsupp.cons n (spatialIndex b) + Finsupp.single (1 : Fin 2) 1) C *
      (((Finsupp.cons n (spatialIndex b)) (Fin.succ (0 : Fin 1)) : ℂ) + 1) =
      MvPowerSeries.coeff
        (Finsupp.cons n (spatialIndex (b + Finsupp.single (Sum.inr (0 : Fin 1)) 1))) C *
      ((b (Sum.inr (0 : Fin 1)) : ℂ) + 1)
    rw [spatialIndex_add, spatialIndex_single, cons_spatial,
      Finsupp.cons_succ, spatialIndex_apply]

private theorem normalCurry_initial {C : MvPowerSeries (Fin 2) ℂ}
    (hC : ∀ a : Fin 2 →₀ ℕ, a 0 = 0 → MvPowerSeries.coeff a C = 0) :
    PowerSeries.constantCoeff (normalCurry C) = 0 := by
  ext b
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_normalCurry]
  exact hC _ (by simp only [Finsupp.cons_zero])

/-- The canonical multiplied PDE is transported through an actual ring hom.
The denominator/numerator on the right are explicit, with no inverse witness. -/
theorem normalCurry_cleared_equation (M R : ℝ) (d0 m0 : Nat)
    {C : MvPowerSeries (Fin 2) ℂ}
    (he : (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) * C)) *
        MvPowerSeries.pderiv 0 C =
      MvPowerSeries.C (M : ℂ) * (1 +
        MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
          MvPowerSeries.pderiv 1 C)) :
    (1 - PowerSeries.C (MvPowerSeries.C ((R : ℂ)⁻¹)) *
      (PowerSeries.X + PowerSeries.C (MvPowerSeries.X (Sum.inr 0)) +
        PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0)) *
          normalCurry C)) * PowerSeries.derivative (normalCurry C) =
      PowerSeries.C (MvPowerSeries.C (M : ℂ)) *
        (1 + PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0)) *
          CKFormalNormalRecursion.spatialDerivative 0 (normalCurry C)) := by
  have hh := congrArg normalCurry he
  simpa only [map_mul, map_sub, map_one, map_add, normalCurry_C,
    normalCurry_X_normal, normalCurry_X_spatial,
    (normalCurry_derivatives C).1, (normalCurry_derivatives C).2] using hh

/-! Disjoint-sum currying is a coefficient-ring operation, not a substitution
of nonnilpotent spatial constants into an outer formal series. -/

private def splitLeft {B S : Type*} (a : B ⊕ S →₀ ℕ) : B →₀ ℕ :=
  Finsupp.comapDomain Sum.inl a Sum.inl_injective.injOn

private def splitRight {B S : Type*} (a : B ⊕ S →₀ ℕ) : S →₀ ℕ :=
  Finsupp.comapDomain Sum.inr a Sum.inr_injective.injOn

private theorem split_reconstruct {B S : Type*} (a : B ⊕ S →₀ ℕ) :
    Finsupp.sumElim (splitLeft a) (splitRight a) = a :=
  Finsupp.comapDomain_sumElim_comapDomain a

private theorem sumElim_eq_iff {B S : Type*} (b c : B →₀ ℕ) (a d : S →₀ ℕ) :
    Finsupp.sumElim b a = Finsupp.sumElim c d ↔ b = c ∧ a = d := by
  constructor
  · intro h
    constructor
    · simpa only [splitLeft, Finsupp.comapDomain_inl_sumElim] using congrArg splitLeft h
    · simpa only [splitRight, Finsupp.comapDomain_inr_sumElim] using congrArg splitRight h
  · rintro ⟨rfl, rfl⟩
    rfl

private def sumCurryFun {B S : Type*} (F : MvPowerSeries (B ⊕ S) ℂ) :
    MvPowerSeries S (MvPowerSeries B ℂ) :=
  fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) F

private theorem coeff_sumCurryFun {B S : Type*} (F : MvPowerSeries (B ⊕ S) ℂ)
    (a : S →₀ ℕ) (b : B →₀ ℕ) :
    MvPowerSeries.coeff b (MvPowerSeries.coeff a (sumCurryFun F)) =
      MvPowerSeries.coeff (Finsupp.sumElim b a) F := rfl

private theorem sumCurryFun_monomial {B S : Type*} (b : B →₀ ℕ) (a : S →₀ ℕ)
    (c : ℂ) :
    sumCurryFun (MvPowerSeries.monomial (Finsupp.sumElim b a) c) =
      MvPowerSeries.monomial a (MvPowerSeries.monomial b c) := by
  classical
  ext u v
  simp only [coeff_sumCurryFun, MvPowerSeries.coeff_monomial,
    apply_ite (MvPowerSeries.coeff v), map_zero, sumElim_eq_iff]
  split_ifs <;> simp_all

private theorem sumCurryFun_mul {B S : Type*} (F G : MvPowerSeries (B ⊕ S) ℂ) :
    sumCurryFun (F * G) = sumCurryFun F * sumCurryFun G := by
  classical
  ext a b
  simp only [coeff_sumCurryFun, MvPowerSeries.coeff_mul, map_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun y _ =>
    ⟨(splitRight y.1, splitRight y.2), (splitLeft y.1, splitLeft y.2)⟩) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_antidiagonal] at hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
    constructor
    · ext i
      have h := congrArg (fun z : B ⊕ S →₀ ℕ => z (Sum.inr i)) hy
      simpa [splitRight] using h
    · ext i
      have h := congrArg (fun z : B ⊕ S →₀ ℕ => z (Sum.inl i)) hy
      simpa [splitLeft] using h
  · intro y hy z hz h
    ext i
    all_goals cases i <;> simp_all [splitLeft, splitRight, Finsupp.ext_iff]
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    refine ⟨(Finsupp.sumElim b1 a1, Finsupp.sumElim b2 a2), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal, ← Finsupp.sumElim_add, h.1, h.2]
    · simp [splitLeft, splitRight]
  · intro y _
    simp only [split_reconstruct]

/-- Literal curried coefficients form a ring homomorphism. Multiplicativity
is proved by the finite antidiagonal bijection, not asserted as a field. -/
@[no_expose] def sumCurryHom (B S : Type*) :
    MvPowerSeries (B ⊕ S) ℂ →+* MvPowerSeries S (MvPowerSeries B ℂ) where
  toFun := sumCurryFun
  map_one' := by
    simpa only [Finsupp.sumElim_zero_zero, MvPowerSeries.monomial_zero_eq_C_apply,
      map_one] using sumCurryFun_monomial (0 : B →₀ ℕ) (0 : S →₀ ℕ) 1
  map_mul' := sumCurryFun_mul
  map_zero' := by
    ext a b
    change MvPowerSeries.coeff (Finsupp.sumElim b a) (0 : MvPowerSeries (B ⊕ S) ℂ) = 0
    exact map_zero _
  map_add' F G := by
    ext a b
    change MvPowerSeries.coeff (Finsupp.sumElim b a) (F + G) =
      MvPowerSeries.coeff (Finsupp.sumElim b a) F +
        MvPowerSeries.coeff (Finsupp.sumElim b a) G
    exact map_add (MvPowerSeries.coeff (Finsupp.sumElim b a)) F G

private theorem coeff_sumCurryHom_impl {B S : Type*} (F : MvPowerSeries (B ⊕ S) ℂ)
    (a : S →₀ ℕ) (b : B →₀ ℕ) :
    MvPowerSeries.coeff b (MvPowerSeries.coeff a (sumCurryHom B S F)) =
      MvPowerSeries.coeff (Finsupp.sumElim b a) F := rfl

/-- The public ring hom has exactly the backend's literal coefficient curry. -/
theorem coeff_sumCurryHom {B S : Type*} (F : MvPowerSeries (B ⊕ S) ℂ)
    (a : S →₀ ℕ) (b : B →₀ ℕ) :
    MvPowerSeries.coeff b (MvPowerSeries.coeff a (sumCurryHom B S F)) =
      MvPowerSeries.coeff (Finsupp.sumElim b a) F :=
  coeff_sumCurryHom_impl F a b

private theorem sumCurryHom_C {B S : Type*} (c : ℂ) :
    sumCurryHom B S (MvPowerSeries.C c) =
      MvPowerSeries.C (MvPowerSeries.C c) := by
  change sumCurryFun (MvPowerSeries.C c) = _
  simpa only [Finsupp.sumElim_zero_zero, MvPowerSeries.monomial_zero_eq_C_apply] using
    sumCurryFun_monomial (0 : B →₀ ℕ) (0 : S →₀ ℕ) c

private theorem sumCurryHom_X_left {B S : Type*} (b : B) :
    sumCurryHom B S (MvPowerSeries.X (Sum.inl b)) =
      MvPowerSeries.C (MvPowerSeries.X b) := by
  change sumCurryFun (MvPowerSeries.X (Sum.inl b)) = _
  simpa only [Finsupp.sumElim_single_zero, MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.X] using sumCurryFun_monomial (Finsupp.single b 1) (0 : S →₀ ℕ) 1

private theorem sumCurryHom_X_right {B S : Type*} (s : S) :
    sumCurryHom B S (MvPowerSeries.X (Sum.inr s)) = MvPowerSeries.X s := by
  change sumCurryFun (MvPowerSeries.X (Sum.inr s)) = _
  simpa only [Finsupp.sumElim_zero_single, MvPowerSeries.monomial_zero_eq_C_apply, map_one,
    MvPowerSeries.X] using sumCurryFun_monomial (0 : B →₀ ℕ) (Finsupp.single s 1) 1

private theorem jet_hasSubst {U : PowerSeries SpatialRing}
    (hU : PowerSeries.constantCoeff U = 0) :
    MvPowerSeries.HasSubst (CKFormalNormalRecursion.jetInput (fun _ : Fin 1 => U)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff
    (CKFormalNormalRecursion.jetInput (fun _ : Fin 1 => U) s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact hU
    | inr ij =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [CKFormalNormalRecursion.jetInput, CKFormalNormalRecursion.spatialDerivative,
        PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, map_zero]

private def timeDenominator (R : ℝ) (d0 m0 : Nat) (U : PowerSeries SpatialRing) :
    PowerSeries SpatialRing :=
  1 - PowerSeries.C (MvPowerSeries.C ((R : ℂ)⁻¹)) *
    (PowerSeries.X + PowerSeries.C (MvPowerSeries.X (Sum.inr 0)) +
      PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0)) * U)

private def timeNumerator (M : ℝ) (d0 m0 : Nat) (U : PowerSeries SpatialRing) :
    PowerSeries SpatialRing :=
  PowerSeries.C (MvPowerSeries.C (M : ℂ)) *
    (1 + PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0)) *
      CKFormalNormalRecursion.spatialDerivative 0 U)

private theorem substituted_denominator (R : ℝ) (d0 m0 : Nat)
    (U : PowerSeries SpatialRing) (hU : PowerSeries.constantCoeff U = 0) :
    MvPowerSeries.subst (R := SpatialRing)
      (CKFormalNormalRecursion.jetInput (fun _ : Fin 1 => U))
      (sumCurryHom Base Slots
        (CKScalarMajorantFormalBridge.scalarDenominator R d0 m0)) =
      timeDenominator R d0 m0 U := by
  let J := MvPowerSeries.substAlgHom (R := SpatialRing) (jet_hasSubst hU)
  rw [← MvPowerSeries.substAlgHom_apply (jet_hasSubst hU)]
  change J _ = _
  have hd : sumCurryHom Base Slots
      (CKScalarMajorantFormalBridge.scalarDenominator R d0 m0) =
      1 - MvPowerSeries.C (MvPowerSeries.C ((R : ℂ)⁻¹)) *
        (MvPowerSeries.X none + MvPowerSeries.C (MvPowerSeries.X (Sum.inr 0)) +
          MvPowerSeries.C (MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0)) *
            MvPowerSeries.X (some (Sum.inl 0))) := by
    simp only [CKScalarMajorantFormalBridge.scalarDenominator, map_sub, map_one,
      map_mul, map_add, sumCurryHom_C, sumCurryHom_X_left, sumCurryHom_X_right]
  rw [hd]
  simp only [map_sub, map_one, map_mul, map_add]
  simp only [J, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C,
    MvPowerSeries.subst_X (jet_hasSubst hU),
    CKFormalNormalRecursion.jetInput, timeDenominator, PowerSeries.C_apply]

/-- The existing literal formalRhs satisfies exactly the same cleared
polynomial equation. Only its actual substitution and the proved full-variable
inverse identity are used; native inverse substitution need not be unfolded. -/
theorem formalRhs_cleared_equation (M R : ℝ) (d0 m0 : Nat)
    (U : PowerSeries (MvPowerSeries (Fin 0 ⊕ Fin 1) ℂ))
    (hU : PowerSeries.constantCoeff U = 0) :
    (1 - PowerSeries.C (MvPowerSeries.C ((R : ℂ)⁻¹)) *
      (PowerSeries.X + PowerSeries.C (MvPowerSeries.X (Sum.inr 0)) +
        PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0)) * U)) *
      CKFormalNormalRecursion.formalRhs
        (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
        (fun _ : Fin 1 => U) 0 =
      PowerSeries.C (MvPowerSeries.C (M : ℂ)) *
        (1 + PowerSeries.C (MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0)) *
          CKFormalNormalRecursion.spatialDerivative 0 U) := by
  let H := sumCurryHom Base Slots
  let J := MvPowerSeries.substAlgHom (R := SpatialRing) (jet_hasSubst hU)
  have he := congrArg (fun F => J (H F))
    (CKScalarMajorantFormalBridge.scalarRhs_denominator_identity M R d0 m0)
  have hD : J (H (CKScalarMajorantFormalBridge.scalarDenominator R d0 m0)) =
      timeDenominator R d0 m0 U := by
    simpa only [J, H, MvPowerSeries.substAlgHom_apply] using
      substituted_denominator R d0 m0 U hU
  have hF : J (H (CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)) =
      CKFormalNormalRecursion.formalRhs
        (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
        (fun _ : Fin 1 => U) 0 := by
    dsimp only [J]
    rw [MvPowerSeries.substAlgHom_apply]
    unfold CKFormalNormalRecursion.formalRhs
    apply congrArg (MvPowerSeries.subst (R := SpatialRing)
      (CKFormalNormalRecursion.jetInput (fun _ : Fin 1 => U)))
    apply MvPowerSeries.ext
    intro a
    apply MvPowerSeries.ext
    intro b
    exact coeff_sumCurryHom (CKScalarMajorantFormalBridge.scalarRhs M R d0 m0) a b
  have hN : J (H (MvPowerSeries.C (M : ℂ) *
      (1 + MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
        MvPowerSeries.X (Sum.inr (some (Sum.inr (0, 0))))))) =
      timeNumerator M d0 m0 U := by
    dsimp only [H]
    simp only [map_mul, map_add, map_one, sumCurryHom_C, sumCurryHom_X_right]
    simp only [J, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X (jet_hasSubst hU),
      CKFormalNormalRecursion.jetInput, timeNumerator, PowerSeries.C_apply]
  rw [map_mul, map_mul, hD, hF, hN] at he
  exact he

private theorem timeDenominator_ne_zero (R : ℝ) (d0 m0 : Nat)
    (U : PowerSeries SpatialRing) (hU : PowerSeries.constantCoeff U = 0) :
    timeDenominator R d0 m0 U ≠ 0 := by
  intro h
  have hh := congrArg
    (fun W : PowerSeries SpatialRing =>
      MvPowerSeries.constantCoeff (PowerSeries.constantCoeff W)) h
  have hleft : MvPowerSeries.constantCoeff
      (PowerSeries.constantCoeff (timeDenominator R d0 m0 U)) = 1 := by
    simp only [timeDenominator, map_sub, map_one, map_mul, map_add,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hU, mul_zero,
      add_zero, zero_add, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X,
      mul_zero, sub_zero]
  rw [hleft, map_zero, map_zero] at hh
  exact one_ne_zero hh

/-- An actual curried canonical series satisfying the multiplied PDE satisfies
the literal rational backend equation. The common denominator is cancelled
in the ordinary power-series domain, with its nonzero coefficient proved. -/
theorem normalCurry_solves_formalRhs (M R : ℝ) (d0 m0 : Nat)
    (C : MvPowerSeries (Fin 2) ℂ)
    (hinit : ∀ a : Fin 2 →₀ ℕ, a 0 = 0 → MvPowerSeries.coeff a C = 0)
    (he : (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (CKScalarMajorant.stateWeight d0 m0) * C)) *
        MvPowerSeries.pderiv 0 C =
      MvPowerSeries.C (M : ℂ) * (1 +
        MvPowerSeries.C (CKScalarMajorant.derivativeWeight d0 m0) *
          MvPowerSeries.pderiv 1 C)) :
    PowerSeries.constantCoeff (normalCurry C) = 0 ∧
    PowerSeries.derivative (normalCurry C) =
      CKFormalNormalRecursion.formalRhs
        (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
        (fun _ : Fin 1 => normalCurry C) 0 := by
  have h0 := normalCurry_initial hinit
  refine ⟨h0, ?_⟩
  have h1 := normalCurry_cleared_equation M R d0 m0 he
  have h2 := formalRhs_cleared_equation M R d0 m0 (normalCurry C) h0
  exact mul_left_cancel₀ (timeDenominator_ne_zero R d0 m0 (normalCurry C) h0)
    (h1.trans h2.symm)

private theorem recurrence_of_equation (M R : ℝ) (d0 m0 : Nat)
    (U : PowerSeries SpatialRing)
    (he : PowerSeries.derivative U = CKFormalNormalRecursion.formalRhs
      (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
      (fun _ : Fin 1 => U) 0) (n : Nat) :
    PowerSeries.coeff (n + 1) U =
      algebraMap ℂ SpatialRing (((n + 1 : Nat) : ℂ)⁻¹) *
        PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
          (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
          (fun _ : Fin 1 => U) 0) := by
  have hn : ((n + 1 : Nat) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hi : algebraMap ℂ SpatialRing (((n + 1 : Nat) : ℂ)⁻¹) *
      ((n : SpatialRing) + 1) = 1 := by
    have hcast : (n : SpatialRing) + 1 =
        algebraMap ℂ SpatialRing ((n + 1 : Nat) : ℂ) := by simp
    rw [hcast, ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hc := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_derivative] at hc
  calc
    _ = PowerSeries.coeff (n + 1) U *
        (algebraMap ℂ SpatialRing (((n + 1 : Nat) : ℂ)⁻¹) * ((n : SpatialRing) + 1)) := by
      rw [hi, mul_one]
    _ = algebraMap ℂ SpatialRing (((n + 1 : Nat) : ℂ)⁻¹) *
        (PowerSeries.coeff (n + 1) U * ((n : SpatialRing) + 1)) := by ring
    _ = _ := by rw [hc]

/-- The existing actual analytic nu has canonical coefficients whose actual
normal curry satisfies the literal rational recurrence. Nonnegativity follows
from that same recurrence, not from an assumed coefficient witness. This
closes only the scalar comparison solution, not general CK domination. -/
theorem exists_actual_canonical_scalar_recurrence (M R : ℝ) (d0 m0 : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ (v : (ℂ × ℂ) → ℂ) (r : ℝ) (C : MvPowerSeries (Fin 2) ℂ),
      0 < r ∧ v 0 = 0 ∧ AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
      PowerSeries.constantCoeff (normalCurry C) = 0 ∧
      PowerSeries.derivative (normalCurry C) =
        CKFormalNormalRecursion.formalRhs
          (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
          (fun _ : Fin 1 => normalCurry C) 0 ∧
      (∀ n, PowerSeries.coeff (n + 1) (normalCurry C) =
        algebraMap ℂ (MvPowerSeries (Fin 0 ⊕ Fin 1) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
          PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
            (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
            (fun _ : Fin 1 => normalCurry C) 0)) ∧
      (∀ n b, CKFormalPositiveCoefficients.NonnegativeCoefficient
        (MvPowerSeries.coeff b (PowerSeries.coeff n (normalCurry C)))) := by
  obtain ⟨v, r, hr, hv0, hv, hslice, C, Ct, Cs, Cd, Cn,
    hC, _hCt, _hCs, hCd, hCn, hrow, ht, _hs, hconv⟩ :=
    CKScalarMajorantFormalBridge.exists_actual_canonical_multiplied_majorant
      M R d0 m0 hM hR
  let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
  have hvAt : AnalyticAt ℂ v 0 := hv 0 (Metric.mem_ball_self hr)
  have hf : AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (x 0, x 1)) 0 := by
    change AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (L x)) 0
    simpa only [map_zero] using!
      hvAt.comp (f := fun x : Fin 2 → ℂ => L x) (L.analyticAt 0)
  obtain ⟨hd, hn⟩ := canonical_denominator_numerator hf M R d0 m0 hC hCd hCn
  have hCtEq : Ct = MvPowerSeries.pderiv 0 C := by
    ext a
    rw [ht a, MvPowerSeries.coeff_pderiv]
    exact mul_comm _ _
  have hmul : Cd * Ct = Cn := by
    ext a
    rw [MvPowerSeries.coeff_mul, hconv a]
  rw [hd, hn, hCtEq] at hmul
  obtain ⟨h0, he⟩ := normalCurry_solves_formalRhs M R d0 m0 C hrow hmul
  have hrec := recurrence_of_equation M R d0 m0 (normalCurry C) he
  have hnn := CKFormalPositiveCoefficients.normal_recurrence_coefficients_nonnegative
    (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d0 m0)
    (fun _ a => CKScalarMajorantFormalBridge.scalarRhs_coeff_nonnegative M R d0 m0 hM hR a)
    (fun _ : Fin 1 => normalCurry C) (fun _ => h0) (fun i n => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hrec n)
  exact ⟨v, r, C, hr, hv0, hv, hslice, hC, h0, he, hrec, fun n b => hnn 0 n b⟩

private theorem joint_nonnegative_of_normalCurry (C : MvPowerSeries (Fin 2) ℂ)
    (h : ∀ n b, CKFormalPositiveCoefficients.NonnegativeCoefficient
      (MvPowerSeries.coeff b (PowerSeries.coeff n (normalCurry C)))) :
    ∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C) := by
  intro a
  let b : Base →₀ Nat := Finsupp.embDomain
    (Function.Embedding.inr : Fin 1 ↪ Base) (Finsupp.tail a)
  have htail : Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn =
      Finsupp.tail a := by
    exact Finsupp.comapDomain_embDomain
      (Function.Embedding.inr : Fin 1 ↪ Base) (Finsupp.tail a)
  have ha := h (a 0) b
  rw [coeff_normalCurry, htail, Finsupp.cons_tail] at ha
  exact ha

/-- The same actual analytic scalar majorant has nonnegative joint Taylor
coefficients in both its normal and spatial variables. -/
theorem exists_actual_nonnegative_canonical_majorant (M R : ℝ) (d0 m0 : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ (v : (ℂ × ℂ) → ℂ) (r : ℝ) (C : MvPowerSeries (Fin 2) ℂ),
      0 < r ∧ v 0 = 0 ∧ AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
      (∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C)) := by
  obtain ⟨v, r, C, hr, hv0, hv, hinit, hC, _h0, _he, _hrec, hnn⟩ :=
    exists_actual_canonical_scalar_recurrence M R d0 m0 hM hR
  exact ⟨v, r, C, hr, hv0, hv, hinit, hC, joint_nonnegative_of_normalCurry C hnn⟩

end ProjectiveTwistorEinsteinGerms.CKScalarMajorantRecurrenceIdentification

/-! Literal quasilinear coefficient comparison and radial algebra. General CK domination remains separate. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CKQuasilinearMajorantDomination

open scoped BigOperators

/-- A literal coefficientwise norm inequality, with a real formal majorant.
This is a defined predicate, not a field supplying preservation theorems. -/
def CoefficientMajorized {σ : Type*} (f : MvPowerSeries σ ℂ)
    (g : MvPowerSeries σ ℝ) : Prop :=
  ∀ a, ‖MvPowerSeries.coeff a f‖ ≤ MvPowerSeries.coeff a g

private theorem majorized_nonneg {σ : Type*} {f : MvPowerSeries σ ℂ}
    {g : MvPowerSeries σ ℝ} (h : CoefficientMajorized f g) (a : σ →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff a g := (norm_nonneg _).trans (h a)

private theorem majorized_zero {σ : Type*} :
    CoefficientMajorized (0 : MvPowerSeries σ ℂ) (0 : MvPowerSeries σ ℝ) := by
  intro a
  simp only [map_zero, norm_zero, le_refl]

private theorem majorized_one {σ : Type*} :
    CoefficientMajorized (1 : MvPowerSeries σ ℂ) (1 : MvPowerSeries σ ℝ) := by
  classical
  intro a
  simp only [MvPowerSeries.coeff_one]
  split_ifs <;> simp only [norm_zero, norm_one, le_refl]

private theorem majorized_X {σ : Type*} (i : σ) :
    CoefficientMajorized (MvPowerSeries.X i : MvPowerSeries σ ℂ)
      (MvPowerSeries.X i : MvPowerSeries σ ℝ) := by
  classical
  intro a
  simp only [MvPowerSeries.coeff_X]
  split_ifs <;> simp only [norm_zero, norm_one, le_refl]

private theorem majorized_add {σ : Type*}
    {f1 f2 : MvPowerSeries σ ℂ} {g1 g2 : MvPowerSeries σ ℝ}
    (h1 : CoefficientMajorized f1 g1) (h2 : CoefficientMajorized f2 g2) :
    CoefficientMajorized (f1 + f2) (g1 + g2) := by
  intro a
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (h1 a) (h2 a))

private theorem majorized_mul {σ : Type*}
    {f1 f2 : MvPowerSeries σ ℂ} {g1 g2 : MvPowerSeries σ ℝ}
    (h1 : CoefficientMajorized f1 g1) (h2 : CoefficientMajorized f2 g2) :
    CoefficientMajorized (f1 * f2) (g1 * g2) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  calc
    _ ≤ ∑ z ∈ Finset.antidiagonal a,
        ‖MvPowerSeries.coeff z.1 f1 * MvPowerSeries.coeff z.2 f2‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      rw [norm_mul]
      exact mul_le_mul (h1 z.1) (h2 z.2) (norm_nonneg _) (majorized_nonneg h1 z.1)

private theorem majorized_pow {σ : Type*}
    {f : MvPowerSeries σ ℂ} {g : MvPowerSeries σ ℝ}
    (h : CoefficientMajorized f g) (n : Nat) : CoefficientMajorized (f ^ n) (g ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using majorized_one (σ := σ)
  | succ n ih => simpa only [pow_succ] using majorized_mul ih h

private theorem majorized_sum {σ ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries σ ℂ} {g : ι → MvPowerSeries σ ℝ}
    (h : ∀ i ∈ s, CoefficientMajorized (f i) (g i)) :
    CoefficientMajorized (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using majorized_zero (σ := σ)
  | @insert i s hi ih =>
    intro h
    simp only [Finset.sum_insert hi]
    exact majorized_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem majorized_prod {σ ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries σ ℂ} {g : ι → MvPowerSeries σ ℝ}
    (h : ∀ i ∈ s, CoefficientMajorized (f i) (g i)) :
    CoefficientMajorized (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty] using majorized_one (σ := σ)
  | @insert i s hi ih =>
    intro h
    simp only [Finset.prod_insert hi]
    exact majorized_mul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Actual formal partial differentiation preserves coefficient norm comparison.
No uniform bound on differentiation on a Banach space is assumed. -/
theorem coefficient_majorized_pderiv {σ : Type*} (i : σ)
    {f : MvPowerSeries σ ℂ} {g : MvPowerSeries σ ℝ}
    (h : CoefficientMajorized f g) :
    CoefficientMajorized (MvPowerSeries.pderiv i f) (MvPowerSeries.pderiv i g) := by
  intro a
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, norm_mul]
  have hn : ‖(a i : ℂ) + 1‖ = (a i : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (a i + 1)
  rw [hn]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

/-- Actual formal substitution preserves coefficient norm comparison. The
comparison is proved on the union of the two actual finite coefficient
supports; it is not supplied by a substitution-majorization witness. -/
theorem coefficient_majorized_subst {σ τ : Type*}
    {a : σ → MvPowerSeries τ ℂ} {b : σ → MvPowerSeries τ ℝ}
    (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst b)
    {f : MvPowerSeries σ ℂ} {g : MvPowerSeries σ ℝ}
    (hF : CoefficientMajorized f g) (hA : ∀ s, CoefficientMajorized (a s) (b s)) :
    CoefficientMajorized (MvPowerSeries.subst (R := ℂ) a f)
      (MvPowerSeries.subst (R := ℝ) b g) := by
  classical
  intro e
  let termF := fun d : σ →₀ ℕ => MvPowerSeries.coeff d f *
    MvPowerSeries.coeff e (d.prod (fun s n => a s ^ n))
  let termG := fun d : σ →₀ ℕ => MvPowerSeries.coeff d g *
    MvPowerSeries.coeff e (d.prod (fun s n => b s ^ n))
  have hfinF : termF.HasFiniteSupport := by
    simpa only [termF, smul_eq_mul] using MvPowerSeries.coeff_subst_finite ha f e
  have hfinG : termG.HasFiniteSupport := by
    simpa only [termG, smul_eq_mul] using MvPowerSeries.coeff_subst_finite hb g e
  let support := hfinF.toFinset ∪ hfinG.toFinset
  have hprod (d : σ →₀ ℕ) : CoefficientMajorized
      (d.prod (fun s n => a s ^ n)) (d.prod (fun s n => b s ^ n)) := by
    change CoefficientMajorized (∏ s ∈ d.support, a s ^ d s) (∏ s ∈ d.support, b s ^ d s)
    exact majorized_prod _ (fun s _ => majorized_pow (hA s) _)
  have hterm (d : σ →₀ ℕ) : ‖termF d‖ ≤ termG d := by
    dsimp only [termF, termG]
    rw [norm_mul]
    exact mul_le_mul (hF d) (hprod d e) (norm_nonneg _) (majorized_nonneg hF d)
  rw [MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst hb]
  simp only [smul_eq_mul]
  change ‖∑ᶠ d, termF d‖ ≤ ∑ᶠ d, termG d
  rw [finsum_eq_sum_of_support_toFinset_subset termF hfinF
      (show hfinF.toFinset ⊆ support from Finset.subset_union_left),
    finsum_eq_sum_of_support_toFinset_subset termG hfinG
      (show hfinG.toFinset ⊆ support from Finset.subset_union_right)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => hterm d))

private theorem majorized_rename {σ τ : Type*} (e : σ ↪ τ)
    {f : MvPowerSeries σ ℂ} {g : MvPowerSeries σ ℝ}
    (h : CoefficientMajorized f g) :
    CoefficientMajorized (MvPowerSeries.rename e f) (MvPowerSeries.rename e g) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst]
  exact coefficient_majorized_subst (MvPowerSeries.HasSubst.X_comp e)
    (MvPowerSeries.HasSubst.X_comp e) h (fun s => majorized_X (e s))

/-! Exact multinomial identities needed by radial profile comparison. -/

private def radialPower {σ : Type*} [Fintype σ] (n : Nat) : MvPolynomial σ ℝ :=
  (∑ i : σ, MvPolynomial.X i) ^ n

private theorem radialPower_coeff {σ : Type*} [Fintype σ] (n : Nat) (a : σ →₀ ℕ) :
    (radialPower (σ := σ) n).coeff a =
      if a.sum (fun _ k => k) = n then (a.multinomial : ℝ) else 0 := by
  classical
  simpa only [radialPower, apply_ite, Nat.cast_zero] using
    (MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℝ) a n)

private theorem degree_add_single {σ : Type*} (a : σ →₀ ℕ) (i : σ) :
    (a + Finsupp.single i 1).sum (fun _ k => k) = a.sum (fun _ k => k) + 1 := by
  change (a + Finsupp.single i 1).degree = a.degree + 1
  rw [map_add, Finsupp.degree_single]

/-- Differentiating one actual coordinate produces precisely the derivative
of a scalar radial profile; no dimension-dependent loss is introduced. -/
private theorem multinomial_derivative_factor {σ : Type*} [Fintype σ]
    (a : σ →₀ ℕ) (i : σ) :
    ((a i : ℝ) + 1) * ((a + Finsupp.single i 1).multinomial : ℝ) =
      (((a.sum (fun _ k => k) : Nat) : ℝ) + 1) * (a.multinomial : ℝ) := by
  classical
  let L : MvPolynomial σ ℝ := ∑ j : σ, MvPolynomial.X j
  have hdL : MvPolynomial.pderiv i L = 1 := by
    dsimp only [L]
    simp only [map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  have hd : MvPolynomial.pderiv i (L ^ (a.sum (fun _ k => k) + 1)) =
      (((a.sum (fun _ k => k) : Nat) : MvPolynomial σ ℝ) + 1) * L ^ a.sum (fun _ k => k) := by
    rw [MvPolynomial.pderiv_pow, hdL, mul_one]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hc := congrArg (fun P : MvPolynomial σ ℝ => P.coeff a) hd
  rw [MvPolynomial.coeff_pderiv] at hc
  have hleft : (L ^ (a.sum (fun _ k => k) + 1)).coeff (a + Finsupp.single i 1) =
      ((a + Finsupp.single i 1).multinomial : ℝ) := by
    rw [show L ^ (a.sum (fun _ k => k) + 1) = radialPower (σ := σ) _ from rfl,
      radialPower_coeff, ite_eq_left (degree_add_single a i)]
  have hright : ((((a.sum (fun _ k => k) : Nat) : MvPolynomial σ ℝ) + 1) *
      L ^ a.sum (fun _ k => k)).coeff a =
      (((a.sum (fun _ k => k) : Nat) : ℝ) + 1) * (a.multinomial : ℝ) := by
    have hnat : ((a.sum (fun _ k => k) : Nat) : MvPolynomial σ ℝ) + 1 =
        MvPolynomial.C (((a.sum (fun _ k => k) : Nat) : ℝ) + 1) := by
      simp only [map_add, map_natCast, map_one]
    rw [hnat, MvPolynomial.coeff_C_mul]
    change _ * (radialPower (σ := σ) (a.sum (fun _ k => k))).coeff a = _
    rw [radialPower_coeff, ite_eq_left rfl]
  rw [hleft, hright] at hc
  exact (mul_comm _ _).trans hc

/-! The coefficient-ring lift is required by the real formal backend. It is
not a Banach norm on MvPowerSeries and does not alter the parameter norm. -/

/-- Literal comparison after retaining an arbitrary inner multiindex. Taking
the outer variable type to be Unit gives simultaneous normal-time/spatial
coefficient comparison. -/
def NestedCoefficientMajorized {B S : Type*}
    (f : MvPowerSeries S (MvPowerSeries B ℂ))
    (g : MvPowerSeries S (MvPowerSeries B ℝ)) : Prop :=
  ∀ a, CoefficientMajorized (MvPowerSeries.coeff a f) (MvPowerSeries.coeff a g)

private theorem nested_one {B S : Type*} :
    NestedCoefficientMajorized (1 : MvPowerSeries S (MvPowerSeries B ℂ))
      (1 : MvPowerSeries S (MvPowerSeries B ℝ)) := by
  classical
  intro a
  simp only [MvPowerSeries.coeff_one]
  split_ifs
  · exact majorized_one
  · exact majorized_zero

private theorem nested_mul {B S : Type*}
    {f1 f2 : MvPowerSeries S (MvPowerSeries B ℂ)}
    {g1 g2 : MvPowerSeries S (MvPowerSeries B ℝ)}
    (h1 : NestedCoefficientMajorized f1 g1) (h2 : NestedCoefficientMajorized f2 g2) :
    NestedCoefficientMajorized (f1 * f2) (g1 * g2) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  exact majorized_sum _ (fun z _ => majorized_mul (h1 z.1) (h2 z.2))

private theorem nested_pow {B S : Type*}
    {f : MvPowerSeries S (MvPowerSeries B ℂ)}
    {g : MvPowerSeries S (MvPowerSeries B ℝ)}
    (h : NestedCoefficientMajorized f g) (n : Nat) :
    NestedCoefficientMajorized (f ^ n) (g ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using nested_one (B := B) (S := S)
  | succ n ih => simpa only [pow_succ] using nested_mul ih h

private theorem nested_prod {B S ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries S (MvPowerSeries B ℂ)}
    {g : ι → MvPowerSeries S (MvPowerSeries B ℝ)}
    (h : ∀ i ∈ s, NestedCoefficientMajorized (f i) (g i)) :
    NestedCoefficientMajorized (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty] using nested_one (B := B) (S := S)
  | @insert i s hi ih =>
    intro h
    simp only [Finset.prod_insert hi]
    exact nested_mul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Actual coefficient-ring substitution comparison, simultaneously at every
inner multiindex. Both finite supports are obtained from coeff_subst_finite.
It applies in particular to normal PowerSeries over the full parameter/spatial
coefficient ring, where no Banach norm on that ring is available or assumed. -/
theorem nested_coefficient_majorized_subst {B σ τ : Type*}
    {a : σ → MvPowerSeries τ (MvPowerSeries B ℂ)}
    {b : σ → MvPowerSeries τ (MvPowerSeries B ℝ)}
    (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst b)
    {f : MvPowerSeries σ (MvPowerSeries B ℂ)}
    {g : MvPowerSeries σ (MvPowerSeries B ℝ)}
    (hF : NestedCoefficientMajorized f g)
    (hA : ∀ s, NestedCoefficientMajorized (a s) (b s)) :
    NestedCoefficientMajorized (MvPowerSeries.subst (R := MvPowerSeries B ℂ) a f)
      (MvPowerSeries.subst (R := MvPowerSeries B ℝ) b g) := by
  classical
  intro e
  let termF := fun d : σ →₀ ℕ => MvPowerSeries.coeff d f *
    MvPowerSeries.coeff e (d.prod (fun s n => a s ^ n))
  let termG := fun d : σ →₀ ℕ => MvPowerSeries.coeff d g *
    MvPowerSeries.coeff e (d.prod (fun s n => b s ^ n))
  have hfinF : termF.HasFiniteSupport := by
    simpa only [termF, smul_eq_mul] using MvPowerSeries.coeff_subst_finite ha f e
  have hfinG : termG.HasFiniteSupport := by
    simpa only [termG, smul_eq_mul] using MvPowerSeries.coeff_subst_finite hb g e
  let support := hfinF.toFinset ∪ hfinG.toFinset
  have hprod (d : σ →₀ ℕ) : NestedCoefficientMajorized
      (d.prod (fun s n => a s ^ n)) (d.prod (fun s n => b s ^ n)) := by
    change NestedCoefficientMajorized (∏ s ∈ d.support, a s ^ d s)
      (∏ s ∈ d.support, b s ^ d s)
    exact nested_prod _ (fun s _ => nested_pow (hA s) _)
  have hterm (d : σ →₀ ℕ) : CoefficientMajorized (termF d) (termG d) :=
    majorized_mul (hF d) (hprod d e)
  rw [MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst hb]
  simp only [smul_eq_mul]
  change CoefficientMajorized (∑ᶠ d, termF d) (∑ᶠ d, termG d)
  rw [finsum_eq_sum_of_support_toFinset_subset termF hfinF
      (show hfinF.toFinset ⊆ support from Finset.subset_union_left),
    finsum_eq_sum_of_support_toFinset_subset termG hfinG
      (show hfinG.toFinset ⊆ support from Finset.subset_union_right)]
  exact majorized_sum support (fun d _ => hterm d)

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev FreeSlots (m : Nat) := Option (Fin m)
private abbrev FullSlots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))

private def gradientFreeEmbedding (p d m : Nat) :
    (Base p d ⊕ FreeSlots m) ↪ (Base p d ⊕ FullSlots d m) :=
  Function.Embedding.sumMap (Function.Embedding.refl _) <|
    Function.Embedding.optionMap Function.Embedding.inl

/-- Literal quasilinear RHS. F0 and A depend on parameters, spatial variables,
normal time, and states, but contain no gradient coordinate. The only W
occurrences are the displayed single linear factors. Empty p,d,m are allowed. -/
@[no_expose] def literalQuasilinear {K : Type*} [CommSemiring K]
    (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K)
    (i : Fin m) :
    MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) K :=
  MvPowerSeries.rename (gradientFreeEmbedding p d m) (F0 i) +
    ∑ j : Fin m, ∑ a : Fin d,
      MvPowerSeries.rename (gradientFreeEmbedding p d m) (A i j a) *
        MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a))))

private theorem literalQuasilinear_eq_impl {K : Type*} [CommSemiring K]
    (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K) (i : Fin m) :
    literalQuasilinear p d m F0 A i =
      MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
            (Function.Embedding.optionMap Function.Embedding.inl)) (F0 i) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename
              (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                (Function.Embedding.optionMap Function.Embedding.inl)) (A i j a) *
            MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a)))) := rfl

theorem literalQuasilinear_eq {K : Type*} [CommSemiring K]
    (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) K) (i : Fin m) :
    literalQuasilinear p d m F0 A i =
      MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
            (Function.Embedding.optionMap Function.Embedding.inl)) (F0 i) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename
              (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                (Function.Embedding.optionMap Function.Embedding.inl)) (A i j a) *
            MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a)))) := by
  exact literalQuasilinear_eq_impl p d m F0 A i

private def geometricCoefficients (σ : Type*) (M R : ℝ) : MvPowerSeries σ ℝ :=
  fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)

/-- The finite family's actual Cauchy coefficient bounds produce an actual
literal quasilinear formal majorant. No source coefficient-majorization
witness is an input beyond the displayed norm bounds. Positivity of M,R is
needed for the intended analytic majorant, not for this algebraic implication. -/
theorem literal_quasilinear_geometric_majorization (p d m : Nat) (M R : ℝ)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k)) (i : Fin m) :
    CoefficientMajorized (literalQuasilinear p d m F0 A i)
      (literalQuasilinear p d m
        (fun _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)))
        (fun _ _ _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))) i) := by
  have h0 (j : Fin m) : CoefficientMajorized (F0 j)
      (geometricCoefficients (Base p d ⊕ FreeSlots m) M R) := by
    intro a
    exact hF0 j a
  have h1 (j l : Fin m) (a : Fin d) : CoefficientMajorized (A j l a)
      (geometricCoefficients (Base p d ⊕ FreeSlots m) M R) := by
    intro b
    exact hA j l a b
  simp only [literalQuasilinear_eq]
  apply majorized_add (majorized_rename _ (h0 i))
  apply majorized_sum Finset.univ
  intro j _
  apply majorized_sum Finset.univ
  intro a _
  exact majorized_mul (majorized_rename _ (h1 i j a)) (majorized_X _)

/-! The actual scalar radial lift and its complete product/derivative calculus. -/

private def radialLinear (σ : Type*) [Fintype σ] : MvPowerSeries σ ℝ :=
  ((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ)

private theorem radialLinear_constantCoeff (σ : Type*) [Fintype σ] :
    MvPowerSeries.constantCoeff (radialLinear σ) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (∑ i : σ, (MvPolynomial.X i : MvPolynomial σ ℝ)).coeff 0 = 0
  simp

private theorem radialLinear_power_coeff {σ : Type*} [Fintype σ]
    (n : Nat) (a : σ →₀ ℕ) :
    MvPowerSeries.coeff a (radialLinear σ ^ n) =
      if a.sum (fun _ k => k) = n then (a.multinomial : ℝ) else 0 := by
  change MvPowerSeries.coeff a
    (((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ) ^ n) = _
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  exact radialPower_coeff n a

private theorem unit_power_product {σ : Type*} [Fintype σ] (d : Unit →₀ ℕ) :
    d.prod (fun (_ : Unit) n => radialLinear σ ^ n) = radialLinear σ ^ d () := by
  simp

/-- The multinomial lift of an actual scalar formal series. It is a
coefficient formula, not a profile/majorization witness. -/
def radialProfile (σ : Type*) (v : PowerSeries ℝ) : MvPowerSeries σ ℝ :=
  fun a => (a.multinomial : ℝ) * PowerSeries.coeff (a.sum (fun _ k => k)) v

private theorem radialProfile_eq_subst {σ : Type*} [Fintype σ]
    (v : PowerSeries ℝ) :
    radialProfile σ v = MvPowerSeries.subst (R := ℝ) (fun _ : Unit => radialLinear σ) v := by
  classical
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => radialLinear σ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => radialLinear_constantCoeff σ)
  ext a
  symm
  rw [MvPowerSeries.coeff_subst ha]
  simp only [smul_eq_mul, unit_power_product, radialLinear_power_coeff]
  have hz (d : Unit →₀ ℕ) (hd : d ≠ Finsupp.single () (a.sum (fun _ k => k))) :
      MvPowerSeries.coeff d v *
        (if a.sum (fun _ k => k) = d () then (a.multinomial : ℝ) else 0) = 0 := by
    have hne : a.sum (fun _ k => k) ≠ d () := by
      intro he
      apply hd
      apply Finsupp.ext
      intro u
      cases u
      simpa only [Finsupp.single_eq_same] using he.symm
    rw [ite_eq_right hne, mul_zero]
  rw [finsum_eq_single _ (Finsupp.single () (a.sum (fun _ k => k))) hz]
  simp only [Finsupp.single_eq_same]
  have hc : MvPowerSeries.coeff (Finsupp.single () (a.sum (fun _ k => k))) v =
      PowerSeries.coeff (a.sum (fun _ k => k)) v :=
      PowerSeries.coeff_coeToMvPowerSeries _
  rw [hc]
  exact mul_comm _ _

/-- The full radial profile product and spatial derivative identities, using
actual formal substitution and coefficients. Empty σ is included; the second
statement is then vacuous. These are identities, without nonnegativity inputs. -/
theorem radial_profile_product_derivative {σ : Type*} [Fintype σ]
    (v w : PowerSeries ℝ) :
    radialProfile σ (v * w) = radialProfile σ v * radialProfile σ w ∧
    (∀ i : σ, MvPowerSeries.pderiv i (radialProfile σ v) =
      radialProfile σ (PowerSeries.derivative v)) := by
  constructor
  · have ha : MvPowerSeries.HasSubst (fun _ : Unit => radialLinear σ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => radialLinear_constantCoeff σ)
    rw [radialProfile_eq_subst, radialProfile_eq_subst, radialProfile_eq_subst,
      MvPowerSeries.subst_mul ha]
  · intro i
    ext a
    rw [MvPowerSeries.coeff_pderiv]
    change (((a + Finsupp.single i 1).multinomial : ℝ) *
        PowerSeries.coeff ((a + Finsupp.single i 1).sum (fun _ k => k)) v) *
        ((a i : ℝ) + 1) =
      (a.multinomial : ℝ) * PowerSeries.coeff (a.sum (fun _ k => k))
        (PowerSeries.derivative v)
    rw [degree_add_single, PowerSeries.coeff_derivative]
    calc
      _ = (((a i : ℝ) + 1) * ((a + Finsupp.single i 1).multinomial : ℝ)) *
          PowerSeries.coeff (a.sum (fun _ k => k) + 1) v := by ring
      _ = ((((a.sum (fun _ k => k) : Nat) : ℝ) + 1) * (a.multinomial : ℝ)) *
          PowerSeries.coeff (a.sum (fun _ k => k) + 1) v := by
        rw [multinomial_derivative_factor]
      _ = _ := by ring

private theorem scalar_geometric_cleared (M R : ℝ) (hR : 0 < R) :
    (1 - PowerSeries.C (R⁻¹) * PowerSeries.X) *
      (PowerSeries.mk (fun n => M / R ^ n)) = PowerSeries.C M := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_mk, pow_zero, div_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
      PowerSeries.coeff_zero_C]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C]
    rw [pow_succ]
    field_simp [ne_of_gt hR]
    all_goals ring

/-- The literal multivariable Cauchy coefficient bound is the actual cleared
rational geometric series, not an arbitrary comparison witness. The linear
form is written as the ordinary polynomial-to-series image of sum X_i. -/
theorem geometric_coefficients_cleared_identity {σ : Type*} [Fintype σ]
    (M R : ℝ) (hR : 0 < R) :
    Mul.mul (α := MvPowerSeries σ ℝ)
      (1 - MvPowerSeries.C (R⁻¹) *
        ((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ))
      (fun a : σ →₀ ℕ => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) =
      (MvPowerSeries.C M : MvPowerSeries σ ℝ) := by
  let E : MvPowerSeries σ ℝ :=
    fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)
  let v : PowerSeries ℝ := PowerSeries.mk (fun n => M / R ^ n)
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => radialLinear σ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun _ => radialLinear_constantCoeff σ)
  let J : MvPowerSeries Unit ℝ →ₐ[ℝ] MvPowerSeries σ ℝ :=
    MvPowerSeries.substAlgHom (R := ℝ) ha
  have hDen : J (1 - PowerSeries.C (R⁻¹) * PowerSeries.X) =
      1 - MvPowerSeries.C (R⁻¹) * radialLinear σ := by
    simp only [map_sub, map_one, map_mul]
    simp only [J, MvPowerSeries.substAlgHom_apply,
      PowerSeries.C_apply, PowerSeries.X_apply,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
  have hV : J v = E := by
    dsimp only [J]
    rw [MvPowerSeries.substAlgHom_apply, ← radialProfile_eq_subst]
    apply MvPowerSeries.ext
    intro a
    have hEa : MvPowerSeries.coeff a E =
        M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k) :=
      MvPowerSeries.coeff_apply E a
    change (a.multinomial : ℝ) *
      PowerSeries.coeff (a.sum (fun _ k => k)) v = MvPowerSeries.coeff a E
    rw [hEa]
    simp only [v, PowerSeries.coeff_mk, div_eq_mul_inv]
    ring
  have hC : J (PowerSeries.C M) = MvPowerSeries.C M := by
    simp only [J, MvPowerSeries.substAlgHom_apply,
      PowerSeries.C_apply, MvPowerSeries.subst_C]
  have hseed : (1 - PowerSeries.C (R⁻¹) * PowerSeries.X) * v = PowerSeries.C M :=
    scalar_geometric_cleared M R hR
  have he := congrArg (fun F : MvPowerSeries Unit ℝ => J F) hseed
  rw [map_mul, hDen, hV, hC] at he
  change (1 - MvPowerSeries.C (R⁻¹) * radialLinear σ) * E =
    (MvPowerSeries.C M : MvPowerSeries σ ℝ)
  exact he

end ProjectiveTwistorEinsteinGerms.CKQuasilinearMajorantDomination

/-! Coefficient currying, gradient-free renaming, and actual quasilinear formal RHS. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CKQuasilinearCurryNaturality

open scoped BigOperators
open CKScalarMajorantRecurrenceIdentification CKQuasilinearMajorantDomination

private theorem embDomain_sumElim {B S T : Type*} (e : S ↪ T)
    (b : B →₀ ℕ) (a : S →₀ ℕ) :
    Finsupp.embDomain (Function.Embedding.sumMap (Function.Embedding.refl B) e)
        (Finsupp.sumElim b a) =
      Finsupp.sumElim b (Finsupp.embDomain e a) := by
  simp only [Finsupp.embDomain_eq_mapDomain, Finsupp.sumElim_eq_add,
    Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
  rfl

private theorem sumElim_eq_iff {B S : Type*}
    (b c : B →₀ ℕ) (a d : S →₀ ℕ) :
    Finsupp.sumElim b a = Finsupp.sumElim c d ↔ b = c ∧ a = d := by
  constructor
  · intro h
    constructor
    · simpa only [Finsupp.comapDomain_inl_sumElim] using
        congrArg (fun x : B ⊕ S →₀ ℕ =>
          Finsupp.comapDomain Sum.inl x Sum.inl_injective.injOn) h
    · simpa only [Finsupp.comapDomain_inr_sumElim] using
        congrArg (fun x : B ⊕ S →₀ ℕ =>
          Finsupp.comapDomain Sum.inr x Sum.inr_injective.injOn) h
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem sumElim_outside_range {B S T : Type*} (e : S ↪ T)
    (b : B →₀ ℕ) (a : T →₀ ℕ) (ha : a ∉ Set.range (Finsupp.embDomain e)) :
    Finsupp.sumElim b a ∉ Set.range
      (Finsupp.mapDomain
        (Function.Embedding.sumMap (Function.Embedding.refl B) e)) := by
  rintro ⟨c, hc⟩
  let bl : B →₀ ℕ := Finsupp.comapDomain Sum.inl c Sum.inl_injective.injOn
  let ar : S →₀ ℕ := Finsupp.comapDomain Sum.inr c Sum.inr_injective.injOn
  have hsplit : Finsupp.sumElim bl ar = c :=
    Finsupp.comapDomain_sumElim_comapDomain c
  have hh : Finsupp.embDomain
      (Function.Embedding.sumMap (Function.Embedding.refl B) e) c =
        Finsupp.sumElim b a := by
    simpa only [Finsupp.embDomain_eq_mapDomain] using hc
  rw [← hsplit, embDomain_sumElim] at hh
  exact ha ⟨ar, ((sumElim_eq_iff bl b (Finsupp.embDomain e ar) a).mp hh).2⟩

/-- A gradient-free variable embedding commutes with the actual coefficient
curry. The image case uses the injective rename coefficient formula; the
complement case has zero coefficients on both sides. No curry body is unfolded. -/
theorem curry_rename_sumMap {B S T : Type*} (e : S ↪ T)
    (F : MvPowerSeries (B ⊕ S) ℂ) :
    sumCurryHom B T
      (MvPowerSeries.rename
        (Function.Embedding.sumMap (Function.Embedding.refl B) e) F) =
      MvPowerSeries.rename e (sumCurryHom B S F) := by
  classical
  apply MvPowerSeries.ext
  intro a
  apply MvPowerSeries.ext
  intro b
  by_cases ha : a ∈ Set.range (Finsupp.embDomain e)
  · obtain ⟨c, rfl⟩ := ha
    rw [coeff_sumCurryHom, ← embDomain_sumElim,
      MvPowerSeries.coeff_embDomain_rename,
      MvPowerSeries.coeff_embDomain_rename, coeff_sumCurryHom]
  · have hfull := sumElim_outside_range e b a ha
    have houter : a ∉ Set.range (Finsupp.mapDomain e) := by
      rintro ⟨c, hc⟩
      exact ha ⟨c, by simpa only [Finsupp.embDomain_eq_mapDomain] using hc⟩
    rw [coeff_sumCurryHom,
      MvPowerSeries.coeff_rename_eq_zero
        (f := Function.Embedding.sumMap (Function.Embedding.refl B) e) F hfull,
      MvPowerSeries.coeff_rename_eq_zero (f := e) (sumCurryHom B S F) houter,
      map_zero]

private theorem curry_X_right {B S : Type*} (s : S) :
    sumCurryHom B S (MvPowerSeries.X (Sum.inr s)) = MvPowerSeries.X s := by
  classical
  apply MvPowerSeries.ext
  intro a
  apply MvPowerSeries.ext
  intro b
  rw [coeff_sumCurryHom, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hx : (Finsupp.single (Sum.inr s) 1 : B ⊕ S →₀ ℕ) =
      Finsupp.sumElim 0 (Finsupp.single s 1) :=
    (Finsupp.sumElim_zero_single s 1).symm
  simp only [hx, sumElim_eq_iff, apply_ite (MvPowerSeries.coeff b),
    map_zero, MvPowerSeries.coeff_one]
  split_ifs <;> simp_all

/-- Actual substitution after an injective renaming equals substitution with
the restricted input family. Both operations use mathlib's actual subst. -/
theorem subst_rename_embedding {R S T τ : Type*} [CommRing R]
    (e : S ↪ T) (a : T → MvPowerSeries τ R)
    (ha : MvPowerSeries.HasSubst a) (F : MvPowerSeries S R) :
    MvPowerSeries.subst (R := R) a (MvPowerSeries.rename e F) =
      MvPowerSeries.subst (R := R) (fun s => a (e s)) F := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp e) ha]
  simp only [Function.comp_apply, MvPowerSeries.subst_X ha]

/-- The exact state/time slot embedding. The input has no gradient slot. -/
def gradientFreeSlots (d m : Nat) :
    Option (Fin m) ↪ Option (Fin m ⊕ (Fin m × Fin d)) :=
  Function.Embedding.optionMap Function.Embedding.inl

private theorem zero_initial_jet_hasSubst {p d m : Nat}
    (U : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (hU : ∀ i, PowerSeries.constantCoeff (U i) = 0) :
    MvPowerSeries.HasSubst (CKFormalNormalRecursion.jetInput U) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (CKFormalNormalRecursion.jetInput U s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact hU i
    | inr ij =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [CKFormalNormalRecursion.jetInput, CKFormalNormalRecursion.spatialDerivative,
        PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU ij.1, map_zero]

private theorem curried_formula {B S : Type*} (F : MvPowerSeries (B ⊕ S) ℂ) :
    (fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) F) = sumCurryHom B S F := by
  apply MvPowerSeries.ext
  intro a
  apply MvPowerSeries.ext
  intro b
  exact (coeff_sumCurryHom F a b).symm

/-- The literal full F0+sum A*W expression has the expected actual curried
quasilinear form. This theorem concerns the displayed expression itself and
needs no visibility into the old no_expose literalQuasilinear definition. -/
theorem curry_quasilinear_expression (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ) (i : Fin m) :
    sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m ⊕ (Fin m × Fin d)))
      (MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
            (gradientFreeSlots d m)) (F0 i) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename
              (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                (gradientFreeSlots d m)) (A i j a) *
            MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a))))) =
      MvPowerSeries.rename (gradientFreeSlots d m)
        (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m)) (F0 i)) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename (gradientFreeSlots d m)
              (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m)) (A i j a)) *
            MvPowerSeries.X (some (Sum.inr (j, a))) := by
  simp only [map_add, map_sum, map_mul, curry_rename_sumMap, curry_X_right]

/-- Applying the actual normal-time substitution to the full literal
quasilinear expression gives the expected F0(t,x,U)+sum A(t,x,U)*D_aU_j.
Every base multiindex is retained in the coefficient ring. -/
theorem formalRhs_quasilinear_expression (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (U : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (hU : ∀ i, PowerSeries.constantCoeff (U i) = 0) (i : Fin m) :
    CKFormalNormalRecursion.formalRhs
      (fun i => MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
            (gradientFreeSlots d m)) (F0 i) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename
              (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                (gradientFreeSlots d m)) (A i j a) *
            MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a))))) U i =
      MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ)
        (fun s : Option (Fin m) => match s with
          | none => PowerSeries.X
          | some j => U j)
        (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m)) (F0 i)) +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ)
            (fun s : Option (Fin m) => match s with
              | none => PowerSeries.X
              | some j => U j)
            (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m)) (A i j a)) *
              CKFormalNormalRecursion.spatialDerivative a (U j) := by
  let F := fun i : Fin m => MvPowerSeries.rename
      (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
        (gradientFreeSlots d m)) (F0 i) +
    ∑ j : Fin m, ∑ a : Fin d,
      MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
            (gradientFreeSlots d m)) (A i j a) *
        MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a))))
  have ha := zero_initial_jet_hasSubst U hU
  have hc := curried_formula (F i)
  change MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ)
    (CKFormalNormalRecursion.jetInput U)
    (fun a b => MvPowerSeries.coeff (Finsupp.sumElim b a) (F i)) = _
  rw [hc]
  have hred : (fun s => CKFormalNormalRecursion.jetInput U (gradientFreeSlots d m s)) =
      (fun s : Option (Fin m) => match s with
        | none => PowerSeries.X
        | some j => U j) := by
    funext s
    cases s <;> rfl
  have hcur := curry_quasilinear_expression p d m F0 A i
  change sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m ⊕ (Fin m × Fin d))) (F i) = _ at hcur
  rw [hcur, ← MvPowerSeries.substAlgHom_apply ha]
  simp only [map_add, map_sum, map_mul, MvPowerSeries.substAlgHom_apply]
  simp only [subst_rename_embedding (gradientFreeSlots d m) _ ha, hred,
    MvPowerSeries.subst_X ha]
  simp only [CKFormalNormalRecursion.jetInput]

/-- The old literal quasilinear constructor's actual formalRhs can be fed
straight into the preceding nested substitution comparison. The source-side
coefficient bound is derived from the actual F0/A Cauchy bounds, not assumed
as a separate curry-majorization witness. Input-family comparison is the
explicit local premise of this operator theorem, not a conclusion of normal
induction; the latter remains a separate unproved step. -/
theorem quasilinear_formalRhs_geometric_comparison (p d m : Nat) (M R : ℝ)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k))
    (U : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (hU : ∀ i, PowerSeries.constantCoeff (U i) = 0)
    (b : Option (Fin m ⊕ (Fin m × Fin d)) →
      PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℝ))
    (hb0 : ∀ s, PowerSeries.constantCoeff (b s) = 0)
    (hInputs : ∀ s, NestedCoefficientMajorized
      (CKFormalNormalRecursion.jetInput U s) (b s)) (i : Fin m) :
    NestedCoefficientMajorized
      (CKFormalNormalRecursion.formalRhs (literalQuasilinear p d m F0 A) U i)
      (MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℝ) b
        (fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a)
          (literalQuasilinear p d m
            (fun _ => (fun x => M * (x.multinomial : ℝ) / R ^ x.sum (fun _ k => k)))
            (fun _ _ _ => (fun x => M * (x.multinomial : ℝ) / R ^ x.sum (fun _ k => k))) i))) := by
  let F := literalQuasilinear p d m F0 A
  let G := literalQuasilinear p d m
    (fun _ => (fun x => M * (x.multinomial : ℝ) / R ^ x.sum (fun _ k => k)))
    (fun _ _ _ => (fun x => M * (x.multinomial : ℝ) / R ^ x.sum (fun _ k => k)))
  have hFG : CoefficientMajorized (F i) (G i) :=
    literal_quasilinear_geometric_majorization p d m M R F0 A hF0 hA i
  have hcur : NestedCoefficientMajorized
      (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m ⊕ (Fin m × Fin d))) (F i))
      (fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a) (G i)) := by
    intro a c
    change ‖MvPowerSeries.coeff c
        (MvPowerSeries.coeff a
          (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m ⊕ (Fin m × Fin d))) (F i)))‖ ≤
      MvPowerSeries.coeff (Finsupp.sumElim c a) (G i)
    rw [coeff_sumCurryHom]
    exact hFG _
  have ha := zero_initial_jet_hasSubst U hU
  have hb : MvPowerSeries.HasSubst b := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro s
    change PowerSeries.constantCoeff (b s) = 0
    exact hb0 s
  have hcmp := nested_coefficient_majorized_subst ha hb hcur hInputs
  change NestedCoefficientMajorized
    (MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ)
      (CKFormalNormalRecursion.jetInput U)
      (fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a) (F i)))
    (MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℝ) b
      (fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a) (G i)))
  rw [curried_formula (F i)]
  exact hcmp

end ProjectiveTwistorEinsteinGerms.CKQuasilinearCurryNaturality

/-! Same actual scalar majorant: geometric state substitution and original weight comparison. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CKGeometricStateMajorant

open scoped BigOperators Topology ComplexOrder
open Filter FiniteCoordinateTaylorCalculus CKFormalPositiveCoefficients
open CKScalarMajorantRecurrenceIdentification CKQuasilinearMajorantDomination

private def Nonneg {σ : Type*} (F : MvPowerSeries σ ℂ) : Prop :=
  ∀ a, 0 ≤ MvPowerSeries.coeff a F

private theorem nonnegative_iff (z : ℂ) : NonnegativeCoefficient z ↔ 0 ≤ z := by
  rw [Complex.nonneg_iff]
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

private theorem nonneg_C {σ : Type*} {c : ℂ} (hc : 0 ≤ c) :
    Nonneg (MvPowerSeries.C c : MvPowerSeries σ ℂ) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact le_rfl

private theorem nonneg_X {σ : Type*} (i : σ) :
    Nonneg (MvPowerSeries.X i : MvPowerSeries σ ℂ) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem nonneg_add {σ : Type*} {F G : MvPowerSeries σ ℂ}
    (hF : Nonneg F) (hG : Nonneg G) : Nonneg (F + G) := by
  intro a
  rw [map_add]
  exact add_nonneg (hF a) (hG a)

private theorem nonneg_mul {σ : Type*} {F G : MvPowerSeries σ ℂ}
    (hF : Nonneg F) (hG : Nonneg G) : Nonneg (F * G) := by
  classical
  intro a
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hF z.1) (hG z.2))

private theorem inverse_coefficient {σ : Type*} [DecidableEq σ] (A : MvPowerSeries σ ℂ)
    (h0 : MvPowerSeries.constantCoeff A = 0) (a : σ →₀ ℕ) (ha : a ≠ 0) :
    MvPowerSeries.coeff a ((1 - A)⁻¹) =
      ∑ z ∈ Finset.antidiagonal a,
        if z.2 < a then MvPowerSeries.coeff z.1 A *
          MvPowerSeries.coeff z.2 ((1 - A)⁻¹) else 0 := by
  classical
  have hD : MvPowerSeries.constantCoeff (1 - A) = 1 := by
    rw [map_sub, map_one, h0, sub_zero]
  rw [MvPowerSeries.coeff_inv, ite_eq_right ha, hD, inv_one, neg_one_mul,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hza : z.2 < a
  · rw [ite_eq_left hza, ite_eq_left hza]
    have hzsum : z.1 + z.2 = a := Finset.mem_antidiagonal.mp hz
    have hz0 : z.1 ≠ 0 := by
      intro h
      have he : z.2 = a := by simpa only [h, zero_add] using hzsum
      exact (ne_of_lt hza) he
    rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right hz0, zero_sub, neg_mul, neg_neg]
  · simp only [ite_eq_right hza, neg_zero]

private theorem inverse_nonneg_order {σ : Type*} (A B : MvPowerSeries σ ℂ)
    (hA0 : MvPowerSeries.constantCoeff A = 0)
    (hB0 : MvPowerSeries.constantCoeff B = 0)
    (hA : Nonneg A) (hB : Nonneg B)
    (hAB : ∀ a, MvPowerSeries.coeff a A ≤ MvPowerSeries.coeff a B) :
    ∀ a, 0 ≤ MvPowerSeries.coeff a ((1 - A)⁻¹) ∧
      0 ≤ MvPowerSeries.coeff a ((1 - B)⁻¹) ∧
      MvPowerSeries.coeff a ((1 - A)⁻¹) ≤ MvPowerSeries.coeff a ((1 - B)⁻¹) := by
  classical
  intro a
  apply WellFoundedLT.induction a
  intro c ih
  by_cases hc : c = 0
  · subst c
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_inv, map_sub, map_one, hA0, hB0, sub_zero, inv_one]
    exact ⟨zero_le_one, zero_le_one, le_rfl⟩
  · rw [inverse_coefficient A hA0 c hc, inverse_coefficient B hB0 c hc]
    have hposA : 0 ≤ ∑ z ∈ Finset.antidiagonal c,
        if z.2 < c then MvPowerSeries.coeff z.1 A *
          MvPowerSeries.coeff z.2 ((1 - A)⁻¹) else 0 := by
      apply Finset.sum_nonneg
      intro z _
      split_ifs with hz
      · exact mul_nonneg (hA z.1) (ih z.2 hz).1
      · exact le_rfl
    have hposB : 0 ≤ ∑ z ∈ Finset.antidiagonal c,
        if z.2 < c then MvPowerSeries.coeff z.1 B *
          MvPowerSeries.coeff z.2 ((1 - B)⁻¹) else 0 := by
      apply Finset.sum_nonneg
      intro z _
      split_ifs with hz
      · exact mul_nonneg (hB z.1) (ih z.2 hz).2.1
      · exact le_rfl
    refine ⟨hposA, hposB, ?_⟩
    apply Finset.sum_le_sum
    intro z _
    split_ifs with hz
    · exact mul_le_mul (hAB z.1) (ih z.2 hz).2.2 (ih z.2 hz).1 (hB z.1)
    · exact le_rfl

private def scalarLinear (R : ℝ) (q : Nat) (C : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.C ((R : ℂ)⁻¹) *
    (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C)

/-- The scalar rational geometric profile at the same canonical C. -/
def scalarGeometric (M R : ℝ) (q : Nat) (C : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.C (M : ℂ) *
    (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C))⁻¹

private theorem scalarLinear_zero (R : ℝ) (q : Nat) {C : MvPowerSeries (Fin 2) ℂ}
    (hC0 : MvPowerSeries.constantCoeff C = 0) :
    MvPowerSeries.constantCoeff (scalarLinear R q C) = 0 := by
  simp only [scalarLinear, map_mul, map_add, MvPowerSeries.constantCoeff_X,
    MvPowerSeries.constantCoeff_C, hC0, mul_zero, add_zero]

private theorem scalarGeometric_cleared (M R : ℝ) (q : Nat)
    {C : MvPowerSeries (Fin 2) ℂ} (hC0 : MvPowerSeries.constantCoeff C = 0) :
    (1 - scalarLinear R q C) * scalarGeometric M R q C = MvPowerSeries.C (M : ℂ) := by
  have h0 : MvPowerSeries.constantCoeff (1 - scalarLinear R q C) ≠ 0 := by
    rw [map_sub, map_one, scalarLinear_zero R q hC0, sub_zero]
    exact one_ne_zero
  have hi := MvPowerSeries.mul_inv_cancel (1 - scalarLinear R q C) h0
  change (1 - scalarLinear R q C) *
    (MvPowerSeries.C (M : ℂ) * (1 - scalarLinear R q C)⁻¹) = _
  calc
    _ = MvPowerSeries.C (M : ℂ) *
        ((1 - scalarLinear R q C) * (1 - scalarLinear R q C)⁻¹) := by ring
    _ = _ := by rw [hi, mul_one]

/-- The original q=m and lambda=m+d*m coefficient comparison follows from
the actual inverse recursion. The same C occurs in both rational profiles. -/
theorem scalar_geometric_weight_comparison (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) (C : MvPowerSeries (Fin 2) ℂ)
    (hC0 : MvPowerSeries.constantCoeff C = 0)
    (hC : ∀ a, NonnegativeCoefficient (MvPowerSeries.coeff a C)) :
    ∀ a, NonnegativeCoefficient (MvPowerSeries.coeff a (scalarGeometric M R m C)) ∧
      NonnegativeCoefficient (MvPowerSeries.coeff a (scalarGeometric M R (m + d * m) C)) ∧
      MvPowerSeries.coeff a (scalarGeometric M R m C) ≤
        MvPowerSeries.coeff a (scalarGeometric M R (m + d * m) C) := by
  have hCc : Nonneg C := fun a => (nonnegative_iff _).mp (hC a)
  have hRc : (0 : ℂ) ≤ (R : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hR.le)
  have hMc : (0 : ℂ) ≤ (M : ℂ) := Complex.zero_le_real.mpr hM.le
  have hN (q : Nat) : Nonneg (scalarLinear R q C) :=
    nonneg_mul (nonneg_C hRc)
      (nonneg_add (nonneg_add (nonneg_X _) (nonneg_X _))
        (nonneg_mul (nonneg_C (Nat.cast_nonneg q)) hCc))
  have hsplit : scalarLinear R (m + d * m) C = scalarLinear R m C +
      MvPowerSeries.C ((R : ℂ)⁻¹) * MvPowerSeries.C ((d * m : Nat) : ℂ) * C := by
    simp only [scalarLinear, Nat.cast_add, map_add]
    ring
  have hle (a : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff a (scalarLinear R m C) ≤
        MvPowerSeries.coeff a (scalarLinear R (m + d * m) C) := by
    rw [hsplit, map_add]
    exact le_add_of_nonneg_right
      (nonneg_mul (nonneg_mul (nonneg_C hRc) (nonneg_C (Nat.cast_nonneg _))) hCc a)
  have hi := inverse_nonneg_order (scalarLinear R m C) (scalarLinear R (m + d * m) C)
    (scalarLinear_zero R m hC0) (scalarLinear_zero R (m + d * m) hC0)
    (hN m) (hN (m + d * m)) hle
  intro a
  have hresult :
      NonnegativeCoefficient ((M : ℂ) * MvPowerSeries.coeff a ((1 - scalarLinear R m C)⁻¹)) ∧
      NonnegativeCoefficient ((M : ℂ) * MvPowerSeries.coeff a ((1 - scalarLinear R (m + d * m) C)⁻¹)) ∧
      (M : ℂ) * MvPowerSeries.coeff a ((1 - scalarLinear R m C)⁻¹) ≤
        (M : ℂ) * MvPowerSeries.coeff a ((1 - scalarLinear R (m + d * m) C)⁻¹) :=
    ⟨(nonnegative_iff _).mpr (mul_nonneg hMc (hi a).1),
      (nonnegative_iff _).mpr (mul_nonneg hMc (hi a).2.1),
      mul_le_mul_of_nonneg_left (hi a).2.2 hMc⟩
  simpa only [scalarGeometric, scalarLinear, MvPowerSeries.coeff_C_mul] using hresult

private def radialLinear (B : Type*) [Fintype B] : MvPowerSeries (Option B) ℂ :=
  ∑ b : B, MvPowerSeries.X (some b)

private def baseLinear (B : Type*) [Fintype B] : MvPowerSeries B ℂ :=
  ((∑ b : B, MvPolynomial.X b : MvPolynomial B ℂ) : MvPowerSeries B ℂ)

private def liftInput (B : Type*) [Fintype B] (i : Fin 2) : MvPowerSeries (Option B) ℂ :=
  if i = 0 then MvPowerSeries.X none else radialLinear B

private theorem liftInput_zero (B : Type*) [Fintype B] (i : Fin 2) :
    MvPowerSeries.constantCoeff (liftInput B i) = 0 := by
  classical
  dsimp only [liftInput]
  split_ifs
  · simp only [MvPowerSeries.constantCoeff_X]
  · simp only [radialLinear, map_sum, MvPowerSeries.constantCoeff_X, Finset.sum_const_zero]

private theorem liftInput_hasSubst (B : Type*) [Fintype B] :
    MvPowerSeries.HasSubst (liftInput B) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (liftInput_zero B)

/-- Actual radial lifting in normal time and the original full finite base. -/
def normalRadialLift (B : Type*) [Fintype B] (F : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Option B) ℂ :=
  MvPowerSeries.subst (R := ℂ)
    (fun i : Fin 2 => if i = 0 then MvPowerSeries.X none else
      ∑ b : B, MvPowerSeries.X (some b)) F

private def jointIndex (n k : Nat) : Fin 2 →₀ ℕ :=
  Finsupp.cons n (Finsupp.single (0 : Fin 1) k)

private theorem jointIndex_zero (n k : Nat) : jointIndex n k 0 = n :=
  Finsupp.cons_zero _ _

private theorem jointIndex_one (n k : Nat) : jointIndex n k 1 = k := by
  change Finsupp.cons n (Finsupp.single (0 : Fin 1) k) (Fin.succ (0 : Fin 1)) = k
  rw [Finsupp.cons_succ, Finsupp.single_eq_same]

private theorem jointIndex_unique (c : Fin 2 →₀ ℕ) (n k : Nat)
    (h0 : c 0 = n) (h1 : c 1 = k) : c = jointIndex n k := by
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [jointIndex_zero]
    exact h0
  · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change c 1 = jointIndex n k 1
    rw [jointIndex_one]
    exact h1

private theorem baseLinear_sum (B : Type*) [Fintype B] :
    baseLinear B = ∑ b : B, (MvPowerSeries.X b : MvPowerSeries B ℂ) := by
  let H : MvPolynomial B ℂ →+* MvPowerSeries B ℂ := MvPolynomial.coeToMvPowerSeries.ringHom
  simpa only [H, baseLinear, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X] using
    map_sum H (fun b : B => MvPolynomial.X b) Finset.univ

private theorem curry_radialLinear (B : Type*) [Fintype B] :
    MvPowerSeries.optionEquivLeft B ℂ (radialLinear B) = PowerSeries.C (baseLinear B) := by
  calc
    _ = ∑ b : B, PowerSeries.C (MvPowerSeries.X b) := by
      simp only [radialLinear, map_sum, MvPowerSeries.optionEquivLeft_X_some]
    _ = PowerSeries.C (∑ b : B, MvPowerSeries.X b) := (map_sum PowerSeries.C _ _).symm
    _ = _ := congrArg PowerSeries.C (baseLinear_sum B).symm

private theorem baseLinear_power_coeff {B : Type*} [Fintype B] (k : Nat) (a : B →₀ ℕ) :
    MvPowerSeries.coeff a (baseLinear B ^ k) =
      if a.sum (fun _ v => v) = k then (a.multinomial : ℂ) else 0 := by
  change MvPowerSeries.coeff a
    (((∑ b : B, MvPolynomial.X b : MvPolynomial B ℂ) : MvPowerSeries B ℂ) ^ k) = _
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  simpa only [apply_ite, Nat.cast_zero] using
    (MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℂ) a k)

private theorem liftInput_product {B : Type*} [Fintype B] (c : Fin 2 →₀ ℕ) :
    c.prod (fun i k => liftInput B i ^ k) =
      MvPowerSeries.X none ^ c 0 * radialLinear B ^ c 1 := by
  classical
  rw [Finsupp.prod_fintype c (fun i k => liftInput B i ^ k) (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, liftInput]

private theorem lift_product_coeff {B : Type*} [Fintype B]
    (n : Nat) (a : B →₀ ℕ) (c : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.optionElim n a)
      (c.prod (fun i k => liftInput B i ^ k)) =
      if n = c 0 then
        if a.sum (fun _ v => v) = c 1 then (a.multinomial : ℂ) else 0
      else 0 := by
  classical
  rw [liftInput_product, ← MvPowerSeries.coeff_coeff_optionEquivLeft]
  have hp : MvPowerSeries.optionEquivLeft B ℂ
      (MvPowerSeries.X none ^ c 0 * radialLinear B ^ c 1) =
      PowerSeries.C (baseLinear B ^ c 1) * PowerSeries.X ^ c 0 := by
    rw [map_mul, map_pow, map_pow, MvPowerSeries.optionEquivLeft_X_none,
      curry_radialLinear, ← map_pow]
    exact mul_comm _ _
  rw [hp, PowerSeries.coeff_C_mul_X_pow]
  simp only [apply_ite (MvPowerSeries.coeff a), map_zero, baseLinear_power_coeff]

private theorem normalRadialLift_coeff {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) (n : Nat) (a : B →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.optionElim n a) (normalRadialLift B F) =
      (a.multinomial : ℂ) * MvPowerSeries.coeff
        (jointIndex n (a.sum (fun _ v => v))) F := by
  classical
  change MvPowerSeries.coeff (Finsupp.optionElim n a)
    (MvPowerSeries.subst (R := ℂ) (liftInput B) F) = _
  rw [MvPowerSeries.coeff_subst (liftInput_hasSubst B)]
  simp only [smul_eq_mul, lift_product_coeff]
  have hz (c : Fin 2 →₀ ℕ) (hc : c ≠ jointIndex n (a.sum (fun _ v => v))) :
      MvPowerSeries.coeff c F *
        (if n = c 0 then
          if a.sum (fun _ v => v) = c 1 then (a.multinomial : ℂ) else 0
         else 0) = 0 := by
    by_cases h0 : n = c 0
    · by_cases h1 : a.sum (fun _ v => v) = c 1
      · exact (hc (jointIndex_unique c _ _ h0.symm h1.symm)).elim
      · rw [ite_eq_left h0, ite_eq_right h1, mul_zero]
    · rw [ite_eq_right h0, mul_zero]
  rw [finsum_eq_single _ (jointIndex n (a.sum (fun _ v => v))) hz]
  rw [jointIndex_zero, jointIndex_one, ite_eq_left rfl, ite_eq_left rfl]
  exact mul_comm _ _

/-- The exact multinomial normal/spatial coefficient profile of the actual
radial substitution, then the actual optionEquivLeft time curry. -/
theorem coeff_normal_radial_profile {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) (n : Nat) (a : B →₀ ℕ) :
    MvPowerSeries.coeff a (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft B ℂ (normalRadialLift B F))) =
      (a.multinomial : ℂ) * MvPowerSeries.coeff
        (Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ v => v)))) F := by
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft]
  exact normalRadialLift_coeff F n a

/-- The actual normal-time curry of the radial lift. -/
def timeRadialLift (B : Type*) [Fintype B] (F : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries (MvPowerSeries B ℂ) :=
  MvPowerSeries.optionEquivLeft B ℂ (normalRadialLift B F)

private def timeLiftHom (B : Type*) [Fintype B] :
    MvPowerSeries (Fin 2) ℂ →+* PowerSeries (MvPowerSeries B ℂ) :=
  (MvPowerSeries.optionEquivLeft B ℂ).toRingHom.comp
    (MvPowerSeries.substAlgHom (R := ℂ) (liftInput_hasSubst B)).toRingHom

private theorem timeLiftHom_apply {B : Type*} [Fintype B] (F : MvPowerSeries (Fin 2) ℂ) :
    timeLiftHom B F = timeRadialLift B F := by
  change MvPowerSeries.optionEquivLeft B ℂ
    ((MvPowerSeries.substAlgHom (R := ℂ) (liftInput_hasSubst B)) F) = _
  rw [MvPowerSeries.substAlgHom_apply]
  rfl

private theorem timeLift_C {B : Type*} [Fintype B] (c : ℂ) :
    timeLiftHom B (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c) := by
  rw [timeLiftHom_apply]
  simp only [timeRadialLift, normalRadialLift, MvPowerSeries.subst_C,
    MvPowerSeries.optionEquivLeft_C]

private theorem timeLift_X0 {B : Type*} [Fintype B] :
    timeLiftHom B (MvPowerSeries.X 0) = PowerSeries.X := by
  rw [timeLiftHom_apply]
  change MvPowerSeries.optionEquivLeft B ℂ
    (MvPowerSeries.subst (R := ℂ) (liftInput B) (MvPowerSeries.X 0)) = _
  rw [MvPowerSeries.subst_X (liftInput_hasSubst B)]
  simp [liftInput, MvPowerSeries.optionEquivLeft_X_none]

private theorem timeLift_X1 {B : Type*} [Fintype B] :
    timeLiftHom B (MvPowerSeries.X 1) = PowerSeries.C (baseLinear B) := by
  rw [timeLiftHom_apply]
  change MvPowerSeries.optionEquivLeft B ℂ
    (MvPowerSeries.subst (R := ℂ) (liftInput B) (MvPowerSeries.X 1)) = _
  rw [MvPowerSeries.subst_X (liftInput_hasSubst B)]
  simp only [liftInput, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), curry_radialLinear]

private theorem curry_monomial {B S : Type*} (b : B →₀ ℕ) (a : S →₀ ℕ) (c : ℂ) :
    sumCurryHom B S (MvPowerSeries.monomial (Finsupp.sumElim b a) c) =
      MvPowerSeries.monomial a (MvPowerSeries.monomial b c) := by
  classical
  have hsplit (b c : B →₀ ℕ) (a d : S →₀ ℕ) :
      Finsupp.sumElim b a = Finsupp.sumElim c d ↔ b = c ∧ a = d := by
    constructor
    · intro h
      exact ⟨by simpa only [Finsupp.comapDomain_inl_sumElim] using
          congrArg (fun z : B ⊕ S →₀ ℕ =>
            Finsupp.comapDomain Sum.inl z Sum.inl_injective.injOn) h,
        by simpa only [Finsupp.comapDomain_inr_sumElim] using
          congrArg (fun z : B ⊕ S →₀ ℕ =>
            Finsupp.comapDomain Sum.inr z Sum.inr_injective.injOn) h⟩
    · rintro ⟨rfl, rfl⟩; rfl
  apply MvPowerSeries.ext
  intro u
  apply MvPowerSeries.ext
  intro v
  simp only [coeff_sumCurryHom, MvPowerSeries.coeff_monomial,
    apply_ite (MvPowerSeries.coeff v), map_zero, hsplit]
  split_ifs <;> simp_all

private theorem curry_C {B S : Type*} (c : ℂ) :
    sumCurryHom B S (MvPowerSeries.C c) = MvPowerSeries.C (MvPowerSeries.C c) := by
  simpa only [Finsupp.sumElim_zero_zero, MvPowerSeries.monomial_zero_eq_C_apply] using
    curry_monomial (0 : B →₀ ℕ) (0 : S →₀ ℕ) c

private theorem curry_Xl {B S : Type*} (b : B) :
    sumCurryHom B S (MvPowerSeries.X (Sum.inl b)) = MvPowerSeries.C (MvPowerSeries.X b) := by
  simpa only [Finsupp.sumElim_single_zero, MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.X] using curry_monomial (Finsupp.single b 1) (0 : S →₀ ℕ) 1

private theorem curry_Xr {B S : Type*} (s : S) :
    sumCurryHom B S (MvPowerSeries.X (Sum.inr s)) = MvPowerSeries.X s := by
  simpa only [Finsupp.sumElim_zero_single, MvPowerSeries.monomial_zero_eq_C_apply,
    map_one, MvPowerSeries.X] using curry_monomial (0 : B →₀ ℕ) (Finsupp.single s 1) 1

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Free (p d m : Nat) := (Fin p ⊕ Fin d) ⊕ Option (Fin m)

private def sourceDen (p d m : Nat) (R : ℝ) : MvPowerSeries (Free p d m) ℂ :=
  1 - MvPowerSeries.C ((R : ℂ)⁻¹) * ∑ x : Free p d m, MvPowerSeries.X x

/-- The literal full-variable geometric series on base, time, and m states. -/
def sourceGeometric (p d m : Nat) (M R : ℝ) :
    MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ :=
  MvPowerSeries.C (M : ℂ) *
    (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      ∑ x : (Fin p ⊕ Fin d) ⊕ Option (Fin m), MvPowerSeries.X x)⁻¹

private theorem sourceDen_const (p d m : Nat) (R : ℝ) :
    MvPowerSeries.constantCoeff (sourceDen p d m R) = 1 := by
  simp only [sourceDen, map_sub, map_one, map_mul, map_sum,
    MvPowerSeries.constantCoeff_X, Finset.sum_const_zero, mul_zero, sub_zero]

private theorem sourceGeometric_cleared (p d m : Nat) (M R : ℝ) :
    sourceDen p d m R * sourceGeometric p d m M R = MvPowerSeries.C (M : ℂ) := by
  have hi := MvPowerSeries.mul_inv_cancel (sourceDen p d m R)
    (by rw [sourceDen_const]; exact one_ne_zero)
  change sourceDen p d m R * (MvPowerSeries.C (M : ℂ) * (sourceDen p d m R)⁻¹) = _
  calc
    _ = MvPowerSeries.C (M : ℂ) *
        (sourceDen p d m R * (sourceDen p d m R)⁻¹) := by ring
    _ = _ := by rw [hi, mul_one]

/-- The native full-variable geometric series has exactly the original
multinomial/R^degree Cauchy coefficients. Only the genuine R→C ring hom is used. -/
theorem coeff_source_geometric (p d m : Nat) (M R : ℝ) (hR : 0 < R)
    (a : ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) →₀ ℕ) :
    MvPowerSeries.coeff a (sourceGeometric p d m M R) =
      ((M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k) : ℝ) : ℂ) := by
  let E : MvPowerSeries (Free p d m) ℝ :=
    fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)
  let H : MvPowerSeries (Free p d m) ℝ →+* MvPowerSeries (Free p d m) ℂ :=
    MvPowerSeries.map (algebraMap ℝ ℂ)
  have hlin : ((∑ x : Free p d m, MvPolynomial.X x : MvPolynomial (Free p d m) ℝ) :
      MvPowerSeries (Free p d m) ℝ) = ∑ x : Free p d m, MvPowerSeries.X x := by
    let K : MvPolynomial (Free p d m) ℝ →+* MvPowerSeries (Free p d m) ℝ :=
      MvPolynomial.coeToMvPowerSeries.ringHom
    simpa only [K, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X] using
      map_sum K (fun x : Free p d m => MvPolynomial.X x) Finset.univ
  have hr := geometric_coefficients_cleared_identity (σ := Free p d m) M R hR
  rw [hlin] at hr
  have hinv : algebraMap ℝ ℂ (R⁻¹) = (R : ℂ)⁻¹ := by
    change ((R⁻¹ : ℝ) : ℂ) = (R : ℂ)⁻¹
    exact Complex.ofReal_inv R
  have hreal : algebraMap ℝ ℂ M = (M : ℂ) := rfl
  let denR : MvPowerSeries (Free p d m) ℝ :=
    1 - MvPowerSeries.C (R⁻¹) *
      ∑ x : Free p d m, MvPowerSeries.X x
  have hReal : denR * E = (MvPowerSeries.C M : MvPowerSeries (Free p d m) ℝ) := by
    change Mul.mul (α := MvPowerSeries (Free p d m) ℝ) denR E =
      (MvPowerSeries.C M : MvPowerSeries (Free p d m) ℝ)
    exact hr
  have hHC (r : ℝ) : H (MvPowerSeries.C r) =
      (MvPowerSeries.C (algebraMap ℝ ℂ r) : MvPowerSeries (Free p d m) ℂ) := by
    change MvPowerSeries.map (algebraMap ℝ ℂ)
      (MvPowerSeries.C r : MvPowerSeries (Free p d m) ℝ) = _
    exact MvPowerSeries.map_C (algebraMap ℝ ℂ) r
  have hHX (x : Free p d m) : H (MvPowerSeries.X x) =
      (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℂ) := by
    change MvPowerSeries.map (algebraMap ℝ ℂ)
      (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℝ) = _
    exact MvPowerSeries.map_X (algebraMap ℝ ℂ) x
  have hHsum : H (∑ x : Free p d m,
      (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℝ)) =
      ∑ x : Free p d m, (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℂ) := by
    calc
      _ = ∑ x : Free p d m, H (MvPowerSeries.X x) := map_sum H _ _
      _ = _ := Finset.sum_congr rfl (fun x _ => hHX x)
  have hHDen : H denR = sourceDen p d m R := by
    change H (1 - MvPowerSeries.C (R⁻¹) *
        ∑ x : Free p d m, (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℝ)) =
      1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
        ∑ x : Free p d m, (MvPowerSeries.X x : MvPowerSeries (Free p d m) ℂ)
    rw [map_sub H, map_one H, map_mul H, hHC, hHsum, hinv]
  have he : sourceDen p d m R * H E = MvPowerSeries.C (M : ℂ) := by
    calc
      _ = H denR * H E :=
        congrArg (fun D : MvPowerSeries (Free p d m) ℂ => D * H E) hHDen.symm
      _ = H (denR * E) := (map_mul H denR E).symm
      _ = H (MvPowerSeries.C M) := congrArg H hReal
      _ = MvPowerSeries.C (algebraMap ℝ ℂ M) := hHC M
      _ = MvPowerSeries.C (M : ℂ) :=
        congrArg (fun z : ℂ => (MvPowerSeries.C z : MvPowerSeries (Free p d m) ℂ)) hreal
  have hn : sourceDen p d m R ≠ 0 := by
    intro hz
    have hh := congrArg MvPowerSeries.constantCoeff hz
    rw [sourceDen_const, map_zero] at hh
    exact one_ne_zero hh
  have hEq : sourceGeometric p d m M R = H E :=
    mul_left_cancel₀ hn ((sourceGeometric_cleared p d m M R).trans he.symm)
  rw [hEq]
  change MvPowerSeries.coeff a (MvPowerSeries.map (algebraMap ℝ ℂ) E) = _
  rw [MvPowerSeries.coeff_map]
  rfl

private def valueInput {p d : Nat} (m : Nat)
    (U : PowerSeries (MvPowerSeries (Base p d) ℂ)) :
    Option (Fin m) → PowerSeries (MvPowerSeries (Base p d) ℂ)
  | none => PowerSeries.X
  | some _ => U

private theorem valueInput_hasSubst {p d m : Nat}
    (U : PowerSeries (MvPowerSeries (Base p d) ℂ)) (hU : PowerSeries.constantCoeff U = 0) :
    MvPowerSeries.HasSubst (valueInput m U) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (valueInput m U s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some _ => exact hU

/-- The actual full geometric series, coefficient-curried and then state-
substituted in the normal PowerSeries backend. Every state receives the same
actual radial lift of C, and all parameter/spatial coefficients are retained. -/
def stateGeometricProfile (p d m : Nat) (M R : ℝ) (C : MvPowerSeries (Fin 2) ℂ) :
    PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
  MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℂ)
    (fun s : Option (Fin m) => match s with
      | none => PowerSeries.X
      | some _ => timeRadialLift (Fin p ⊕ Fin d) C)
    (sumCurryHom (Fin p ⊕ Fin d) (Option (Fin m)) (sourceGeometric p d m M R))

private def timeDen {B : Type*} [Fintype B] (R : ℝ) (q : Nat)
    (U : PowerSeries (MvPowerSeries B ℂ)) : PowerSeries (MvPowerSeries B ℂ) :=
  1 - PowerSeries.C (MvPowerSeries.C ((R : ℂ)⁻¹)) *
    (PowerSeries.X + PowerSeries.C (baseLinear B) +
      PowerSeries.C (MvPowerSeries.C (q : ℂ)) * U)

private theorem timeLift_den {B : Type*} [Fintype B] (R : ℝ) (q : Nat)
    (C : MvPowerSeries (Fin 2) ℂ) :
    timeLiftHom B (1 - scalarLinear R q C) = timeDen R q (timeRadialLift B C) := by
  simp only [scalarLinear, map_sub, map_one, map_mul, map_add, timeLift_C,
    timeLift_X0, timeLift_X1]
  simp only [timeLiftHom_apply, timeDen]

private theorem timeLift_initial {B : Type*} [Fintype B] (C : MvPowerSeries (Fin 2) ℂ)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0) :
    PowerSeries.constantCoeff (timeRadialLift B C) = 0 := by
  apply MvPowerSeries.ext
  intro a
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff a (PowerSeries.coeff 0
    (MvPowerSeries.optionEquivLeft B ℂ (normalRadialLift B C))) = 0
  rw [coeff_normal_radial_profile, hrow, mul_zero]

private theorem timeDen_ne_zero {B : Type*} [Fintype B] (R : ℝ) (q : Nat)
    (U : PowerSeries (MvPowerSeries B ℂ)) (hU : PowerSeries.constantCoeff U = 0) :
    timeDen R q U ≠ 0 := by
  intro hz
  have hh := congrArg (fun W : PowerSeries (MvPowerSeries B ℂ) =>
    MvPowerSeries.constantCoeff (PowerSeries.constantCoeff W)) hz
  have hb : MvPowerSeries.constantCoeff (baseLinear B) = 0 := by
    rw [baseLinear_sum]
    simp only [map_sum, MvPowerSeries.constantCoeff_X, Finset.sum_const_zero]
  have hleft : MvPowerSeries.constantCoeff
      (PowerSeries.constantCoeff (timeDen R q U)) = 1 := by
    simp only [timeDen, map_sub, map_one, map_mul, map_add,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hU, mul_zero,
      add_zero, zero_add, MvPowerSeries.constantCoeff_C, hb, mul_zero, sub_zero]
  rw [hleft, map_zero, map_zero] at hh
  exact one_ne_zero hh

/-- The geometric state substitution is the same scalar q=m rational profile,
then actual radial lifting. This is a cleared-equation proof with actual
coefficient curry and subst; native inverse/subst commutation is not assumed. -/
theorem geometric_state_substitution (p d m : Nat) (M R : ℝ)
    (C : MvPowerSeries (Fin 2) ℂ)
    (hC0 : MvPowerSeries.constantCoeff C = 0)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0) :
    stateGeometricProfile p d m M R C =
      timeRadialLift (Fin p ⊕ Fin d) (scalarGeometric M R m C) := by
  let U : PowerSeries (MvPowerSeries (Base p d) ℂ) :=
    timeRadialLift (Base p d) C
  have hU : PowerSeries.constantCoeff U = 0 := timeLift_initial C hrow
  let H : MvPowerSeries (Free p d m) ℂ →+*
      MvPowerSeries (Option (Fin m)) (MvPowerSeries (Base p d) ℂ) :=
    sumCurryHom (Base p d) (Option (Fin m))
  have ha : MvPowerSeries.HasSubst (valueInput (p := p) (d := d) m U) :=
    valueInput_hasSubst (p := p) (d := d) (m := m) U hU
  let J : MvPowerSeries (Option (Fin m)) (MvPowerSeries (Base p d) ℂ) →ₐ[
      MvPowerSeries (Base p d) ℂ] PowerSeries (MvPowerSeries (Base p d) ℂ) :=
    MvPowerSeries.substAlgHom (R := MvPowerSeries (Base p d) ℂ) ha
  have hDen : J (H (sourceDen p d m R)) = timeDen R m U := by
    simp only [H, sourceDen, map_sub, map_one, map_mul, map_add, map_sum,
      Fintype.sum_sum_type, Fintype.sum_option, curry_C, curry_Xl, curry_Xr]
    simp only [J, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X ha, valueInput]
    have hcast : (m : PowerSeries (MvPowerSeries (Base p d) ℂ)) =
        PowerSeries.C (MvPowerSeries.C (m : ℂ)) := by simp
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcast]
    have hbase :
        (∑ x : Fin p, (MvPowerSeries.X (Sum.inl x) : MvPowerSeries (Base p d) ℂ)) +
          (∑ x : Fin d, (MvPowerSeries.X (Sum.inr x) : MvPowerSeries (Base p d) ℂ)) =
        baseLinear (Base p d) := by
      rw [baseLinear_sum, Fintype.sum_sum_type]
    rw [← map_sum, ← map_sum, ← map_add, hbase]
    simp only [timeDen, PowerSeries.C_apply]
    ring
  have hConst : J (H (MvPowerSeries.C (M : ℂ))) =
      PowerSeries.C (MvPowerSeries.C (M : ℂ)) := by
    simp only [H, curry_C, J, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, PowerSeries.C_apply]
  have hSource := congrArg (fun F => J (H F)) (sourceGeometric_cleared p d m M R)
  rw [map_mul, map_mul, hDen, hConst] at hSource
  have hSourceValue : J (H (sourceGeometric p d m M R)) =
      stateGeometricProfile p d m M R C := by
    simp only [J, H, MvPowerSeries.substAlgHom_apply]
    rfl
  rw [hSourceValue] at hSource
  have hTarget := congrArg (timeLiftHom (Base p d))
    (scalarGeometric_cleared M R m hC0)
  rw [map_mul, timeLift_den, timeLiftHom_apply, timeLift_C] at hTarget
  exact mul_left_cancel₀ (timeDen_ne_zero R m U hU) (hSource.trans hTarget.symm)

/-- The same state-substituted geometric profile is coefficientwise dominated
by the original lambda=m+d*m profile. The statement retains every normal
coefficient and every parameter/spatial multiindex, including empty bases. -/
theorem state_geometric_weight_comparison (p d m : Nat) (M R : ℝ)
    (hM : 0 < M) (hR : 0 < R) (C : MvPowerSeries (Fin 2) ℂ)
    (hC0 : MvPowerSeries.constantCoeff C = 0)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0)
    (hC : ∀ a, NonnegativeCoefficient (MvPowerSeries.coeff a C))
    (n : Nat) (a : (Fin p ⊕ Fin d) →₀ ℕ) :
    NonnegativeCoefficient (MvPowerSeries.coeff a (PowerSeries.coeff n
      (stateGeometricProfile p d m M R C))) ∧
    NonnegativeCoefficient (MvPowerSeries.coeff a (PowerSeries.coeff n
      (timeRadialLift (Fin p ⊕ Fin d) (scalarGeometric M R (m + d * m) C)))) ∧
    MvPowerSeries.coeff a (PowerSeries.coeff n (stateGeometricProfile p d m M R C)) ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n
        (timeRadialLift (Fin p ⊕ Fin d) (scalarGeometric M R (m + d * m) C))) := by
  simp only [geometric_state_substitution p d m M R C hC0 hrow,
    timeRadialLift, coeff_normal_radial_profile]
  have h := scalar_geometric_weight_comparison M R d m hM hR C hC0 hC
    (Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ k => k))))
  have ha : (0 : ℂ) ≤ (a.multinomial : ℂ) := Nat.cast_nonneg _
  exact ⟨(nonnegative_iff _).mpr (mul_nonneg ha ((nonnegative_iff _).mp h.1)),
    (nonnegative_iff _).mpr (mul_nonneg ha ((nonnegative_iff _).mp h.2.1)),
    mul_le_mul_of_nonneg_left h.2.2 ha⟩

private theorem canonical_exists {N : Nat} (f : (Fin N → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f 0) : ∃ C, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hc, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1 (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun p hp a => hc 0 p hp a⟩

private theorem canonical_const_eq {N : Nat} (c : ℂ) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor (fun _ => c) C) : C = MvPowerSeries.C c := by
  classical
  apply MvPowerSeries.ext
  intro a
  by_cases ha : a = 0
  · subst a
    rw [canonical_zero_coefficient (analyticAt_const (v := c)) hC]
    simp
  · rw [hC (constFormalMultilinearSeries ℂ (Fin N → ℂ) c) hasFPowerSeriesAt_const a]
    have hd : a.sum (fun _ k => k) ≠ 0 := by
      change a.degree ≠ 0
      exact (Finsupp.degree_eq_zero_iff a).not.mpr ha
    simp only [constFormalMultilinearSeries_apply_of_nonzero hd, zero_apply,
      ite_self, Finset.sum_const_zero, MvPowerSeries.coeff_C, ite_eq_right ha]

private theorem canonical_const {N : Nat} (c : ℂ) :
    IsCanonicalTaylor (fun _ : Fin N → ℂ => c) (MvPowerSeries.C c) := by
  obtain ⟨C, hC⟩ := canonical_exists (fun _ : Fin N → ℂ => c) analyticAt_const
  rw [← canonical_const_eq c hC]
  exact hC

private theorem canonical_germ {N : Nat} {f g : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hfg : f =ᶠ[𝓝 0] g)
    {C D : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (hD : IsCanonicalTaylor g D) : C = D := by
  obtain ⟨p, hp⟩ := hf
  apply MvPowerSeries.ext
  intro a
  rw [hC p hp a, hD p (hp.congr hfg) a]

/-- The rational profile is the canonical Taylor series of the ordinary
rational function evaluated at the same actual analytic germ f. -/
theorem canonical_scalar_geometric {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (M R : ℝ) (q : Nat)
    (C : MvPowerSeries (Fin 2) ℂ) (hC : IsCanonicalTaylor f C) :
    IsCanonicalTaylor
      (fun x : Fin 2 → ℂ => (M : ℂ) /
        (1 - (x 0 + x 1 + (q : ℂ) * f x) / (R : ℂ)))
      (scalarGeometric M R q C) := by
  let D : (Fin 2 → ℂ) → ℂ :=
    fun x => CKScalarMajorant.denominator R 0 q (x 0, x 1) (f x)
  let G : (Fin 2 → ℂ) → ℂ := fun x => (M : ℂ) / D x
  have hD : AnalyticAt ℂ D 0 := by
    change AnalyticAt ℂ
      (fun x : Fin 2 → ℂ => 1 -
        (x 0 + x 1 + CKScalarMajorant.stateWeight 0 q * f x) / (R : ℂ)) 0
    exact analyticAt_const.sub
      (((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt 0).add
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt 0)).add
          (analyticAt_const.mul hf)).div_const)
  have hD0 : D 0 = 1 := by
    simp only [D, CKScalarMajorant.denominator, Pi.zero_apply, hf0, mul_zero,
      add_zero, zero_div, sub_zero]
  have hDne : D 0 ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hG : AnalyticAt ℂ G 0 := analyticAt_const.div hD hDne
  obtain ⟨Cd, hCd⟩ := canonical_exists D hD
  obtain ⟨Cg, hCg⟩ := canonical_exists G hG
  have hNum : IsCanonicalTaylor
      (fun x : Fin 2 → ℂ => (M : ℂ) * (1 + CKScalarMajorant.derivativeWeight 0 q *
        fderiv ℂ f x (Pi.single 1 1))) (MvPowerSeries.C (M : ℂ)) := by
    simpa only [CKScalarMajorant.derivativeWeight, Nat.zero_mul, Nat.cast_zero,
      zero_mul, add_zero, mul_one] using! canonical_const (N := 2) (M : ℂ)
  have hDen := (canonical_denominator_numerator hf M R 0 q hC hCd hNum).1
  have hDen' : Cd = 1 - scalarLinear R q C := by
    simpa only [scalarLinear, CKScalarMajorant.stateWeight, CKScalarMajorant.derivativeWeight,
      Nat.zero_mul, Nat.cast_zero, add_zero] using hDen
  obtain ⟨P, hP⟩ := canonical_exists (D * G) (hD.mul hG)
  have hNear : D * G =ᶠ[𝓝 0] (fun _ => (M : ℂ)) := by
    filter_upwards [hD.continuousAt.eventually_ne hDne] with x hx
    change D x * ((M : ℂ) / D x) = (M : ℂ)
    rw [div_eq_mul_inv]
    calc
      _ = (M : ℂ) * (D x * (D x)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx, mul_one]
  have hPeq := canonical_germ (hD.mul hG) hNear hP (canonical_const (M : ℂ))
  have hMul : Cd * Cg = MvPowerSeries.C (M : ℂ) := by
    apply MvPowerSeries.ext
    intro a
    rw [MvPowerSeries.coeff_mul, ← canonical_function_product hD hG hCd hCg hP a, hPeq]
  rw [hDen'] at hMul
  have hC0 : MvPowerSeries.constantCoeff C = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, canonical_zero_coefficient hf hC, hf0]
  have hNZ : 1 - scalarLinear R q C ≠ 0 := by
    intro hz
    have hh := congrArg MvPowerSeries.constantCoeff hz
    rw [map_sub, map_one, scalarLinear_zero R q hC0, sub_zero, map_zero] at hh
    exact one_ne_zero hh
  have heq : Cg = scalarGeometric M R q C :=
    mul_left_cancel₀ hNZ (hMul.trans (scalarGeometric_cleared M R q hC0).symm)
  rw [← heq]
  simpa only [G, D, CKScalarMajorant.denominator, CKScalarMajorant.stateWeight,
    CKScalarMajorant.derivativeWeight, Nat.zero_mul, Nat.cast_zero, add_zero] using! hCg

private theorem joint_nonnegative {C : MvPowerSeries (Fin 2) ℂ}
    (h : ∀ n b, NonnegativeCoefficient
      (MvPowerSeries.coeff b (PowerSeries.coeff n (normalCurry C)))) :
    ∀ a, NonnegativeCoefficient (MvPowerSeries.coeff a C) := by
  intro a
  let b : (Fin 0 ⊕ Fin 1) →₀ ℕ := Finsupp.embDomain
    (Function.Embedding.inr : Fin 1 ↪ (Fin 0 ⊕ Fin 1)) (Finsupp.tail a)
  have ht : Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn = Finsupp.tail a :=
    Finsupp.comapDomain_embDomain
      (Function.Embedding.inr : Fin 1 ↪ (Fin 0 ⊕ Fin 1)) (Finsupp.tail a)
  have ha := h (a 0) b
  rw [coeff_normalCurry, ht, Finsupp.cons_tail] at ha
  exact ha

private theorem normal_initial_row {C : MvPowerSeries (Fin 2) ℂ}
    (h : PowerSeries.constantCoeff (normalCurry C) = 0) :
    ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0 := by
  intro k
  let b : (Fin 0 ⊕ Fin 1) →₀ ℕ := Finsupp.embDomain
    (Function.Embedding.inr : Fin 1 ↪ (Fin 0 ⊕ Fin 1)) (Finsupp.single (0 : Fin 1) k)
  have ht : Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn = Finsupp.single (0 : Fin 1) k :=
    Finsupp.comapDomain_embDomain
      (Function.Embedding.inr : Fin 1 ↪ (Fin 0 ⊕ Fin 1)) (Finsupp.single (0 : Fin 1) k)
  have hb : MvPowerSeries.coeff b (PowerSeries.coeff 0 (normalCurry C)) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]
  rw [coeff_normalCurry, ht] at hb
  exact hb

/-- The geometric q=m state substitution and original lambda=m+d*m profile
are attached to the same actual analytic nu and its same canonical C. Its
ordinary normal formal equation is retained; full U<=nu induction is absent. -/
theorem exists_actual_geometric_state_majorant (M R : ℝ) (d m : Nat)
    (hM : 0 < M) (hR : 0 < R) :
    ∃ (v : (ℂ × ℂ) → ℂ) (r : ℝ) (C : MvPowerSeries (Fin 2) ℂ),
      0 < r ∧ v 0 = 0 ∧ AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
      (∀ a, NonnegativeCoefficient (MvPowerSeries.coeff a C)) ∧
      MvPowerSeries.constantCoeff C = 0 ∧
      (∀ k, MvPowerSeries.coeff
        (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0) ∧
      PowerSeries.constantCoeff (normalCurry C) = 0 ∧
      PowerSeries.derivative (normalCurry C) = CKFormalNormalRecursion.formalRhs
        (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d m)
        (fun _ : Fin 1 => normalCurry C) 0 ∧
      IsCanonicalTaylor
        (fun x : Fin 2 → ℂ => CKScalarMajorant.G M R d m (x 0, x 1) (v (x 0, x 1)))
        (scalarGeometric M R (m + d * m) C) ∧
      (∀ p n (a : (Fin p ⊕ Fin d) →₀ ℕ),
        NonnegativeCoefficient (MvPowerSeries.coeff a (PowerSeries.coeff n
          (stateGeometricProfile p d m M R C))) ∧
        NonnegativeCoefficient (MvPowerSeries.coeff a (PowerSeries.coeff n
          (timeRadialLift (Fin p ⊕ Fin d) (scalarGeometric M R (m + d * m) C)))) ∧
        MvPowerSeries.coeff a (PowerSeries.coeff n (stateGeometricProfile p d m M R C)) ≤
          MvPowerSeries.coeff a (PowerSeries.coeff n
            (timeRadialLift (Fin p ⊕ Fin d) (scalarGeometric M R (m + d * m) C)))) := by
  obtain ⟨v, r, C, hr, hv0, hv, hinit, hC, h0, he, _hrec, hn⟩ :=
    exists_actual_canonical_scalar_recurrence M R d m hM hR
  have hNN := joint_nonnegative hn
  let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
  have hf : AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (x 0, x 1)) 0 := by
    change AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (L x)) 0
    simpa only [map_zero] using!
      (hv 0 (Metric.mem_ball_self hr)).comp
        (f := fun x : Fin 2 → ℂ => L x) (L.analyticAt 0)
  have hf0 : (fun x : Fin 2 → ℂ => v (x 0, x 1)) 0 = 0 := by
    change v 0 = 0
    exact hv0
  have hC0 : MvPowerSeries.constantCoeff C = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      canonical_zero_coefficient hf hC]
    exact hf0
  have hrow := normal_initial_row h0
  have hG := canonical_scalar_geometric hf hf0 M R (m + d * m) C hC
  have hActualG : IsCanonicalTaylor
      (fun x : Fin 2 → ℂ => CKScalarMajorant.G M R d m (x 0, x 1) (v (x 0, x 1)))
      (scalarGeometric M R (m + d * m) C) := by
    simpa only [CKScalarMajorant.G, CKScalarMajorant.denominator,
      CKScalarMajorant.stateWeight, CKScalarMajorant.derivativeWeight, Nat.cast_add] using! hG
  exact ⟨v, r, C, hr, hv0, hv, hinit, hC, hNN, hC0, hrow, h0, he, hActualG,
    fun p n a => state_geometric_weight_comparison p d m M R hM hR C hC0 hrow hNN n a⟩

end ProjectiveTwistorEinsteinGerms.CKGeometricStateMajorant

/-! Simultaneous normal-time coefficient majorization and real coefficient reconstruction. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CKQuasilinearNormalInduction

open scoped BigOperators
open CKQuasilinearMajorantDomination

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Slots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))

/-- Coefficientwise real part, as an actual function, with no multiplicative
structure on the operation asserted. -/
def realCoefficients {B : Type*} (f : MvPowerSeries B ℂ) : MvPowerSeries B ℝ :=
  fun a => (MvPowerSeries.coeff a f).re

/-- The outer normal variable and every inner multiindex are retained. -/
def realNormalCoefficients {B : Type*}
    (U : PowerSeries (MvPowerSeries B ℂ)) : PowerSeries (MvPowerSeries B ℝ) :=
  PowerSeries.mk fun n => realCoefficients (PowerSeries.coeff n U)

/-- Exact normal/base coefficient evaluation of the actual realification. -/
theorem coeff_realNormalCoefficients {B : Type*}
    (U : PowerSeries (MvPowerSeries B ℂ)) (n : Nat) (a : B →₀ Nat) :
    MvPowerSeries.coeff a (PowerSeries.coeff n (realNormalCoefficients U)) =
      (MvPowerSeries.coeff a (PowerSeries.coeff n U)).re := by
  rw [realNormalCoefficients, PowerSeries.coeff_mk, MvPowerSeries.coeff_apply]
  rfl

/-- Realification of an initialized actual complex profile with real
nonnegative coefficients. The legitimate ring map goes from R to C. -/
theorem real_normal_coefficients_of_nonnegative {B : Type*}
    (U : PowerSeries (MvPowerSeries B ℂ))
    (h0 : PowerSeries.constantCoeff U = 0)
    (hU : ∀ n a, CKFormalPositiveCoefficients.NonnegativeCoefficient
      (MvPowerSeries.coeff a (PowerSeries.coeff n U))) :
    PowerSeries.constantCoeff (realNormalCoefficients U) = 0 ∧
    PowerSeries.map (MvPowerSeries.map (σ := B) Complex.ofRealHom)
      (realNormalCoefficients U) = U ∧
    (∀ n a, 0 ≤ MvPowerSeries.coeff a
      (PowerSeries.coeff n (realNormalCoefficients U))) ∧
    (∀ n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n U)‖ =
      MvPowerSeries.coeff a (PowerSeries.coeff n (realNormalCoefficients U))) := by
  have hreal (n : Nat) (a : B →₀ Nat) :
      (((MvPowerSeries.coeff a (PowerSeries.coeff n U)).re : ℝ) : ℂ) =
        MvPowerSeries.coeff a (PowerSeries.coeff n U) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using (hU n a).1.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply MvPowerSeries.ext
    intro a
    change (MvPowerSeries.coeff a (PowerSeries.coeff 0 U)).re =
      MvPowerSeries.coeff a 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
    rfl
  · apply PowerSeries.ext
    intro n
    apply MvPowerSeries.ext
    intro a
    simp only [PowerSeries.coeff_map, realNormalCoefficients, PowerSeries.coeff_mk,
      MvPowerSeries.coeff_apply]
    exact hreal n a
  · intro n a
    rw [coeff_realNormalCoefficients]
    exact (hU n a).2
  · intro n a
    rw [coeff_realNormalCoefficients]
    calc
      _ = ‖(((MvPowerSeries.coeff a (PowerSeries.coeff n U)).re : ℝ) : ℂ)‖ :=
        congrArg norm (hreal n a).symm
      _ = _ := Complex.norm_of_nonneg (hU n a).2

private def realSpatialDerivative {p d : Nat} (a : Fin d)
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ)) :
    PowerSeries (MvPowerSeries (Base p d) ℝ) :=
  PowerSeries.mk fun n =>
    MvPowerSeries.pderiv (Sum.inr a) (PowerSeries.coeff n V)

private def realJet {p d m : Nat}
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ)) :
    Slots d m → PowerSeries (MvPowerSeries (Base p d) ℝ)
  | none => PowerSeries.X
  | some (Sum.inl _) => V
  | some (Sum.inr (_, a)) => realSpatialDerivative a V

/-- Actual real geometric comparison RHS, with one copy of V in every state
slot and its actual spatial partial in every corresponding gradient slot.
The source coefficients are the literal geometric formula, not a field. -/
def geometricNormalRhs (p d m : Nat) (M R : ℝ)
    (V : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℝ)) (i : Fin m) :
    PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℝ) :=
  MvPowerSeries.subst (R := MvPowerSeries (Fin p ⊕ Fin d) ℝ)
    (fun s : Option (Fin m ⊕ (Fin m × Fin d)) => match s with
      | none => PowerSeries.X
      | some (Sum.inl _) => V
      | some (Sum.inr (_, a)) => PowerSeries.mk fun n =>
          MvPowerSeries.pderiv (Sum.inr a) (PowerSeries.coeff n V))
    (fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a)
      (literalQuasilinear p d m
        (fun _ => (fun b => M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k)))
        (fun _ _ _ => (fun b => M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k))) i))

private theorem complexJet_hasSubst {p d m : Nat}
    (u : Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    MvPowerSeries.HasSubst (CKFormalNormalRecursion.jetInput u) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (CKFormalNormalRecursion.jetInput u s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact h0 i
    | inr ij =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [CKFormalNormalRecursion.jetInput,
        CKFormalNormalRecursion.spatialDerivative, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 ij.1, map_zero]

private theorem realJet_hasSubst {p d m : Nat}
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ))
    (h0 : PowerSeries.constantCoeff V = 0) :
    MvPowerSeries.HasSubst (realJet (m := m) V) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (realJet (m := m) V s) = 0
  cases s with
  | none => exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl _ => exact h0
    | inr ij =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [realJet, realSpatialDerivative, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]

private theorem X_majorized {B : Type*} (n : Nat) :
    CoefficientMajorized
      (PowerSeries.coeff n (PowerSeries.X : PowerSeries (MvPowerSeries B ℂ)))
      (PowerSeries.coeff n (PowerSeries.X : PowerSeries (MvPowerSeries B ℝ))) := by
  classical
  intro a
  by_cases hn : n = 1
  · subst n
    by_cases ha : a = 0 <;>
      simp [PowerSeries.coeff_X, MvPowerSeries.coeff_one, ha]
  · simp [PowerSeries.coeff_X, hn]

private theorem jet_majorized_below {p d m k : Nat}
    (u : Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ))
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ))
    (h : ∀ i n, n < k → CoefficientMajorized
      (PowerSeries.coeff n (u i)) (PowerSeries.coeff n V)) :
    ∀ s n, n < k → CoefficientMajorized
      (PowerSeries.coeff n (CKFormalNormalRecursion.jetInput u s))
      (PowerSeries.coeff n (realJet (m := m) V s)) := by
  intro s n hn
  cases s with
  | none => exact X_majorized n
  | some s =>
    cases s with
    | inl i => exact h i n hn
    | inr ij =>
      simpa only [CKFormalNormalRecursion.jetInput,
        CKFormalNormalRecursion.spatialDerivative, realJet,
        realSpatialDerivative, PowerSeries.coeff_mk] using
          coefficient_majorized_pderiv (Sum.inr ij.2) (h ij.1 n hn)

private theorem truncated_majorized {B : Type*} (k : Nat)
    (f : PowerSeries (MvPowerSeries B ℂ))
    (g : PowerSeries (MvPowerSeries B ℝ))
    (h : ∀ n, n < k → CoefficientMajorized
      (PowerSeries.coeff n f) (PowerSeries.coeff n g)) :
    NestedCoefficientMajorized ((f.truncTotal k).toMvPowerSeries)
      ((g.truncTotal k).toMvPowerSeries) := by
  classical
  intro a
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe]
  by_cases ha : a.degree < k
  · rw [MvPowerSeries.coeff_truncTotal f ha,
      MvPowerSeries.coeff_truncTotal g ha]
    have hd : a.degree = a () := by
      rw [Finsupp.degree_eq_sum]
      simp
    have hh := h (a ()) (by simpa only [hd] using ha)
    simpa only [
      PowerSeries.coeff_def (R := MvPowerSeries B ℂ) (s := a) (n := a ()) rfl,
      PowerSeries.coeff_def (R := MvPowerSeries B ℝ) (s := a) (n := a ()) rfl] using hh
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero f (Nat.le_of_not_gt ha),
      MvPowerSeries.coeff_truncTotal_eq_zero g (Nat.le_of_not_gt ha)]
    intro b
    simp only [map_zero, norm_zero, le_refl]

private theorem coeff_subst_truncated {A σ : Type*} [CommRing A]
    (f : MvPowerSeries σ A) {a : σ → PowerSeries A}
    (ha : MvPowerSeries.HasSubst a) (n : Nat) :
    PowerSeries.coeff n (MvPowerSeries.subst (R := A) a f) =
      PowerSeries.coeff n (MvPowerSeries.subst (R := A)
        (fun s => ((a s).truncTotal (n + 1)).toMvPowerSeries) f) := by
  have h := MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
    (f := f) (k := n + 1) (x := fun _ => n + 1) ha (fun _ => le_rfl)
  have hd : (Finsupp.single () n).degree < n + 1 := by
    simpa only [Finsupp.degree_single] using Nat.lt_succ_self n
  have hc := congrArg
    (fun Q : MvPolynomial Unit A => Q.coeff (Finsupp.single () n)) h
  rw [MvPowerSeries.coeff_truncTotal _ hd,
    MvPowerSeries.coeff_truncTotal _ hd] at hc
  exact hc

private theorem rhs_coefficient_majorized {p d m : Nat} (M R : ℝ)
    (F0 : Fin m → MvPowerSeries ((Base p d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Base p d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k))
    (u : Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ))
    (hV0 : PowerSeries.constantCoeff V = 0) (n : Nat)
    (hu : ∀ i r, r < n + 1 → CoefficientMajorized
      (PowerSeries.coeff r (u i)) (PowerSeries.coeff r V)) (i : Fin m) :
    CoefficientMajorized
      (PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
        (literalQuasilinear p d m F0 A) u i))
      (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) := by
  let F := literalQuasilinear p d m F0 A
  let G := literalQuasilinear p d m
    (fun _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)))
    (fun _ _ _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)))
  let a := CKFormalNormalRecursion.jetInput u
  let b := realJet (m := m) V
  have ha : MvPowerSeries.HasSubst a := complexJet_hasSubst u h0
  have hb : MvPowerSeries.HasSubst b := realJet_hasSubst V hV0
  have ht : ∀ s, NestedCoefficientMajorized
      (((a s).truncTotal (n + 1)).toMvPowerSeries)
      (((b s).truncTotal (n + 1)).toMvPowerSeries) := by
    intro s
    exact truncated_majorized (n + 1) (a s) (b s)
      (jet_majorized_below u V hu s)
  let Fc : MvPowerSeries (Slots d m) (MvPowerSeries (Base p d) ℂ) :=
    fun x y => MvPowerSeries.coeff (Finsupp.sumElim y x) (F i)
  let Gc : MvPowerSeries (Slots d m) (MvPowerSeries (Base p d) ℝ) :=
    fun x y => MvPowerSeries.coeff (Finsupp.sumElim y x) (G i)
  have hFG : NestedCoefficientMajorized Fc Gc := by
    intro x y
    exact literal_quasilinear_geometric_majorization p d m M R F0 A hF0 hA i _
  have hcmp := nested_coefficient_majorized_subst
    (ha.truncTotal (x := fun _ => n + 1))
    (hb.truncTotal (x := fun _ => n + 1)) hFG ht
  change CoefficientMajorized
    (PowerSeries.coeff n (MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ) a Fc))
    (PowerSeries.coeff n (MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℝ) b Gc))
  rw [coeff_subst_truncated Fc ha n, coeff_subst_truncated Gc hb n]
  exact hcmp (Finsupp.single () n)

/-- The C/D induction step, conditional only on the explicitly displayed
geometric supersolution inequality for V. This premise has no unknown u in it.
The recurrence of u is the SAME actual formalRhs recurrence. -/
theorem normal_recurrence_majorized_by_geometric_supersolution
    (p d m : Nat) (M R : ℝ)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k))
    (V : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℝ))
    (hV0 : PowerSeries.constantCoeff V = 0)
    (hModel : ∀ i n a, MvPowerSeries.coeff a
      (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) ≤
        ((n + 1 : Nat) : ℝ) * MvPowerSeries.coeff a (PowerSeries.coeff (n + 1) V))
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hrec : ∀ i n, PowerSeries.coeff (n + 1) (u i) =
      algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
        PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
          (literalQuasilinear p d m F0 A) u i)) :
    ∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n V) := by
  have hbound : ∀ n i, CoefficientMajorized
      (PowerSeries.coeff n (u i)) (PowerSeries.coeff n V) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        intro i a
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, h0 i, hV0]
        simp only [map_zero, norm_zero, le_refl]
      | succ n =>
        intro i a
        have hcmp := rhs_coefficient_majorized M R F0 A hF0 hA u h0 V hV0 n
          (fun j r hr => ih r hr j) i a
        rw [hrec i n]
        change ‖MvPowerSeries.coeff a
          (MvPowerSeries.C (((n + 1 : Nat) : ℂ)⁻¹) *
            PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
              (literalQuasilinear p d m F0 A) u i))‖ ≤ _
        rw [MvPowerSeries.coeff_C_mul, norm_mul, norm_inv, Complex.norm_natCast]
        have hn : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by positivity
        calc
          _ ≤ (((n + 1 : Nat) : ℝ)⁻¹) *
              MvPowerSeries.coeff a
                (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) :=
            mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hn.le)
          _ ≤ (((n + 1 : Nat) : ℝ)⁻¹) *
              (((n + 1 : Nat) : ℝ) *
                MvPowerSeries.coeff a (PowerSeries.coeff (n + 1) V)) :=
            mul_le_mul_of_nonneg_left (hModel i n a) (inv_nonneg.mpr hn.le)
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  exact fun i n a => hbound n i a

/-- Apply the preceding induction to the actual formal solution
constructed by FormalNormalRecursion. Existence is not an input field. The
remaining scalar-profile supersolution inequality is kept explicit. -/
theorem existsUnique_majorized_formal_normal_solution
    (p d m : Nat) (M R : ℝ)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k))
    (V : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℝ))
    (hV0 : PowerSeries.constantCoeff V = 0)
    (hModel : ∀ i n a, MvPowerSeries.coeff a
      (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) ≤
        ((n + 1 : Nat) : ℝ) * MvPowerSeries.coeff a (PowerSeries.coeff (n + 1) V)) :
    ∃! u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ),
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs
        (literalQuasilinear p d m F0 A) u i) ∧
      (∀ i n, PowerSeries.coeff (n + 1) (u i) =
        algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
          PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
            (literalQuasilinear p d m F0 A) u i)) ∧
      (∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
        MvPowerSeries.coeff a (PowerSeries.coeff n V)) := by
  obtain ⟨u, hu, huniq⟩ := CKFormalNormalRecursion.existsUnique_formal_normal_solution
    p d m (literalQuasilinear p d m F0 A)
  have hb := normal_recurrence_majorized_by_geometric_supersolution
    p d m M R F0 A hF0 hA V hV0 hModel u hu.1 hu.2.2
  refine ⟨u, ⟨hu.1, hu.2.1, hu.2.2, hb⟩, ?_⟩
  intro v hv
  exact huniq v ⟨hv.1, hv.2.1, hv.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.CKQuasilinearNormalInduction

/-! Same scalar geometric supersolution and actual formal coefficient domination. -/
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CKQuasilinearGeometricSupersolution

open scoped BigOperators ComplexOrder Topology
open CKScalarMajorantRecurrenceIdentification CKGeometricStateMajorant
open CKQuasilinearMajorantDomination CKQuasilinearNormalInduction

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev ScalarBase := Fin 0 ⊕ Fin 1
private abbrev Time (B : Type*) := PowerSeries (MvPowerSeries B ℂ)
private def push (b : Fin 1 →₀ Nat) : ScalarBase →₀ Nat :=
  Finsupp.embDomain (Function.Embedding.inr : Fin 1 ↪ ScalarBase) b
private def pull (b : ScalarBase →₀ Nat) : Fin 1 →₀ Nat :=
  Finsupp.comapDomain Sum.inr b Sum.inr_injective.injOn

private theorem push_pull (b : ScalarBase →₀ Nat) : push (pull b) = b := by
  rw [push, Finsupp.embDomain_inr]
  apply Finsupp.ext
  intro i
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i => rfl

private theorem pull_push (b : Fin 1 →₀ Nat) : pull (push b) = b :=
  Finsupp.comapDomain_embDomain
    (Function.Embedding.inr : Fin 1 ↪ ScalarBase) b

private theorem pull_eq_iff (a : ScalarBase →₀ Nat) (b : Fin 1 →₀ Nat) :
    pull a = b ↔ a = push b := by
  constructor
  · intro h
    exact (push_pull a).symm.trans (congrArg push h)
  · rintro rfl
    exact pull_push b

private theorem normal_injective : Function.Injective normalCurry := by
  intro F G h
  apply MvPowerSeries.ext
  intro a
  have hc := congrArg (fun U : Time ScalarBase =>
    MvPowerSeries.coeff (push (Finsupp.tail a)) (PowerSeries.coeff (a 0) U)) h
  rw [coeff_normalCurry, coeff_normalCurry] at hc
  change MvPowerSeries.coeff (Finsupp.cons (a 0) (pull (push (Finsupp.tail a)))) F =
    MvPowerSeries.coeff (Finsupp.cons (a 0) (pull (push (Finsupp.tail a)))) G at hc
  rw [pull_push, Finsupp.cons_tail] at hc
  exact hc

private theorem normal_monomial (n : Nat) (a : Fin 1 →₀ Nat) (c : ℂ) :
    normalCurry (MvPowerSeries.monomial (Finsupp.cons n a) c) =
      PowerSeries.monomial n (MvPowerSeries.monomial (push a) c) := by
  classical
  apply PowerSeries.ext
  intro k
  apply MvPowerSeries.ext
  intro b
  rw [coeff_normalCurry, MvPowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
  change (if Finsupp.cons k (pull b) = Finsupp.cons n a then c else 0) = _
  simp only [Finsupp.cons_injective2.eq_iff, pull_eq_iff,
    apply_ite (MvPowerSeries.coeff b), map_zero, MvPowerSeries.coeff_monomial]
  split_ifs <;> simp_all

private theorem normal_C (c : ℂ) :
    normalCurry (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c) := by
  simpa only [Finsupp.cons_zero_zero, push, Finsupp.embDomain_zero,
    MvPowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_zero_eq_C_apply] using
      normal_monomial 0 0 c

private theorem normal_X0 : normalCurry (MvPowerSeries.X 0) = PowerSeries.X := by
  have h := normal_monomial 1 0 1
  simpa only [Finsupp.cons_zero_eq_single_zero, ← MvPowerSeries.X_def,
    push, Finsupp.embDomain_zero, MvPowerSeries.monomial_zero_eq_C_apply, map_one,
    PowerSeries.monomial, ← MvPowerSeries.X_def, PowerSeries.X_apply] using h

private theorem normal_X1 : normalCurry (MvPowerSeries.X 1) =
    PowerSeries.C (MvPowerSeries.X (Sum.inr (0 : Fin 1))) := by
  have h := normal_monomial 0 (Finsupp.single (0 : Fin 1) 1) 1
  have hs : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := by decide
  have hi : (Function.Embedding.inr : Fin 1 ↪ ScalarBase) (0 : Fin 1) =
      Sum.inr (0 : Fin 1) := rfl
  simpa only [Finsupp.cons_zero_single_eq_single_succ, ← MvPowerSeries.X_def,
    push, Finsupp.embDomain_single, PowerSeries.monomial_zero_eq_C_apply, hs, hi] using h

private theorem joint_equation (M R : ℝ) (d m : Nat)
    (C : MvPowerSeries (Fin 2) ℂ)
    (h0 : PowerSeries.constantCoeff (normalCurry C) = 0)
    (he : PowerSeries.derivative (normalCurry C) =
      CKFormalNormalRecursion.formalRhs
        (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d m)
        (fun _ : Fin 1 => normalCurry C) 0) :
    (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C ((m + d * m : Nat) : ℂ) * C)) * MvPowerSeries.pderiv 0 C =
      MvPowerSeries.C (M : ℂ) *
        (1 + MvPowerSeries.C ((d * m : Nat) : ℂ) * MvPowerSeries.pderiv 1 C) := by
  apply normal_injective
  have h := formalRhs_cleared_equation M R d m (normalCurry C) h0
  rw [← he] at h
  simpa only [map_mul, map_sub, map_one, map_add, normal_C, normal_X0, normal_X1,
    (normalCurry_derivatives C).1, (normalCurry_derivatives C).2,
    CKScalarMajorant.stateWeight, CKScalarMajorant.derivativeWeight, Nat.cast_add] using h

private def radialInput (B : Type*) [Fintype B] (i : Fin 2) :
    MvPowerSeries (Option B) ℂ :=
  if i = 0 then MvPowerSeries.X none else ∑ b : B, MvPowerSeries.X (some b)

private theorem radialInput_hasSubst (B : Type*) [Fintype B] :
    MvPowerSeries.HasSubst (radialInput B) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  classical
  simp [radialInput, apply_ite MvPowerSeries.constantCoeff]

private def liftHom (B : Type*) [Fintype B] :
    MvPowerSeries (Fin 2) ℂ →+* Time B :=
  (MvPowerSeries.optionEquivLeft B ℂ).toRingHom.comp
    (MvPowerSeries.substAlgHom (R := ℂ) (radialInput_hasSubst B)).toRingHom

private theorem lift_apply {B : Type*} [Fintype B] (F : MvPowerSeries (Fin 2) ℂ) :
    liftHom B F = timeRadialLift B F := by
  change MvPowerSeries.optionEquivLeft B ℂ
    ((MvPowerSeries.substAlgHom (R := ℂ) (radialInput_hasSubst B)) F) = _
  rw [MvPowerSeries.substAlgHom_apply]
  rfl

private theorem coeff_timeRadialLift {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) (n : Nat) (a : B →₀ Nat) :
    MvPowerSeries.coeff a (PowerSeries.coeff n (timeRadialLift B F)) =
      (a.multinomial : ℂ) * MvPowerSeries.coeff
        (Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ k => k)))) F := by
  simpa only [timeRadialLift] using coeff_normal_radial_profile F n a

private theorem lift_C {B : Type*} [Fintype B] (c : ℂ) :
    liftHom B (MvPowerSeries.C c) = PowerSeries.C (MvPowerSeries.C c) := by
  rw [lift_apply]
  simp only [timeRadialLift, normalRadialLift, MvPowerSeries.subst_C,
    MvPowerSeries.optionEquivLeft_C]

private theorem lift_X0 {B : Type*} [Fintype B] :
    liftHom B (MvPowerSeries.X 0) = PowerSeries.X := by
  rw [lift_apply, timeRadialLift]
  change MvPowerSeries.optionEquivLeft B ℂ
    (MvPowerSeries.subst (R := ℂ) (radialInput B) (MvPowerSeries.X 0)) = _
  rw [MvPowerSeries.subst_X (radialInput_hasSubst B)]
  simp [radialInput, MvPowerSeries.optionEquivLeft_X_none]

private theorem lift_X1 {B : Type*} [Fintype B] :
    liftHom B (MvPowerSeries.X 1) = PowerSeries.C (∑ b : B, MvPowerSeries.X b) := by
  rw [lift_apply, timeRadialLift]
  change MvPowerSeries.optionEquivLeft B ℂ
    (MvPowerSeries.subst (R := ℂ) (radialInput B) (MvPowerSeries.X 1)) = _
  rw [MvPowerSeries.subst_X (radialInput_hasSubst B)]
  simp only [radialInput, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    map_sum, MvPowerSeries.optionEquivLeft_X_some]

private theorem cons_normal (n k : Nat) :
    Finsupp.cons n (Finsupp.single (0 : Fin 1) k) + Finsupp.single (0 : Fin 2) 1 =
      Finsupp.cons (n + 1) (Finsupp.single (0 : Fin 1) k) := by
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

private theorem cons_spatial (n k : Nat) :
    Finsupp.cons n (Finsupp.single (0 : Fin 1) k) + Finsupp.single (1 : Fin 2) 1 =
      Finsupp.cons n (Finsupp.single (0 : Fin 1) (k + 1)) := by
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    have hval (a : Fin 1 →₀ Nat) : Finsupp.cons n a (1 : Fin 2) = a 0 := by
      change Finsupp.cons n a (Fin.succ (0 : Fin 1)) = a 0
      rw [Finsupp.cons_succ]
    change Finsupp.cons n (Finsupp.single (0 : Fin 1) k) (1 : Fin 2) +
        Finsupp.single (1 : Fin 2) 1 (1 : Fin 2) =
      Finsupp.cons n (Finsupp.single (0 : Fin 1) (k + 1)) (1 : Fin 2)
    simp only [hval, Finsupp.single_eq_same]

private theorem degree_add_single {B : Type*} (a : B →₀ Nat) (b : B) :
    (a + Finsupp.single b 1).sum (fun _ k => k) = a.sum (fun _ k => k) + 1 := by
  change (a + Finsupp.single b 1).degree = a.degree + 1
  rw [map_add, Finsupp.degree_single]

private theorem multinomial_factor {B : Type*} [Fintype B] (a : B →₀ Nat) (b : B) :
    (((a b : ℂ) + 1) * ((a + Finsupp.single b 1).multinomial : ℂ)) =
      (((a.sum (fun _ k => k) : Nat) : ℂ) + 1) * (a.multinomial : ℂ) := by
  classical
  let L : MvPolynomial B ℂ := ∑ j : B, MvPolynomial.X j
  have hdL : MvPolynomial.pderiv b L = 1 := by
    simp [L, MvPolynomial.pderiv_X, Pi.single_apply]
  have hd : MvPolynomial.pderiv b (L ^ (a.sum (fun _ k => k) + 1)) =
      (((a.sum (fun _ k => k) : Nat) : MvPolynomial B ℂ) + 1) * L ^ a.sum (fun _ k => k) := by
    rw [MvPolynomial.pderiv_pow, hdL, mul_one]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hc := congrArg (fun P : MvPolynomial B ℂ => P.coeff a) hd
  rw [MvPolynomial.coeff_pderiv] at hc
  have hl : (L ^ (a.sum (fun _ k => k) + 1)).coeff (a + Finsupp.single b 1) =
      ((a + Finsupp.single b 1).multinomial : ℂ) := by
    rw [show L = ∑ j : B, MvPolynomial.X j from rfl,
      MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left (degree_add_single a b)]
  have hr : ((((a.sum (fun _ k => k) : Nat) : MvPolynomial B ℂ) + 1) *
      L ^ a.sum (fun _ k => k)).coeff a =
      (((a.sum (fun _ k => k) : Nat) : ℂ) + 1) * (a.multinomial : ℂ) := by
    have hn : ((a.sum (fun _ k => k) : Nat) : MvPolynomial B ℂ) + 1 =
        MvPolynomial.C (((a.sum (fun _ k => k) : Nat) : ℂ) + 1) := by
      simp only [map_add, map_natCast, map_one]
    rw [hn, MvPolynomial.coeff_C_mul]
    simp only [L, MvPolynomial.coeff_sum_X_pow_of_fintype, ite_true]
  rw [hl, hr] at hc
  exact (mul_comm _ _).trans hc

private theorem lift_normal_derivative {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) :
    liftHom B (MvPowerSeries.pderiv 0 F) = PowerSeries.derivative (liftHom B F) := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [lift_apply, coeff_timeRadialLift, MvPowerSeries.coeff_pderiv,
    PowerSeries.coeff_derivative]
  have hn : (n : MvPowerSeries B ℂ) + 1 = MvPowerSeries.C ((n : ℂ) + 1) := by simp
  rw [hn, MvPowerSeries.coeff_mul_C, lift_apply, coeff_timeRadialLift,
    cons_normal, Finsupp.cons_zero]
  ring

private theorem lift_spatial_derivative {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) (b : B) :
    PowerSeries.mk (fun n => MvPowerSeries.pderiv b
      (PowerSeries.coeff n (liftHom B F))) = liftHom B (MvPowerSeries.pderiv 1 F) := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_pderiv, lift_apply,
    coeff_timeRadialLift, lift_apply, coeff_timeRadialLift,
    MvPowerSeries.coeff_pderiv, degree_add_single, cons_spatial]
  have hj : Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ k => k))) 1 =
      a.sum (fun _ k => k) := by
    change Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ k => k)))
      (Fin.succ (0 : Fin 1)) = _
    rw [Finsupp.cons_succ, Finsupp.single_eq_same]
  rw [hj]
  calc
    _ = (((a b : ℂ) + 1) * ((a + Finsupp.single b 1).multinomial : ℂ)) *
        MvPowerSeries.coeff
          (Finsupp.cons n (Finsupp.single (0 : Fin 1) (a.sum (fun _ k => k) + 1))) F := by ring
    _ = _ := by rw [multinomial_factor]; ring

private theorem lift_initial {B : Type*} [Fintype B]
    (C : MvPowerSeries (Fin 2) ℂ)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0) :
    PowerSeries.constantCoeff (liftHom B C) = 0 := by
  apply MvPowerSeries.ext
  intro a
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lift_apply,
    coeff_timeRadialLift, hrow, mul_zero, map_zero]

private def NestedNN {B : Type*} (U : Time B) : Prop :=
  ∀ n a, 0 ≤ MvPowerSeries.coeff a (PowerSeries.coeff n U)

private theorem lift_nonnegative {B : Type*} [Fintype B]
    (F : MvPowerSeries (Fin 2) ℂ) (hF : ∀ a, 0 ≤ MvPowerSeries.coeff a F) :
    NestedNN (liftHom B F) := by
  intro n a
  rw [lift_apply, coeff_timeRadialLift]
  exact mul_nonneg (Nat.cast_nonneg _) (hF _)

private theorem pderiv_nonnegative (C : MvPowerSeries (Fin 2) ℂ)
    (hC : ∀ a, 0 ≤ MvPowerSeries.coeff a C) :
    ∀ a, 0 ≤ MvPowerSeries.coeff a (MvPowerSeries.pderiv 1 C) := by
  intro a
  rw [MvPowerSeries.coeff_pderiv]
  exact mul_nonneg (hC _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)

private theorem nested_one_nonnegative {B : Type*} : NestedNN (1 : Time B) := by
  classical
  intro n a
  by_cases hn : n = 0
  · subst n
    by_cases ha : a = 0 <;> simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one, ha]
  · simp [PowerSeries.coeff_one, hn]

private theorem nested_C_nonnegative {B : Type*} (c : ℂ) (hc : 0 ≤ c) :
    NestedNN (PowerSeries.C (MvPowerSeries.C c) : Time B) := by
  classical
  intro n a
  by_cases hn : n = 0
  · subst n
    by_cases ha : a = 0 <;> simp [PowerSeries.coeff_C, MvPowerSeries.coeff_C, ha, hc]
  · simp [PowerSeries.coeff_C, hn]

private theorem nested_add_nonnegative {B : Type*} {U V : Time B}
    (hU : NestedNN U) (hV : NestedNN V) : NestedNN (U + V) := by
  intro n a
  rw [map_add, map_add]
  exact add_nonneg (hU n a) (hV n a)

private theorem nested_mul_nonnegative {B : Type*} {U V : Time B}
    (hU : NestedNN U) (hV : NestedNN V) : NestedNN (U * V) := by
  classical
  intro n a
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_nonneg
  intro z _
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hU z.1 x.1) (hV z.2 x.2))

private theorem nested_mul_order {B : Type*} {S T Z : Time B}
    (hST : ∀ n a, MvPowerSeries.coeff a (PowerSeries.coeff n S) ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n T)) (hZ : NestedNN Z) :
    ∀ n a, MvPowerSeries.coeff a (PowerSeries.coeff n (S * Z)) ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n (T * Z)) := by
  classical
  intro n a
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  exact Finset.sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_right (hST z.1 x.1) (hZ z.2 x.2))

private theorem radial_denominator_nonzero (B : Type*) [Fintype B]
    (R : ℝ) (q : Nat) (C : MvPowerSeries (Fin 2) ℂ)
    (hC0 : MvPowerSeries.constantCoeff C = 0) :
    liftHom B (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C)) ≠ 0 := by
  intro hz
  have h := congrArg (fun U : Time B =>
    MvPowerSeries.constantCoeff (PowerSeries.constantCoeff U)) hz
  have hleft : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
      (liftHom B (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C)))) = 1 := by
    simp only [map_sub, map_one, map_mul, map_add, lift_C, lift_X0, lift_X1]
    have hC : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff (liftHom B C)) = 0 := by
      rw [lift_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_timeRadialLift]
      simp [hC0]
    simp [hC]
  rw [hleft, map_zero, map_zero] at h
  exact one_ne_zero h

private theorem scalar_cleared (M R : ℝ) (q : Nat)
    (C : MvPowerSeries (Fin 2) ℂ) (hC0 : MvPowerSeries.constantCoeff C = 0) :
    (1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C)) *
        scalarGeometric M R q C = MvPowerSeries.C (M : ℂ) := by
  let D := 1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
    (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.C (q : ℂ) * C)
  have hd : MvPowerSeries.constantCoeff D ≠ 0 := by simp [D, hC0]
  have hi := MvPowerSeries.mul_inv_cancel D hd
  change D * (MvPowerSeries.C (M : ℂ) * D⁻¹) = _
  calc
    _ = MvPowerSeries.C (M : ℂ) * (D * D⁻¹) := by ring
    _ = _ := by rw [hi, mul_one]

private theorem radial_equation (M R : ℝ) (p d m : Nat)
    (C : MvPowerSeries (Fin 2) ℂ) (hC0 : MvPowerSeries.constantCoeff C = 0)
    (h0 : PowerSeries.constantCoeff (normalCurry C) = 0)
    (he : PowerSeries.derivative (normalCurry C) = CKFormalNormalRecursion.formalRhs
      (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d m)
      (fun _ : Fin 1 => normalCurry C) 0) :
    PowerSeries.derivative (liftHom (Base p d) C) =
      liftHom (Base p d) (scalarGeometric M R (m + d * m) C) *
        (1 + PowerSeries.C (MvPowerSeries.C ((d * m : Nat) : ℂ)) *
          liftHom (Base p d) (MvPowerSeries.pderiv 1 C)) := by
  let D := 1 - MvPowerSeries.C ((R : ℂ)⁻¹) *
    (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.C ((m + d * m : Nat) : ℂ) * C)
  have hp := congrArg (liftHom (Base p d)) (joint_equation M R d m C h0 he)
  have hg := congrArg (liftHom (Base p d))
    (scalar_cleared M R (m + d * m) C hC0)
  rw [map_mul, lift_normal_derivative, map_mul, map_add, map_one, map_mul,
    lift_C, lift_C] at hp
  rw [map_mul, lift_C] at hg
  apply mul_left_cancel₀ (radial_denominator_nonzero (Base p d) R (m + d * m) C hC0)
  calc
    _ = _ := hp
    _ = liftHom (Base p d) D *
        (liftHom (Base p d) (scalarGeometric M R (m + d * m) C) *
          (1 + PowerSeries.C (MvPowerSeries.C ((d * m : Nat) : ℂ)) *
            liftHom (Base p d) (MvPowerSeries.pderiv 1 C))) := by
      rw [← mul_assoc, hg]

private abbrev FullSlots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))
private def toComplex (B : Type*) : MvPowerSeries B ℝ →+* MvPowerSeries B ℂ :=
  MvPowerSeries.map Complex.ofRealHom

private def realInput {p d m : Nat}
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ)) :
    FullSlots d m → PowerSeries (MvPowerSeries (Base p d) ℝ)
  | none => PowerSeries.X
  | some (Sum.inl _) => V
  | some (Sum.inr (_, a)) => PowerSeries.mk fun n =>
      MvPowerSeries.pderiv (Sum.inr a) (PowerSeries.coeff n V)

private theorem realInput_hasSubst {p d m : Nat}
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ))
    (hV0 : PowerSeries.constantCoeff V = 0) :
    MvPowerSeries.HasSubst (realInput (m := m) V) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  change PowerSeries.constantCoeff (realInput (m := m) V s) = 0
  cases s with
  | none =>
    change PowerSeries.constantCoeff
      (PowerSeries.X : PowerSeries (MvPowerSeries (Base p d) ℝ)) = 0
    exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl _ => exact hV0
    | inr ij =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [realInput, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0, map_zero]

private theorem complexify_input {p d m : Nat}
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ))
    (U : Time (Base p d)) (hVU : PowerSeries.map (toComplex (Base p d)) V = U) :
    (fun s => PowerSeries.map (toComplex (Base p d)) (realInput (m := m) V s)) =
      CKFormalNormalRecursion.jetInput (fun _ : Fin m => U) := by
  funext s
  cases s with
  | none =>
    change MvPowerSeries.map (toComplex (Base p d))
      (MvPowerSeries.X () : MvPowerSeries Unit (MvPowerSeries (Base p d) ℝ)) =
        (MvPowerSeries.X () : MvPowerSeries Unit (MvPowerSeries (Base p d) ℂ))
    exact MvPowerSeries.map_X (toComplex (Base p d)) ()
  | some s =>
    cases s with
    | inl _ => exact hVU
    | inr ij =>
      rw [← hVU]
      apply PowerSeries.ext
      intro n
      apply MvPowerSeries.ext
      intro a
      simp only [realInput, CKFormalNormalRecursion.jetInput,
        CKFormalNormalRecursion.spatialDerivative, PowerSeries.coeff_map,
        PowerSeries.coeff_mk, toComplex, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_pderiv, map_mul, map_add, map_natCast, map_one]

private theorem map_literal {K L : Type*} [CommSemiring K] [CommSemiring L]
    (φ : K →+* L) (p d m : Nat)
    (F0 : Fin m → MvPowerSeries ((Base p d) ⊕ Option (Fin m)) K)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Base p d) ⊕ Option (Fin m)) K) (i : Fin m) :
    MvPowerSeries.map φ (literalQuasilinear p d m F0 A i) =
      literalQuasilinear p d m (fun j => MvPowerSeries.map φ (F0 j))
        (fun j k a => MvPowerSeries.map φ (A j k a)) i := by
  simp only [literalQuasilinear_eq, map_add, map_sum, map_mul,
    ← MvPowerSeries.rename_map, MvPowerSeries.map_X]

private theorem complexify_model (p d m : Nat) (M R : ℝ) (hR : 0 < R)
    (V : PowerSeries (MvPowerSeries (Base p d) ℝ)) (hV0 : PowerSeries.constantCoeff V = 0)
    (U : Time (Base p d)) (hVU : PowerSeries.map (toComplex (Base p d)) V = U)
    (i : Fin m) :
    PowerSeries.map (toComplex (Base p d)) (geometricNormalRhs p d m M R V i) =
      CKFormalNormalRecursion.formalRhs
        (literalQuasilinear p d m (fun _ => sourceGeometric p d m M R)
          (fun _ _ _ => sourceGeometric p d m M R)) (fun _ : Fin m => U) i := by
  let E : MvPowerSeries ((Base p d) ⊕ Option (Fin m)) ℝ :=
    fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)
  let Gr := literalQuasilinear p d m (fun _ => E) (fun _ _ _ => E)
  let Gc := literalQuasilinear p d m (fun _ => sourceGeometric p d m M R)
    (fun _ _ _ => sourceGeometric p d m M R)
  have hE : MvPowerSeries.map Complex.ofRealHom E = sourceGeometric p d m M R := by
    apply MvPowerSeries.ext
    intro a
    rw [MvPowerSeries.coeff_map, coeff_source_geometric p d m M R hR]
    rfl
  have hG : MvPowerSeries.map Complex.ofRealHom (Gr i) = Gc i := by
    simpa only [Gr, Gc, hE] using
      map_literal Complex.ofRealHom p d m (fun _ => E) (fun _ _ _ => E) i
  let GrC : MvPowerSeries (FullSlots d m)
      (MvPowerSeries (Base p d) ℝ) :=
    fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a) (Gr i)
  let GcC : MvPowerSeries (FullSlots d m)
      (MvPowerSeries (Base p d) ℂ) :=
    fun a c => MvPowerSeries.coeff (Finsupp.sumElim c a) (Gc i)
  have hCurry : MvPowerSeries.map (toComplex (Base p d)) GrC = GcC := by
    apply MvPowerSeries.ext
    intro a
    apply MvPowerSeries.ext
    intro c
    rw [MvPowerSeries.coeff_map]
    change MvPowerSeries.coeff c
        (MvPowerSeries.map Complex.ofRealHom (MvPowerSeries.coeff a GrC)) =
      MvPowerSeries.coeff c (MvPowerSeries.coeff a GcC)
    rw [MvPowerSeries.coeff_map]
    change Complex.ofRealHom
        (MvPowerSeries.coeff (Finsupp.sumElim c a) (Gr i)) =
      MvPowerSeries.coeff (Finsupp.sumElim c a) (Gc i)
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.sumElim c a)) hG
    simpa only [MvPowerSeries.coeff_map] using hc
  have ha := realInput_hasSubst (m := m) V hV0
  change MvPowerSeries.map (toComplex (Base p d))
      (MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℝ)
        (realInput (m := m) V) GrC) =
    MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
      (CKFormalNormalRecursion.jetInput (fun _ : Fin m => U)) GcC
  calc
    _ = MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
        (fun s => MvPowerSeries.map (toComplex (Base p d))
          (realInput (m := m) V s))
        (MvPowerSeries.map (toComplex (Base p d)) GrC) :=
      MvPowerSeries.map_subst (h := toComplex (Base p d)) ha GrC
    _ = MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
        (CKFormalNormalRecursion.jetInput (fun _ : Fin m => U)) GcC := by
      rw [hCurry]
      change MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
          (fun s => PowerSeries.map (toComplex (Base p d))
            (realInput (m := m) V s)) GcC = _
      rw [complexify_input (m := m) V U hVU]

private theorem complex_model_factorization (p d m : Nat) (M R : ℝ)
    (C : MvPowerSeries (Fin 2) ℂ)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0)
    (i : Fin m) :
    CKFormalNormalRecursion.formalRhs
      (literalQuasilinear p d m (fun _ => sourceGeometric p d m M R)
        (fun _ _ _ => sourceGeometric p d m M R))
      (fun _ : Fin m => liftHom (Base p d) C) i =
        stateGeometricProfile p d m M R C *
          (1 + PowerSeries.C (MvPowerSeries.C ((d * m : Nat) : ℂ)) *
            liftHom (Base p d) (MvPowerSeries.pderiv 1 C)) := by
  let U := liftHom (Base p d) C
  let S := sourceGeometric p d m M R
  have hU0 : PowerSeries.constantCoeff U = 0 := lift_initial C hrow
  have hRhs := CKQuasilinearCurryNaturality.formalRhs_quasilinear_expression
    p d m (fun _ => S) (fun _ _ _ => S) (fun _ : Fin m => U) (fun _ => hU0) i
  have hF : literalQuasilinear p d m (fun _ => S) (fun _ _ _ => S) =
      (fun i : Fin m => MvPowerSeries.rename
          (Function.Embedding.sumMap (Function.Embedding.refl (Base p d))
            (CKQuasilinearCurryNaturality.gradientFreeSlots d m)) S +
        ∑ j : Fin m, ∑ a : Fin d,
          MvPowerSeries.rename
            (Function.Embedding.sumMap (Function.Embedding.refl (Base p d))
              (CKQuasilinearCurryNaturality.gradientFreeSlots d m)) S *
            MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a))))) := by
    funext j
    exact literalQuasilinear_eq p d m (fun _ => S) (fun _ _ _ => S) j
  rw [← hF] at hRhs
  change CKFormalNormalRecursion.formalRhs
      (literalQuasilinear p d m (fun _ => S) (fun _ _ _ => S))
        (fun _ : Fin m => U) i = _
  rw [hRhs]
  have hDa (a : Fin d) : CKFormalNormalRecursion.spatialDerivative a U =
      liftHom (Base p d) (MvPowerSeries.pderiv 1 C) :=
    lift_spatial_derivative C (Sum.inr a)
  have hSU : MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
      (fun s : Option (Fin m) => match s with
        | none => PowerSeries.X
        | some _ => U)
      (sumCurryHom (Base p d) (Option (Fin m)) S) =
        stateGeometricProfile p d m M R C := by
    simp only [U, lift_apply]
    rfl
  simp only [hSU, hDa, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hk : (PowerSeries.C (MvPowerSeries.C ((d * m : Nat) : ℂ)) : Time (Base p d)) =
      ((d * m : Nat) : Time (Base p d)) := by simp
  rw [hk]
  simp only [Nat.cast_mul]
  ring

/-- All four scalar bridges for one and the same C. There is no hModel,
unknown-solution bound,or transformed-RHS witness among the hypotheses. -/
theorem same_scalar_geometric_supersolution (p d m : Nat) (M R : ℝ)
    (hM : 0 < M) (hR : 0 < R) (C : MvPowerSeries (Fin 2) ℂ)
    (hC0 : MvPowerSeries.constantCoeff C = 0)
    (hrow : ∀ k, MvPowerSeries.coeff (Finsupp.cons 0 (Finsupp.single (0 : Fin 1) k)) C = 0)
    (hC : ∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C))
    (h0 : PowerSeries.constantCoeff (normalCurry C) = 0)
    (he : PowerSeries.derivative (normalCurry C) = CKFormalNormalRecursion.formalRhs
      (fun _ : Fin 1 => CKScalarMajorantFormalBridge.scalarRhs M R d m)
      (fun _ : Fin 1 => normalCurry C) 0) :
    let V := realNormalCoefficients (timeRadialLift (Fin p ⊕ Fin d) C)
    PowerSeries.constantCoeff V = 0 ∧
      ∀ i n a, MvPowerSeries.coeff a
        (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) ≤
          ((n + 1 : Nat) : ℝ) * MvPowerSeries.coeff a (PowerSeries.coeff (n + 1) V) := by
  let U := liftHom (Base p d) C
  let V := realNormalCoefficients U
  have hCo : ∀ a, 0 ≤ MvPowerSeries.coeff a C := by
    intro a
    exact (Complex.nonneg_iff).mpr ⟨(hC a).2, (hC a).1.symm⟩
  have hUn : NestedNN U := lift_nonnegative C hCo
  have hUp : ∀ n a, CKFormalPositiveCoefficients.NonnegativeCoefficient
      (MvPowerSeries.coeff a (PowerSeries.coeff n U)) := by
    intro n a
    have h := Complex.nonneg_iff.mp (hUn n a)
    exact ⟨h.2.symm, h.1⟩
  obtain ⟨hV0, hVU, _hVn, _hNorm⟩ :=
    real_normal_coefficients_of_nonnegative U (lift_initial C hrow) hUp
  suffices h : PowerSeries.constantCoeff V = 0 ∧
      ∀ i n a, MvPowerSeries.coeff a
        (PowerSeries.coeff n (geometricNormalRhs p d m M R V i)) ≤
          ((n + 1 : Nat) : ℝ) * MvPowerSeries.coeff a (PowerSeries.coeff (n + 1) V) by
    simpa only [V, U, lift_apply] using h
  refine ⟨hV0, ?_⟩
  intro i n a
  let Z : Time (Base p d) :=
    1 + PowerSeries.C (MvPowerSeries.C ((d * m : Nat) : ℂ)) *
      liftHom (Base p d) (MvPowerSeries.pderiv 1 C)
  have hZ : NestedNN Z := nested_add_nonnegative nested_one_nonnegative
    (nested_mul_nonnegative (nested_C_nonnegative _ (Nat.cast_nonneg _))
      (lift_nonnegative _ (pderiv_nonnegative C hCo)))
  have hST : ∀ k b, MvPowerSeries.coeff b
      (PowerSeries.coeff k (stateGeometricProfile p d m M R C)) ≤
        MvPowerSeries.coeff b (PowerSeries.coeff k
          (liftHom (Base p d) (scalarGeometric M R (m + d * m) C))) := by
    intro k b
    simpa only [lift_apply] using
      (state_geometric_weight_comparison p d m M R hM hR C hC0 hrow hC k b).2.2
  have hproduct := nested_mul_order hST hZ n a
  have hEq := radial_equation M R p d m C hC0 h0 he
  have hFactor := complex_model_factorization p d m M R C hrow i
  have hMap := complexify_model p d m M R hR V hV0 U hVU i
  have hIneq : MvPowerSeries.coeff a
      (PowerSeries.coeff n (PowerSeries.map (toComplex (Base p d))
        (geometricNormalRhs p d m M R V i))) ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n (PowerSeries.derivative U)) := by
    rw [hMap, hFactor, hEq]
    exact hproduct
  have hr := (Complex.le_def.mp hIneq).1
  have hcoe (z : ℝ) : Complex.ofRealHom z = (z : ℂ) := rfl
  have hCoeff (k : Nat) :
      ((MvPowerSeries.coeff a (PowerSeries.coeff k V) : ℝ) : ℂ) =
        MvPowerSeries.coeff a (PowerSeries.coeff k U) := by
    have h := congrArg (fun W : Time (Base p d) =>
      MvPowerSeries.coeff a (PowerSeries.coeff k W)) hVU
    simpa only [PowerSeries.coeff_map, toComplex, MvPowerSeries.coeff_map, hcoe, V] using h
  rw [PowerSeries.coeff_map, toComplex, MvPowerSeries.coeff_map,
    PowerSeries.coeff_derivative] at hr
  have hn : (n : MvPowerSeries (Base p d) ℂ) + 1 = MvPowerSeries.C ((n : ℂ) + 1) := by simp
  rw [hn, MvPowerSeries.coeff_mul_C, ← hCoeff (n + 1)] at hr
  simpa only [hcoe, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.add_re, Complex.natCast_re, Complex.one_re,
    Complex.add_im, Complex.natCast_im, Complex.one_im, zero_add,
    mul_zero, sub_zero, Nat.cast_add, Nat.cast_one, mul_comm] using hr

/-- The actual scalar-majorant construction,followed by the genuine formal
normal solution and the C/D induction. No scalar supersolution premise remains.
This concludes formal coefficient domination,not convergence of the system. -/
theorem exists_actual_majorized_formal_solution (p d m : Nat) (M R : ℝ)
    (hM : 0 < M) (hR : 0 < R)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k)) :
    ∃ (v : (ℂ × ℂ) → ℂ) (r : ℝ) (C : MvPowerSeries (Fin 2) ℂ),
      0 < r ∧ v 0 = 0 ∧ AnalyticOnNhd ℂ v (Metric.ball 0 r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, v (0, s) = 0) ∧
      FiniteCoordinateTaylorCalculus.IsCanonicalTaylor
        (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
      (∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C)) ∧
      (∃! u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ),
        (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
        (∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs
          (literalQuasilinear p d m F0 A) u i) ∧
        (∀ i n, PowerSeries.coeff (n + 1) (u i) =
          algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
            PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
              (literalQuasilinear p d m F0 A) u i)) ∧
        (∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
          MvPowerSeries.coeff a (PowerSeries.coeff n
            (realNormalCoefficients (timeRadialLift (Fin p ⊕ Fin d) C))))) := by
  obtain ⟨v, r, C, hr, hv0, hv, hinit, hC, hNN, hC0, hrow, h0, he, _hG, _hWeights⟩ :=
    exists_actual_geometric_state_majorant M R d m hM hR
  obtain ⟨hV0, hModel⟩ := same_scalar_geometric_supersolution p d m M R hM hR
    C hC0 hrow hNN h0 he
  have hu := existsUnique_majorized_formal_normal_solution p d m M R F0 A hF0 hA
    (realNormalCoefficients (timeRadialLift (Base p d) C)) hV0 hModel
  exact ⟨v, r, C, hr, hv0, hv, hinit, hC, hNN, hu⟩

end ProjectiveTwistorEinsteinGerms.CKQuasilinearGeometricSupersolution

namespace ProjectiveTwistorEinsteinGerms.CKMajorizedSeriesAnalyticReconstruction

open scoped BigOperators Topology ENNReal ComplexOrder
open FiniteCoordinateTaylorCalculus CKGeometricStateMajorant CKQuasilinearNormalInduction

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Count (p d : Nat) := 1 + p + d
private def degree {S : Type*} (a : S →₀ Nat) : Nat := a.sum (fun _ k => k)

/-- The normal coordinate is none;the original parameter/spatial coordinates
are some(inl p)/some(inr d). No coordinate is discarded,including empty bases. -/
def jointIndexEquiv (p d : Nat) : Fin (1 + p + d) ≃ Option (Fin p ⊕ Fin d) :=
  (finCongr ((Nat.add_assoc 1 p d).trans (Nat.add_comm 1 (p + d)))).trans
    ((_root_.finSuccEquiv (p + d)).trans
      (Equiv.optionCongr (finSumFinEquiv : Fin p ⊕ Fin d ≃ Fin (p + d)).symm))

/-- Finite coordinate reordering,with the standard Pi norm on both sides. -/
def reindexPoint (p d : Nat) (x : Option (Fin p ⊕ Fin d) → ℂ) :
    Fin (1 + p + d) → ℂ := fun j => x (jointIndexEquiv p d j)

theorem reindexPoint_norm (p d : Nat) (x : Option (Fin p ⊕ Fin d) → ℂ) :
    ‖reindexPoint p d x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      (fun j => norm_le_pi_norm x (jointIndexEquiv p d j))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (reindexPoint p d x))).mpr
    intro s
    simpa only [reindexPoint, Equiv.apply_symm_apply] using
      norm_le_pi_norm (reindexPoint p d x) ((jointIndexEquiv p d).symm s)

private theorem emb_inverse {A B : Type*} (e : A ≃ B) (b : B →₀ Nat) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b) = b := by
  apply Finsupp.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b)
    (e.toEmbedding i) = b (e i)
  rw [Finsupp.embDomain_apply_self]
  simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
    Finsupp.embDomain_apply_self e.symm.toEmbedding b (e i)

private theorem emb_apply_equiv {A B : Type*} (e : A ≃ B) (a : A →₀ Nat) (b : B) :
    Finsupp.embDomain e.toEmbedding a b = a (e.symm b) := by
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
    Finsupp.embDomain_apply_self e.toEmbedding a (e.symm b)

/-- The literal joint time/base coefficients of the GIVEN u. This is a formal
series of coefficients,not a new formal solution or a norm on series. -/
def jointSeries (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    MvPowerSeries (Fin (1 + p + d)) ℂ := fun a =>
  let b := Finsupp.embDomain (jointIndexEquiv p d).toEmbedding a
  MvPowerSeries.coeff b.some (PowerSeries.coeff (b none) u)

theorem jointSeries_coefficient (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (n : Nat) (a : (Fin p ⊕ Fin d) →₀ Nat) :
    MvPowerSeries.coeff
      (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding (Finsupp.optionElim n a))
      (jointSeries p d u) = MvPowerSeries.coeff a (PowerSeries.coeff n u) := by
  simp only [jointSeries, MvPowerSeries.coeff_apply, emb_inverse,
    Finsupp.optionElim_apply_none, Finsupp.some_optionElim]

private theorem jointSeries_backend (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    MvPowerSeries.optionEquivLeft (Fin p ⊕ Fin d) ℂ
      (MvPowerSeries.rename (jointIndexEquiv p d).toEmbedding (jointSeries p d u)) = u := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft]
  have h := MvPowerSeries.coeff_embDomain_rename (jointIndexEquiv p d).toEmbedding
    (jointSeries p d u)
    (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding (Finsupp.optionElim n a))
  rw [emb_inverse] at h
  exact h.trans (jointSeries_coefficient p d u n a)

private theorem degree_emb {A B : Type*} (e : A ↪ B) (a : A →₀ Nat) :
    degree (Finsupp.embDomain e a) = degree a := by
  simp only [degree, Finsupp.sum_embDomain]

private theorem multinomial_emb {A B : Type*} (e : A ↪ B) (a : A →₀ Nat) :
    (Finsupp.embDomain e a).multinomial = a.multinomial := by
  simp only [Finsupp.multinomial, Finsupp.sum_embDomain, Finsupp.prod_embDomain]

private theorem degree_option {B : Type*} [Fintype B] (n : Nat) (a : B →₀ Nat) :
    degree (Finsupp.optionElim n a) = n + degree a := by
  classical
  rw [degree, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
  simp only [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]
  rw [← Finsupp.sum_fintype a (fun _ k => k) (fun _ => rfl)]
  rfl

private theorem option_update_zero {B : Type*} (n : Nat) (a : B →₀ Nat) :
    (Finsupp.optionElim n a).update none 0 =
      Finsupp.embDomain (Function.Embedding.some : B ↪ Option B) a := by
  classical
  apply Finsupp.ext
  intro b
  cases b with
  | none => simp [Finsupp.coe_update, Finsupp.embDomain_apply]
  | some b => simp [Finsupp.coe_update]

private theorem multinomial_option {B : Type*} [Fintype B] (n : Nat) (a : B →₀ Nat) :
    (Finsupp.optionElim n a).multinomial =
      (n + degree a).choose n * a.multinomial := by
  classical
  rw [Finsupp.multinomial_update none]
  change (degree (Finsupp.optionElim n a)).choose
    ((Finsupp.optionElim n a) none) *
      ((Finsupp.optionElim n a).update none 0).multinomial = _
  rw [degree_option, Finsupp.optionElim_apply_none, option_update_zero, multinomial_emb]

private theorem multinomial_single {B : Type*} (b : B) (k : Nat) :
    (Finsupp.single b k).multinomial = 1 := by
  classical
  rw [Finsupp.multinomial_eq_of_support_subset
    (f := Finsupp.single b k) (s := {b}) Finsupp.support_single_subset,
    Nat.multinomial_singleton]

private theorem degree_single {B : Type*} (b : B) (k : Nat) :
    degree (Finsupp.single b k) = k := by simp [degree]

private theorem cons_to_option (n k : Nat) :
    Finsupp.embDomain (_root_.finSuccEquiv 1).toEmbedding
      (Finsupp.cons n (Finsupp.single (0 : Fin 1) k)) =
        Finsupp.optionElim n (Finsupp.single (0 : Fin 1) k) := by
  apply Finsupp.ext
  intro a
  cases a <;> simp [Finsupp.embDomain_eq_mapDomain]

private theorem multinomial_scalar_index (n k : Nat) :
    (Finsupp.cons n (Finsupp.single (0 : Fin 1) k)).multinomial = (n + k).choose n := by
  have h := multinomial_emb (_root_.finSuccEquiv 1).toEmbedding
    (Finsupp.cons n (Finsupp.single (0 : Fin 1) k))
  rw [cons_to_option] at h
  rw [← h, multinomial_option, degree_single, multinomial_single, mul_one]

private theorem degree_scalar_index (n k : Nat) :
    degree (Finsupp.cons n (Finsupp.single (0 : Fin 1) k)) = n + k := by
  have h := degree_emb (_root_.finSuccEquiv 1).toEmbedding
    (Finsupp.cons n (Finsupp.single (0 : Fin 1) k))
  rw [cons_to_option] at h
  rw [← h, degree_option, degree_single]

private theorem multinomial_joint_factor {B : Type*} [Fintype B] (n : Nat) (a : B →₀ Nat) :
    a.multinomial *
      (Finsupp.cons n (Finsupp.single (0 : Fin 1) (degree a))).multinomial =
        (Finsupp.optionElim n a).multinomial := by
  rw [multinomial_scalar_index, multinomial_option]
  exact mul_comm _ _

private theorem fresh_nu_cauchy (v : (ℂ × ℂ) → ℂ) (hv : AnalyticAt ℂ v 0)
    (C : MvPowerSeries (Fin 2) ℂ)
    (hC : IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C) :
    ∃ Mν Rν : ℝ, 0 < Mν ∧ 0 < Rν ∧
      ∀ a, ‖MvPowerSeries.coeff a C‖ ≤
        Mν * (a.multinomial : ℝ) / Rν ^ degree a := by
  let L : (Fin 2 → ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
  have hf : AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (x 0, x 1)) 0 := by
    change AnalyticAt ℂ (fun x : Fin 2 → ℂ => v (L x)) 0
    simpa only [map_zero] using! hv.comp (f := fun x : Fin 2 → ℂ => L x) (L.analyticAt 0)
  obtain ⟨Mν, Rν, hM, hR, D, hBound, _hValues, hAny, _hBall⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor 2 1
      (fun _ => fun x : Fin 2 → ℂ => v (x 0, x 1)) (fun _ => hf)
  have hEq : C = D 0 := by
    obtain ⟨p, hp⟩ := hf
    apply MvPowerSeries.ext
    intro a
    rw [hC p hp a, hAny 0 p hp a]
  refine ⟨Mν, Rν, hM, hR, ?_⟩
  intro a
  rw [hEq]
  exact hBound 0 a

private theorem normal_joint_bound (p d m : Nat) (C : MvPowerSeries (Fin 2) ℂ)
    (hNN : ∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C))
    (Mν Rν : ℝ)
    (hC : ∀ a, ‖MvPowerSeries.coeff a C‖ ≤ Mν * (a.multinomial : ℝ) / Rν ^ degree a)
    (u : Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ))
    (hDom : ∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n
        (realNormalCoefficients (timeRadialLift (Base p d) C)))) :
    ∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
      Mν * ((Finsupp.optionElim n a).multinomial : ℝ) / Rν ^ (n + degree a) := by
  intro i n a
  let bν := Finsupp.cons n (Finsupp.single (0 : Fin 1) (degree a))
  have hb := hDom i n a
  rw [coeff_realNormalCoefficients] at hb
  change ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
    (MvPowerSeries.coeff a (PowerSeries.coeff n
      (MvPowerSeries.optionEquivLeft (Base p d) ℂ (normalRadialLift (Base p d) C)))).re at hb
  rw [coeff_normal_radial_profile] at hb
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hb
  have hn : (MvPowerSeries.coeff bν C).re = ‖MvPowerSeries.coeff bν C‖ :=
    Complex.re_eq_norm.mpr (Complex.nonneg_iff.mpr ⟨(hNN bν).2, (hNN bν).1.symm⟩)
  change ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
    (a.multinomial : ℝ) * (MvPowerSeries.coeff bν C).re at hb
  rw [hn] at hb
  calc
    _ ≤ (a.multinomial : ℝ) * ‖MvPowerSeries.coeff bν C‖ := hb
    _ ≤ (a.multinomial : ℝ) *
        (Mν * (bν.multinomial : ℝ) / Rν ^ degree bν) :=
      mul_le_mul_of_nonneg_left (hC bν) (Nat.cast_nonneg _)
    _ = Mν * ((Finsupp.optionElim n a).multinomial : ℝ) / Rν ^ (n + degree a) := by
      rw [show degree bν = n + degree a from degree_scalar_index n (degree a)]
      have hm := congrArg (fun z : Nat => (z : ℝ)) (multinomial_joint_factor n a)
      rw [Nat.cast_mul] at hm
      calc
        _ = Mν * ((a.multinomial : ℝ) * (bν.multinomial : ℝ)) /
            Rν ^ (n + degree a) := by ring
        _ = _ := by rw [hm]

private theorem flat_joint_bound (p d m : Nat) (Mν Rν : ℝ)
    (u : Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ))
    (h : ∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
      Mν * ((Finsupp.optionElim n a).multinomial : ℝ) / Rν ^ (n + degree a)) :
    ∀ i a, ‖MvPowerSeries.coeff a (jointSeries p d (u i))‖ ≤
      Mν * (a.multinomial : ℝ) / Rν ^ degree a := by
  intro i a
  let b := Finsupp.embDomain (jointIndexEquiv p d).toEmbedding a
  have hm : (Finsupp.optionElim (b none) b.some).multinomial = a.multinomial := by
    rw [Finsupp.optionElim_some]
    exact multinomial_emb (jointIndexEquiv p d).toEmbedding a
  have hd : b none + degree b.some = degree a := by
    calc
      _ = degree (Finsupp.optionElim (b none) b.some) := (degree_option _ _).symm
      _ = degree b := congrArg degree (Finsupp.optionElim_some b)
      _ = _ := degree_emb (jointIndexEquiv p d).toEmbedding a
  have hb := h i (b none) b.some
  rw [hm, hd] at hb
  exact hb

private theorem flat_zero_row (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Base p d) ℂ))
    (h0 : PowerSeries.constantCoeff u = 0)
    (a : Fin (Count p d) →₀ Nat)
    (ha : a ((jointIndexEquiv p d).symm none) = 0) :
    MvPowerSeries.coeff a (jointSeries p d u) = 0 := by
  let b := Finsupp.embDomain (jointIndexEquiv p d).toEmbedding a
  have hb : b none = 0 := (emb_apply_equiv (jointIndexEquiv p d) a none).trans ha
  change MvPowerSeries.coeff b.some (PowerSeries.coeff (b none) u) = 0
  rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]

private theorem zero_value_of_row {N : Nat} (t : Fin N)
    (S : MvPowerSeries (Fin N) ℂ) (f : (Fin N → ℂ) → ℂ)
    (hRow : ∀ a, a t = 0 → MvPowerSeries.coeff a S = 0)
    (x : Fin N → ℂ) (hx : x t = 0)
    (hSum : HasSum (fun a : Fin N →₀ Nat =>
      MvPowerSeries.coeff a S * a.prod (fun j k => x j ^ k)) (f x)) : f x = 0 := by
  classical
  have hTerm (a : Fin N →₀ Nat) :
      MvPowerSeries.coeff a S * a.prod (fun j k => x j ^ k) = 0 := by
    by_cases ha : a t = 0
    · rw [hRow a ha, zero_mul]
    · have ht : t ∈ a.support := Finsupp.mem_support_iff.mpr ha
      have hp : a.prod (fun j k => x j ^ k) = 0 := by
        change (∏ j ∈ a.support, x j ^ a j) = 0
        apply Finset.prod_eq_zero ht
        rw [hx, zero_pow ha]
      rw [hp, mul_zero]
  have hZero : HasSum (fun a : Fin N →₀ Nat =>
      MvPowerSeries.coeff a S * a.prod (fun j k => x j ^ k)) 0 := by
    simpa only [hTerm] using (hasSum_zero : HasSum (fun _ : Fin N →₀ Nat => (0 : ℂ)) 0)
  exact hSum.unique hZero

/-- Fresh Cauchy constants of the SAME actual analytic nu reconstruct the
GIVEN u on a common positive original-Pi-norm ball. Literal coefficients and
the full zero-initial row are retained. No PDE/composition/uniqueness is asserted. -/
theorem exists_analytic_family_of_majorized_normal_series
    (p d m : Nat) (v : (ℂ × ℂ) → ℂ) (hv : AnalyticAt ℂ v 0)
    (C : MvPowerSeries (Fin 2) ℂ)
    (hC : IsCanonicalTaylor (fun x : Fin 2 → ℂ => v (x 0, x 1)) C)
    (hNN : ∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C))
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hDom : ∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
      MvPowerSeries.coeff a (PowerSeries.coeff n
        (realNormalCoefficients (timeRadialLift (Fin p ⊕ Fin d) C)))) :
    ∃ Mν Rν : ℝ, 0 < Mν ∧ 0 < Rν ∧
      0 < Rν / (((1 + p + d : Nat) : ℝ) + 1) ∧
      (∀ a, ‖MvPowerSeries.coeff a C‖ ≤
        Mν * (a.multinomial : ℝ) / Rν ^ a.sum (fun _ k => k)) ∧
      (∀ i a, ‖MvPowerSeries.coeff a (jointSeries p d (u i))‖ ≤
        Mν * (a.multinomial : ℝ) / Rν ^ a.sum (fun _ k => k)) ∧
      ∃ (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
        (P : Fin m → FormalMultilinearSeries ℂ (Fin (1 + p + d) → ℂ) ℂ),
        HasFPowerSeriesAt (fun x i => U i x) (FormalMultilinearSeries.pi P) 0 ∧
        AnalyticOnNhd ℂ (fun x i => U i x)
          (Metric.ball 0 (Rν / (((1 + p + d : Nat) : ℝ) + 1))) ∧
        ∀ i,
          HasFPowerSeriesOnBall (U i) (P i) 0
            (ENNReal.ofReal (Rν / (((1 + p + d : Nat) : ℝ) + 1))) ∧
          HasFPowerSeriesAt (U i) (P i) 0 ∧
          AnalyticOnNhd ℂ (U i) (Metric.ball 0 (Rν / (((1 + p + d : Nat) : ℝ) + 1))) ∧
          IsCanonicalTaylor (U i) (jointSeries p d (u i)) ∧
          (∀ n, ‖P i n‖ ≤ (Mν / Rν ^ n) * ((1 + p + d : Nat) : ℝ) ^ n) ∧
          (∀ n a, MvPowerSeries.coeff
            (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding
              (Finsupp.optionElim n a)) (jointSeries p d (u i)) =
                MvPowerSeries.coeff a (PowerSeries.coeff n (u i))) ∧
          (∀ x : Fin (1 + p + d) → ℂ, ‖x‖ < Rν / (((1 + p + d : Nat) : ℝ) + 1) →
            Summable (fun a : Fin (1 + p + d) →₀ Nat =>
              ‖MvPowerSeries.coeff a (jointSeries p d (u i)) *
                a.prod (fun j k => x j ^ k)‖) ∧
            HasSum (fun a : Fin (1 + p + d) →₀ Nat =>
              MvPowerSeries.coeff a (jointSeries p d (u i)) *
                a.prod (fun j k => x j ^ k)) (U i x)) ∧
          (∀ a, a ((jointIndexEquiv p d).symm none) = 0 →
            MvPowerSeries.coeff a (jointSeries p d (u i)) = 0) ∧
          (∀ x : Fin (1 + p + d) → ℂ,
            ‖x‖ < Rν / (((1 + p + d : Nat) : ℝ) + 1) →
            x ((jointIndexEquiv p d).symm none) = 0 → U i x = 0) := by
  obtain ⟨Mν, Rν, hM, hR, hνBound⟩ := fresh_nu_cauchy v hv C hC
  have hNormal := normal_joint_bound p d m C hNN Mν Rν hνBound u hDom
  have hJoint := flat_joint_bound p d m Mν Rν u hNormal
  have hr : 0 < Rν / (((Count p d : Nat) : ℝ) + 1) := div_pos hR (by positivity)
  have hRec (i : Fin m) :=
    (FiniteCoordinateTaylor.CKGeometricSeriesReconstruction.exists_analytic_of_geometric_coefficients
      (Count p d) (jointSeries p d (u i)) Mν Rν hM hR (hJoint i)).2
  choose U P hPkg using hRec
  refine ⟨Mν, Rν, hM, hR, hr, hνBound, hJoint, U, P,
    HasFPowerSeriesAt.pi (fun i => (hPkg i).2.1),
    AnalyticOnNhd.pi (fun i => (hPkg i).2.2.1), ?_⟩
  intro i
  rcases hPkg i with ⟨hOn, hAt, hAn, hCan, hNorm, hValues⟩
  refine ⟨hOn, hAt, hAn, hCan, hNorm, jointSeries_coefficient p d (u i),
    hValues, flat_zero_row p d (u i) (h0 i), ?_⟩
  intro x hx ht
  exact zero_value_of_row ((jointIndexEquiv p d).symm none)
    (jointSeries p d (u i)) (U i) (flat_zero_row p d (u i) (h0 i)) x ht
    (hValues x hx).2

end ProjectiveTwistorEinsteinGerms.CKMajorizedSeriesAnalyticReconstruction

namespace ProjectiveTwistorEinsteinGerms.CKQuasilinearActualAnalyticExistence

open scoped BigOperators Topology ENNReal
open CKQuasilinearMajorantDomination CKGeometricStateMajorant
open CKQuasilinearNormalInduction CKMajorizedSeriesAnalyticReconstruction

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Point (p d : Nat) := Fin (1 + p + d) → ℂ
private abbrev Normal (p d m : Nat) :=
  Fin m → PowerSeries (MvPowerSeries (Base p d) ℂ)

/-- Actual analytic representatives of the SAME literal F0+sum A*W formal
solution. Inputs are only the source coefficients and their common displayed
Cauchy bound. There is no domination,analytic-U,convergence or PDE witness input. -/
theorem exists_same_formal_and_actual_analytic_family
    (p d m : Nat) (M R : ℝ) (hM : 0 < M) (hR : 0 < R)
    (F0 : Fin m → MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (A : Fin m → Fin m → Fin d →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i a, ‖MvPowerSeries.coeff a (F0 i)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))
    (hA : ∀ i j a b, ‖MvPowerSeries.coeff b (A i j a)‖ ≤
      M * (b.multinomial : ℝ) / R ^ b.sum (fun _ k => k)) :
    ∃ (v : (ℂ × ℂ) → ℂ) (C : MvPowerSeries (Fin 2) ℂ)
      (u : (Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))) (Mν Rν ρ : ℝ)
      (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
      (P : Fin m → FormalMultilinearSeries ℂ ((Fin (1 + p + d) → ℂ)) ℂ),
      0 < Mν ∧ 0 < Rν ∧ 0 < ρ ∧
      ρ ≤ Rν / (((1 + p + d : Nat) : ℝ) + 1) ∧
      v 0 = 0 ∧ AnalyticOnNhd ℂ v (Metric.ball 0 ρ) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) ρ, v (0, s) = 0) ∧
      FiniteCoordinateTaylorCalculus.IsCanonicalTaylor
        (fun x : Fin 2 → ℂ => v (x 0, x 1)) C ∧
      (∀ a, CKFormalPositiveCoefficients.NonnegativeCoefficient (MvPowerSeries.coeff a C)) ∧
      (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
      (∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs
        (literalQuasilinear p d m F0 A) u i) ∧
      (∀ i n, PowerSeries.coeff (n + 1) (u i) =
        algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
          PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
            (literalQuasilinear p d m F0 A) u i)) ∧
      (∀ i n a, ‖MvPowerSeries.coeff a (PowerSeries.coeff n (u i))‖ ≤
        MvPowerSeries.coeff a (PowerSeries.coeff n
          (realNormalCoefficients (timeRadialLift (Fin p ⊕ Fin d) C)))) ∧
      (∀ a, ‖MvPowerSeries.coeff a C‖ ≤
        Mν * (a.multinomial : ℝ) / Rν ^ a.sum (fun _ k => k)) ∧
      (∀ i a, ‖MvPowerSeries.coeff a (jointSeries p d (u i))‖ ≤
        Mν * (a.multinomial : ℝ) / Rν ^ a.sum (fun _ k => k)) ∧
      HasFPowerSeriesAt (fun x i => U i x) (FormalMultilinearSeries.pi P) 0 ∧
      AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 ρ) ∧
      ∀ i,
        HasFPowerSeriesOnBall (U i) (P i) 0 (ENNReal.ofReal ρ) ∧
        HasFPowerSeriesAt (U i) (P i) 0 ∧
        AnalyticOnNhd ℂ (U i) (Metric.ball 0 ρ) ∧
        FiniteCoordinateTaylorCalculus.IsCanonicalTaylor (U i) (jointSeries p d (u i)) ∧
        (∀ n, ‖P i n‖ ≤ (Mν / Rν ^ n) * ((1 + p + d : Nat) : ℝ) ^ n) ∧
        (∀ n a, MvPowerSeries.coeff
          (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding
            (Finsupp.optionElim n a)) (jointSeries p d (u i)) =
              MvPowerSeries.coeff a (PowerSeries.coeff n (u i))) ∧
        (∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ →
          Summable (fun a : Fin (1 + p + d) →₀ Nat =>
            ‖MvPowerSeries.coeff a (jointSeries p d (u i)) *
              a.prod (fun j k => x j ^ k)‖) ∧
          HasSum (fun a : Fin (1 + p + d) →₀ Nat =>
            MvPowerSeries.coeff a (jointSeries p d (u i)) *
              a.prod (fun j k => x j ^ k)) (U i x)) ∧
        (∀ a, a ((jointIndexEquiv p d).symm none) = 0 →
          MvPowerSeries.coeff a (jointSeries p d (u i)) = 0) ∧
        (∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ →
          x ((jointIndexEquiv p d).symm none) = 0 → U i x = 0) := by
  obtain ⟨v, rν, C, hrν, hv0, hv, hSlice, hC, hNN, huExist⟩ :=
    CKQuasilinearGeometricSupersolution.exists_actual_majorized_formal_solution
      p d m M R hM hR F0 A hF0 hA
  obtain ⟨u, hu, _hFormalUnique⟩ := huExist
  rcases hu with ⟨hu0, huEq, huRec, huDom⟩
  have hvAt : AnalyticAt ℂ v (0 : ℂ × ℂ) := hv 0 (Metric.mem_ball_self hrν)
  obtain ⟨Mν, Rν, hMν, hRν, hrU, hνBound, huBound, U, P, hUAt, hUAn, hComponents⟩ :=
    exists_analytic_family_of_majorized_normal_series p d m v hvAt C hC hNN u hu0 huDom
  let rU : ℝ := Rν / (((1 + p + d : Nat) : ℝ) + 1)
  let ρ : ℝ := min rν rU
  have hρ : 0 < ρ := lt_min hrν hrU
  have hρν : ρ ≤ rν := min_le_left _ _
  have hρU : ρ ≤ rU := min_le_right _ _
  have hνCommon : AnalyticOnNhd ℂ v (Metric.ball 0 ρ) :=
    hv.mono (Metric.ball_subset_ball hρν)
  have hSliceCommon : ∀ s ∈ Metric.ball (0 : ℂ) ρ, v (0, s) = 0 := by
    intro s hs
    exact hSlice s (Metric.ball_subset_ball hρν hs)
  have hUCommon : AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 ρ) :=
    hUAn.mono (Metric.ball_subset_ball hρU)
  refine ⟨v, C, u, Mν, Rν, ρ, U, P, hMν, hRν, hρ, hρU,
    hv0, hνCommon, hSliceCommon, hC, hNN, hu0, huEq, huRec, huDom,
    hνBound, huBound, hUAt, hUCommon, ?_⟩
  intro i
  rcases hComponents i with ⟨hOn, hAt, hAn, hCan, hNorm, hCoeff, hValues, hRow, hZero⟩
  have hOnCommon : HasFPowerSeriesOnBall (U i) (P i) 0 (ENNReal.ofReal ρ) :=
    hOn.mono (ENNReal.ofReal_pos.mpr hρ) (ENNReal.ofReal_le_ofReal hρU)
  refine ⟨hOnCommon, hAt, hAn.mono (Metric.ball_subset_ball hρU), hCan,
    hNorm, hCoeff, ?_, hRow, ?_⟩
  · intro x hx
    exact hValues x (lt_of_lt_of_le hx hρU)
  · intro x hx ht
    exact hZero x (lt_of_lt_of_le hx hρU) ht

end ProjectiveTwistorEinsteinGerms.CKQuasilinearActualAnalyticExistence

namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearTaylorData

open scoped BigOperators Topology
open FiniteCoordinateTaylorCalculus CKQuasilinearMajorantDomination

/-- Move the SAME normal/parameter/tangential/state coordinates to native slots. -/
def actualToNative (p d m : Nat) :
    (Option (Fin p ⊕ Fin d) ⊕ Fin m) ≃ ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) where
  toFun
    | Sum.inl none => Sum.inr none
    | Sum.inl (some b) => Sum.inl b
    | Sum.inr i => Sum.inr (some i)
  invFun
    | Sum.inl b => Sum.inl (some b)
    | Sum.inr none => Sum.inl none
    | Sum.inr (some i) => Sum.inr i
  left_inv s := by
    cases s with
    | inl s => cases s <;> rfl
    | inr i => rfl
  right_inv s := by
    cases s with
    | inl b => rfl
    | inr s => cases s <;> rfl

/-- A finite coordinate chart;its inverse is always retained explicitly. -/
def sourceIndexEquiv (p d m : Nat) :
    Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) ≃
      (Option (Fin p ⊕ Fin d) ⊕ Fin m) :=
  (Fintype.equivFin _).symm

def nativeIndexEquiv (p d m : Nat) :
    Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) ≃
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) :=
  (sourceIndexEquiv p d m).trans (actualToNative p d m)

/-- Actual continuous linear pullback of a Fin-coordinate point. -/
def sourcePoint (p d m : Nat) :
    (Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) → ℂ) →L[ℂ]
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) :=
  ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.proj (R := ℂ) ((sourceIndexEquiv p d m).symm s)

theorem sourcePoint_norm (p d m : Nat)
    (x : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) → ℂ) :
    ‖sourcePoint p d m x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro s
    exact norm_le_pi_norm x ((sourceIndexEquiv p d m).symm s)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (sourcePoint p d m x))).mpr
    intro j
    have h := norm_le_pi_norm (sourcePoint p d m x) (sourceIndexEquiv p d m j)
    simpa only [sourcePoint, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Equiv.symm_apply_apply] using h

/-- The literal finite family contains exactly every F0_i and every A_ija. -/
def sourceFamily {p d m : Nat}
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ) :
    (Fin m ⊕ ((Fin m × Fin m) × Fin d)) →
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ
  | Sum.inl i => F0 i
  | Sum.inr ((i, j), a) => A i j a

private theorem sourceFamily_analytic {p d m : Nat}
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (c : Fin m ⊕ ((Fin m × Fin m) × Fin d)) :
    AnalyticAt ℂ (sourceFamily F0 A c) 0 := by
  cases c with
  | inl i => exact hF0 i
  | inr c => exact hA c.1.1 c.1.2 c.2

private theorem native_reindex_norm (p d m : Nat)
    (x : ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) → ℂ) :
    ‖fun j => x (nativeIndexEquiv p d m j)‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      (fun j => norm_le_pi_norm x (nativeIndexEquiv p d m j))
  · apply (pi_norm_le_iff_of_nonneg
      (norm_nonneg (fun j => x (nativeIndexEquiv p d m j)))).mpr
    intro s
    simpa only [Equiv.apply_symm_apply] using
      norm_le_pi_norm (fun j => x (nativeIndexEquiv p d m j))
        ((nativeIndexEquiv p d m).symm s)

private theorem emb_inverse {S T : Type*} (e : S ≃ T) (a : T →₀ ℕ) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding a) = a := by
  apply Finsupp.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding a)
    (e.toEmbedding i) = a (e i)
  rw [Finsupp.embDomain_apply_self]
  simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
    Finsupp.embDomain_apply_self e.symm.toEmbedding a (e i)

private theorem degree_emb {S T : Type*} (e : S ↪ T) (a : S →₀ ℕ) :
    (Finsupp.embDomain e a).sum (fun _ k => k) = a.sum (fun _ k => k) := by
  simp only [Finsupp.sum_embDomain]

private theorem multinomial_emb {S T : Type*} (e : S ↪ T) (a : S →₀ ℕ) :
    (Finsupp.embDomain e a).multinomial = a.multinomial := by
  simp only [Finsupp.multinomial, Finsupp.sum_embDomain, Finsupp.prod_embDomain]

private theorem coeff_renameEquiv {S T : Type*} (e : S ≃ T)
    (C : MvPowerSeries S ℂ) (a : T →₀ ℕ) :
    MvPowerSeries.coeff a (MvPowerSeries.renameEquiv ℂ e C) =
      MvPowerSeries.coeff (Finsupp.embDomain e.symm.toEmbedding a) C := by
  have h := MvPowerSeries.coeff_embDomain_rename e.toEmbedding C
    (Finsupp.embDomain e.symm.toEmbedding a)
  rw [emb_inverse] at h
  exact h

private theorem renamed_geometric_bound {S T : Type*} (e : S ≃ T)
    (C : MvPowerSeries S ℂ) (M R : ℝ)
    (h : ∀ a, ‖MvPowerSeries.coeff a C‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) :
    ∀ a, ‖MvPowerSeries.coeff a (MvPowerSeries.renameEquiv ℂ e C)‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k) := by
  intro a
  rw [coeff_renameEquiv]
  simpa only [multinomial_emb, degree_emb] using h (Finsupp.embDomain e.symm.toEmbedding a)

/-- One finite-family application yields native coefficients for the SAME
actual F0/A,common positive M,R,all literal coefficient bounds,and the actual
gradient-linear formal constructor with its geometric coefficient comparison.
Canonicality is stated in a fixed isometric Fin chart via the inverse rename;
it is an actual IsCanonicalTaylor conclusion,not a new witness interface. -/
theorem exists_canonical_quasilinear_source (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∃ C : (Fin m ⊕ ((Fin m × Fin m) × Fin d)) →
        MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ,
        (∀ c a, ‖MvPowerSeries.coeff a (C c)‖ ≤
          M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) ∧
        (∀ c, IsCanonicalTaylor
          (fun x => sourceFamily F0 A c (sourcePoint p d m x))
          ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c))) ∧
        (∀ c (x : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) → ℂ),
          ‖x‖ < R / ((Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m) : ℝ) + 1) →
          Summable (fun a => ‖MvPowerSeries.coeff a
            ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)) *
              a.prod (fun j k => x j ^ k)‖) ∧
          HasSum (fun a => MvPowerSeries.coeff a
            ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)) *
              a.prod (fun j k => x j ^ k))
            (sourceFamily F0 A c (sourcePoint p d m x))) ∧
        ∃ F : Fin m →
          MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ,
          F = literalQuasilinear p d m (fun i => C (Sum.inl i))
            (fun i j a => C (Sum.inr ((i, j), a))) ∧
          (∀ i, F i =
            MvPowerSeries.rename
                (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                  (Function.Embedding.optionMap Function.Embedding.inl)) (C (Sum.inl i)) +
              ∑ j : Fin m, ∑ a : Fin d,
                (MvPowerSeries.rename
                    (Function.Embedding.sumMap (Function.Embedding.refl (Fin p ⊕ Fin d))
                      (Function.Embedding.optionMap Function.Embedding.inl))
                    (C (Sum.inr ((i, j), a))) *
                  MvPowerSeries.X (Sum.inr (some (Sum.inr (j, a)))))) ∧
          (∀ i, CoefficientMajorized (F i)
            (literalQuasilinear p d m
              (fun _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)))
              (fun _ _ _ => (fun a => M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k))) i)) := by
  let I := Fin m ⊕ ((Fin m × Fin m) × Fin d)
  let N := Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)
  let L := Fintype.card I
  let e : I ≃ Fin L := Fintype.equivFin I
  let family : Fin L → (Fin N → ℂ) → ℂ :=
    fun l x => sourceFamily F0 A (e.symm l) (sourcePoint p d m x)
  have hf (l : Fin L) : AnalyticAt ℂ (family l) 0 := by
    exact (sourceFamily_analytic F0 A hF0 hA (e.symm l)).comp_of_eq
      ((sourcePoint p d m).analyticAt 0) (map_zero _)
  obtain ⟨M, R, hM, hR, D, hBound, hValues, hAny, hBall⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N L family hf
  let J := MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)
  let C := fun c : I => J (D (e c))
  have hback (c : I) : J.symm (C c) = D (e c) := J.symm_apply_apply _
  have hNative (c : I) (a : ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) →₀ ℕ) :
      ‖MvPowerSeries.coeff a (C c)‖ ≤
        M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k) :=
    renamed_geometric_bound (nativeIndexEquiv p d m) (D (e c)) M R (hBound (e c)) a
  let F := literalQuasilinear p d m (fun i => C (Sum.inl i))
    (fun i j a => C (Sum.inr ((i, j), a)))
  refine ⟨M, R, hM, hR, C, hNative, ?_, ?_, F, rfl, ?_, ?_⟩
  · intro c q hq a
    rw [hback]
    have hq' : HasFPowerSeriesAt (family (e c)) q 0 := by
      simpa only [family, Equiv.symm_apply_apply] using hq
    exact hAny (e c) q hq' a
  · intro c x hx
    rw [show (MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c) =
      D (e c) from hback c]
    have hv := hValues (e c) x (hBall x hx)
    simpa only [family, Equiv.symm_apply_apply] using hv
  · intro i
    exact literalQuasilinear_eq p d m (fun i => C (Sum.inl i))
      (fun i j a => C (Sum.inr ((i, j), a))) i
  · intro i
    exact literal_quasilinear_geometric_majorization p d m M R
      (fun i => C (Sum.inl i)) (fun i j a => C (Sum.inr ((i, j), a)))
      (fun i a => hNative (Sum.inl i) a)
      (fun i j a b => hNative (Sum.inr ((i, j), a)) b) i

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearTaylorData

namespace ProjectiveTwistorEinsteinGerms.CKJointSeriesDerivativeAdapter

open scoped BigOperators Topology
open CKMajorizedSeriesAnalyticReconstruction FiniteCoordinateTaylorCalculus

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Point (p d : Nat) := Fin (1 + p + d) → ℂ
private abbrev TimeSlot (p d : Nat) := (jointIndexEquiv p d).symm none
private abbrev TangentSlot (p d : Nat) (b : Base p d) :=
  (jointIndexEquiv p d).symm (some b)

/-- Actual joint variable rename,then actual normal coefficient curry. -/
def normalAdapter (p d : Nat) : MvPowerSeries (Fin (1 + p + d)) ℂ ≃ₐ[ℂ]
    PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
  (MvPowerSeries.renameEquiv ℂ (jointIndexEquiv p d)).trans
    (MvPowerSeries.optionEquivLeft (Fin p ⊕ Fin d) ℂ)

private def jointMulti (p d : Nat) (n : Nat) (a : Base p d →₀ Nat) :
    Fin (1 + p + d) →₀ Nat :=
  Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding (Finsupp.optionElim n a)

private theorem emb_inverse {A B : Type*} (e : A ≃ B) (b : B →₀ Nat) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b) = b := by
  apply Finsupp.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b)
    (e.toEmbedding i) = b (e i)
  rw [Finsupp.embDomain_apply_self]
  simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
    Finsupp.embDomain_apply_self e.symm.toEmbedding b (e i)

private theorem adapter_coeff (p d : Nat) (S : MvPowerSeries (Fin (1 + p + d)) ℂ)
    (n : Nat) (a : Base p d →₀ Nat) :
    MvPowerSeries.coeff a (PowerSeries.coeff n (normalAdapter p d S)) =
      MvPowerSeries.coeff (jointMulti p d n a) S := by
  change MvPowerSeries.coeff a (PowerSeries.coeff n
    (MvPowerSeries.optionEquivLeft (Base p d) ℂ
      (MvPowerSeries.rename (jointIndexEquiv p d).toEmbedding S))) = _
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft]
  have h := MvPowerSeries.coeff_embDomain_rename (jointIndexEquiv p d).toEmbedding S
    (jointMulti p d n a)
  rw [jointMulti, emb_inverse] at h
  exact h

private theorem adapter_joint (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Base p d) ℂ)) :
    normalAdapter p d (jointSeries p d u) = u := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [adapter_coeff]
  exact jointSeries_coefficient p d u n a

private theorem jointMulti_apply (p d : Nat) (n : Nat) (a : Base p d →₀ Nat)
    (b : Option (Base p d)) :
    jointMulti p d n a ((jointIndexEquiv p d).symm b) = Finsupp.optionElim n a b := by
  simpa only [jointMulti, Equiv.toEmbedding_apply] using
    Finsupp.embDomain_apply_self (jointIndexEquiv p d).symm.toEmbedding
      (Finsupp.optionElim n a) b

private theorem jointMulti_normal_add (p d : Nat) (n : Nat) (a : Base p d →₀ Nat) :
    jointMulti p d n a + Finsupp.single (TimeSlot p d) 1 = jointMulti p d (n + 1) a := by
  classical
  apply Finsupp.ext
  intro j
  obtain ⟨b, rfl⟩ := (jointIndexEquiv p d).symm.surjective j
  cases b with
  | none => simp [Finsupp.add_apply, jointMulti_apply, TimeSlot]
  | some b =>
    simp [Finsupp.add_apply, jointMulti_apply, TimeSlot,
      (jointIndexEquiv p d).symm.injective.eq_iff]

private theorem jointMulti_tangent_add (p d : Nat) (n : Nat)
    (a : Base p d →₀ Nat) (b : Base p d) :
    jointMulti p d n a + Finsupp.single (TangentSlot p d b) 1 =
      jointMulti p d n (a + Finsupp.single b 1) := by
  classical
  apply Finsupp.ext
  intro j
  obtain ⟨c, rfl⟩ := (jointIndexEquiv p d).symm.surjective j
  cases c with
  | none =>
    simp [Finsupp.add_apply, jointMulti_apply, TangentSlot,
      (jointIndexEquiv p d).symm.injective.eq_iff]
  | some c =>
    by_cases hcb : c = b
    · subst c
      simp [Finsupp.add_apply, jointMulti_apply, TangentSlot]
    · simp [Finsupp.add_apply, jointMulti_apply, TangentSlot,
        (jointIndexEquiv p d).symm.injective.eq_iff, hcb]

private theorem adapter_normal (p d : Nat) (S : MvPowerSeries (Fin (1 + p + d)) ℂ) :
    normalAdapter p d (MvPowerSeries.pderiv (TimeSlot p d) S) =
      PowerSeries.derivative (normalAdapter p d S) := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [adapter_coeff, MvPowerSeries.coeff_pderiv, jointMulti_normal_add,
    jointMulti_apply, Finsupp.optionElim_apply_none, PowerSeries.coeff_derivative]
  have hn : (n : MvPowerSeries (Base p d) ℂ) + 1 = MvPowerSeries.C ((n : ℂ) + 1) := by simp
  rw [hn, MvPowerSeries.coeff_mul_C, adapter_coeff]

private theorem adapter_tangent (p d : Nat) (S : MvPowerSeries (Fin (1 + p + d)) ℂ)
    (b : Base p d) :
    normalAdapter p d (MvPowerSeries.pderiv (TangentSlot p d b) S) =
      PowerSeries.mk (fun n => MvPowerSeries.pderiv b
        (PowerSeries.coeff n (normalAdapter p d S))) := by
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  rw [adapter_coeff, MvPowerSeries.coeff_pderiv, jointMulti_tangent_add,
    jointMulti_apply, Finsupp.optionElim_apply_some,
    PowerSeries.coeff_mk, MvPowerSeries.coeff_pderiv, adapter_coeff]

/-- The same original u is recovered,and both normal and arbitrary base
partials commute. Spatial b=inr a and parameter b=inl q are both retained. -/
theorem normalAdapter_joint_partials (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    normalAdapter p d (jointSeries p d u) = u ∧
    MvPowerSeries.pderiv ((jointIndexEquiv p d).symm none) (jointSeries p d u) =
      jointSeries p d (PowerSeries.derivative u) ∧
    ∀ b : Fin p ⊕ Fin d,
      MvPowerSeries.pderiv ((jointIndexEquiv p d).symm (some b)) (jointSeries p d u) =
        jointSeries p d (PowerSeries.mk (fun n =>
          MvPowerSeries.pderiv b (PowerSeries.coeff n u))) := by
  refine ⟨adapter_joint p d u, ?_, ?_⟩
  · apply (normalAdapter p d).injective
    rw [adapter_normal, adapter_joint, adapter_joint]
  · intro b
    apply (normalAdapter p d).injective
    rw [adapter_tangent, adapter_joint, adapter_joint]

private theorem partial_analytic {N : Nat} {U : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ U 0) (j : Fin N) :
    AnalyticAt ℂ (fun x => fderiv ℂ U x (Pi.single j (1 : ℂ))) 0 := by
  let L : ((Fin N → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin N → ℂ)
  change AnalyticAt ℂ (fun x => L (fderiv ℂ U x)) 0
  exact (L.analyticAt (fderiv ℂ U 0)).comp (f := fderiv ℂ U) hf.fderiv

private theorem partial_canonical {N : Nat} {U : (Fin N → ℂ) → ℂ}
    (hf : AnalyticAt ℂ U 0) (j : Fin N) {S : MvPowerSeries (Fin N) ℂ}
    (hS : IsCanonicalTaylor U S) :
    IsCanonicalTaylor (fun x => fderiv ℂ U x (Pi.single j (1 : ℂ)))
      (MvPowerSeries.pderiv j S) := by
  have hd := partial_analytic hf j
  obtain ⟨_M, _R, _hM, _hR, D, _hBound, _hValues, hAny, _hBall⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1
      (fun _ => fun x => fderiv ℂ U x (Pi.single j (1 : ℂ))) (fun _ => hd)
  have hD : IsCanonicalTaylor (fun x => fderiv ℂ U x (Pi.single j (1 : ℂ))) (D 0) :=
    fun q hq a => hAny 0 q hq a
  have hEq : D 0 = MvPowerSeries.pderiv j S := by
    apply MvPowerSeries.ext
    intro a
    rw [canonical_coordinate_derivative hf j hS hD a, MvPowerSeries.coeff_pderiv]
    exact mul_comm _ _
  rw [← hEq]
  exact hD

private theorem joint_zero_value (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Base p d) ℂ))
    (U : Point p d → ℂ) (hf : AnalyticAt ℂ U 0)
    (hCan : IsCanonicalTaylor U (jointSeries p d u))
    (hu0 : PowerSeries.constantCoeff u = 0) : U 0 = 0 := by
  have h := jointSeries_coefficient p d u 0 (0 : Base p d →₀ Nat)
  simp only [Finsupp.optionElim_zero, Finsupp.single_zero, Finsupp.embDomain_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero] at h
  rw [canonical_zero_coefficient hf hCan] at h
  exact h

/-- Actual partials of the SAME reconstructed U,with canonical coefficients
equal to the nested derivatives of the SAME u. Full u_0=0 derives U(0)=0 and
all parameter/spatial directional values0;no jet0 witness is an input. -/
theorem actual_joint_partials_and_zero_jet (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (U : (Fin (1 + p + d) → ℂ) → ℂ) (hf : AnalyticAt ℂ U 0)
    (hCan : IsCanonicalTaylor U (jointSeries p d u))
    (hu0 : PowerSeries.constantCoeff u = 0) :
    AnalyticAt ℂ
      (fun x => fderiv ℂ U x (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) 0 ∧
    (∀ b : Fin p ⊕ Fin d, AnalyticAt ℂ
      (fun x => fderiv ℂ U x
        (Pi.single ((jointIndexEquiv p d).symm (some b)) (1 : ℂ))) 0) ∧
    IsCanonicalTaylor
      (fun x => fderiv ℂ U x (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ)))
      (jointSeries p d (PowerSeries.derivative u)) ∧
    (∀ b : Fin p ⊕ Fin d, IsCanonicalTaylor
      (fun x => fderiv ℂ U x
        (Pi.single ((jointIndexEquiv p d).symm (some b)) (1 : ℂ)))
      (jointSeries p d (PowerSeries.mk (fun n =>
        MvPowerSeries.pderiv b (PowerSeries.coeff n u))))) ∧
    U 0 = 0 ∧
    ∀ b : Fin p ⊕ Fin d,
      fderiv ℂ U 0 (Pi.single ((jointIndexEquiv p d).symm (some b)) (1 : ℂ)) = 0 := by
  obtain ⟨_hRecover, hNormal, hTangent⟩ := normalAdapter_joint_partials p d u
  have hN := partial_canonical hf ((jointIndexEquiv p d).symm none) hCan
  rw [hNormal] at hN
  have hT (b : Base p d) : IsCanonicalTaylor
      (fun x => fderiv ℂ U x (Pi.single (TangentSlot p d b) (1 : ℂ)))
      (jointSeries p d (PowerSeries.mk (fun n =>
        MvPowerSeries.pderiv b (PowerSeries.coeff n u)))) := by
    have h := partial_canonical hf (TangentSlot p d b) hCan
    rw [hTangent b] at h
    exact h
  refine ⟨partial_analytic hf ((jointIndexEquiv p d).symm none),
    (fun b => partial_analytic hf (TangentSlot p d b)),
    hN, hT, joint_zero_value p d u U hf hCan hu0, ?_⟩
  intro b
  have hD0 : PowerSeries.constantCoeff
      (PowerSeries.mk (fun n => MvPowerSeries.pderiv b (PowerSeries.coeff n u))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero]
  exact joint_zero_value p d _ _ (partial_analytic hf (TangentSlot p d b)) (hT b) hD0

end ProjectiveTwistorEinsteinGerms.CKJointSeriesDerivativeAdapter

namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticExistence

open scoped BigOperators Topology ENNReal
open FiniteCoordinateTaylorCalculus CKQuasilinearMajorantDomination
open CKMajorizedSeriesAnalyticReconstruction ActualQuasilinearTaylorData

/-- Actual source analyticity alone constructs canonical source coefficients,
their common Cauchy bound, and analytic representatives of the SAME literal
quasilinear formal solution with its zero normal row. All p,d,m, including
empty equation/tangential/parameter indices, are retained. -/
theorem exists_same_source_formal_and_actual_analytic_family (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∃ C : (Fin m ⊕ ((Fin m × Fin m) × Fin d)) →
        MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ,
        (∀ c a, ‖MvPowerSeries.coeff a (C c)‖ ≤
          M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k)) ∧
        (∀ c, IsCanonicalTaylor
          (fun x => sourceFamily F0 A c (sourcePoint p d m x))
          ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c))) ∧
        (∀ c (x : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) → ℂ),
          ‖x‖ < R / ((Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m) : ℝ) + 1) →
          Summable (fun a => ‖MvPowerSeries.coeff a
            ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)) *
              a.prod (fun j k => x j ^ k)‖) ∧
          HasSum (fun a => MvPowerSeries.coeff a
            ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)) *
              a.prod (fun j k => x j ^ k))
            (sourceFamily F0 A c (sourcePoint p d m x))) ∧
        ∃ (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
          (Mν Rν ρ : ℝ)
          (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
          (P : Fin m → FormalMultilinearSeries ℂ (Fin (1 + p + d) → ℂ) ℂ),
          0 < Mν ∧ 0 < Rν ∧ 0 < ρ ∧
          ρ ≤ Rν / (((1 + p + d : Nat) : ℝ) + 1) ∧
          (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
          (∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs
            (literalQuasilinear p d m (fun j => C (Sum.inl j))
              (fun j k a => C (Sum.inr ((j, k), a)))) u i) ∧
          (∀ i n, PowerSeries.coeff (n + 1) (u i) =
            algebraMap ℂ (MvPowerSeries (Fin p ⊕ Fin d) ℂ) (((n + 1 : Nat) : ℂ)⁻¹) *
              PowerSeries.coeff n (CKFormalNormalRecursion.formalRhs
                (literalQuasilinear p d m (fun j => C (Sum.inl j))
                  (fun j k a => C (Sum.inr ((j, k), a)))) u i)) ∧
          (∀ i a, ‖MvPowerSeries.coeff a (jointSeries p d (u i))‖ ≤
            Mν * (a.multinomial : ℝ) / Rν ^ a.sum (fun _ k => k)) ∧
          HasFPowerSeriesAt (fun x i => U i x) (FormalMultilinearSeries.pi P) 0 ∧
          AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 ρ) ∧
          ∀ i,
            HasFPowerSeriesOnBall (U i) (P i) 0 (ENNReal.ofReal ρ) ∧
            HasFPowerSeriesAt (U i) (P i) 0 ∧
            AnalyticOnNhd ℂ (U i) (Metric.ball 0 ρ) ∧
            IsCanonicalTaylor (U i) (jointSeries p d (u i)) ∧
            (∀ n, ‖P i n‖ ≤ (Mν / Rν ^ n) * ((1 + p + d : Nat) : ℝ) ^ n) ∧
            (∀ n a, MvPowerSeries.coeff
              (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding
                (Finsupp.optionElim n a)) (jointSeries p d (u i)) =
                  MvPowerSeries.coeff a (PowerSeries.coeff n (u i))) ∧
            (∀ x : Fin (1 + p + d) → ℂ, ‖x‖ < ρ →
              Summable (fun a : Fin (1 + p + d) →₀ Nat =>
                ‖MvPowerSeries.coeff a (jointSeries p d (u i)) *
                  a.prod (fun j k => x j ^ k)‖) ∧
              HasSum (fun a : Fin (1 + p + d) →₀ Nat =>
                MvPowerSeries.coeff a (jointSeries p d (u i)) *
                  a.prod (fun j k => x j ^ k)) (U i x)) ∧
            (∀ a, a ((jointIndexEquiv p d).symm none) = 0 →
              MvPowerSeries.coeff a (jointSeries p d (u i)) = 0) ∧
            (∀ x : Fin (1 + p + d) → ℂ, ‖x‖ < ρ →
              x ((jointIndexEquiv p d).symm none) = 0 → U i x = 0) := by
  obtain ⟨M, R, hM, hR, C, hBound, hCanonical, hSourceValues, _⟩ :=
    exists_canonical_quasilinear_source p d m F0 A hF0 hA
  obtain ⟨_v, _Cν, u, Mν, Rν, ρ, U, P,
      hMν, hRν, hρ, hρle, _hv0, _hv, _hSlice, _hCν, _hNN,
      hu0, huEq, huRec, _huDom, _hνBound, huBound, hUAt, hUAn, hComponents⟩ :=
    CKQuasilinearActualAnalyticExistence.exists_same_formal_and_actual_analytic_family
      p d m M R hM hR (fun i => C (Sum.inl i))
      (fun i j a => C (Sum.inr ((i, j), a)))
      (fun i a => hBound (Sum.inl i) a)
      (fun i j a b => hBound (Sum.inr ((i, j), a)) b)
  exact ⟨M, R, hM, hR, C, hBound, hCanonical, hSourceValues,
    u, Mν, Rν, ρ, U, P, hMν, hRν, hρ, hρle,
    hu0, huEq, huRec, huBound, hUAt, hUAn, hComponents⟩

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticExistence

namespace ProjectiveTwistorEinsteinGerms.CKActualStateInputTaylor

open scoped BigOperators Topology
open CKMajorizedSeriesAnalyticReconstruction ActualQuasilinearTaylorData
open FiniteCoordinateTaylorCalculus

private abbrev Coord (N : Nat) := Fin N → ℂ
private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev SourceIndex (p d m : Nat) := Option (Base p d) ⊕ Fin m

private theorem canonical_exists {N : Nat} (f : Coord N → ℂ)
    (hf : AnalyticAt ℂ f 0) : ∃ C, IsCanonicalTaylor f C := by
  obtain ⟨_, _, _, _, C, _, _, hAny, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1
      (fun _ => f) (fun _ => hf)
  exact ⟨C 0, fun q hq a => hAny 0 q hq a⟩

private theorem canonical_const_eq {N : Nat} (c : ℂ)
    {C : MvPowerSeries (Fin N) ℂ} (hC : IsCanonicalTaylor (fun _ => c) C) :
    C = MvPowerSeries.C c := by
  classical
  apply MvPowerSeries.ext
  intro a
  by_cases ha : a = 0
  · subst a
    rw [canonical_zero_coefficient (analyticAt_const (v := c)) hC]
    simp
  · rw [hC (constFormalMultilinearSeries ℂ (Coord N) c) hasFPowerSeriesAt_const a]
    have hd : a.sum (fun _ k => k) ≠ 0 := by
      change a.degree ≠ 0
      exact (Finsupp.degree_eq_zero_iff a).not.mpr ha
    simp only [constFormalMultilinearSeries_apply_of_nonzero hd,
      zero_apply, ite_self, Finset.sum_const_zero,
      MvPowerSeries.coeff_C, ite_eq_right ha]

private theorem partial_analytic {N : Nat} {f : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) (j : Fin N) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x (Pi.single j (1 : ℂ))) 0 := by
  let L : (Coord N →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Coord N)
  change AnalyticAt ℂ (fun x => L (fderiv ℂ f x)) 0
  exact (L.analyticAt (fderiv ℂ f 0)).comp (f := fderiv ℂ f) hf.fderiv

private theorem canonical_partial {N : Nat} {f : Coord N → ℂ}
    (hf : AnalyticAt ℂ f 0) {C : MvPowerSeries (Fin N) ℂ}
    (hC : IsCanonicalTaylor f C) (j : Fin N) :
    IsCanonicalTaylor (fun x => fderiv ℂ f x (Pi.single j (1 : ℂ)))
      (MvPowerSeries.pderiv j C) := by
  obtain ⟨D, hD⟩ := canonical_exists _ (partial_analytic hf j)
  have hEq : D = MvPowerSeries.pderiv j C := by
    apply MvPowerSeries.ext
    intro a
    rw [canonical_coordinate_derivative hf j hC hD a, MvPowerSeries.coeff_pderiv]
    exact mul_comm _ _
  rw [← hEq]
  exact hD

/-- The actual coordinate projection has canonical series X_j,for every
finite dimension. Its ANY-witness claim is derived,not a raw-FMS uniqueness
assumption. For N=0 the index j simply has no inhabitant. -/
theorem canonical_coordinate {N : Nat} (j : Fin N) :
    IsCanonicalTaylor (fun x : (Fin N → ℂ) => x j) (MvPowerSeries.X j) := by
  classical
  let L : Coord N →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
  obtain ⟨C, hC⟩ := canonical_exists (fun x : Coord N => x j) (L.analyticAt 0)
  have he : C = MvPowerSeries.X j := by
    apply MvPowerSeries.pderiv.ext
    · intro i
      have hd := canonical_partial (L.analyticAt 0) hC i
      have hfun : (fun x : Coord N => fderiv ℂ L x
          (Pi.single i (1 : ℂ) : Coord N)) =
          (fun _ : Coord N => (Pi.single i (1 : ℂ) : Coord N) j) := by
        funext x
        change fderiv ℂ L x (Pi.single i (1 : ℂ) : Coord N) =
          L (Pi.single i (1 : ℂ) : Coord N)
        rw [L.fderiv]
      rw [hfun] at hd
      rw [canonical_const_eq _ hd, MvPowerSeries.pderiv_X]
      by_cases hij : i = j
      · subst j
        simp
      · simp [Ne.symm hij]
    · have hc : MvPowerSeries.coeff 0 C = 0 := by
        have hval := canonical_zero_coefficient (L.analyticAt 0) hC
        simpa only [map_zero] using hval
      simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.constantCoeff_X] using hc
  rw [← he]
  exact hC

/-- In the existing source chart: normal/base slots are the original joint
coordinates,and each state slot is the SAME actual reconstructed U_i. -/
def stateInput (p d m : Nat) (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (x : Fin (1 + p + d) → ℂ)
    (j : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m))) : ℂ :=
  match sourceIndexEquiv p d m j with
  | Sum.inl c => x ((jointIndexEquiv p d).symm c)
  | Sum.inr i => U i x

/-- The corresponding literal joint formal input: X at the same normal/base
slot and jointSeries of the SAME u_i at every state slot. -/
def stateCoefficients (p d m : Nat)
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (j : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m))) :
    MvPowerSeries (Fin (1 + p + d)) ℂ :=
  match sourceIndexEquiv p d m j with
  | Sum.inl c => MvPowerSeries.X ((jointIndexEquiv p d).symm c)
  | Sum.inr i => jointSeries p d (u i)

private theorem actual_state_zero (p d : Nat)
    (u : PowerSeries (MvPowerSeries (Base p d) ℂ))
    (U : Coord (1 + p + d) → ℂ) (hf : AnalyticAt ℂ U 0)
    (hCan : IsCanonicalTaylor U (jointSeries p d u))
    (hu0 : PowerSeries.constantCoeff u = 0) : U 0 = 0 := by
  have h := jointSeries_coefficient p d u 0 (0 : Base p d →₀ Nat)
  simp only [Finsupp.optionElim_zero, Finsupp.single_zero, Finsupp.embDomain_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero] at h
  rw [canonical_zero_coefficient hf hCan] at h
  exact h

/-- Actual analytic input data ready for the public canonical composition
theorem. G(0)=0 and HasSubst are consequences of the full u_0=0 condition.
The last equality holds for every x and every original source component,
so this is the original actual tuple,not a newly selected analytic map. -/
theorem actual_state_input_taylor (p d m : Nat)
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (hu0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    AnalyticAt ℂ (stateInput p d m U) 0 ∧
    stateInput p d m U 0 = 0 ∧
    (∀ j, IsCanonicalTaylor (fun x => stateInput p d m U x j)
      (stateCoefficients p d m u j)) ∧
    MvPowerSeries.HasSubst (stateCoefficients p d m u) ∧
    ∀ x : (Fin (1 + p + d) → ℂ),
      sourcePoint p d m (stateInput p d m U x) =
        (fun s : Option (Fin p ⊕ Fin d) ⊕ Fin m =>
          match s with
          | Sum.inl c => x ((jointIndexEquiv p d).symm c)
          | Sum.inr i => U i x) := by
  classical
  have hComponent (j : Fin (Fintype.card (SourceIndex p d m))) :
      AnalyticAt ℂ (fun x => stateInput p d m U x j) 0 := by
    cases h : sourceIndexEquiv p d m j with
    | inl c =>
      have he : (ContinuousLinearMap.proj (R := ℂ) ((jointIndexEquiv p d).symm c) :
          Coord (1 + p + d) → ℂ) = (fun x => x ((jointIndexEquiv p d).symm c)) := by
        funext x
        exact ContinuousLinearMap.proj_apply _ _
      have hp :=
        (ContinuousLinearMap.proj (R := ℂ) ((jointIndexEquiv p d).symm c)).analyticAt
          (0 : Coord (1 + p + d))
      rw [he] at hp
      simpa only [stateInput, h] using hp
    | inr i => simpa only [stateInput, h] using hU i
  have hG : AnalyticAt ℂ (stateInput p d m U) 0 := by
    simpa only using AnalyticAt.pi hComponent
  have hStateZero (i : Fin m) : U i 0 = 0 :=
    actual_state_zero p d (u i) (U i) (hU i) (hCan i) (hu0 i)
  have hG0 : stateInput p d m U 0 = 0 := by
    funext j
    cases h : sourceIndexEquiv p d m j with
    | inl c => simp only [stateInput, h, Pi.zero_apply]
    | inr i => simpa only [stateInput, h, Pi.zero_apply] using hStateZero i
  have hCG (j : Fin (Fintype.card (SourceIndex p d m))) :
      IsCanonicalTaylor (fun x => stateInput p d m U x j)
        (stateCoefficients p d m u j) := by
    cases h : sourceIndexEquiv p d m j with
    | inl c =>
      simpa only [stateInput, stateCoefficients, h] using
        canonical_coordinate ((jointIndexEquiv p d).symm c)
    | inr i => simpa only [stateInput, stateCoefficients, h] using hCan i
  have hConst (j : Fin (Fintype.card (SourceIndex p d m))) :
      (stateCoefficients p d m u j).constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      canonical_zero_coefficient (hComponent j) (hCG j)]
    simpa only [Pi.zero_apply] using
      congrArg (fun y : Fin (Fintype.card (SourceIndex p d m)) → ℂ => y j) hG0
  refine ⟨hG, hG0, hCG, MvPowerSeries.hasSubst_of_constantCoeff_zero hConst, ?_⟩
  intro x
  funext s
  simp only [sourcePoint, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    stateInput, Equiv.apply_symm_apply]

end ProjectiveTwistorEinsteinGerms.CKActualStateInputTaylor

namespace ProjectiveTwistorEinsteinGerms.CKFormalJointSubstitutionAdapter

open scoped BigOperators
open CKMajorizedSeriesAnalyticReconstruction CKJointSeriesDerivativeAdapter
open CKScalarMajorantRecurrenceIdentification

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Slots (d m : Nat) := Option (Fin m ⊕ (Fin m × Fin d))
private abbrev Joint (p d : Nat) := MvPowerSeries (Fin (1 + p + d)) ℂ
private abbrev Normal (p d : Nat) := PowerSeries (MvPowerSeries (Base p d) ℂ)

/-- The literal joint input retains every parameter/base variable and every
time/state/gradient slot. Its gradient is the actual coefficientwise partial. -/
def jointInput {p d m : Nat}
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ)) :
    ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) →
      MvPowerSeries (Fin (1 + p + d)) ℂ
  | Sum.inl b => MvPowerSeries.X ((jointIndexEquiv p d).symm (some b))
  | Sum.inr none => MvPowerSeries.X ((jointIndexEquiv p d).symm none)
  | Sum.inr (some (Sum.inl i)) => jointSeries p d (u i)
  | Sum.inr (some (Sum.inr (i, a))) =>
      jointSeries p d (CKFormalNormalRecursion.spatialDerivative a (u i))

private theorem joint_adapter (p d : Nat) (F : Joint p d) :
    jointSeries p d (normalAdapter p d F) = F := by
  apply (normalAdapter p d).injective
  exact (normalAdapter_joint_partials p d (normalAdapter p d F)).1

private theorem adapter_coeff (p d : Nat) (F : Joint p d)
    (n : Nat) (a : Base p d →₀ Nat) :
    MvPowerSeries.coeff a (PowerSeries.coeff n (normalAdapter p d F)) =
      MvPowerSeries.coeff
        (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding
          (Finsupp.optionElim n a)) F := by
  have h := jointSeries_coefficient p d (normalAdapter p d F) n a
  rw [joint_adapter] at h
  exact h.symm

private theorem adapter_X (p d : Nat) (s : Option (Base p d)) :
    normalAdapter p d (MvPowerSeries.X ((jointIndexEquiv p d).symm s)) =
      MvPowerSeries.optionEquivLeft (Base p d) ℂ (MvPowerSeries.X s) := by
  change MvPowerSeries.optionEquivLeft (Base p d) ℂ
    (MvPowerSeries.rename (jointIndexEquiv p d).toEmbedding
      (MvPowerSeries.X ((jointIndexEquiv p d).symm s))) = _
  rw [MvPowerSeries.rename_X]
  simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]

private theorem adapter_input_base {p d m : Nat}
    (u : Fin m → Normal p d) (b : Base p d) :
    normalAdapter p d (jointInput u (Sum.inl b)) =
      PowerSeries.C (MvPowerSeries.X b) := by
  simpa only [jointInput, MvPowerSeries.optionEquivLeft_X_some] using
    adapter_X p d (some b)

private theorem adapter_input_slot {p d m : Nat}
    (u : Fin m → Normal p d) (s : Slots d m) :
    normalAdapter p d (jointInput u (Sum.inr s)) =
      CKFormalNormalRecursion.jetInput u s := by
  cases s with
  | none =>
    simpa only [jointInput, CKFormalNormalRecursion.jetInput,
      MvPowerSeries.optionEquivLeft_X_none] using adapter_X p d none
  | some s =>
    cases s with
    | inl i => exact (normalAdapter_joint_partials p d (u i)).1
    | inr ia =>
      exact (normalAdapter_joint_partials p d
        (CKFormalNormalRecursion.spatialDerivative ia.2 (u ia.1))).1

private theorem jet_zero {p d m : Nat} (u : Fin m → Normal p d)
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (s : Slots d m) :
    PowerSeries.constantCoeff (CKFormalNormalRecursion.jetInput u s) = 0 := by
  cases s with
  | none =>
    change PowerSeries.constantCoeff (PowerSeries.X : Normal p d) = 0
    exact PowerSeries.constantCoeff_X
  | some s =>
    cases s with
    | inl i => exact h0 i
    | inr ia =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [CKFormalNormalRecursion.jetInput,
        CKFormalNormalRecursion.spatialDerivative, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]

private theorem joint_constant_zero (p d : Nat) (U : Normal p d)
    (h0 : PowerSeries.constantCoeff U = 0) :
    MvPowerSeries.constantCoeff (jointSeries p d U) = 0 := by
  have ho : (Finsupp.optionElim 0 (0 : Base p d →₀ Nat)) = 0 := by
    rw [Finsupp.optionElim_zero, Finsupp.single_zero]
  have h := jointSeries_coefficient p d U 0 0
  rw [ho, Finsupp.embDomain_zero] at h
  simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero] using h

private theorem input_slot_joint {p d m : Nat}
    (u : Fin m → Normal p d) (s : Slots d m) :
    jointInput u (Sum.inr s) =
      jointSeries p d (CKFormalNormalRecursion.jetInput u s) := by
  apply (normalAdapter p d).injective
  rw [adapter_input_slot, (normalAdapter_joint_partials p d _).1]

/-- Legal ordinary joint substitution follows from the full normal-zero row
of u. Gradient input constants are derived from actual coefficient partials. -/
theorem jointInput_hasSubst {p d m : Nat}
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    MvPowerSeries.HasSubst (jointInput u) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  cases s with
  | inl b => exact MvPowerSeries.constantCoeff_X _
  | inr s =>
    rw [input_slot_joint]
    exact joint_constant_zero p d _ (jet_zero u h0 s)

private theorem jet_hasSubst {p d m : Nat}
    (u : Fin m → Normal p d) (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) :
    MvPowerSeries.HasSubst (CKFormalNormalRecursion.jetInput u) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (jet_zero u h0)

private theorem product_adapter {p d m : Nat}
    (u : Fin m → Normal p d) (b : Base p d →₀ Nat) (s : Slots d m →₀ Nat) :
    normalAdapter p d ((Finsupp.sumElim b s).prod
      (fun z k => jointInput u z ^ k)) =
      PowerSeries.C (MvPowerSeries.monomial b (1 : ℂ)) *
        s.prod (fun z k => CKFormalNormalRecursion.jetInput u z ^ k) := by
  have hbase : normalAdapter p d (b.prod (fun z k => jointInput u (Sum.inl z) ^ k)) =
      PowerSeries.C (MvPowerSeries.monomial b (1 : ℂ)) := by
    rw [map_finsuppProd]
    simp only [map_pow, adapter_input_base]
    calc
      _ = b.prod (fun z k => PowerSeries.C (MvPowerSeries.X z ^ k)) := by
        apply Finsupp.prod_congr
        intro z _
        exact (map_pow PowerSeries.C (MvPowerSeries.X z) (b z)).symm
      _ = PowerSeries.C (b.prod (fun z k => MvPowerSeries.X z ^ k)) :=
        (map_finsuppProd PowerSeries.C b (fun z k => MvPowerSeries.X z ^ k)).symm
      _ = _ := congrArg PowerSeries.C (MvPowerSeries.monomial_one_eq b).symm
  have hslot : normalAdapter p d (s.prod (fun z k => jointInput u (Sum.inr z) ^ k)) =
      s.prod (fun z k => CKFormalNormalRecursion.jetInput u z ^ k) := by
    rw [map_finsuppProd]
    apply Finsupp.prod_congr
    intro z _
    rw [map_pow, adapter_input_slot]
  rw [Finsupp.prod_sumElim]
  simp only [Function.comp_def, map_mul, hbase, hslot]

private theorem coefficient_product_finsum {B : Type*}
    (P Q : MvPowerSeries B ℂ) (a : B →₀ Nat) :
    MvPowerSeries.coeff a (P * Q) =
      ∑ᶠ b : B →₀ Nat, MvPowerSeries.coeff b P *
        MvPowerSeries.coeff a (MvPowerSeries.monomial b (1 : ℂ) * Q) := by
  classical
  let s : Finset (B →₀ Nat) := (Finset.antidiagonal a).image Prod.fst
  have hs : Function.support (fun b : B →₀ Nat => MvPowerSeries.coeff b P *
      MvPowerSeries.coeff a (MvPowerSeries.monomial b (1 : ℂ) * Q)) ⊆ s := by
    intro b hb
    have hc : MvPowerSeries.coeff a (MvPowerSeries.monomial b (1 : ℂ) * Q) ≠ 0 :=
      right_ne_zero_of_mul hb
    by_cases hba : b ≤ a
    · exact Finset.mem_image.mpr ⟨(b, a - b),
        Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hba), rfl⟩
    · rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right hba] at hc
      exact False.elim (hc rfl)
  rw [finsum_eq_sum_of_support_subset _ hs, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · intro z hz w hw h
    apply Prod.ext h
    have hzw : z.1 + z.2 = w.1 + w.2 :=
      (Finset.mem_antidiagonal.mp hz).trans (Finset.mem_antidiagonal.mp hw).symm
    rw [h] at hzw
    exact add_left_cancel hzw
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · intro z hz
    have hzsum : z.1 + z.2 = a := Finset.mem_antidiagonal.mp hz
    have hle : z.1 ≤ a := hzsum ▸ le_self_add
    have hsub : a - z.1 = z.2 := by rw [← hzsum, add_tsub_cancel_left]
    rw [MvPowerSeries.coeff_monomial_mul, ite_eq_left hle, one_mul, hsub]

private theorem adapter_substitution {p d m : Nat}
    (u : Fin m → Normal p d) (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (F : MvPowerSeries (Base p d ⊕ Slots d m) ℂ) :
    normalAdapter p d (MvPowerSeries.subst (R := ℂ) (jointInput u) F) =
      MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ)
        (CKFormalNormalRecursion.jetInput u) (sumCurryHom (Base p d) (Slots d m) F) := by
  classical
  let C : MvPowerSeries (Slots d m) (MvPowerSeries (Base p d) ℂ) :=
    sumCurryHom (Base p d) (Slots d m) F
  let T : Slots d m → PowerSeries (MvPowerSeries (Base p d) ℂ) :=
    CKFormalNormalRecursion.jetInput u
  have hZ := jointInput_hasSubst u h0
  have hT := jet_hasSubst u h0
  apply PowerSeries.ext
  intro n
  apply MvPowerSeries.ext
  intro a
  let target : Fin (1 + p + d) →₀ Nat :=
    Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding (Finsupp.optionElim n a)
  let phi : ((Base p d ⊕ Slots d m) →₀ Nat) → ℂ :=
    fun z => MvPowerSeries.coeff z F *
      MvPowerSeries.coeff target (z.prod (fun s k => jointInput u s ^ k))
  let split : ((Slots d m →₀ Nat) × (Base p d →₀ Nat)) ≃
      ((Base p d ⊕ Slots d m) →₀ Nat) :=
    (Equiv.prodComm _ _).trans Finsupp.sumFinsuppEquivProdFinsupp.symm
  have hphi : Function.HasFiniteSupport phi := by
    simpa only [phi, smul_eq_mul] using
      MvPowerSeries.coeff_subst_finite hZ F target
  have hsplit : Function.HasFiniteSupport (fun z => phi (split z)) :=
    Function.HasFiniteSupport.fun_comp_of_injective split.injective hphi
  have hterm (s : Slots d m →₀ Nat) (b : Base p d →₀ Nat) :
      phi (Finsupp.sumElim b s) = MvPowerSeries.coeff b (MvPowerSeries.coeff s C) *
        MvPowerSeries.coeff a (MvPowerSeries.monomial b (1 : ℂ) *
          PowerSeries.coeff n (s.prod (fun z k => T z ^ k))) := by
    rw [show MvPowerSeries.coeff b (MvPowerSeries.coeff s C) =
      MvPowerSeries.coeff (Finsupp.sumElim b s) F from coeff_sumCurryHom F s b]
    have hproduct := adapter_coeff p d
      ((Finsupp.sumElim b s).prod (fun z k => jointInput u z ^ k)) n a
    rw [product_adapter, PowerSeries.coeff_C_mul] at hproduct
    change MvPowerSeries.coeff (Finsupp.sumElim b s) F *
      MvPowerSeries.coeff target _ = _
    exact congrArg (fun z => MvPowerSeries.coeff (Finsupp.sumElim b s) F * z)
      hproduct.symm
  have houter : PowerSeries.coeff n
      (MvPowerSeries.subst (R := MvPowerSeries (Base p d) ℂ) T C) =
        ∑ᶠ s : Slots d m →₀ Nat,
          MvPowerSeries.coeff s C * PowerSeries.coeff n (s.prod (fun z k => T z ^ k)) := by
    simpa only [smul_eq_mul, PowerSeries.coeff_coeToMvPowerSeries] using
      MvPowerSeries.coeff_subst hT C (Finsupp.single () n)
  have houterFinite : Function.HasFiniteSupport
      (fun s : Slots d m →₀ Nat => MvPowerSeries.coeff s C *
        PowerSeries.coeff n (s.prod (fun z k => T z ^ k))) := by
    simpa only [smul_eq_mul, PowerSeries.coeff_coeToMvPowerSeries] using
      MvPowerSeries.coeff_subst_finite hT C (Finsupp.single () n)
  calc
    _ = ∑ᶠ z, phi z := by
      rw [adapter_coeff, MvPowerSeries.coeff_subst hZ F]
      simp only [phi, target, smul_eq_mul]
    _ = ∑ᶠ z : (Slots d m →₀ Nat) × (Base p d →₀ Nat), phi (split z) :=
      (finsum_comp_equiv split).symm
    _ = ∑ᶠ s : Slots d m →₀ Nat, ∑ᶠ b : Base p d →₀ Nat,
        phi (Finsupp.sumElim b s) := by
      exact finsum_curry (fun z => phi (split z)) hsplit
    _ = ∑ᶠ s : Slots d m →₀ Nat, MvPowerSeries.coeff a
        (MvPowerSeries.coeff s C *
          PowerSeries.coeff n (s.prod (fun z k => T z ^ k))) := by
      apply finsum_congr
      intro s
      rw [coefficient_product_finsum]
      apply finsum_congr
      intro b
      exact hterm s b
    _ = _ := by
      rw [houter]
      exact ((MvPowerSeries.coeff a).toAddMonoidHom.map_finsum houterFinite).symm

/-- Actual ordinary joint substitution, transported by the same normalAdapter,
is the existing actual formalRhs. No currying/substitution identity is an input. -/
theorem normalAdapter_subst_formalRhs (p d m : Nat)
    (F : Fin m → MvPowerSeries
      ((Fin p ⊕ Fin d) ⊕ Option (Fin m ⊕ (Fin m × Fin d))) ℂ)
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (i : Fin m) :
    normalAdapter p d (MvPowerSeries.subst (R := ℂ) (jointInput u) (F i)) =
      CKFormalNormalRecursion.formalRhs F u i := by
  have hC : sumCurryHom (Base p d) (Slots d m) (F i) =
      (fun s b => MvPowerSeries.coeff (Finsupp.sumElim b s) (F i) :
        MvPowerSeries (Slots d m) (MvPowerSeries (Base p d) ℂ)) := by
    apply MvPowerSeries.ext
    intro s
    apply MvPowerSeries.ext
    intro b
    exact coeff_sumCurryHom (F i) s b
  rw [adapter_substitution u h0 (F i), hC]
  rfl

end ProjectiveTwistorEinsteinGerms.CKFormalJointSubstitutionAdapter

namespace ProjectiveTwistorEinsteinGerms.CKActualQuasilinearPDEGerm

open scoped BigOperators Topology
open Filter FiniteCoordinateTaylorCalculus
open CKMajorizedSeriesAnalyticReconstruction ActualQuasilinearTaylorData
open CKJointSeriesDerivativeAdapter CKActualStateInputTaylor
open CKFormalJointSubstitutionAdapter CKQuasilinearMajorantDomination
open FiniteCoordinateTaylorAlgebra

private abbrev Base (p d : Nat) := Fin p ⊕ Fin d
private abbrev Point (p d : Nat) := Fin (1 + p + d) → ℂ
private abbrev Native (p d m : Nat) := Base p d ⊕ Option (Fin m)
private abbrev Full (p d m : Nat) := Base p d ⊕ Option (Fin m ⊕ (Fin m × Fin d))
private abbrev Family (d m : Nat) := Fin m ⊕ ((Fin m × Fin m) × Fin d)
private abbrev Normal (p d : Nat) := PowerSeries (MvPowerSeries (Base p d) ℂ)

private def stateEmbedding (p d m : Nat) : Native p d m ↪ Full p d m :=
  Function.Embedding.sumMap (Function.Embedding.refl (Base p d))
    (Function.Embedding.optionMap Function.Embedding.inl)

/-- The original normal/parameter/spatial/state tuple,with every slot retained. -/
def sourceTuple (p d m : Nat) (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (x : Fin (1 + p + d) → ℂ) : (Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ
  | Sum.inl c => x ((jointIndexEquiv p d).symm c)
  | Sum.inr i => U i x

private def spatialPart {p d m : Nat} (U : Fin m → Point p d → ℂ)
    (j : Fin m) (a : Fin d) (x : Point p d) : ℂ :=
  fderiv ℂ (U j) x
    (Pi.single ((jointIndexEquiv p d).symm (some (Sum.inr a))) (1 : ℂ))

private def actualRhs {p d m : Nat}
    (F0 : Fin m → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (U : Fin m → Point p d → ℂ) (i : Fin m) (x : Point p d) : ℂ :=
  F0 i (sourceTuple p d m U x) +
    ∑ j : Fin m, ∑ a : Fin d,
      A i j a (sourceTuple p d m U x) * spatialPart U j a x

private theorem source_analytic {p d m : Nat}
    (F0 : Fin m → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) (c : Family d m) :
    AnalyticAt ℂ (sourceFamily F0 A c) 0 := by
  cases c with
  | inl i => exact hF0 i
  | inr c => exact hA c.1.1 c.1.2 c.2

private theorem source_chart_index (p d m : Nat) (v : Native p d m) :
    sourceIndexEquiv p d m ((nativeIndexEquiv p d m).symm v) =
      (actualToNative p d m).symm v := by
  apply (actualToNative p d m).injective
  calc
    actualToNative p d m
        (sourceIndexEquiv p d m ((nativeIndexEquiv p d m).symm v)) = v :=
      (nativeIndexEquiv p d m).apply_symm_apply v
    _ = actualToNative p d m ((actualToNative p d m).symm v) :=
      ((actualToNative p d m).apply_symm_apply v).symm

private theorem state_restrict_joint {p d m : Nat}
    (u : Fin m → Normal p d) :
    (fun v : Native p d m =>
      stateCoefficients p d m u ((nativeIndexEquiv p d m).symm v)) =
      (fun v => jointInput u (stateEmbedding p d m v)) := by
  funext v
  change (match sourceIndexEquiv p d m ((nativeIndexEquiv p d m).symm v) with
    | Sum.inl c => MvPowerSeries.X ((jointIndexEquiv p d).symm c)
    | Sum.inr i => jointSeries p d (u i)) = _
  rw [source_chart_index]
  cases v with
  | inl b => rfl
  | inr s => cases s <;> rfl

private theorem source_substitution_chart {p d m : Nat}
    (u : Fin m → Normal p d)
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hState : MvPowerSeries.HasSubst (stateCoefficients p d m u))
    (C : MvPowerSeries (Native p d m) ℂ) :
    MvPowerSeries.subst (R := ℂ) (stateCoefficients p d m u)
        ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm C) =
      MvPowerSeries.subst (R := ℂ) (jointInput u)
        (MvPowerSeries.rename (stateEmbedding p d m) C) := by
  have hFull := jointInput_hasSubst u h0
  have hBack : (MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm C =
      MvPowerSeries.rename (nativeIndexEquiv p d m).symm.toEmbedding C := rfl
  rw [hBack,
    CKQuasilinearCurryNaturality.subst_rename_embedding
      (nativeIndexEquiv p d m).symm.toEmbedding _ hState C,
    CKQuasilinearCurryNaturality.subst_rename_embedding
      (stateEmbedding p d m) _ hFull C]
  simp only [Equiv.toEmbedding_apply]
  rw [state_restrict_joint]

private theorem actual_source_composition (p d m : Nat)
    (F0 : Fin m → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (C : Family d m → MvPowerSeries (Native p d m) ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hC : ∀ c, IsCanonicalTaylor
      (fun y => sourceFamily F0 A c (sourcePoint p d m y))
      ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)))
    (u : Fin m → Normal p d) (U : Fin m → Point p d → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (c : Family d m) :
    AnalyticAt ℂ (fun x => sourceFamily F0 A c (sourceTuple p d m U x)) 0 ∧
    IsCanonicalTaylor (fun x => sourceFamily F0 A c (sourceTuple p d m U x))
      (MvPowerSeries.subst (R := ℂ) (jointInput u)
        (MvPowerSeries.rename (stateEmbedding p d m) (C c))) := by
  obtain ⟨hG, hG0, hCG, hState, hPoint⟩ :=
    actual_state_input_taylor p d m u U hU hCan h0
  have hFin : AnalyticAt ℂ
      (fun y => sourceFamily F0 A c (sourcePoint p d m y)) 0 :=
    (source_analytic F0 A hF0 hA c).comp_of_eq
      ((sourcePoint p d m).analyticAt 0) (map_zero _)
  have hAn := hFin.comp_of_eq hG hG0
  have hComp :=
    (FiniteCoordinateTaylor.FiniteCoordinateTaylorComposition.canonical_function_composition
      hFin hG hG0 (hC c) hCG).2
  have hActual :
      (fun x => sourceFamily F0 A c (sourcePoint p d m (stateInput p d m U x))) =
        (fun x => sourceFamily F0 A c (sourceTuple p d m U x)) := by
    funext x
    exact congrArg (sourceFamily F0 A c) (hPoint x)
  change AnalyticAt ℂ
    (fun x => sourceFamily F0 A c (sourcePoint p d m (stateInput p d m U x))) 0 at hAn
  rw [hActual] at hAn
  change IsCanonicalTaylor
    (fun x => sourceFamily F0 A c (sourcePoint p d m (stateInput p d m U x))) _ at hComp
  rw [hActual, source_substitution_chart u h0 hState (C c)] at hComp
  exact ⟨hAn, hComp⟩

private theorem spatial_data {p d m : Nat}
    (u : Fin m → Normal p d) (U : Fin m → Point p d → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (j : Fin m) (a : Fin d) :
    AnalyticAt ℂ (spatialPart U j a) 0 ∧
    IsCanonicalTaylor (spatialPart U j a)
      (jointSeries p d (CKFormalNormalRecursion.spatialDerivative a (u j))) := by
  obtain ⟨_hN, hT, _hNC, hTC, _hv, _hJet⟩ :=
    actual_joint_partials_and_zero_jet p d (u j) (U j) (hU j) (hCan j) (h0 j)
  exact ⟨hT (Sum.inr a), hTC (Sum.inr a)⟩

private theorem joint_subst_literal {p d m : Nat}
    (C : Family d m → MvPowerSeries (Native p d m) ℂ)
    (u : Fin m → Normal p d)
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (i : Fin m) :
    MvPowerSeries.subst (R := ℂ) (jointInput u)
      (literalQuasilinear p d m (fun i => C (Sum.inl i))
        (fun i j a => C (Sum.inr ((i, j), a))) i) =
    MvPowerSeries.subst (R := ℂ) (jointInput u)
      (MvPowerSeries.rename (stateEmbedding p d m) (C (Sum.inl i))) +
      ∑ j : Fin m, ∑ a : Fin d,
        MvPowerSeries.subst (R := ℂ) (jointInput u)
          (MvPowerSeries.rename (stateEmbedding p d m) (C (Sum.inr ((i, j), a)))) *
          jointSeries p d (CKFormalNormalRecursion.spatialDerivative a (u j)) := by
  classical
  have hZ := jointInput_hasSubst u h0
  simp only [literalQuasilinear_eq, stateEmbedding,
    ← MvPowerSeries.substAlgHom_apply hZ, map_add, map_sum, map_mul,
    MvPowerSeries.substAlgHom_X, jointInput]

private theorem actual_rhs_canonical (p d m : Nat)
    (F0 : Fin m → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (C : Family d m → MvPowerSeries (Native p d m) ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hC : ∀ c, IsCanonicalTaylor
      (fun y => sourceFamily F0 A c (sourcePoint p d m y))
      ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)))
    (u : Fin m → Normal p d) (U : Fin m → Point p d → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0) (i : Fin m) :
    AnalyticAt ℂ (actualRhs F0 A U i) 0 ∧
    IsCanonicalTaylor (actualRhs F0 A U i)
      (MvPowerSeries.subst (R := ℂ) (jointInput u)
        (literalQuasilinear p d m (fun i => C (Sum.inl i))
          (fun i j a => C (Sum.inr ((i, j), a))) i)) := by
  classical
  let S (c : Family d m) := MvPowerSeries.subst (R := ℂ) (jointInput u)
    (MvPowerSeries.rename (stateEmbedding p d m) (C c))
  let P (j : Fin m) (a : Fin d) :=
    jointSeries p d (CKFormalNormalRecursion.spatialDerivative a (u j))
  have hComp (c : Family d m) :=
    actual_source_composition p d m F0 A C hF0 hA hC u U hU hCan h0 c
  have hF : AnalyticAt ℂ (fun x => F0 i (sourceTuple p d m U x)) 0 ∧
      IsCanonicalTaylor (fun x => F0 i (sourceTuple p d m U x)) (S (Sum.inl i)) := by
    simpa only [sourceFamily] using hComp (Sum.inl i)
  have hCoeff (j : Fin m) (a : Fin d) :
      AnalyticAt ℂ (fun x => A i j a (sourceTuple p d m U x)) 0 ∧
      IsCanonicalTaylor (fun x => A i j a (sourceTuple p d m U x))
        (S (Sum.inr ((i, j), a))) := by
    simpa only [sourceFamily] using hComp (Sum.inr ((i, j), a))
  have hSp (j : Fin m) (a : Fin d) :
      AnalyticAt ℂ (spatialPart U j a) 0 ∧
      IsCanonicalTaylor (spatialPart U j a) (P j a) :=
    spatial_data u U hU hCan h0 j a
  let f (j : Fin m) (a : Fin d) (x : Point p d) :=
    A i j a (sourceTuple p d m U x) * spatialPart U j a x
  let Q (j : Fin m) (a : Fin d) := S (Sum.inr ((i, j), a)) * P j a
  have hf (j : Fin m) (a : Fin d) : AnalyticAt ℂ (f j a) 0 := by
    simpa only [f, Pi.mul_apply] using! (hCoeff j a).1.mul (hSp j a).1
  have hQ (j : Fin m) (a : Fin d) : IsCanonicalTaylor (f j a) (Q j a) := by
    simpa only [f, Q, Pi.mul_apply] using!
      canonical_function_mul (hCoeff j a).1 (hSp j a).1 (hCoeff j a).2 (hSp j a).2
  have hInnerAn (j : Fin m) : AnalyticAt ℂ (fun x => ∑ a : Fin d, f j a x) 0 :=
    Finset.univ.analyticAt_fun_sum (fun a _ => hf j a)
  have hInnerCan (j : Fin m) :
      IsCanonicalTaylor (fun x => ∑ a : Fin d, f j a x) (∑ a : Fin d, Q j a) := by
    simpa only using canonical_function_finset_sum Finset.univ (f j) (Q j)
      (fun a _ => hf j a) (fun a _ => hQ j a)
  have hSumAn : AnalyticAt ℂ (fun x => ∑ j : Fin m, ∑ a : Fin d, f j a x) 0 :=
    Finset.univ.analyticAt_fun_sum (fun j _ => hInnerAn j)
  have hSumCan : IsCanonicalTaylor
      (fun x => ∑ j : Fin m, ∑ a : Fin d, f j a x)
      (∑ j : Fin m, ∑ a : Fin d, Q j a) := by
    simpa only using canonical_function_finset_sum Finset.univ
      (fun j x => ∑ a : Fin d, f j a x) (fun j => ∑ a : Fin d, Q j a)
      (fun j _ => hInnerAn j) (fun j _ => hInnerCan j)
  have hAn : AnalyticAt ℂ (actualRhs F0 A U i) 0 := by
    simpa only [actualRhs, f, Pi.add_apply] using! hF.1.add hSumAn
  have hCanR : IsCanonicalTaylor (actualRhs F0 A U i)
      (S (Sum.inl i) + ∑ j : Fin m, ∑ a : Fin d, Q j a) := by
    simpa only [actualRhs, f, Pi.add_apply] using!
      canonical_function_add hF.1 hSumAn hF.2 hSumCan
  have hExpand := joint_subst_literal C u h0 i
  change MvPowerSeries.subst (R := ℂ) (jointInput u)
      (literalQuasilinear p d m (fun i => C (Sum.inl i))
        (fun i j a => C (Sum.inr ((i, j), a))) i) =
    S (Sum.inl i) + ∑ j : Fin m, ∑ a : Fin d, Q j a at hExpand
  rw [← hExpand] at hCanR
  exact ⟨hAn, hCanR⟩

/-- The original actual quasilinear PDE follows for the SAME U and u.
The equation first holds as an actual germ and then on one common positive
original-Pi-norm ball for every unknown component. No actual-PDE/jet0/substitution
identity or convergence witness is an extra hypothesis. -/
theorem actual_pde_germ_and_common_ball (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d →
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (C : (Fin m ⊕ ((Fin m × Fin m) × Fin d)) →
      MvPowerSeries ((Fin p ⊕ Fin d) ⊕ Option (Fin m)) ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hC : ∀ c, IsCanonicalTaylor
      (fun y => sourceFamily F0 A c (sourcePoint p d m y))
      ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)))
    (u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ))
    (U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hFormal : ∀ i, PowerSeries.derivative (u i) =
      CKFormalNormalRecursion.formalRhs
        (literalQuasilinear p d m (fun i => C (Sum.inl i))
          (fun i j a => C (Sum.inr ((i, j), a)))) u i) :
    (∀ i, (fun x => fderiv ℂ (U i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => F0 i (sourceTuple p d m U x) +
        ∑ j : Fin m, ∑ a : Fin d,
          A i j a (sourceTuple p d m U x) *
            fderiv ℂ (U j) x
              (Pi.single ((jointIndexEquiv p d).symm (some (Sum.inr a))) (1 : ℂ)))) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ → ∀ i,
        fderiv ℂ (U i) x (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ)) =
          F0 i (sourceTuple p d m U x) +
            ∑ j : Fin m, ∑ a : Fin d,
              A i j a (sourceTuple p d m U x) *
                fderiv ℂ (U j) x
                  (Pi.single ((jointIndexEquiv p d).symm (some (Sum.inr a))) (1 : ℂ)) := by
  classical
  let F := literalQuasilinear p d m (fun i => C (Sum.inl i))
    (fun i j a => C (Sum.inr ((i, j), a)))
  have hPDE (i : Fin m) :
      (fun x => fderiv ℂ (U i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      actualRhs F0 A U i := by
    obtain ⟨hN, _hT, hNC, _hTC, _hv, _hJet⟩ :=
      actual_joint_partials_and_zero_jet p d (u i) (U i) (hU i) (hCan i) (h0 i)
    obtain ⟨hR, hRC⟩ := actual_rhs_canonical p d m F0 A C hF0 hA hC
      u U hU hCan h0 i
    have hSeries : jointSeries p d (PowerSeries.derivative (u i)) =
        MvPowerSeries.subst (R := ℂ) (jointInput u) (F i) := by
      apply (normalAdapter p d).injective
      rw [(normalAdapter_joint_partials p d (PowerSeries.derivative (u i))).1,
        normalAdapter_subst_formalRhs p d m F u h0 i]
      exact hFormal i
    exact FiniteCoordinateTaylorGermExtensionality.eventuallyEq_of_canonical_eq
      hN hR hNC hRC hSeries
  have hAll : {x : Point p d | ∀ i,
      fderiv ℂ (U i) x (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ)) =
        actualRhs F0 A U i x} ∈ 𝓝 (0 : Point p d) :=
    Filter.eventually_all.mpr hPDE
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨?_, ρ, hρ, ?_⟩
  · intro i
    filter_upwards [hPDE i] with x hx
    simpa only [actualRhs, spatialPart] using hx
  · intro x hx i
    have hxBall : x ∈ Metric.ball (0 : Point p d) ρ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    simpa only [actualRhs, spatialPart] using hBall hxBall i

end ProjectiveTwistorEinsteinGerms.CKActualQuasilinearPDEGerm

namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticPDEExistence

open scoped BigOperators Topology
open CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm
open FiniteCoordinateTaylorCalculus

/-- Actual F0/A analyticity alone constructs a joint analytic initialized U
on one original-Pi-norm positive ball,satisfying the original actual PDE.
Analytic solution uniqueness is not asserted. All p,d,m:Nat are retained. -/
theorem exists_actual_initialized_analytic_pde (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d →
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ,
        AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 ρ) ∧
        (∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ →
          x ((jointIndexEquiv p d).symm none) = 0 → ∀ i, U i x = 0) ∧
        ∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ → ∀ i,
          fderiv ℂ (U i) x
              (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ)) =
            F0 i (sourceTuple p d m U x) +
              ∑ j : Fin m, ∑ a : Fin d,
                A i j a (sourceTuple p d m U x) *
                  fderiv ℂ (U j) x
                    (Pi.single ((jointIndexEquiv p d).symm
                      (some (Sum.inr a))) (1 : ℂ)) := by
  obtain ⟨_M, _R, _hM, _hR, C, _hBound, hC, _hSourceValues,
      u, _Mν, _Rν, ρAn, U, _P, _hMν, _hRν, hρAn, _hρle,
      hu0, huEq, _huRec, _huBound, _hUAt, hUAn, hComponents⟩ :=
    ActualQuasilinearAnalyticExistence.exists_same_source_formal_and_actual_analytic_family
      p d m F0 A hF0 hA
  have hU (i : Fin m) : AnalyticAt ℂ (U i) 0 :=
    (hComponents i).2.1.analyticAt
  have hCan (i : Fin m) :
      IsCanonicalTaylor (U i) (jointSeries p d (u i)) :=
    (hComponents i).2.2.2.1
  obtain ⟨_hGerm, ρPDE, hρPDE, hPDE⟩ :=
    actual_pde_germ_and_common_ball p d m F0 A C hF0 hA hC
      u U hU hCan hu0 huEq
  let ρ : ℝ := min ρAn ρPDE
  have hρ : 0 < ρ := lt_min hρAn hρPDE
  have hρAnLe : ρ ≤ ρAn := min_le_left _ _
  have hρPDELe : ρ ≤ ρPDE := min_le_right _ _
  refine ⟨ρ, hρ, U, hUAn.mono (Metric.ball_subset_ball hρAnLe), ?_, ?_⟩
  · intro x hx ht i
    rcases hComponents i with
      ⟨_hOn, _hAt, _hAn, _hCanonical, _hNorm, _hCoeff, _hValues, _hRow, hZero⟩
    exact hZero x (lt_of_lt_of_le hx hρAnLe) ht
  · intro x hx i
    exact hPDE x (lt_of_lt_of_le hx hρPDELe) i

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticPDEExistence

namespace ProjectiveTwistorEinsteinGerms.CKActualInitialRowRecovery

open scoped BigOperators Topology
open Filter FiniteCoordinateTaylorCalculus FiniteCoordinateTaylorGermExtensionality
open CKMajorizedSeriesAnalyticReconstruction CKJointSeriesDerivativeAdapter

private abbrev baseToFin (p d : Nat) : (Fin p ⊕ Fin d) ≃ Fin (p + d) :=
  finSumFinEquiv

private abbrev sliceIndex (p d : Nat) : Fin (1 + p + d) ≃ Option (Fin (p + d)) :=
  (jointIndexEquiv p d).trans (Equiv.optionCongr (baseToFin p d))

/-- An actual CLM:normal is zero;every parameter/tangential coordinate remains. -/
def initialSlice (p d : Nat) : (Fin (p + d) → ℂ) →L[ℂ] (Fin (1 + p + d) → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    match ((jointIndexEquiv p d).trans
      (Equiv.optionCongr (finSumFinEquiv : (Fin p ⊕ Fin d) ≃ Fin (p + d)))) j with
    | none => 0
    | some i => ContinuousLinearMap.proj (R := ℂ) i

theorem initialSlice_norm (p d : Nat) (x : Fin (p + d) → ℂ) :
    ‖initialSlice p d x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    cases h : sliceIndex p d j with
    | none =>
      change Option.map (finSumFinEquiv : (Fin p ⊕ Fin d) → Fin (p + d))
        (jointIndexEquiv p d j) = none at h
      simp [initialSlice, h]
    | some i =>
      change Option.map (finSumFinEquiv : (Fin p ⊕ Fin d) → Fin (p + d))
        (jointIndexEquiv p d j) = some i at h
      simpa [initialSlice, h] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (initialSlice p d x))).mpr
    intro i
    have h := norm_le_pi_norm (initialSlice p d x) ((sliceIndex p d).symm (some i))
    simpa only [initialSlice, ContinuousLinearMap.pi_apply,
      Equiv.apply_symm_apply, ContinuousLinearMap.proj_apply] using h

/-- Literal canonical coordinate inputs of the same initial slice. -/
def initialSliceCoefficients (p d : Nat) (j : Fin (1 + p + d)) :
    MvPowerSeries (Fin (p + d)) ℂ :=
  match ((jointIndexEquiv p d).trans
    (Equiv.optionCongr (finSumFinEquiv : (Fin p ⊕ Fin d) ≃ Fin (p + d)))) j with
  | none => 0
  | some i => MvPowerSeries.X i

private def optionInput (σ : Type*) : Option σ → MvPowerSeries σ ℂ
  | none => 0
  | some i => MvPowerSeries.X i

private theorem optionInput_hasSubst (σ : Type*) [Finite σ] :
    MvPowerSeries.HasSubst (optionInput σ) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  cases s <;> simp [optionInput]

private theorem option_product {σ : Type*} (a : Option σ →₀ Nat) :
    a.prod (fun s n => optionInput σ s ^ n) =
      if a none = 0 then MvPowerSeries.monomial a.some (1 : ℂ) else 0 := by
  classical
  rw [a.prod_option_index (fun s n => optionInput σ s ^ n)
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  change (0 : MvPowerSeries σ ℂ) ^ a none *
    a.some.prod (fun s n => MvPowerSeries.X s ^ n) = _
  rw [← MvPowerSeries.monomial_one_eq]
  by_cases h : a none = 0 <;> simp [h]

private theorem option_subst_coeff {σ : Type*} [Finite σ]
    (S : MvPowerSeries (Option σ) ℂ) (a : σ →₀ Nat) :
    MvPowerSeries.coeff a (MvPowerSeries.subst (optionInput σ) S) =
      MvPowerSeries.coeff (Finsupp.optionElim 0 a) S := by
  classical
  rw [MvPowerSeries.coeff_subst (optionInput_hasSubst σ),
    finsum_eq_single _ (Finsupp.optionElim 0 a)]
  · simp only [option_product, Finsupp.optionElim_apply_none, Finsupp.some_optionElim,
      ite_true, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro b hb
    by_cases hn : b none = 0
    · have hs : b.some ≠ a := by
        intro hs
        apply hb
        apply Finsupp.ext
        intro s
        cases s with
        | none => simpa only [Finsupp.optionElim_apply_none] using hn
        | some i =>
          simpa only [Finsupp.some_apply, Finsupp.optionElim_apply_some] using
            congrArg (fun t : σ →₀ Nat => t i) hs
      rw [option_product, ite_eq_left hn,
        MvPowerSeries.coeff_monomial_ne hs.symm, smul_zero]
    · rw [option_product, ite_eq_right hn, map_zero, smul_zero]

private theorem emb_inverse {A B : Type*} (e : A ≃ B) (b : B →₀ Nat) :
    Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b) = b := by
  apply Finsupp.ext
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  change Finsupp.embDomain e.toEmbedding (Finsupp.embDomain e.symm.toEmbedding b)
    (e.toEmbedding i) = b (e i)
  rw [Finsupp.embDomain_apply_self]
  simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
    Finsupp.embDomain_apply_self e.symm.toEmbedding b (e i)

private theorem emb_equiv_apply {A B : Type*} (e : A ≃ B) (a : A →₀ Nat) (b : B) :
    Finsupp.embDomain e.toEmbedding a b = a (e.symm b) := by
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
    Finsupp.embDomain_apply_self e.toEmbedding a (e.symm b)

private theorem coeff_rename_equiv {A B : Type*} (e : A ≃ B)
    (S : MvPowerSeries A ℂ) (b : B →₀ Nat) :
    MvPowerSeries.coeff b (MvPowerSeries.renameEquiv ℂ e S) =
      MvPowerSeries.coeff (Finsupp.embDomain e.symm.toEmbedding b) S := by
  have h := MvPowerSeries.coeff_embDomain_rename e.toEmbedding S
    (Finsupp.embDomain e.symm.toEmbedding b)
  rw [emb_inverse] at h
  exact h

private theorem subst_slice_rename (p d : Nat)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) :
    MvPowerSeries.subst (initialSliceCoefficients p d) S =
      MvPowerSeries.subst (optionInput (Fin (p + d)))
        (MvPowerSeries.renameEquiv ℂ (sliceIndex p d) S) := by
  have h := MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.HasSubst.X_comp (R := ℂ) (sliceIndex p d).toEmbedding)
    (optionInput_hasSubst (Fin (p + d))) S
  have hf : (fun j : Fin (1 + p + d) => MvPowerSeries.subst (R := ℂ)
      (optionInput (Fin (p + d)))
      (MvPowerSeries.X ((sliceIndex p d).toEmbedding j))) =
        initialSliceCoefficients p d := by
    funext j
    rw [MvPowerSeries.subst_X (optionInput_hasSubst (Fin (p + d)))]
    simp only [optionInput, initialSliceCoefficients, Equiv.toEmbedding_apply,
      sliceIndex, baseToFin]
    apply MvPowerSeries.ext
    intro a
    cases hj : jointIndexEquiv p d j with
    | none => simp [hj]
    | some b =>
      cases b with
      | inl q => simp [hj]
      | inr r => simp [hj]
  change MvPowerSeries.subst (optionInput (Fin (p + d)))
      (MvPowerSeries.subst (MvPowerSeries.X ∘ (sliceIndex p d).toEmbedding) S) =
        MvPowerSeries.subst (fun j => MvPowerSeries.subst (optionInput (Fin (p + d)))
          (MvPowerSeries.X ((sliceIndex p d).toEmbedding j))) S at h
  rw [hf, ← MvPowerSeries.rename_eq_subst] at h
  exact h.symm

private theorem joint_base_embedding (p d : Nat) (a : Fin (p + d) →₀ Nat) :
    Finsupp.embDomain (sliceIndex p d).symm.toEmbedding (Finsupp.optionElim 0 a) =
      Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding
        (Finsupp.optionElim 0 (Finsupp.embDomain (baseToFin p d).symm.toEmbedding a)) := by
  apply Finsupp.ext
  intro j
  simp only [emb_equiv_apply]
  cases h : jointIndexEquiv p d j with
  | none => simp [sliceIndex, h]
  | some b => simp [sliceIndex, h, emb_equiv_apply]

private theorem adapter_zero_coeff (p d : Nat)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) (a : (Fin p ⊕ Fin d) →₀ Nat) :
    MvPowerSeries.coeff a (PowerSeries.constantCoeff (normalAdapter p d S)) =
      MvPowerSeries.coeff
        (Finsupp.embDomain (jointIndexEquiv p d).symm.toEmbedding (Finsupp.optionElim 0 a)) S := by
  have hback : jointSeries p d (normalAdapter p d S) = S := by
    apply (normalAdapter p d).injective
    exact (normalAdapter_joint_partials p d (normalAdapter p d S)).1
  have h := jointSeries_coefficient p d (normalAdapter p d S) 0 a
  rw [hback] at h
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm

private theorem slice_formal_row (p d : Nat)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) :
    MvPowerSeries.subst (initialSliceCoefficients p d) S =
      MvPowerSeries.renameEquiv ℂ (baseToFin p d)
        (PowerSeries.constantCoeff (normalAdapter p d S)) := by
  apply MvPowerSeries.ext
  intro a
  rw [subst_slice_rename, option_subst_coeff, coeff_rename_equiv,
    joint_base_embedding, coeff_rename_equiv, adapter_zero_coeff]

private theorem zero_canonical {N : Nat} :
    IsCanonicalTaylor (fun _ : Fin N → ℂ => (0 : ℂ)) 0 := by
  classical
  obtain ⟨_, _, _, _, C, _, _, hAny, _⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1
      (fun _ _ => (0 : ℂ)) (fun _ => analyticAt_const)
  have hC : IsCanonicalTaylor (fun _ : Fin N → ℂ => (0 : ℂ)) (C 0) :=
    fun q hq a => hAny 0 q hq a
  have hz : HasFPowerSeriesAt (fun _ : Fin N → ℂ => (0 : ℂ))
      (0 : FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ) 0 := by
    simpa only [constFormalMultilinearSeries_zero] using
      (hasFPowerSeriesAt_const (𝕜 := ℂ) (E := Fin N → ℂ)
        (c := (0 : ℂ)) (e := (0 : Fin N → ℂ)))
  have hEq : C 0 = 0 := by
    apply MvPowerSeries.ext
    intro a
    simpa using hC 0 hz a
  simpa only [hEq] using hC

private theorem slice_component_canonical (p d : Nat) (j : Fin (1 + p + d)) :
    IsCanonicalTaylor (fun x => initialSlice p d x j) (initialSliceCoefficients p d j) := by
  cases h : sliceIndex p d j with
  | none =>
    change Option.map (finSumFinEquiv : (Fin p ⊕ Fin d) → Fin (p + d))
      (jointIndexEquiv p d j) = none at h
    simpa [initialSlice, initialSliceCoefficients, h] using
      (zero_canonical (N := p + d))
  | some i =>
    change Option.map (finSumFinEquiv : (Fin p ⊕ Fin d) → Fin (p + d))
      (jointIndexEquiv p d j) = some i at h
    simpa [initialSlice, initialSliceCoefficients, h] using
      CKActualStateInputTaylor.canonical_coordinate i

/-- Actual composition identifies the slice's canonical series with the
FULL normal row,reindexed to Fin(p+d),not merely its scalar constant. -/
theorem initial_slice_canonical (p d : Nat)
    (U : (Fin (1 + p + d) → ℂ) → ℂ) (hU : AnalyticAt ℂ U 0)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) (hS : IsCanonicalTaylor U S) :
    MvPowerSeries.HasSubst (initialSliceCoefficients p d) ∧
      IsCanonicalTaylor (fun x => U (initialSlice p d x))
        (MvPowerSeries.renameEquiv ℂ
          (finSumFinEquiv : (Fin p ⊕ Fin d) ≃ Fin (p + d))
          (PowerSeries.constantCoeff (normalAdapter p d S))) := by
  have h := FiniteCoordinateTaylor.FiniteCoordinateTaylorComposition.canonical_function_composition
    hU ((initialSlice p d).analyticAt 0) (map_zero _) hS (slice_component_canonical p d)
  refine ⟨h.1, ?_⟩
  simpa only [slice_formal_row, baseToFin] using h.2

private theorem initialSlice_normal (p d : Nat) (x : Fin (p + d) → ℂ) :
    initialSlice p d x ((jointIndexEquiv p d).symm none) = 0 := by
  simp [initialSlice]

/-- Actual zero data on a neighborhood's entire normal plane force the
FULL initial formal row of u=normalAdapter S to vanish. No row0 input. -/
theorem normal_initial_row_zero (p d : Nat)
    (U : (Fin (1 + p + d) → ℂ) → ℂ) (hU : AnalyticAt ℂ U 0)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) (hS : IsCanonicalTaylor U S)
    (hPlane : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x ((jointIndexEquiv p d).symm none) = 0 → U x = 0) :
    PowerSeries.constantCoeff (normalAdapter p d S) = 0 := by
  have hT : Tendsto (initialSlice p d) (𝓝 (0 : Fin (p + d) → ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (initialSlice p d) (0 : Fin (p + d) → ℂ) :=
      (initialSlice p d).continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  have hSliceZero : (fun x => U (initialSlice p d x)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [hT.eventually hPlane] with x hx
    exact hx (initialSlice_normal p d x)
  have hSliceAnalytic : AnalyticAt ℂ (fun x => U (initialSlice p d x)) 0 :=
    hU.comp_of_eq ((initialSlice p d).analyticAt 0) (map_zero _)
  have hSliceCanonical := (initial_slice_canonical p d U hU S hS).2
  have hRow := canonical_eq_of_eventuallyEq hSliceAnalytic hSliceZero
    hSliceCanonical (zero_canonical (N := p + d))
  apply (MvPowerSeries.renameEquiv ℂ
    (finSumFinEquiv : (Fin p ⊕ Fin d) ≃ Fin (p + d))).injective
  simpa only [map_zero] using hRow

end ProjectiveTwistorEinsteinGerms.CKActualInitialRowRecovery

namespace ProjectiveTwistorEinsteinGerms.CKActualQuasilinearPDEGerm

open scoped BigOperators Topology
open Filter FiniteCoordinateTaylorCalculus FiniteCoordinateTaylorGermExtensionality
open CKMajorizedSeriesAnalyticReconstruction ActualQuasilinearTaylorData
open CKJointSeriesDerivativeAdapter CKFormalJointSubstitutionAdapter
open CKActualInitialRowRecovery CKQuasilinearMajorantDomination

private theorem uniqueness_joint_recover (p d : Nat)
    (S : MvPowerSeries (Fin (1 + p + d)) ℂ) :
    jointSeries p d (normalAdapter p d S) = S := by
  apply (normalAdapter p d).injective
  exact (normalAdapter_joint_partials p d (normalAdapter p d S)).1

private theorem formal_equation_of_actual_germ (p d m : Nat)
    (F0 : Fin m → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d → ((Option (Base p d) ⊕ Fin m) → ℂ) → ℂ)
    (C : Family d m → MvPowerSeries (Native p d m) ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hC : ∀ c, IsCanonicalTaylor
      (fun y => sourceFamily F0 A c (sourcePoint p d m y))
      ((MvPowerSeries.renameEquiv ℂ (nativeIndexEquiv p d m)).symm (C c)))
    (u : Fin m → Normal p d) (U : Fin m → Point p d → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hCan : ∀ i, IsCanonicalTaylor (U i) (jointSeries p d (u i)))
    (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 0)
    (hPDE : ∀ i, (fun x => fderiv ℂ (U i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      actualRhs F0 A U i) :
    ∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs
      (literalQuasilinear p d m (fun j => C (Sum.inl j))
        (fun j k a => C (Sum.inr ((j, k), a)))) u i := by
  let F := literalQuasilinear p d m (fun j => C (Sum.inl j))
    (fun j k a => C (Sum.inr ((j, k), a)))
  intro i
  obtain ⟨hN, _hT, hNC, _hTC, _hv, _hJet⟩ :=
    actual_joint_partials_and_zero_jet p d (u i) (U i) (hU i) (hCan i) (h0 i)
  obtain ⟨_hR, hRC⟩ := actual_rhs_canonical p d m F0 A C hF0 hA hC
    u U hU hCan h0 i
  have hJoint : jointSeries p d (PowerSeries.derivative (u i)) =
      MvPowerSeries.subst (R := ℂ) (jointInput u) (F i) :=
    canonical_eq_of_eventuallyEq hN (hPDE i) hNC hRC
  have hNormal := congrArg (normalAdapter p d) hJoint
  rw [(normalAdapter_joint_partials p d (PowerSeries.derivative (u i))).1,
    normalAdapter_subst_formalRhs p d m F u h0 i] at hNormal
  exact hNormal

private theorem recurrence_of_formal_derivative {B : Type*} [CommRing B] [Algebra ℂ B]
    (u r : PowerSeries B) (h : PowerSeries.derivative u = r) (n : Nat) :
    PowerSeries.coeff (n + 1) u =
      algebraMap ℂ B (((n + 1 : Nat) : ℂ)⁻¹) * PowerSeries.coeff n r := by
  let a : B := algebraMap ℂ B (((n + 1 : Nat) : ℂ)⁻¹)
  have hInv : a * ((n + 1 : Nat) : B) = 1 := by
    have hn : ((n + 1 : Nat) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hm := congrArg (algebraMap ℂ B) (inv_mul_cancel₀ hn)
    simpa only [a, map_mul, map_one, map_natCast] using hm
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_derivative] at hc
  change PowerSeries.coeff (n + 1) u = a * PowerSeries.coeff n r
  calc
    _ = PowerSeries.coeff (n + 1) u * (a * ((n + 1 : Nat) : B)) := by
      rw [hInv, mul_one]
    _ = a * (PowerSeries.coeff (n + 1) u * (n + 1)) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [hc]

/-- Two actual analytic families with the SAME actual analytic F0/A,the
same actual quasilinear PDE germ and actual zero normal-plane data agree
as a Pi-valued germ. No formal solution/coefficient/row0/uniqueness witness
is an input. Empty parameter,tangential and component indices are included. -/
theorem actual_analytic_germ_unique (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d →
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (U V : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hV : ∀ i, AnalyticAt ℂ (V i) 0)
    (hPlaneU : ∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x ((jointIndexEquiv p d).symm none) = 0 → U i x = 0)
    (hPlaneV : ∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x ((jointIndexEquiv p d).symm none) = 0 → V i x = 0)
    (hPDEU : ∀ i, (fun x => fderiv ℂ (U i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => F0 i (sourceTuple p d m U x) +
        ∑ j : Fin m, ∑ a : Fin d,
          (A i j a (sourceTuple p d m U x) *
            fderiv ℂ (U j) x
              (Pi.single ((jointIndexEquiv p d).symm (some (Sum.inr a))) (1 : ℂ)))))
    (hPDEV : ∀ i, (fun x => fderiv ℂ (V i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => F0 i (sourceTuple p d m V x) +
        ∑ j : Fin m, ∑ a : Fin d,
          (A i j a (sourceTuple p d m V x) *
            fderiv ℂ (V j) x
              (Pi.single ((jointIndexEquiv p d).symm (some (Sum.inr a))) (1 : ℂ))))) :
    (fun x : Fin (1 + p + d) → ℂ => fun i => U i x) =ᶠ[𝓝 0]
      (fun x => fun i => V i x) := by
  classical
  obtain ⟨_M, _R, _hM, _hR, C, _hBound, hC, _hSourceValues, _hLiteral⟩ :=
    exists_canonical_quasilinear_source p d m F0 A hF0 hA
  let I := Fin m ⊕ Fin m
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let family : Fin (Fintype.card I) → (Fin (1 + p + d) → ℂ) → ℂ :=
    fun l => Sum.elim U V (e.symm l)
  have hFamily (l : Fin (Fintype.card I)) : AnalyticAt ℂ (family l) 0 := by
    cases h : e.symm l with
    | inl i => simpa only [family, h, Sum.elim_inl] using hU i
    | inr i => simpa only [family, h, Sum.elim_inr] using hV i
  obtain ⟨_MUV, _RUV, _hMUV, _hRUV, D, _hUVBound, _hUVValues, hAny, _hUVBall⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor
      (1 + p + d) (Fintype.card I) family hFamily
  let SU : Fin m → MvPowerSeries (Fin (1 + p + d)) ℂ :=
    fun i => D (e (Sum.inl i))
  let SV : Fin m → MvPowerSeries (Fin (1 + p + d)) ℂ :=
    fun i => D (e (Sum.inr i))
  have hSU (i : Fin m) : IsCanonicalTaylor (U i) (SU i) := by
    intro q hq a
    have hq' : HasFPowerSeriesAt (family (e (Sum.inl i))) q 0 := by
      simpa only [family, Equiv.symm_apply_apply, Sum.elim_inl] using hq
    exact hAny (e (Sum.inl i)) q hq' a
  have hSV (i : Fin m) : IsCanonicalTaylor (V i) (SV i) := by
    intro q hq a
    have hq' : HasFPowerSeriesAt (family (e (Sum.inr i))) q 0 := by
      simpa only [family, Equiv.symm_apply_apply, Sum.elim_inr] using hq
    exact hAny (e (Sum.inr i)) q hq' a
  let u : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
    fun i => normalAdapter p d (SU i)
  let v : Fin m → PowerSeries (MvPowerSeries (Fin p ⊕ Fin d) ℂ) :=
    fun i => normalAdapter p d (SV i)
  have hu0 (i : Fin m) : PowerSeries.constantCoeff (u i) = 0 :=
    normal_initial_row_zero p d (U i) (hU i) (SU i) (hSU i) (hPlaneU i)
  have hv0 (i : Fin m) : PowerSeries.constantCoeff (v i) = 0 :=
    normal_initial_row_zero p d (V i) (hV i) (SV i) (hSV i) (hPlaneV i)
  have hCanU (i : Fin m) : IsCanonicalTaylor (U i) (jointSeries p d (u i)) := by
    rw [show jointSeries p d (u i) = SU i from uniqueness_joint_recover p d (SU i)]
    exact hSU i
  have hCanV (i : Fin m) : IsCanonicalTaylor (V i) (jointSeries p d (v i)) := by
    rw [show jointSeries p d (v i) = SV i from uniqueness_joint_recover p d (SV i)]
    exact hSV i
  have hPDEU' (i : Fin m) : (fun x => fderiv ℂ (U i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      actualRhs F0 A U i := by
    filter_upwards [hPDEU i] with x hx
    simpa only [actualRhs, spatialPart] using hx
  have hPDEV' (i : Fin m) : (fun x => fderiv ℂ (V i) x
        (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      actualRhs F0 A V i := by
    filter_upwards [hPDEV i] with x hx
    simpa only [actualRhs, spatialPart] using hx
  let F := literalQuasilinear p d m (fun i => C (Sum.inl i))
    (fun i j a => C (Sum.inr ((i, j), a)))
  have huEq : ∀ i, PowerSeries.derivative (u i) = CKFormalNormalRecursion.formalRhs F u i :=
    formal_equation_of_actual_germ p d m F0 A C hF0 hA hC u U hU hCanU hu0 hPDEU'
  have hvEq : ∀ i, PowerSeries.derivative (v i) = CKFormalNormalRecursion.formalRhs F v i :=
    formal_equation_of_actual_germ p d m F0 A C hF0 hA hC v V hV hCanV hv0 hPDEV'
  obtain ⟨w, _hw, hUnique⟩ := CKFormalNormalRecursion.existsUnique_formal_normal_solution p d m F
  have huw : u = w := hUnique u ⟨hu0, huEq,
    fun i n => recurrence_of_formal_derivative (u i)
      (CKFormalNormalRecursion.formalRhs F u i) (huEq i) n⟩
  have hvw : v = w := hUnique v ⟨hv0, hvEq,
    fun i n => recurrence_of_formal_derivative (v i)
      (CKFormalNormalRecursion.formalRhs F v i) (hvEq i) n⟩
  have huv : u = v := huw.trans hvw.symm
  have hSeries (i : Fin m) : SU i = SV i := by
    apply (normalAdapter p d).injective
    exact congrArg (fun z => z i) huv
  have hGerm (i : Fin m) : U i =ᶠ[𝓝 0] V i :=
    eventuallyEq_of_canonical_eq (hU i) (hV i) (hSU i) (hSV i) (hSeries i)
  have hAll : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), ∀ i, U i x = V i x :=
    Filter.eventually_all.mpr hGerm
  filter_upwards [hAll] with x hx
  funext i
  exact hx i

end ProjectiveTwistorEinsteinGerms.CKActualQuasilinearPDEGerm


namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticCK

open scoped BigOperators Topology
open Filter CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm

/-- Actual analytic gradient-linear F0/A construct one initialized joint
analytic PDE family on a positive original-Pi ball. Every actual analytic
competitor with the same zero-plane/PDE germ agrees as a Pi-valued germ.
No formal/coefficient/row/uniqueness witness is an input. -/
theorem exists_unique_zero_initial_analytic_germ (p d m : Nat)
    (F0 : Fin m → ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (A : Fin m → Fin m → Fin d →
      ((Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ) → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∃ U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ,
        AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 ρ) ∧
        (∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ →
          x ((jointIndexEquiv p d).symm none) = 0 → ∀ i, U i x = 0) ∧
        (∀ x : (Fin (1 + p + d) → ℂ), ‖x‖ < ρ → ∀ i,
          fderiv ℂ (U i) x
              (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ)) =
            F0 i (sourceTuple p d m U x) +
              ∑ j : Fin m, ∑ a : Fin d,
                A i j a (sourceTuple p d m U x) *
                  fderiv ℂ (U j) x
                    (Pi.single ((jointIndexEquiv p d).symm
                      (some (Sum.inr a))) (1 : ℂ))) ∧
        ∀ V : Fin m → (Fin (1 + p + d) → ℂ) → ℂ,
          (∀ i, AnalyticAt ℂ (V i) 0) →
          (∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
            x ((jointIndexEquiv p d).symm none) = 0 → V i x = 0) →
          (∀ i, (fun x => fderiv ℂ (V i) x
              (Pi.single ((jointIndexEquiv p d).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
            (fun x => F0 i (sourceTuple p d m V x) +
              ∑ j : Fin m, ∑ a : Fin d,
                A i j a (sourceTuple p d m V x) *
                  fderiv ℂ (V j) x
                    (Pi.single ((jointIndexEquiv p d).symm
                      (some (Sum.inr a))) (1 : ℂ)))) →
          (fun x : Fin (1 + p + d) → ℂ => fun i => U i x) =ᶠ[𝓝 0]
            (fun x => fun i => V i x) := by
  obtain ⟨ρ, hρ, U, hUAn, hPlane, hPDE⟩ :=
    ActualQuasilinearAnalyticPDEExistence.exists_actual_initialized_analytic_pde
      p d m F0 A hF0 hA
  have hJoint : AnalyticAt ℂ (fun x i => U i x)
      (0 : Fin (1 + p + d) → ℂ) :=
    hUAn 0 (Metric.mem_ball_self hρ)
  have hU (i : Fin m) : AnalyticAt ℂ (U i) 0 := by
    let L : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    have h := (L.analyticAt (fun j => U j 0)).comp
      (f := fun x : Fin (1 + p + d) → ℂ => fun j => U j x) hJoint
    simpa only [L, Function.comp_def, ContinuousLinearMap.proj_apply] using! h
  have hNear : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), ‖x‖ < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (1 + p + d) → ℂ) hρ] with x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨ρ, hρ, U, hUAn, hPlane, hPDE, ?_⟩
  intro V hV hPlaneV hPDEV
  refine actual_analytic_germ_unique p d m F0 A hF0 hA U V hU hV ?_ hPlaneV ?_ hPDEV
  · intro i
    filter_upwards [hNear] with x hx
    intro ht
    exact hPlane x hx ht i
  · intro i
    filter_upwards [hNear] with x hx
    exact hPDE x hx i

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearAnalyticCK


namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearInitialProfile

open scoped BigOperators Topology
open Filter CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm

abbrev Point (p d : Nat) := Fin (1 + p + d) → ℂ
abbrev Source (p d m : Nat) := (Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ

def normalIndex (p d : Nat) : Fin (1 + p + d) := (jointIndexEquiv p d).symm none
def tangentIndex (p d : Nat) (a : Fin d) : Fin (1 + p + d) :=
  (jointIndexEquiv p d).symm (some (.inr a))

def eraseNormal (p d : Nat) : Point p d →L[ℂ] Point p d :=
  ContinuousLinearMap.pi fun k =>
    if k = normalIndex p d then 0 else ContinuousLinearMap.proj (R := ℂ) k

def domainProjection (p d m : Nat) : Source p d m →L[ℂ] Point p d :=
  ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.proj (R := ℂ) (.inl (jointIndexEquiv p d k))

def extension (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (i : Fin m) (x : Point p d) : ℂ := b i (eraseNormal p d x)

def shiftedInput (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (z : Source p d m) : Source p d m
  | .inl c => z (.inl c)
  | .inr i => z (.inr i) + extension p d m b i (domainProjection p d m z)

def shiftedF0 (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (i : Fin m) (z : Source p d m) : ℂ :=
  F0 i (shiftedInput p d m b z) + ∑ j : Fin m, ∑ a : Fin d,
    A i j a (shiftedInput p d m b z) *
      fderiv ℂ (extension p d m b j) (domainProjection p d m z)
        (Pi.single (tangentIndex p d a) (1 : ℂ))

def shiftedA (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (i j : Fin m) (a : Fin d) (z : Source p d m) : ℂ :=
  A i j a (shiftedInput p d m b z)

def Equation (p d m : Nat)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (U : Fin m → Point p d → ℂ) (x : Point p d) : Prop :=
  ∀ i, fderiv ℂ (U i) x (Pi.single (normalIndex p d) (1 : ℂ)) =
    F0 i (sourceTuple p d m U x) + ∑ j : Fin m, ∑ a : Fin d,
      A i j a (sourceTuple p d m U x) *
        fderiv ℂ (U j) x (Pi.single (tangentIndex p d a) (1 : ℂ))

private theorem erase_normal_direction (p d : Nat) :
    eraseNormal p d (Pi.single (normalIndex p d) (1 : ℂ)) = 0 := by
  classical
  ext k
  by_cases hk : k = normalIndex p d
  · simp [eraseNormal, hk]
  · simp [eraseNormal, hk]

private theorem erase_on_plane {p d : Nat} {x : Point p d}
    (hx : x (normalIndex p d) = 0) : eraseNormal p d x = x := by
  classical
  ext k
  by_cases hk : k = normalIndex p d
  · subst k
    simpa [eraseNormal] using hx.symm
  · simp [eraseNormal, hk]

private theorem domain_source (p d m : Nat) (V : Fin m → Point p d → ℂ)
    (x : Point p d) : domainProjection p d m (sourceTuple p d m V x) = x := by
  ext k
  simp [domainProjection, sourceTuple]

private theorem shifted_source (p d m : Nat) (b V : Fin m → Point p d → ℂ)
    (x : Point p d) :
    shiftedInput p d m b (sourceTuple p d m V x) =
      sourceTuple p d m (fun i y => V i y + extension p d m b i y) x := by
  funext s
  cases s with
  | inl c => rfl
  | inr i => simp only [shiftedInput, sourceTuple, domain_source]

private theorem extension_analytic {p d m : Nat} (b : Fin m → Point p d → ℂ)
    {x : Point p d} (hb : ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x)) (i : Fin m) :
    AnalyticAt ℂ (extension p d m b i) x :=
  (hb i).comp (f := eraseNormal p d) ((eraseNormal p d).analyticAt x)

private theorem extension_normal_zero {p d m : Nat} (b : Fin m → Point p d → ℂ)
    {x : Point p d} (hb : ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x)) (i : Fin m) :
    fderiv ℂ (extension p d m b i) x (Pi.single (normalIndex p d) (1 : ℂ)) = 0 := by
  have hd := (hb i).differentiableAt.hasFDerivAt.comp x
    (eraseNormal p d).hasFDerivAt
  change HasFDerivAt (extension p d m b i)
    ((fderiv ℂ (b i) (eraseNormal p d x)).comp (eraseNormal p d)) x at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, erase_normal_direction, map_zero]

private theorem derivative_analytic {p d m : Nat} (b : Fin m → Point p d → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0) (j : Fin m) (a : Fin d) :
    AnalyticAt ℂ (fun x : Point p d =>
      fderiv ℂ (extension p d m b j) x (Pi.single (tangentIndex p d a) (1 : ℂ))) 0 := by
  have he : AnalyticAt ℂ (extension p d m b j) 0 :=
    extension_analytic b (by simpa only [map_zero] using hb) j
  let L : (Point p d →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single (tangentIndex p d a) (1 : ℂ) : Point p d)
  change AnalyticAt ℂ (fun x => L (fderiv ℂ (extension p d m b j) x)) 0
  exact (L.analyticAt _).comp (f := fderiv ℂ (extension p d m b j)) he.fderiv

private theorem shift_analytic (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0) : AnalyticAt ℂ (shiftedInput p d m b) 0 := by
  apply AnalyticAt.pi
  intro s
  cases s with
  | inl c =>
    exact (ContinuousLinearMap.proj (R := ℂ) (Sum.inl c) : Source p d m →L[ℂ] ℂ).analyticAt 0
  | inr i =>
    have he : AnalyticAt ℂ (extension p d m b i) 0 :=
      extension_analytic b (by simpa only [map_zero] using hb) i
    have hc := he.comp (f := domainProjection p d m)
      ((domainProjection p d m).analyticAt 0)
    exact ((ContinuousLinearMap.proj (R := ℂ) (Sum.inr i) :
      Source p d m →L[ℂ] ℂ).analyticAt 0).fun_add hc

private theorem shifted_zero (p d m : Nat) (b : Fin m → Point p d → ℂ) :
    shiftedInput p d m b 0 = sourceTuple p d m (extension p d m b) 0 := by
  funext s
  cases s <;> simp [shiftedInput, sourceTuple]

theorem shifted_coefficients_analytic (p d m : Nat) (b : Fin m → Point p d → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (sourceTuple p d m (extension p d m b) 0))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (sourceTuple p d m (extension p d m b) 0)) :
    (∀ i, AnalyticAt ℂ (shiftedF0 p d m b F0 A i) 0) ∧
    (∀ i j a, AnalyticAt ℂ (shiftedA p d m b A i j a) 0) := by
  have hs := shift_analytic p d m b hb
  have hAc (i j : Fin m) (a : Fin d) :
      AnalyticAt ℂ (fun z => A i j a (shiftedInput p d m b z)) 0 := by
    apply (hA i j a).comp_of_eq hs
    exact shifted_zero p d m b
  refine ⟨?_, hAc⟩
  intro i
  apply AnalyticAt.fun_add
  · apply (hF0 i).comp_of_eq hs
    exact shifted_zero p d m b
  · apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro a _
    apply (hAc i j a).fun_mul
    exact (derivative_analytic b hb j a).comp (f := domainProjection p d m)
      ((domainProjection p d m).analyticAt 0)

theorem equation_shift_iff (p d m : Nat) (b V : Fin m → Point p d → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ) (x : Point p d)
    (hb : ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x))
    (hV : ∀ i, AnalyticAt ℂ (V i) x) :
    Equation p d m F0 A (fun i y => V i y + extension p d m b i y) x ↔
      Equation p d m (shiftedF0 p d m b F0 A) (shiftedA p d m b A) V x := by
  have hd (i : Fin m) (e : Point p d) :
      fderiv ℂ (fun y => V i y + extension p d m b i y) x e =
        fderiv ℂ (V i) x e + fderiv ℂ (extension p d m b i) x e := by
    rw [fderiv_fun_add (hV i).differentiableAt (extension_analytic b hb i).differentiableAt]
    rfl
  unfold Equation shiftedF0 shiftedA
  simp_rw [shifted_source, domain_source, hd, extension_normal_zero b hb, add_zero]
  simp only [mul_add, Finset.sum_add_distrib]
  constructor <;> intro h i <;> specialize h i <;> linear_combination h

/-- Actual nonzero analytic initial data, on one positive original-Pi ball.
The profile is prescribed on the normal-zero hyperplane. Off that plane the
adapter uses its actual normal-independent extension; the original F0/A
and original first derivatives are recovered in the conclusion. -/
theorem exists_initialized_analytic_pde (p d m : Nat)
    (b : Fin m → Point p d → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (sourceTuple p d m (extension p d m b) 0))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (sourceTuple p d m (extension p d m b) 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Fin m → Point p d → ℂ,
      AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 r) ∧
      (∀ x : Point p d, ‖x‖ < r → x (normalIndex p d) = 0 → ∀ i, U i x = b i x) ∧
      (∀ x : Point p d, ‖x‖ < r → Equation p d m F0 A U x) := by
  obtain ⟨hG0, hGA⟩ := shifted_coefficients_analytic p d m b F0 A hb hF0 hA
  obtain ⟨rho, hrho, V, hVAn, hPlane, hPDE, _hUnique⟩ :=
    ActualQuasilinearAnalyticCK.exists_unique_zero_initial_analytic_germ p d m
      (shiftedF0 p d m b F0 A) (shiftedA p d m b A) hG0 hGA
  have ht : Tendsto (eraseNormal p d) (𝓝 (0 : Point p d)) (𝓝 0) := by
    simpa only [map_zero] using
      (eraseNormal p d).continuous.continuousAt.tendsto (x := (0 : Point p d))
  have hbNear : ∀ᶠ x : Point p d in 𝓝 0,
      ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x) :=
    Filter.eventually_all.mpr (fun i => ht.eventually (hb i).eventually_analyticAt)
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hbNear
  let r : ℝ := min rho epsilon
  have hr : 0 < r := lt_min hrho hepsilon
  let U : Fin m → Point p d → ℂ := fun i x => V i x + extension p d m b i x
  have hOld {x : Point p d} (hx : ‖x‖ < r) : ‖x‖ < rho :=
    hx.trans_le (min_le_left rho epsilon)
  have hB {x : Point p d} (hx : ‖x‖ < r) :
      ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x) := by
    apply hBall
    simpa only [Metric.mem_ball, dist_zero_right] using
      hx.trans_le (min_le_right rho epsilon)
  have hV {x : Point p d} (hx : ‖x‖ < r) (i : Fin m) : AnalyticAt ℂ (V i) x := by
    let L : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    have h := (L.analyticAt (fun j => V j x)).comp
      (f := fun y : Point p d => fun j => V j y)
      (hVAn x (by simpa only [Metric.mem_ball, dist_zero_right] using hOld hx))
    simpa only [L, Function.comp_def, ContinuousLinearMap.proj_apply] using! h
  refine ⟨r, hr, U, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    apply AnalyticAt.pi
    intro i
    exact (hV hx' i).fun_add (extension_analytic b (hB hx') i)
  · intro x hx hn i
    change V i x + extension p d m b i x = b i x
    rw [hPlane x (hOld hx) hn i]
    simp only [zero_add, extension, erase_on_plane hn]
  · intro x hx
    apply (equation_shift_iff p d m b V F0 A x (hB hx) (hV hx)).mpr
    exact hPDE x (hOld hx)

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearInitialProfile


namespace ProjectiveTwistorEinsteinGerms.ActualQuasilinearInitialProfileUniqueness

open scoped BigOperators Topology
open Filter ActualQuasilinearInitialProfile CKActualQuasilinearPDEGerm
open CKMajorizedSeriesAnalyticReconstruction

private def correction (p d m : Nat) (b U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (i : Fin m) (x : Fin (1 + p + d) → ℂ) : ℂ := U i x - extension p d m b i x

private theorem extension_at_zero (p d m : Nat)
    (b : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0) (i : Fin m) :
    AnalyticAt ℂ (extension p d m b i) 0 := by
  apply (hb i).comp_of_eq (f := eraseNormal p d) ((eraseNormal p d).analyticAt 0)
  exact map_zero _

private theorem erase_plane (p d : Nat) (x : Fin (1 + p + d) → ℂ)
    (hn : x (normalIndex p d) = 0) : eraseNormal p d x = x := by
  classical
  ext k
  by_cases hk : k = normalIndex p d
  · subst k
    simpa [eraseNormal] using hn.symm
  · simp [eraseNormal, hk]

private theorem correction_plane (p d m : Nat)
    (b U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hPlane : ∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x (normalIndex p d) = 0 → U i x = b i x) (i : Fin m) :
    ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x (normalIndex p d) = 0 → correction p d m b U i x = 0 := by
  filter_upwards [hPlane i] with x hx
  intro hn
  simp only [correction, extension, erase_plane p d x hn, hx hn, sub_self]

private theorem correction_equation (p d m : Nat)
    (b U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0) (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), Equation p d m F0 A U x) :
    ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      Equation p d m (shiftedF0 p d m b F0 A) (shiftedA p d m b A)
        (correction p d m b U) x := by
  have ht : Tendsto (eraseNormal p d) (𝓝 (0 : Fin (1 + p + d) → ℂ)) (𝓝 0) := by
    simpa only [map_zero] using
      (eraseNormal p d).continuous.continuousAt.tendsto (x := (0 : Fin (1 + p + d) → ℂ))
  have hBNear : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      ∀ i, AnalyticAt ℂ (b i) (eraseNormal p d x) :=
    Filter.eventually_all.mpr (fun i => ht.eventually (hb i).eventually_analyticAt)
  have hW (i : Fin m) : AnalyticAt ℂ (correction p d m b U i) 0 :=
    (hU i).fun_sub (extension_at_zero p d m b hb i)
  have hWNear : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      ∀ i, AnalyticAt ℂ (correction p d m b U i) x :=
    Filter.eventually_all.mpr (fun i => (hW i).eventually_analyticAt)
  have hReturn : (fun i y => correction p d m b U i y + extension p d m b i y) = U := by
    funext i y
    exact sub_add_cancel _ _
  filter_upwards [hEquation, hBNear, hWNear] with x hx hbx hwx
  have h := equation_shift_iff p d m b (correction p d m b U) F0 A x hbx hwx
  rw [hReturn] at h
  exact h.mp hx

/-- The original F0/A and the original nonzero Cauchy data determine the
actual analytic solution as a Pi-valued germ. No uniqueness witness is an
input; the zero-initial uniqueness is applied to actual corrections. -/
theorem initialized_analytic_germ_unique (p d m : Nat)
    (b : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (sourceTuple p d m (extension p d m b) 0))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (sourceTuple p d m (extension p d m b) 0))
    (U V : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0) (hV : ∀ i, AnalyticAt ℂ (V i) 0)
    (hPlaneU : ∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x (normalIndex p d) = 0 → U i x = b i x)
    (hPlaneV : ∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
      x (normalIndex p d) = 0 → V i x = b i x)
    (hEquationU : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), Equation p d m F0 A U x)
    (hEquationV : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), Equation p d m F0 A V x) :
    (fun x : Fin (1 + p + d) → ℂ => fun i => U i x) =ᶠ[𝓝 0]
      (fun x => fun i => V i x) := by
  obtain ⟨hG0, hGA⟩ := shifted_coefficients_analytic p d m b F0 A hb hF0 hA
  have hU0 (i : Fin m) : AnalyticAt ℂ (correction p d m b U i) 0 :=
    (hU i).fun_sub (extension_at_zero p d m b hb i)
  have hV0 (i : Fin m) : AnalyticAt ℂ (correction p d m b V i) 0 :=
    (hV i).fun_sub (extension_at_zero p d m b hb i)
  have hUEq := correction_equation p d m b U F0 A hb hU hEquationU
  have hVEq := correction_equation p d m b V F0 A hb hV hEquationV
  have he := actual_analytic_germ_unique p d m
    (shiftedF0 p d m b F0 A) (shiftedA p d m b A) hG0 hGA
    (correction p d m b U) (correction p d m b V) hU0 hV0
    (correction_plane p d m b U hPlaneU) (correction_plane p d m b V hPlaneV)
    (fun i => hUEq.mono (fun _ hx => hx i)) (fun i => hVEq.mono (fun _ hx => hx i))
  filter_upwards [he] with x hx
  funext i
  have h := congrArg (fun z : ℂ => z + extension p d m b i x) (congrFun hx i)
  simpa only [correction, sub_add_cancel] using h

/-- One positive original-Pi ball and the SAME initialized solution, with
uniqueness only as an analytic germ, including p,d,m=0. -/
theorem exists_unique_initialized_analytic_germ (p d m : Nat)
    (b : Fin m → (Fin (1 + p + d) → ℂ) → ℂ)
    (F0 : Fin m → Source p d m → ℂ)
    (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hb : ∀ i, AnalyticAt ℂ (b i) 0)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (sourceTuple p d m (extension p d m b) 0))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (sourceTuple p d m (extension p d m b) 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Fin m → (Fin (1 + p + d) → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun x i => U i x) (Metric.ball 0 r) ∧
      (∀ x : Fin (1 + p + d) → ℂ, ‖x‖ < r → x (normalIndex p d) = 0 →
        ∀ i, U i x = b i x) ∧
      (∀ x : Fin (1 + p + d) → ℂ, ‖x‖ < r → Equation p d m F0 A U x) ∧
      ∀ V : Fin m → (Fin (1 + p + d) → ℂ) → ℂ,
        (∀ i, AnalyticAt ℂ (V i) 0) →
        (∀ i, ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ),
          x (normalIndex p d) = 0 → V i x = b i x) →
        (∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), Equation p d m F0 A V x) →
        (fun x : Fin (1 + p + d) → ℂ => fun i => U i x) =ᶠ[𝓝 0]
          (fun x => fun i => V i x) := by
  obtain ⟨r, hr, U, hAn, hPlane, hEquation⟩ :=
    exists_initialized_analytic_pde p d m b F0 A hb hF0 hA
  have hU (i : Fin m) : AnalyticAt ℂ (U i) 0 := by
    let L : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    have h := (L.analyticAt (fun j => U j 0)).comp
      (f := fun x : Fin (1 + p + d) → ℂ => fun j => U j x)
      (hAn 0 (Metric.mem_ball_self hr))
    simpa only [L, Function.comp_def, ContinuousLinearMap.proj_apply] using! h
  have hNear : ∀ᶠ x in 𝓝 (0 : Fin (1 + p + d) → ℂ), ‖x‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (1 + p + d) → ℂ) hr] with x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨r, hr, U, hAn, hPlane, hEquation, ?_⟩
  intro V hV hPlaneV hEqV
  apply initialized_analytic_germ_unique p d m b F0 A hb hF0 hA U V hU hV
  · intro i
    filter_upwards [hNear] with x hx
    intro hn
    exact hPlane x hx hn i
  · exact hPlaneV
  · exact hNear.mono (fun x hx => hEquation x hx)
  · exact hEqV

end ProjectiveTwistorEinsteinGerms.ActualQuasilinearInitialProfileUniqueness



