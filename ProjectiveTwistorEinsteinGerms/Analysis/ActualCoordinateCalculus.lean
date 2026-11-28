module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualCoordinateCalculus

open FixedTangent PlaneWaves CoordinateFields ActualSpinTaylor Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped BigOperators Topology

theorem clm_apply_coordinate_sum (L : Point →L[ℂ] ℂ) (v : Point) :
    L v = ∑ p : Index, L (Pi.single p (1 : ℂ)) * v p := by
  calc
    L v = L (∑ p : Index, v p • Pi.single p (1 : ℂ)) := congrArg L (pi_eq_sum_univ' v)
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _

theorem coordPartial_add (f g : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (a : Index) :
    coordPartial a (fun y => f y + g y) x = coordPartial a f x + coordPartial a g x := by
  rw [coordPartial_eq_fderiv _ x (hf.fun_add hg) a,
    coordPartial_eq_fderiv f x hf a, coordPartial_eq_fderiv g x hg a]
  exact congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a 1)) (fderiv_fun_add hf hg)

theorem coordPartial_sub (f g : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (a : Index) :
    coordPartial a (fun y => f y - g y) x = coordPartial a f x - coordPartial a g x := by
  rw [coordPartial_eq_fderiv _ x (hf.fun_sub hg) a,
    coordPartial_eq_fderiv f x hf a, coordPartial_eq_fderiv g x hg a]
  exact congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a 1)) (fderiv_fun_sub hf hg)

theorem coordPartial_mul (f g : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (a : Index) :
    coordPartial a (fun y => f y * g y) x =
      coordPartial a f x * g x + f x * coordPartial a g x := by
  rw [coordPartial_eq_fderiv _ x (hf.fun_mul hg) a,
    coordPartial_eq_fderiv f x hf a, coordPartial_eq_fderiv g x hg a]
  have h := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a 1)) (fderiv_fun_mul hf hg)
  change fderiv ℂ (fun y => f y * g y) x (Pi.single a 1) =
    f x * fderiv ℂ g x (Pi.single a 1) + g x * fderiv ℂ f x (Pi.single a 1) at h
  exact h.trans (by ring)

theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℂ)
    (x : Point) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) (a : Index) :
    coordPartial a (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordPartial a (f i) x := by
  have hd := HasFDerivAt.fun_sum (u := s) (fun i hi => (hf i hi).hasFDerivAt)
  rw [coordPartial_eq_fderiv _ x hd.differentiableAt a, fderiv_fun_sum hf,
    sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact (coordPartial_eq_fderiv (f i) x (hf i hi) a).symm

theorem coordPartial_component (χ : Point → Point) (x : Point)
    (hχ : DifferentiableAt ℂ χ x) (a p : Index) :
    coordPartial a (fun y => χ y p) x = fderiv ℂ χ x (Pi.single a (1 : ℂ)) p := by
  have hd : HasFDerivAt (fun y => χ y p)
      ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp (fderiv ℂ χ x)) x :=
    (ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).hasFDerivAt.comp x hχ.hasFDerivAt
  exact (coordPartial_eq_fderiv _ x hd.differentiableAt a).trans
    (congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a 1)) hd.fderiv)

theorem coordPartial_comp (f : Point → ℂ) (χ : Point → Point) (x : Point)
    (hf : DifferentiableAt ℂ f (χ x)) (hχ : DifferentiableAt ℂ χ x) (a : Index) :
    coordPartial a (fun y => f (χ y)) x =
      ∑ p : Index, coordPartial p f (χ x) * coordPartial a (fun y => χ y p) x := by
  have hcomp : DifferentiableAt ℂ (fun y => f (χ y)) x := hf.comp x hχ
  rw [coordPartial_eq_fderiv (fun y => f (χ y)) x hcomp a]
  have h := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single a 1)) (fderiv_comp x hf hχ)
  change fderiv ℂ (fun y => f (χ y)) x (Pi.single a 1) =
    fderiv ℂ f (χ x) (fderiv ℂ χ x (Pi.single a 1)) at h
  apply h.trans
  rw [clm_apply_coordinate_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coordPartial_eq_fderiv f (χ x) hf p, coordPartial_component χ x hχ a p]

theorem coordPartial_congr {f g : Point → ℂ} {x : Point} (he : f =ᶠ[𝓝 x] g) (a : Index) :
    coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

theorem analytic_coordPartial_at (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x :=
  (DirectionalDerivatives.analyticAt_directional hf (Pi.single a 1)).congr
    (hf.eventually_analyticAt.mono (fun y hy =>
      (coordPartial_eq_fderiv f y hy.differentiableAt a).symm))

theorem coordPartial_commute (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      DirectionalDerivatives.directional (Pi.single c 1) f :=
    hf.eventually_analyticAt.mono (fun y hy => coordPartial_eq_fderiv f y hy.differentiableAt c)
  calc
    _ = coordPartial a (DirectionalDerivatives.directional (Pi.single b 1) f) x :=
      coordPartial_congr (he b) a
    _ = DirectionalDerivatives.directional (Pi.single a 1)
        (DirectionalDerivatives.directional (Pi.single b 1) f) x :=
      coordPartial_eq_fderiv _ x
        (DirectionalDerivatives.analyticAt_directional hf (Pi.single b 1)).differentiableAt a
    _ = DirectionalDerivatives.directional (Pi.single b 1)
        (DirectionalDerivatives.directional (Pi.single a 1) f) x :=
      DirectionalDerivatives.directional_commute hf (Pi.single a 1) (Pi.single b 1)
    _ = coordPartial b (DirectionalDerivatives.directional (Pi.single a 1) f) x :=
      (coordPartial_eq_fderiv _ x
        (DirectionalDerivatives.analyticAt_directional hf (Pi.single a 1)).differentiableAt b).symm
    _ = _ := (coordPartial_congr (he a) b).symm

theorem jacobian_eq_partial (χ : Point → Point) (x : Point)
    (hχ : DifferentiableAt ℂ χ x) (p a : Index) :
    jacobian χ x p a = coordPartial a (fun y => χ y p) x :=
  (coordPartial_component χ x hχ a p).symm

theorem jacobian_analytic_at (χ : Point → Point) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (p a : Index) :
    AnalyticAt ℂ (fun y => jacobian χ y p a) x := by
  obtain ⟨s, r, hs⟩ := hχ
  exact (((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ Point (Pi.single a (1 : ℂ)))).comp_hasFPowerSeriesOnBall
      hs.fderiv).analyticAt

theorem jacobian_partial_symmetry (χ : Point → Point) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (p a b : Index) :
    coordPartial a (fun y => jacobian χ y p b) x =
      coordPartial b (fun y => jacobian χ y p a) x := by
  have he (c : Index) : (fun y => jacobian χ y p c) =ᶠ[𝓝 x]
      coordPartial c (fun y => χ y p) :=
    hχ.eventually_analyticAt.mono (fun y hy => jacobian_eq_partial χ y hy.differentiableAt p c)
  have hp : AnalyticAt ℂ (fun y => χ y p) x :=
    ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).analyticAt (χ x)).comp hχ
  exact (coordPartial_congr (he b) a).trans
    ((coordPartial_commute (fun y => χ y p) x hp a b).trans (coordPartial_congr (he a) b).symm)

/-- Every actual first derivative of the SAME nonlinear pullback metric. -/
theorem pullback_first (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (a i j : Index) :
    coordPartial a (fun y => pullback χ g y i j) x =
      ∑ q : Index, ∑ p : Index,
        (coordPartial a (fun y => jacobian χ y p i) x * g (χ x) p q * jacobian χ x q j +
          jacobian χ x p i * (∑ r : Index, coordPartial r (fun y => g y p q) (χ x) *
            jacobian χ x r a) * jacobian χ x q j +
          jacobian χ x p i * g (χ x) p q * coordPartial a (fun y => jacobian χ y q j) x) := by
  have hJ := fun p i => (jacobian_analytic_at χ x hχ p i).differentiableAt
  have hG : ∀ p q, DifferentiableAt ℂ (fun y => g (χ y) p q) x :=
    fun p q => ((hg p q).comp hχ).differentiableAt
  have hS : ∀ q : Index, DifferentiableAt ℂ
      (fun y => ∑ p : Index, jacobian χ y p i * g (χ y) p q) x := by
    intro q
    exact (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun p _ => ((hJ p i).fun_mul (hG p q)).hasFDerivAt)).differentiableAt
  change coordPartial a (fun y => ∑ q : Index,
    (∑ p : Index, jacobian χ y p i * g (χ y) p q) * jacobian χ y q j) x = _
  rw [coordPartial_finset_sum Finset.univ _ x (fun q _ => (hS q).fun_mul (hJ q j)) a]
  apply Finset.sum_congr rfl
  intro q _
  rw [coordPartial_mul _ _ x (hS q) (hJ q j) a,
    coordPartial_finset_sum Finset.univ
      (fun p y => jacobian χ y p i * g (χ y) p q) x
      (fun p _ => (hJ p i).fun_mul (hG p q)) a,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [coordPartial_mul _ _ x (hJ p i) (hG p q) a,
    coordPartial_comp (fun y => g y p q) χ x (hg p q).differentiableAt hχ.differentiableAt a]
  have hcoord (r : Index) : coordPartial a (fun y => χ y r) x = jacobian χ x r a :=
    (jacobian_eq_partial χ x hχ.differentiableAt r a).symm
  simp_rw [hcoord]
  ring

end ProjectiveTwistorEinsteinGerms.ActualCoordinateCalculus
