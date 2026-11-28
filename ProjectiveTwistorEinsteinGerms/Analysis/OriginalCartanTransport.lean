module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticDerivativeChain
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearInitialData
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalPaperLieDerivations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanTransport

open FiniteCurvature OriginalIndexSpinTenCoefficientBasisR1
open OriginalActualDataJacobiR1 OriginalActualCoefficientJacobiR1 OriginalActualTenAnchorBracketR1
open Filter Set
open scoped BigOperators Topology

abbrev Column := Fin 10 → ℂ

def direction (i : Fin 10) : Derivation ℂ RecordPolynomial RecordPolynomial :=
  actualrho (tenBasis i)

/-- Exactly C_n(k,l)=c_nl^k evaluated on the original polynomial record. -/
def coefficientOperator (n : Fin 10) (e : RecordPolynomial →ₐ[ℂ] ℂ) : Column →L[ℂ] Column :=
  ∑ k : Fin 10, ∑ l : Fin 10, e (actualCoefficient n l k) •
    (ContinuousLinearMap.proj l : Column →L[ℂ] ℂ).smulRight (Pi.single k 1)

theorem coefficientOperator_apply (n : Fin 10) (e : RecordPolynomial →ₐ[ℂ] ℂ)
    (v : Column) (k : Fin 10) :
    coefficientOperator n e v k = ∑ l : Fin 10, e (actualCoefficient n l k) * v l := by
  simp [coefficientOperator, Pi.single_apply]

/-- Actual initialized column transport for the SAME original Cartan
coefficients. Analytic parameter-dependent initial data are inputs, while the
solution, common local parameter/time ball and its ODE are conclusions. -/
theorem exists_original_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : Fin 10) (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (v : E → Column) (q₀ : E)
    (he : ∀ k l, AnalyticAt ℂ (fun y => e y (actualCoefficient n l k)) (q₀, 0))
    (hv : AnalyticAt ℂ v q₀) :
    ∃ (a : E × ℂ → Column) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ a (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        a (y.1, 0) = v y.1 ∧
        HasDerivAt (fun z => a (y.1, z))
          (fun k => -(∑ l : Fin 10, e y (actualCoefficient n l k) * a y l)) y.2 := by
  have hA : AnalyticAt ℂ (fun y => coefficientOperator n (e y)) (q₀, 0) := by
    apply Finset.univ.analyticAt_fun_sum
    intro k _
    apply Finset.univ.analyticAt_fun_sum
    intro l _
    exact (he k l).smul analyticAt_const
  obtain ⟨a, r, hr, ha, hdata⟩ :=
    AnalyticLinearInitialData.exists_variable_initialized_solution
      (fun y => coefficientOperator n (e y)) v q₀ hA hv
  refine ⟨a, r, hr, ha, ?_⟩
  intro y hy
  obtain ⟨h0, hD⟩ := hdata y hy
  refine ⟨h0, hD.congr_deriv ?_⟩
  funext k
  change -(coefficientOperator n (e y) (a y) k) = _
  rw [coefficientOperator_apply]

/-- Actual anchor residual for every original cylinder polynomial. W is the
parameter partial of evaluation when this lemma is connected to U_n. -/
def residual (e : ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (W : RecordPolynomial → ℂ → ℂ)
    (a : ℂ → Column) (p : RecordPolynomial) (z : ℂ) : ℂ :=
  W p z - ∑ k : Fin 10, a z k * e z (direction k p)

/-- The original bracket and negative column ODE give the infinite residual
chain Z(p)'=Z(D_n p), not an assumed finite closed system. -/
theorem residual_hasDerivAt (n : Fin 10) (e : ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (W : RecordPolynomial → ℂ → ℂ) (a : ℂ → Column) (p : RecordPolynomial) (z : ℂ)
    (he : ∀ k : Fin 10, HasDerivAt (fun w => e w (direction k p))
      (e z (direction n (direction k p))) z)
    (hW : HasDerivAt (W p) (W (direction n p) z) z)
    (ha : ∀ k : Fin 10, HasDerivAt (fun w => a w k)
      (-(∑ l : Fin 10, e z (actualCoefficient n l k) * a z l)) z) :
    HasDerivAt (residual e W a p) (residual e W a (direction n p) z) z := by
  have hbr (k : Fin 10) : e z (direction n (direction k p)) =
      e z (direction k (direction n p)) +
        ∑ l : Fin 10, e z (actualCoefficient n k l) * e z (direction l p) := by
    have h := congrArg (fun q : RecordPolynomial => e z q) (actualCoefficient_anchor n k p)
    change e z (direction n (direction k p) - direction k (direction n p)) =
      e z (∑ l : Fin 10, actualCoefficient n k l * direction l p) at h
    simp only [map_sub, map_sum, map_mul] at h
    linear_combination h
  have hswap :
      (∑ k : Fin 10, (∑ l : Fin 10, e z (actualCoefficient n l k) * a z l) *
        e z (direction k p)) =
      ∑ k : Fin 10, a z k *
        (∑ l : Fin 10, e z (actualCoefficient n k l) * e z (direction l p)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hc : (∑ k : Fin 10,
      ((-(∑ l : Fin 10, e z (actualCoefficient n l k) * a z l)) * e z (direction k p) +
        a z k * e z (direction n (direction k p)))) =
      ∑ k : Fin 10, a z k * e z (direction k (direction n p)) := by
    simp_rw [hbr]
    simp only [neg_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hswap]
    ring
  have hd := hW.sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (ha k).mul (he k)))
  apply hd.congr_deriv
  rw [hc]
  rfl

/-- The polynomial index set stays infinite; only the ten frame slots are
intersected to derive each residual's actual derivative germ. -/
theorem residual_zero_germ (n : Fin 10) (e : ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (W : RecordPolynomial → ℂ → ℂ) (a : ℂ → Column)
    (hZ : ∀ p, AnalyticAt ℂ (residual e W a p) 0)
    (he : ∀ p, ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w => e w p) (e z (direction n p)) z)
    (hW : ∀ p, ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (W p) (W (direction n p) z) z)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 10, HasDerivAt (fun w => a w k)
      (-(∑ l : Fin 10, e z (actualCoefficient n l k) * a z l)) z)
    (h0 : ∀ p, residual e W a p 0 = 0) (p : RecordPolynomial) :
    residual e W a p =ᶠ[𝓝 0] 0 := by
  apply AnalyticDerivativeChain.zero_germ (direction n) (residual e W a) hZ _ h0 p
  intro q
  have hEq : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 10,
      HasDerivAt (fun w => e w (direction k q)) (e z (direction n (direction k q))) z :=
    Filter.eventually_all.mpr (fun k => he (direction k q))
  filter_upwards [hEq, hW q, ha] with z hz hWz haz
  exact residual_hasDerivAt n e W a q z hz hWz haz

/-- Given one connected actual analytic domain, the original anchor residual
vanishes there for ALL polynomials, without an infinite neighborhood shrink. -/
theorem residual_zero_on_domain (n : Fin 10) (e : ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (W : RecordPolynomial → ℂ → ℂ) (a : ℂ → Column)
    (S : Set ℂ) (hS : IsPreconnected S) (hN : S ∈ 𝓝 (0 : ℂ))
    (hZ : ∀ p, AnalyticOnNhd ℂ (residual e W a p) S)
    (he : ∀ p z, z ∈ S → HasDerivAt (fun w => e w p) (e z (direction n p)) z)
    (hW : ∀ p z, z ∈ S → HasDerivAt (W p) (W (direction n p) z) z)
    (ha : ∀ z ∈ S, ∀ k : Fin 10, HasDerivAt (fun w => a w k)
      (-(∑ l : Fin 10, e z (actualCoefficient n l k) * a z l)) z)
    (h0 : ∀ p, residual e W a p 0 = 0) :
    ∀ p z, z ∈ S → residual e W a p z = 0 := by
  apply AnalyticDerivativeChain.zero_on_preconnected (direction n) (residual e W a) S hS hN hZ _ h0
  intro p z hz
  exact residual_hasDerivAt n e W a p z (fun k => he (direction k p) z hz) (hW p z hz) (ha z hz)

end ProjectiveTwistorEinsteinGerms.OriginalCartanTransport
