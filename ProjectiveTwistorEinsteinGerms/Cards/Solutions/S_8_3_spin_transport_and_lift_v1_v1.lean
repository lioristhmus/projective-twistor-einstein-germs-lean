module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_spin_lift_kernel
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportDeterminant
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Analysis.LinearCartanDefectUniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_8_3_spin_transport_and_lift_v1` (Section 8.3, Block SP Part 1)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Coordinatewise derivative and connection analyticity helpers -/

private def sp_pointBasisCLM (m : Index) : ℂ →L[ℂ] Point :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c k => if k = m then c else 0
      map_add' := fun c₁ c₂ => by
        funext k
        change (if k = m then c₁ + c₂ else 0) =
          (if k = m then c₁ else 0) + (if k = m then c₂ else 0)
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext k
        change (if k = m then r * c else 0) = r * (if k = m then c else 0)
        split_ifs <;> simp }

private theorem sp_hasDerivAt_point {f : ℂ → Point} {f' : Point} {w : ℂ}
    (hf : ∀ m : Index, HasDerivAt (fun z => f z m) (f' m) w) :
    HasDerivAt f f' w := by
  have hsum : HasDerivAt (fun z => ∑ m : Index, sp_pointBasisCLM m (f z m))
      (∑ m : Index, sp_pointBasisCLM m (f' m)) w :=
    HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      (sp_pointBasisCLM m).hasFDerivAt.comp_hasDerivAt w (hf m)
  have hfeq : (fun z => ∑ m : Index, sp_pointBasisCLM m (f z m)) = f := by
    funext z k
    rw [Finset.sum_apply]
    change (∑ m : Index, if k = m then f z m else 0) = f z k
    rw [Finset.sum_eq_single k (fun m _ hmk => by simp [Ne.symm hmk])
      (fun hk => absurd (Finset.mem_univ k) hk)]
    simp
  have hdeq : (∑ m : Index, sp_pointBasisCLM m (f' m)) = f' := by
    funext k
    rw [Finset.sum_apply]
    change (∑ m : Index, if k = m then f' m else 0) = f' k
    rw [Finset.sum_eq_single k (fun m _ hmk => by simp [Ne.symm hmk])
      (fun hk => absurd (Finset.mem_univ k) hk)]
    simp
  rwa [hfeq, hdeq] at hsum

private def sp_spinBasisCLM (i j : SpinIndex) : ℂ →L[ℝ] (SpinIndex → SpinIndex → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c a b => if a = i ∧ b = j then c else 0
      map_add' := fun c₁ c₂ => by
        funext a b
        change (if a = i ∧ b = j then c₁ + c₂ else 0) =
          (if a = i ∧ b = j then c₁ else 0) + (if a = i ∧ b = j then c₂ else 0)
        split_ifs <;> simp
      map_smul' := fun r c => by
        funext a b
        change (if a = i ∧ b = j then r • c else 0) = r • (if a = i ∧ b = j then c else 0)
        split_ifs <;> simp }

private theorem sp_hasDerivWithinAt_spinMatrix {f : ℝ → SpinIndex → SpinIndex → ℂ}
    {f' : SpinIndex → SpinIndex → ℂ} {s : Set ℝ} {t : ℝ}
    (hf : ∀ i j : SpinIndex, HasDerivWithinAt (fun τ => f τ i j) (f' i j) s t) :
    HasDerivWithinAt f f' s t := by
  have hsum : HasDerivWithinAt
      (fun τ => ∑ i : SpinIndex, ∑ j : SpinIndex, sp_spinBasisCLM i j (f τ i j))
      (∑ i : SpinIndex, ∑ j : SpinIndex, sp_spinBasisCLM i j (f' i j)) s t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
        (sp_spinBasisCLM i j).hasFDerivAt.comp_hasDerivWithinAt t (hf i j)
  have hfeq : (fun τ => ∑ i : SpinIndex, ∑ j : SpinIndex, sp_spinBasisCLM i j (f τ i j)) = f := by
    funext τ a b
    rw [Finset.sum_apply, Finset.sum_apply]
    have hinner (i : SpinIndex) :
        (∑ j : SpinIndex, sp_spinBasisCLM i j (f τ i j)) a b =
          ∑ j : SpinIndex, (if a = i ∧ b = j then f τ i j else 0) := by
      rw [Finset.sum_apply, Finset.sum_apply]
      rfl
    simp_rw [hinner]
    rw [Finset.sum_eq_single a
      (fun i _ hia => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia])
      (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b (fun j _ hjb => by simp [Ne.symm hjb])
      (fun hb => absurd (Finset.mem_univ b) hb)]
    simp
  have hdeq : (∑ i : SpinIndex, ∑ j : SpinIndex, sp_spinBasisCLM i j (f' i j)) = f' := by
    funext a b
    rw [Finset.sum_apply, Finset.sum_apply]
    have hinner (i : SpinIndex) :
        (∑ j : SpinIndex, sp_spinBasisCLM i j (f' i j)) a b =
          ∑ j : SpinIndex, (if a = i ∧ b = j then f' i j else 0) := by
      rw [Finset.sum_apply, Finset.sum_apply]
      rfl
    simp_rw [hinner]
    rw [Finset.sum_eq_single a
      (fun i _ hia => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia])
      (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b (fun j _ hjb => by simp [Ne.symm hjb])
      (fun hb => absurd (Finset.mem_univ b) hb)]
    simp
  rwa [hfeq, hdeq] at hsum

private theorem sp_hasDerivWithinAt_prod {f₁ f₂ : ℝ → Point} {d₁ d₂ : Point}
    {s : Set ℝ} {t : ℝ}
    (h1 : HasDerivWithinAt f₁ d₁ s t) (h2 : HasDerivWithinAt f₂ d₂ s t) :
    HasDerivWithinAt (fun x => (f₁ x, f₂ x)) (d₁, d₂) s t := by
  have hsum :=
    ((ContinuousLinearMap.inl ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt t h1).fun_add
      ((ContinuousLinearMap.inr ℝ Point Point).hasFDerivAt.comp_hasDerivWithinAt t h2)
  have hfun : (fun x => (⇑(ContinuousLinearMap.inl ℝ Point Point) ∘ f₁) x +
      (⇑(ContinuousLinearMap.inr ℝ Point Point) ∘ f₂) x) = fun x => (f₁ x, f₂ x) := by
    funext x
    exact Prod.ext (add_zero _) (zero_add _)
  have hder : ContinuousLinearMap.inl ℝ Point Point d₁ +
      ContinuousLinearMap.inr ℝ Point Point d₂ = (d₁, d₂) :=
    Prod.ext (add_zero _) (zero_add _)
  rwa [hfun, hder] at hsum

private theorem sp_analyticAt_connection (h : MetricField) (x₀ : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => h y i j) x₀) (hdet : (h x₀).det ≠ 0)
    (a b m : Index) :
    AnalyticAt ℂ (fun y : Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m) x₀ := by
  have hG (p q : Index) : AnalyticAt ℂ (fun z : ℂ × Point => h z.2 p q) ((0 : ℂ), x₀) :=
    AnalyticAt.comp (g := fun y => h y p q) (f := Prod.snd) (x := ((0 : ℂ), x₀))
      (hg p q) analyticAt_snd
  have h1 : AnalyticAt ℂ (fun z : ℂ × Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z.2 a b m)
      ((0 : ℂ), x₀) :=
    GenericAnalyticGeodesic.analyticAt_connection_joint (fun _ : ℂ => h) hG hdet a b m
  exact AnalyticAt.comp
    (g := fun z : ℂ × Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z.2 a b m)
    (f := fun y : Point => ((0 : ℂ), y)) (x := x₀)
    h1 (analyticAt_const.prod analyticAt_id)

/-! ### Part 1: Orthonormal-frame Levi-Civita spin connection decomposition -/

private theorem sp_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hGram : (E x)ᵀ * g x * E x = metric) : (E x).det ≠ 0 := by
  have he := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul] at he
  intro hz
  rw [hz, mul_zero] at he
  exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero he.symm

private theorem sp_point_basis_expansion (v : Point) :
    (∑ a : Index, v a • (Pi.single a (1 : ℂ) : Point)) = v := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sp_fderiv_eq_sum_coordPartial (f : Point → ℂ) (x v : Point)
    (hf : DifferentiableAt ℂ f x) :
    fderiv ℂ f x v = ∑ a : Index, v a * coordPartial a f x := by
  conv_lhs => rw [← sp_point_basis_expansion v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, ActualSpinTaylor.coordPartial_eq_fderiv f x hf a]

private theorem sp_line_hasDerivAt (f : Point → ℂ) (x v : Point) (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
  have hline : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    rw [one_smul] at h
    exact h
  have hf0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact hf.differentiableAt.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℂ) hline

private theorem sp_eta_skew_and_decomp (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (x v : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hdetg : (g x).det ≠ 0)
    (hE : ∀ i j, AnalyticAt ℂ (fun y => E y i j) x)
    (hGram : ∀ᶠ y in 𝓝 x, (E y)ᵀ * g y * E y = metric) :
    (E x).det ≠ 0 ∧
    SpinConnectionAlgebra.EtaSkew (orthonormalFrameConnection g E x v) ∧
    SpinConnectionAlgebra.TraceFree (spinConnectionPlus g E x v) ∧
    SpinConnectionAlgebra.TraceFree (spinConnectionMinus g E x v) ∧
    orthonormalFrameConnection g E x v =
      SpinConnectionAlgebra.tensorSum (spinConnectionPlus g E x v)
        (spinConnectionMinus g E x v) := by
  have hGram0 : (E x)ᵀ * g x * E x = metric := hGram.self_of_nhds
  have hdetE : (E x).det ≠ 0 := sp_frame_det_ne_zero g E x hGram0
  have hEinv : E x * (E x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (E x) (isUnit_iff_ne_zero.mpr hdetE)
  have hdiffGram (i j : Index) :
      (∑ b : Index, ∑ c : Index,
        fderiv ℂ (fun y => g y b c) x v * E x b i * E x c j) +
      (∑ b : Index, ∑ c : Index,
        g x b c * fderiv ℂ (fun y => E y b i) x v * E x c j) +
      (∑ b : Index, ∑ c : Index,
        g x b c * E x b i * fderiv ℂ (fun y => E y c j) x v) = 0 := by
    have hprod : HasDerivAt
        (fun t : ℂ => ∑ b : Index, ∑ c : Index,
          g (x + t • v) b c * E (x + t • v) b i * E (x + t • v) c j)
        ((∑ b : Index, ∑ c : Index,
          fderiv ℂ (fun y => g y b c) x v * E x b i * E x c j) +
        (∑ b : Index, ∑ c : Index,
          g x b c * fderiv ℂ (fun y => E y b i) x v * E x c j) +
        (∑ b : Index, ∑ c : Index,
          g x b c * E x b i * fderiv ℂ (fun y => E y c j) x v)) 0 := by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
          ((sp_line_hasDerivAt (fun y => g y b c) x v (hg b c)).fun_mul
            (sp_line_hasDerivAt (fun y => E y b i) x v (hE b i))).fun_mul
              (sp_line_hasDerivAt (fun y => E y c j) x v (hE c j))))
      apply h1.congr_deriv
      simp only [zero_smul, add_zero, add_mul, Finset.sum_add_distrib]
    have hlineT : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (fun t : ℂ => x + t • v) 0 := by fun_prop
      simpa only [zero_smul, add_zero] using hc.tendsto
    have hev : (fun t : ℂ => ∑ b : Index, ∑ c : Index,
        g (x + t • v) b c * E (x + t • v) b i * E (x + t • v) c j) =ᶠ[𝓝 0]
        (fun _ => metric i j) := by
      filter_upwards [hlineT.eventually hGram] with t ht
      have hte := congrArg (fun M : Matrix Index Index ℂ => M i j) ht
      rw [← hte]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    exact (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (metric i j))
  have hmc (b c : Index) :
      fderiv ℂ (fun y => g y b c) x v =
        (∑ a : Index, ∑ m : Index,
          v a * connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
            x a b m * g x m c) +
        (∑ a : Index, ∑ m : Index,
          v a * g x b m *
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              x a c m) := by
    rw [sp_fderiv_eq_sum_coordPartial (fun y => g y b c) x v (hg b c).differentiableAt]
    simp_rw [ActualMetricCompatibility.actual_metric_compatible g x hdetg hsym]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  have hcovSkew (i j : Index) :
      (∑ b : Index, ∑ c : Index,
        g x b c * frameCovariantDeriv g E x v b i * E x c j) +
      (∑ b : Index, ∑ c : Index,
        g x b c * E x b i * frameCovariantDeriv g E x v c j) = 0 := by
    have hD := hdiffGram i j
    simp_rw [hmc] at hD
    have hsplit1 :
        (∑ b : Index, ∑ c : Index,
          ((∑ a : Index, ∑ m : Index,
            v a * connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              x a b m * g x m c) +
          (∑ a : Index, ∑ m : Index,
            v a * g x b m *
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                x a c m)) * E x b i * E x c j) =
        (∑ m : Index, ∑ c : Index, g x m c *
          (∑ a : Index, ∑ b : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              x a b m * v a * E x b i) * E x c j) +
        (∑ b : Index, ∑ m : Index, g x b m * E x b i *
          (∑ a : Index, ∑ c : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              x a c m * v a * E x c j)) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · conv_lhs =>
          arg 2; ext b; arg 2; ext c
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext m
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext m; arg 2; ext c
          rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        ring
      · apply Finset.sum_congr rfl; intro b _
        conv_lhs =>
          arg 2; ext c
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext m
          rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        ring
    rw [hsplit1] at hD
    unfold frameCovariantDeriv
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    linear_combination hD
  have hEta : SpinConnectionAlgebra.EtaSkew (orthonormalFrameConnection g E x v) := by
    intro i j
    have hcov_eq : E x * orthonormalFrameConnection g E x v = frameCovariantDeriv g E x v := by
      unfold orthonormalFrameConnection
      rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
    have hterm1 :
        (∑ k : Index, metric k j * orthonormalFrameConnection g E x v k i) =
          ∑ b : Index, ∑ c : Index, g x b c * frameCovariantDeriv g E x v b i * E x c j := by
      calc
        (∑ k : Index, metric k j * orthonormalFrameConnection g E x v k i)
            = ∑ k : Index, ((E x)ᵀ * g x * E x) k j * orthonormalFrameConnection g E x v k i := by
              rw [hGram0]
        _ = ∑ k : Index, (∑ c : Index, (∑ b : Index, E x b k * g x b c) * E x c j) *
              orthonormalFrameConnection g E x v k i := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ b : Index, ∑ c : Index, g x b c *
              (∑ k : Index, E x b k * orthonormalFrameConnection g E x v k i) * E x c j := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext c
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              apply Finset.sum_congr rfl; intro k _
              ring
        _ = ∑ b : Index, ∑ c : Index, g x b c * frameCovariantDeriv g E x v b i * E x c j := by
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              have hc := congrArg (fun M : Matrix Index Index ℂ => M b i) hcov_eq
              simp only [Matrix.mul_apply] at hc
              rw [hc]
    have hterm2 :
        (∑ k : Index, metric i k * orthonormalFrameConnection g E x v k j) =
          ∑ b : Index, ∑ c : Index, g x b c * E x b i * frameCovariantDeriv g E x v c j := by
      calc
        (∑ k : Index, metric i k * orthonormalFrameConnection g E x v k j)
            = ∑ k : Index, ((E x)ᵀ * g x * E x) i k * orthonormalFrameConnection g E x v k j := by
              rw [hGram0]
        _ = ∑ k : Index, (∑ c : Index, (∑ b : Index, E x b i * g x b c) * E x c k) *
              orthonormalFrameConnection g E x v k j := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ b : Index, ∑ c : Index, g x b c * E x b i *
              (∑ k : Index, E x c k * orthonormalFrameConnection g E x v k j) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext c
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              apply Finset.sum_congr rfl; intro k _
              ring
        _ = ∑ b : Index, ∑ c : Index, g x b c * E x b i * frameCovariantDeriv g E x v c j := by
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              have hc := congrArg (fun M : Matrix Index Index ℂ => M c j) hcov_eq
              simp only [Matrix.mul_apply] at hc
              rw [hc]
    rw [hterm1, hterm2]
    exact hcovSkew i j
  exact ⟨hdetE, hEta, SpinConnectionAlgebra.trace_alpha _ hEta,
    SpinConnectionAlgebra.trace_beta _ hEta, SpinConnectionAlgebra.decomposition _ hEta⟩

/-! ### Part 2: Continuous spin-lift uniqueness on `[0, 1]` -/

private theorem sp_sl2_inv_entries (A : FullSpinGroup.Factor) :
    (A⁻¹ : FullSpinGroup.Factor).val 0 0 = A.val 1 1 ∧
    (A⁻¹ : FullSpinGroup.Factor).val 0 1 = -A.val 0 1 ∧
    (A⁻¹ : FullSpinGroup.Factor).val 1 0 = -A.val 1 0 ∧
    (A⁻¹ : FullSpinGroup.Factor).val 1 1 = A.val 0 0 := by
  let B : Matrix SpinIndex SpinIndex ℂ :=
    Matrix.of ![![A.val 1 1, -A.val 0 1], ![-A.val 1 0, A.val 0 0]]
  have hBA : B * A.val = 1 := by
    have hd := FullSpinGroup.determinant_one A
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · rw [Matrix.one_apply_eq]
      change A.val 1 1 * A.val 0 0 + (-A.val 0 1) * A.val 1 0 = 1
      linear_combination hd
    · rw [Matrix.one_apply_ne (by decide)]
      change A.val 1 1 * A.val 0 1 + (-A.val 0 1) * A.val 1 1 = 0
      ring
    · rw [Matrix.one_apply_ne (by decide)]
      change (-A.val 1 0) * A.val 0 0 + A.val 0 0 * A.val 1 0 = 0
      ring
    · rw [Matrix.one_apply_eq]
      change (-A.val 1 0) * A.val 0 1 + A.val 0 0 * A.val 1 1 = 1
      linear_combination hd
  have hAinv : A.val * (A⁻¹ : FullSpinGroup.Factor).val = 1 := by
    have h := congrArg Subtype.val (mul_inv_cancel A)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
  have hEq : (A⁻¹ : FullSpinGroup.Factor).val = B := by
    calc
      (A⁻¹ : FullSpinGroup.Factor).val = 1 * (A⁻¹ : FullSpinGroup.Factor).val :=
        (Matrix.one_mul _).symm
      _ = (B * A.val) * (A⁻¹ : FullSpinGroup.Factor).val := by rw [hBA]
      _ = B * (A.val * (A⁻¹ : FullSpinGroup.Factor).val) := Matrix.mul_assoc _ _ _
      _ = B * 1 := by rw [hAinv]
      _ = B := Matrix.mul_one _
  exact ⟨by rw [hEq]; rfl, by rw [hEq]; rfl, by rw [hEq]; rfl, by rw [hEq]; rfl⟩

private theorem sp_spin_lift_unique (S₁ S₂ : ℝ → FullSpinGroup.Spin)
    (h1 : ∀ i j, ContinuousOn (fun t => (S₁ t).1.val i j) (Set.Icc (0 : ℝ) 1))
    (h2 : ∀ i j, ContinuousOn (fun t => (S₂ t).1.val i j) (Set.Icc (0 : ℝ) 1))
    (h0 : S₁ 0 = S₂ 0)
    (hvec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      FullSpinGroup.vectorMatrix (S₁ t) = FullSpinGroup.vectorMatrix (S₂ t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, S₁ t = S₂ t := by
  let g : ℝ → FullSpinGroup.Spin := fun t => (S₁ t)⁻¹ * S₂ t
  have hg_ker : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 ∨ g t = FullSpinGroup.central := by
    intro t ht
    apply (FullSpinGroup.vectorMatrix_kernel (g t)).mp
    have hm : FullSpinGroup.vectorMatrix (g t) =
        FullSpinGroup.vectorMatrix (S₁ t)⁻¹ * FullSpinGroup.vectorMatrix (S₂ t) :=
      FullSpinGroup.vectorMatrix_mul (S₁ t)⁻¹ (S₂ t)
    rw [hm, ← hvec t ht, ← FullSpinGroup.vectorMatrix_mul, inv_mul_cancel,
      FullSpinGroup.vectorMatrix_one]
  let f : ℝ → ℂ := fun t => (g t).1.val 0 0
  have hf_eq : f = fun t =>
      (S₁ t).1.val 1 1 * (S₂ t).1.val 0 0 + (-(S₁ t).1.val 0 1) * (S₂ t).1.val 1 0 := by
    funext t
    have hinv := sp_sl2_inv_entries (S₁ t).1
    change ((S₁ t).1⁻¹.val * (S₂ t).1.val) 0 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hinv.1, hinv.2.1]
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    rw [hf_eq]
    exact ((h1 1 1).mul (h2 0 0)).add ((h1 0 1).neg.mul (h2 1 0))
  have hpre : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image f hf_cont
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let V : Set ℂ := {z : ℂ | z.re < 0}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hVo : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hsub : f '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hg_ker t ht with h1t | hct
    · left
      change 0 < ((g t).1.val 0 0).re
      rw [h1t]
      norm_num
    · right
      change ((g t).1.val 0 0).re < 0
      rw [hct]
      norm_num [FullSpinGroup.central, FullSpinGroup.minusIdentity]
  have hnonempty : ((f '' Set.Icc (0 : ℝ) 1) ∩ U).Nonempty := by
    refine ⟨f 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
    change 0 < ((g 0).1.val 0 0).re
    have hg0 : g 0 = 1 := by simp [g, h0]
    rw [hg0]
    norm_num
  have hleft : f '' Set.Icc (0 : ℝ) 1 ⊆ U := by
    intro y hy
    rcases hsub hy with hyU | hyV
    · exact hyU
    · exfalso
      obtain ⟨z, _, hzU, hzV⟩ := hpre U V hUo hVo hsub hnonempty ⟨y, hy, hyV⟩
      exact lt_irrefl (0 : ℝ) (lt_trans hzU hzV)
  intro t ht
  rcases hg_ker t ht with h1t | hct
  · exact inv_mul_eq_one.mp h1t
  · exfalso
    have hpos : 0 < (f t).re := hleft ⟨t, ht, rfl⟩
    have hval : (f t).re = -1 := by
      change ((g t).1.val 0 0).re = -1
      rw [hct]
      norm_num [FullSpinGroup.central, FullSpinGroup.minusIdentity]
    linarith

/-! ### Part 3: Vector parallel transport and linear ODE uniqueness on `[0, 1]` -/

private theorem sp_derivWithin_productMatrix (U V A B : ℝ → SpinConnectionAlgebra.SpinMatrix)
    (t : ℝ) (s : Set ℝ)
    (hU : ∀ a b, HasDerivWithinAt (fun τ => U τ a b) (-((A t * U t) a b)) s t)
    (hV : ∀ a b, HasDerivWithinAt (fun τ => V τ a b) (-((B t * V t) a b)) s t)
    (i j : Index) :
    HasDerivWithinAt (fun τ => SpinTransportProduct.productMatrix (U τ) (V τ) i j)
      (-((SpinConnectionAlgebra.tensorSum (A t) (B t) *
        SpinTransportProduct.productMatrix (U t) (V t)) i j)) s t := by
  have hd := (hU i.1 j.1).fun_mul (hV i.2 j.2)
  apply hd.congr_deriv
  rw [SpinTransportProduct.tensorSum_mul_productMatrix]
  ring

private theorem sp_linear_spinMatrix_ode_unique
    (A U₁ U₂ : ℝ → SpinConnectionAlgebra.SpinMatrix)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Set.Icc (0 : ℝ) 1))
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => U₁ s i j) (-((A t * U₁ t) i j)) (Set.Icc (0 : ℝ) 1) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => U₂ s i j) (-((A t * U₂ t) i j)) (Set.Icc (0 : ℝ) 1) t)
    (h0 : U₁ 0 = U₂ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, U₁ t = U₂ t := by
  let D : ℝ → SpinIndex → SpinIndex → ℂ := fun t i j => U₁ t i j - U₂ t i j
  let D' : ℝ → SpinIndex → SpinIndex → ℂ := fun t i j => -((A t * (U₁ t - U₂ t)) i j)
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt D (D' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    refine sp_hasDerivWithinAt_spinMatrix fun i j => ?_
    apply ((h1 t ht i j).fun_sub (h2 t ht i j)).congr_deriv
    simp only [D', Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hD_deriv t ht).continuousWithinAt
  have hA_cont : ContinuousOn (fun t => (fun i j => A t i j : SpinIndex → SpinIndex → ℂ))
      (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j; exact hA i j
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hD0 : D 0 = 0 := by
    funext i j
    simp [D, h0]
  have hD_ici : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt D (D' t) (Set.Ici t) t :=
    fun t ht => (hD_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D' t‖ ≤ (2 * max C 0) * ‖D t‖ := by
    intro t ht
    have hCt : ‖(fun i j => A t i j : SpinIndex → SpinIndex → ℂ)‖ ≤ max C 0 :=
      (hC t ⟨ht.1, ht.2.le⟩).trans (le_max_left C 0)
    have hRHS0 : 0 ≤ (2 * max C 0) * ‖D t‖ := mul_nonneg (by linarith) (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hRHS0).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hRHS0).mpr fun j => ?_
    change ‖-((A t * (U₁ t - U₂ t)) i j)‖ ≤ (2 * max C 0) * ‖D t‖
    rw [norm_neg]
    calc
      ‖∑ k : SpinIndex, A t i k * (U₁ t k j - U₂ t k j)‖
          ≤ ∑ k : SpinIndex, ‖A t i k * (U₁ t k j - U₂ t k j)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : SpinIndex, (max C 0) * ‖D t‖ := Finset.sum_le_sum fun k _ => by
            rw [norm_mul]
            exact mul_le_mul
              ((norm_le_pi_norm (A t i) k).trans
                (norm_le_pi_norm (fun a b => A t a b : SpinIndex → SpinIndex → ℂ) i) |>.trans hCt)
              ((norm_le_pi_norm (D t k) j).trans (norm_le_pi_norm (D t) k))
              (norm_nonneg _) hC0
      _ = (2 * max C 0) * ‖D t‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hD_cont hD_ici hD0 hbound
  intro t ht
  ext i j
  have hij := congrFun (congrFun (hzero t ht) i) j
  exact sub_eq_zero.mp hij

private theorem sp_det_eq_one_on_Icc (U A : ℝ → SpinConnectionAlgebra.SpinMatrix)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, SpinConnectionAlgebra.TraceFree (A t))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => U s i j) (-((A t * U t) i j)) (Set.Icc (0 : ℝ) 1) t)
    (h0 : U 0 = 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).det = 1 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (U s).det) 0 (Set.Icc (0 : ℝ) 1) t := by
    have h1 := ((hU t ht 0 0).fun_mul (hU t ht 1 1)).fun_sub
      ((hU t ht 0 1).fun_mul (hU t ht 1 0))
    have htr : A t 0 0 + A t 1 1 = 0 := by
      have ht' := hA t ht
      unfold SpinConnectionAlgebra.TraceFree at ht'
      rwa [Fin.sum_univ_two] at ht'
    have he :
        (-((A t * U t) 0 0) * U t 1 1 + U t 0 0 * -((A t * U t) 1 1)) -
          (-((A t * U t) 0 1) * U t 1 0 + U t 0 1 * -((A t * U t) 1 0)) = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(U t 0 0 * U t 1 1 - U t 0 1 * U t 1 0) * htr
    have h2 := h1.congr_deriv he
    have hfun : (fun s => (U s).det) = fun s => U s 0 0 * U s 1 1 - U s 0 1 * U s 1 0 :=
      funext fun s => Matrix.det_fin_two (U s)
    rw [hfun]
    exact h2
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => (U s).det) (C := 0) hd (fun _ _ => (norm_zero (E := ℂ)).le)
  intro t ht
  have hle := hmv t ht
  rw [zero_mul] at hle
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [heq, h0, Matrix.det_one]

private theorem sp_analyticAt_spinConnections (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (x₀ v₀ : Point) (hx₀ : x₀ ∈ Metric.ball (0 : Point) ρ) :
    (∀ i j, AnalyticAt ℂ (fun p : Point × Point =>
      spinConnectionPlus h E p.1 p.2 i j) (x₀, v₀)) ∧
    (∀ i j, AnalyticAt ℂ (fun p : Point × Point =>
      spinConnectionMinus h E p.1 p.2 i j) (x₀, v₀)) := by
  have hball := hh.2.2 x₀ hx₀
  have hEball := hE.2 x₀ hx₀
  have hdetE : (E x₀).det ≠ 0 := sp_frame_det_ne_zero h E x₀ hEball.2.1
  have hEinv (i j : Index) :
      AnalyticAt ℂ (fun p : Point × Point => (E p.1)⁻¹ i j) (x₀, v₀) :=
    AnalyticAt.comp (g := fun y : Point => (E y)⁻¹ i j) (f := Prod.fst) (x := (x₀, v₀))
      (AnalyticMatrixInverse.analyticAt_inverse_component E hEball.1 hdetE i j)
      analyticAt_fst
  have hconn (a b m : Index) :
      AnalyticAt ℂ (fun p : Point × Point =>
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          p.1 a b m) (x₀, v₀) :=
    AnalyticAt.comp
      (g := fun y : Point =>
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m)
      (f := Prod.fst) (x := (x₀, v₀))
      (sp_analyticAt_connection h x₀ hball.1 hball.2.1 a b m) analyticAt_fst
  have hv_coord (a : Index) : AnalyticAt ℂ (fun p : Point × Point => p.2 a) (x₀, v₀) :=
    AnalyticAt.comp (f := Prod.snd) (x := (x₀, v₀))
      ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt v₀) analyticAt_snd
  have hcov (m k : Index) :
      AnalyticAt ℂ (fun p : Point × Point => frameCovariantDeriv h E p.1 p.2 m k) (x₀, v₀) := by
    unfold frameCovariantDeriv
    have hfd : AnalyticAt ℂ (fun p : Point × Point =>
        fderiv ℂ (fun y => E y m k) p.1 p.2) (x₀, v₀) := by
      have hf1 : AnalyticAt ℂ (fun y : Point => fderiv ℂ (fun z => E z m k) y) x₀ :=
        (hEball.1 m k).fderiv
      have hf1' : AnalyticAt ℂ (fun p : Point × Point => fderiv ℂ (fun z => E z m k) p.1)
          (x₀, v₀) :=
        AnalyticAt.comp (f := Prod.fst) (x := (x₀, v₀)) hf1 analyticAt_fst
      exact ((ContinuousLinearMap.id ℂ (Point →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
        hf1' analyticAt_snd
    apply hfd.fun_add
    apply Finset.analyticAt_fun_sum; intro a _
    apply Finset.analyticAt_fun_sum; intro b _
    exact ((hconn a b m).fun_mul (hv_coord a)).fun_mul
      (AnalyticAt.comp (g := fun y : Point => E y b k) (f := Prod.fst) (x := (x₀, v₀))
        (hEball.1 b k) analyticAt_fst)
  have hfc (i j : Index) :
      AnalyticAt ℂ (fun p : Point × Point =>
        orthonormalFrameConnection h E p.1 p.2 i j) (x₀, v₀) := by
    change AnalyticAt ℂ (fun p : Point × Point =>
      ∑ m : Index, (E p.1)⁻¹ i m * frameCovariantDeriv h E p.1 p.2 m j) (x₀, v₀)
    apply Finset.analyticAt_fun_sum; intro m _
    exact (hEinv i m).fun_mul (hcov m j)
  constructor
  · intro i j
    change AnalyticAt ℂ (fun p : Point × Point =>
      (1 / 2 : ℂ) * ∑ c : SpinIndex,
        orthonormalFrameConnection h E p.1 p.2 (i, c) (j, c)) (x₀, v₀)
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum _ fun c _ => hfc (i, c) (j, c))
  · intro i j
    change AnalyticAt ℂ (fun p : Point × Point =>
      (1 / 2 : ℂ) * ∑ c : SpinIndex,
        orthonormalFrameConnection h E p.1 p.2 (c, i) (c, j)) (x₀, v₀)
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum _ fun c _ => hfc (c, i) (c, j))

private theorem sp_transport_vector_and_unique (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (c v : ℝ → Point)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hc_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : Point) ρ)
    (hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1)) :
    (∀ S : ℝ → FullSpinGroup.Spin, IsSpinTransportAlong h E c v S →
      E (c 0) * FullSpinGroup.vectorMatrix (S 0) = E (c 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
        HasDerivWithinAt
          (fun s => (E (c s) * FullSpinGroup.vectorMatrix (S s)) m k)
          (-(∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (c t) p q m * v t p *
              (E (c t) * FullSpinGroup.vectorMatrix (S t)) q k))
          (Set.Icc (0 : ℝ) 1) t) ∧
    (∀ S₁ S₂ : ℝ → FullSpinGroup.Spin,
      IsSpinTransportAlong h E c v S₁ → IsSpinTransportAlong h E c v S₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, S₁ t = S₂ t) := by
  constructor
  · intro S hS
    rcases hS with ⟨hS0, hcd, hS1, hS2⟩
    refine ⟨by rw [hS0, FullSpinGroup.vectorMatrix_one, Matrix.mul_one], ?_⟩
    intro t ht m k
    have hct := hc_mem t ht
    have hball := hh.2.2 (c t) hct
    have hEball := hE.2 (c t) hct
    have hsym : ∀ᶠ y in 𝓝 (c t), ∀ i j, h y i j = h y j i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hct] with y hy
      exact (hh.2.2 y hy).2.2.1
    have hGram : ∀ᶠ y in 𝓝 (c t), (E y)ᵀ * h y * E y = metric := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hct] with y hy
      exact (hE.2 y hy).2.1
    obtain ⟨hdetE, _, _, _, hdecomp⟩ :=
      sp_eta_skew_and_decomp h E (c t) (v t) hball.1 hsym hball.2.1 hEball.1 hGram
    have hE_deriv (i j : Index) :
        HasDerivWithinAt (fun s => E (c s) i j)
          (fderiv ℂ (fun y => E y i j) (c t) (v t)) (Set.Icc (0 : ℝ) 1) t :=
      ((hEball.1 i j).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt
        t (hcd t ht)
    have hP_deriv (i j : Index) :
        HasDerivWithinAt (fun s => FullSpinGroup.vectorMatrix (S s) i j)
          (-((orthonormalFrameConnection h E (c t) (v t) *
            FullSpinGroup.vectorMatrix (S t)) i j)) (Set.Icc (0 : ℝ) 1) t := by
      have hp := sp_derivWithin_productMatrix
        (fun s => (S s).1.val) (fun s => (S s).2.val)
        (fun s => spinConnectionPlus h E (c s) (v s))
        (fun s => spinConnectionMinus h E (c s) (v s))
        t (Set.Icc (0 : ℝ) 1) (hS1 t ht) (hS2 t ht) i j
      rw [← hdecomp] at hp
      exact hp
    have hsum : HasDerivWithinAt
        (fun s => ∑ r : Index, E (c s) m r * FullSpinGroup.vectorMatrix (S s) r k)
        (∑ r : Index,
          (fderiv ℂ (fun y => E y m r) (c t) (v t) * FullSpinGroup.vectorMatrix (S t) r k +
            E (c t) m r *
              (-((orthonormalFrameConnection h E (c t) (v t) *
                FullSpinGroup.vectorMatrix (S t)) r k))))
        (Set.Icc (0 : ℝ) 1) t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ)
        (fun r _ => (hE_deriv m r).fun_mul (hP_deriv r k))
    apply hsum.congr_deriv
    have hEinv : E (c t) * (E (c t))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (E (c t)) (isUnit_iff_ne_zero.mpr hdetE)
    have hEω : E (c t) * orthonormalFrameConnection h E (c t) (v t) =
        frameCovariantDeriv h E (c t) (v t) := by
      unfold orthonormalFrameConnection
      rw [← Matrix.mul_assoc, hEinv, Matrix.one_mul]
    have hmid :
        (∑ r : Index, E (c t) m r *
          (orthonormalFrameConnection h E (c t) (v t) *
            FullSpinGroup.vectorMatrix (S t)) r k) =
        ∑ r : Index, frameCovariantDeriv h E (c t) (v t) m r *
          FullSpinGroup.vectorMatrix (S t) r k := by
      calc
        (∑ r : Index, E (c t) m r *
            (orthonormalFrameConnection h E (c t) (v t) *
              FullSpinGroup.vectorMatrix (S t)) r k)
            = (E (c t) * (orthonormalFrameConnection h E (c t) (v t) *
                FullSpinGroup.vectorMatrix (S t))) m k := by
              simp only [Matrix.mul_apply]
        _ = ((E (c t) * orthonormalFrameConnection h E (c t) (v t)) *
              FullSpinGroup.vectorMatrix (S t)) m k := by
              rw [Matrix.mul_assoc]
        _ = (frameCovariantDeriv h E (c t) (v t) * FullSpinGroup.vectorMatrix (S t)) m k := by
              rw [hEω]
        _ = _ := by simp only [Matrix.mul_apply]
    have hmul_neg :
        (∑ r : Index,
          (fderiv ℂ (fun y => E y m r) (c t) (v t) * FullSpinGroup.vectorMatrix (S t) r k +
            E (c t) m r *
              (-((orthonormalFrameConnection h E (c t) (v t) *
                FullSpinGroup.vectorMatrix (S t)) r k)))) =
        (∑ r : Index,
          fderiv ℂ (fun y => E y m r) (c t) (v t) * FullSpinGroup.vectorMatrix (S t) r k) -
        ∑ r : Index, frameCovariantDeriv h E (c t) (v t) m r *
          FullSpinGroup.vectorMatrix (S t) r k := by
      rw [Finset.sum_add_distrib]
      simp only [mul_neg, Finset.sum_neg_distrib, hmid, sub_eq_add_neg]
    rw [hmul_neg]
    unfold frameCovariantDeriv
    simp only [add_mul, Finset.sum_add_distrib, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    have hrearr :
        (∑ r : Index, ∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (c t) p q m * v t p * E (c t) q r * FullSpinGroup.vectorMatrix (S t) r k) =
        ∑ p : Index, ∑ q : Index, ∑ r : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (c t) p q m * v t p * (E (c t) q r * FullSpinGroup.vectorMatrix (S t) r k) := by
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext p
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [hrearr]
    ring
  · intro S₁ S₂ hS₁ hS₂
    have hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hS₁.2.1 t ht).continuousWithinAt
    have hAp : ∀ i j, ContinuousOn (fun t => spinConnectionPlus h E (c t) (v t) i j)
        (Set.Icc (0 : ℝ) 1) := by
      intro i j t ht
      have han := (sp_analyticAt_spinConnections Λ h ρ E hh hE (c t) (v t) (hc_mem t ht)).1 i j
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun p : Point × Point => spinConnectionPlus h E p.1 p.2 i j)
        (f := fun x => (c x, v x))
        han.continuousAt ((hc_cont t ht).prodMk (hv_cont t ht))
    have hAm : ∀ i j, ContinuousOn (fun t => spinConnectionMinus h E (c t) (v t) i j)
        (Set.Icc (0 : ℝ) 1) := by
      intro i j t ht
      have han := (sp_analyticAt_spinConnections Λ h ρ E hh hE (c t) (v t) (hc_mem t ht)).2 i j
      exact ContinuousAt.comp_continuousWithinAt
        (g := fun p : Point × Point => spinConnectionMinus h E p.1 p.2 i j)
        (f := fun x => (c x, v x))
        han.continuousAt ((hc_cont t ht).prodMk (hv_cont t ht))
    have hU1 := sp_linear_spinMatrix_ode_unique
      (fun t => spinConnectionPlus h E (c t) (v t))
      (fun t => (S₁ t).1.val) (fun t => (S₂ t).1.val)
      hAp hS₁.2.2.1 hS₂.2.2.1 (by rw [hS₁.1, hS₂.1])
    have hU2 := sp_linear_spinMatrix_ode_unique
      (fun t => spinConnectionMinus h E (c t) (v t))
      (fun t => (S₁ t).2.val) (fun t => (S₂ t).2.val)
      hAm hS₁.2.2.2 hS₂.2.2.2 (by rw [hS₁.1, hS₂.1])
    intro t ht
    apply Prod.ext
    · exact Subtype.ext (hU1 t ht)
    · exact Subtype.ext (hU2 t ht)

/-! ### Part 4: Geodesic segment uniqueness on `[0, 1]` -/

private theorem sp_geodesic_segment_unique (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (x₀ v₀ : Point) (γ₁ vel₁ γ₂ vel₂ : ℝ → Point)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ)
    (h1 : IsGeodesicSegment h ρ x₀ v₀ γ₁ vel₁)
    (h2 : IsGeodesicSegment h ρ x₀ v₀ γ₂ vel₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t ∧ vel₁ t = vel₂ t := by
  have hγ1c : ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (h1.2.2 t ht).2.1.continuousWithinAt
  have hγ2c : ContinuousOn γ₂ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (h2.2.2 t ht).2.1.continuousWithinAt
  have hv1c : ContinuousOn vel₁ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (h1.2.2 t ht).2.2.continuousWithinAt
  have hv2c : ContinuousOn vel₂ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (h2.2.2 t ht).2.2.continuousWithinAt
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t₁, ht₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne hγ1c.norm
  obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne hγ2c.norm
  have hn1 : ‖γ₁ t₁‖ < ρ := mem_ball_zero_iff.mp (h1.2.2 t₁ ht₁).1
  have hn2 : ‖γ₂ t₂‖ < ρ := mem_ball_zero_iff.mp (h2.2.2 t₂ ht₂).1
  let r0 : ℝ := max ‖γ₁ t₁‖ ‖γ₂ t₂‖
  have hr0_lt : r0 < ρ := max_lt hn1 hn2
  have hr0_nonneg : 0 ≤ r0 := (norm_nonneg _).trans (le_max_left _ _)
  let r1 : ℝ := (r0 + ρ) / 2
  let r2 : ℝ := (r1 + ρ) / 2
  have hr1_def : r1 = (r0 + ρ) / 2 := rfl
  have hr2_def : r2 = (r1 + ρ) / 2 := rfl
  have hr1_pos : 0 < r1 := by linarith
  have hr0_le_r1 : r0 ≤ r1 := by linarith
  have hr1_lt_r2 : r1 < r2 := by linarith
  have hr2_lt_ρ : r2 < ρ := by linarith
  obtain ⟨Mv1, hMv1⟩ := isCompact_Icc.exists_bound_of_continuousOn hv1c
  obtain ⟨Mv2, hMv2⟩ := isCompact_Icc.exists_bound_of_continuousOn hv2c
  let Mv : ℝ := max (max Mv1 Mv2) 0
  have hMv_nonneg : 0 ≤ Mv := le_max_right _ _
  let lam : ℝ := r1 / (Mv + 1)
  have hlam_def : lam = r1 / (Mv + 1) := rfl
  have hlam_pos : 0 < lam := div_pos hr1_pos (by linarith)
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam_pos)
  let F : ℂ × (Point × Point) → Point × Point := fun p =>
    ((lam⁻¹ : ℂ) • p.2.2,
      (lam : ℂ) • (fun m => -(∑ a : Index, ∑ b : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          p.2.1 a b m * ((lam⁻¹ : ℂ) • p.2.2) a * ((lam⁻¹ : ℂ) • p.2.2) b)))
  have hF_an : AnalyticOnNhd ℂ F ((Set.univ : Set ℂ) ×ˢ Metric.ball (0 : Point × Point) r2) := by
    intro p hp
    have hxρ : p.2.1 ∈ Metric.ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr ((norm_fst_le p.2).trans_lt ((mem_ball_zero_iff.mp hp.2).trans hr2_lt_ρ))
    have hball := hh.2.2 p.2.1 hxρ
    have hq21 : AnalyticAt ℂ (fun q : ℂ × (Point × Point) => q.2.1) p :=
      AnalyticAt.comp (g := Prod.fst) (f := Prod.snd) (x := p) analyticAt_fst analyticAt_snd
    have hq22 : AnalyticAt ℂ (fun q : ℂ × (Point × Point) => q.2.2) p :=
      AnalyticAt.comp (g := Prod.snd) (f := Prod.snd) (x := p) analyticAt_snd analyticAt_snd
    have hconn (a b m : Index) :
        AnalyticAt ℂ (fun q : ℂ × (Point × Point) =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            q.2.1 a b m) p :=
      AnalyticAt.comp
        (g := fun y : Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m)
        (f := fun q : ℂ × (Point × Point) => q.2.1) (x := p)
        (sp_analyticAt_connection h p.2.1 hball.1 hball.2.1 a b m) hq21
    have hq22c (a : Index) : AnalyticAt ℂ (fun q : ℂ × (Point × Point) => q.2.2 a) p :=
      AnalyticAt.comp (f := fun q : ℂ × (Point × Point) => q.2.2) (x := p)
        ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt p.2.2) hq22
    have hwc (a : Index) : AnalyticAt ℂ (fun q : ℂ × (Point × Point) =>
        ((lam⁻¹ : ℂ) • q.2.2) a) p := by
      change AnalyticAt ℂ (fun q : ℂ × (Point × Point) => (lam⁻¹ : ℂ) * q.2.2 a) p
      exact analyticAt_const.fun_mul (hq22c a)
    have hw : AnalyticAt ℂ (fun q : ℂ × (Point × Point) => (lam⁻¹ : ℂ) • q.2.2) p :=
      AnalyticAt.pi fun a => hwc a
    refine hw.prod (AnalyticAt.pi fun m => ?_)
    change AnalyticAt ℂ (fun q : ℂ × (Point × Point) =>
      (lam : ℂ) * -(∑ a : Index, ∑ b : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          q.2.1 a b m * ((lam⁻¹ : ℂ) • q.2.2) a * ((lam⁻¹ : ℂ) • q.2.2) b)) p
    apply analyticAt_const.fun_mul
    apply AnalyticAt.neg
    apply Finset.analyticAt_fun_sum; intro a _
    apply Finset.analyticAt_fun_sum; intro b _
    exact ((hconn a b m).fun_mul (hwc a)).fun_mul (hwc b)
  have hF_cont_cl : ContinuousOn (fun s : Point × Point => F (0, s))
      (Metric.closedBall (0 : Point × Point) r2) := by
    intro s hs
    have hxρ : s.1 ∈ Metric.ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr (((norm_fst_le s).trans (mem_closedBall_zero_iff.mp hs)).trans_lt
        hr2_lt_ρ)
    have hball := hh.2.2 s.1 hxρ
    have hconn (a b m : Index) :
        AnalyticAt ℂ (fun q : Point × Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            q.1 a b m) s :=
      AnalyticAt.comp
        (g := fun y : Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m)
        (f := Prod.fst) (x := s)
        (sp_analyticAt_connection h s.1 hball.1 hball.2.1 a b m) analyticAt_fst
    have hs2c (a : Index) : AnalyticAt ℂ (fun q : Point × Point => q.2 a) s :=
      AnalyticAt.comp (f := Prod.snd) (x := s)
        ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt s.2) analyticAt_snd
    have hwc (a : Index) : AnalyticAt ℂ (fun q : Point × Point => ((lam⁻¹ : ℂ) • q.2) a) s := by
      change AnalyticAt ℂ (fun q : Point × Point => (lam⁻¹ : ℂ) * q.2 a) s
      exact analyticAt_const.fun_mul (hs2c a)
    have hw : AnalyticAt ℂ (fun q : Point × Point => (lam⁻¹ : ℂ) • q.2) s :=
      AnalyticAt.pi fun a => hwc a
    have han : AnalyticAt ℂ (fun q : Point × Point => F (0, q)) s := by
      refine hw.prod (AnalyticAt.pi fun m => ?_)
      change AnalyticAt ℂ (fun q : Point × Point =>
        (lam : ℂ) * -(∑ a : Index, ∑ b : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            q.1 a b m * ((lam⁻¹ : ℂ) • q.2) a * ((lam⁻¹ : ℂ) • q.2) b)) s
      apply analyticAt_const.fun_mul
      apply AnalyticAt.neg
      apply Finset.analyticAt_fun_sum; intro a _
      apply Finset.analyticAt_fun_sum; intro b _
      exact ((hconn a b m).fun_mul (hwc a)).fun_mul (hwc b)
    exact han.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Point × Point) r2).exists_bound_of_continuousOn
    hF_cont_cl
  have hF_bd : ∀ p ∈ (Set.univ : Set ℂ) ×ˢ Metric.ball (0 : Point × Point) r2, ‖F p‖ ≤ M := by
    intro p hp
    have hmem : p.2 ∈ Metric.closedBall (0 : Point × Point) r2 := Metric.ball_subset_closedBall hp.2
    exact hM p.2 hmem
  let σ₁ : ℝ → Point × Point := fun t => (γ₁ t, (lam : ℂ) • vel₁ t)
  let σ₂ : ℝ → Point × Point := fun t => (γ₂ t, (lam : ℂ) • vel₂ t)
  have hσ0 : σ₁ 0 = σ₂ 0 := by simp [σ₁, σ₂, h1.1, h1.2.1, h2.1, h2.2.1]
  have hσ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt σ₁ (F (0, σ₁ t)) (Set.Icc (0 : ℝ) 1) t ∧ ‖σ₁ t‖ ≤ r1 := by
    intro t ht
    have hinv_vel : (lam⁻¹ : ℂ) • ((lam : ℂ) • vel₁ t) = vel₁ t := by
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    constructor
    · have hfst : HasDerivWithinAt γ₁ ((F (0, σ₁ t)).1) (Set.Icc (0 : ℝ) 1) t :=
        (h1.2.2 t ht).2.1.congr_deriv hinv_vel.symm
      have hsnd : HasDerivWithinAt (fun s => (lam : ℂ) • vel₁ s) ((F (0, σ₁ t)).2)
          (Set.Icc (0 : ℝ) 1) t := by
        have hd := ((h1.2.2 t ht).2.2).const_smul (lam : ℂ)
        apply hd.congr_deriv
        dsimp only [F, σ₁]
        rw [hinv_vel]
      exact sp_hasDerivWithinAt_prod hfst hsnd
    · rw [Prod.norm_def]
      refine max_le ((hmax₁ ht).trans ((le_max_left _ _).trans hr0_le_r1)) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have hv : ‖vel₁ t‖ ≤ Mv := (hMv1 t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
      calc
        lam * ‖vel₁ t‖ ≤ lam * Mv := mul_le_mul_of_nonneg_left hv hlam_pos.le
        _ ≤ lam * (Mv + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ = r1 := by rw [hlam_def, div_mul_cancel₀ r1 (by linarith)]
  have hσ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt σ₂ (F (0, σ₂ t)) (Set.Icc (0 : ℝ) 1) t ∧ ‖σ₂ t‖ ≤ r1 := by
    intro t ht
    have hinv_vel : (lam⁻¹ : ℂ) • ((lam : ℂ) • vel₂ t) = vel₂ t := by
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    constructor
    · have hfst : HasDerivWithinAt γ₂ ((F (0, σ₂ t)).1) (Set.Icc (0 : ℝ) 1) t :=
        (h2.2.2 t ht).2.1.congr_deriv hinv_vel.symm
      have hsnd : HasDerivWithinAt (fun s => (lam : ℂ) • vel₂ s) ((F (0, σ₂ t)).2)
          (Set.Icc (0 : ℝ) 1) t := by
        have hd := ((h2.2.2 t ht).2.2).const_smul (lam : ℂ)
        apply hd.congr_deriv
        dsimp only [F, σ₂]
        rw [hinv_vel]
      exact sp_hasDerivWithinAt_prod hfst hsnd
    · rw [Prod.norm_def]
      refine max_le ((hmax₂ ht).trans ((le_max_right _ _).trans hr0_le_r1)) ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have hv : ‖vel₂ t‖ ≤ Mv := (hMv2 t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
      calc
        lam * ‖vel₂ t‖ ≤ lam * Mv := mul_le_mul_of_nonneg_left hv hlam_pos.le
        _ ≤ lam * (Mv + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ = r1 := by rw [hlam_def, div_mul_cancel₀ r1 (by linarith)]
  have heq := hFlow ℂ (Point × Point) Set.univ F r2 M r1 1 hr1_lt_r2 hF_an hF_bd
    0 (Set.mem_univ 0) σ₁ σ₂ hσ0 hσ1 hσ2
  intro t ht
  have ht_eq := heq t ht
  refine ⟨congrArg Prod.fst ht_eq, ?_⟩
  have hveq : (lam : ℂ) • vel₁ t = (lam : ℂ) • vel₂ t := congrArg Prod.snd ht_eq
  have hveq' := congrArg ((lam⁻¹ : ℂ) • ·) hveq
  simp only [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at hveq'
  exact hveq'

/-! ### Part 5: Radial invariance and trivial radial / reversed-radial / zero shifts -/

private theorem sp_radial_connection_zero (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (a : Point) (z : ℂ)
    (hz : z • a ∈ Metric.ball (0 : Point) ρ) (m : Index) :
    (∑ p : Index, ∑ q : Index,
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (z • a) p q m * a p * a q) = 0 := by
  let f : ℂ → ℂ := fun w =>
    ∑ p : Index, ∑ q : Index,
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (w • a) p q m * a p * a q
  have hne : ∀ w : ℂ, w ≠ 0 → w • a ∈ Metric.ball (0 : Point) ρ → f w = 0 := by
    intro w hw hwa
    have hrad := (hh.2.2 (w • a) hwa).2.2.2.2 m
    have hfac : (∑ p : Index, ∑ q : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (w • a) p q m * (w • a) p * (w • a) q) = (w * w) * f w := by
      simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      ring
    rw [hfac] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left (mul_ne_zero hw hw)
  by_cases hz0 : z = 0
  · subst hz0
    have hf_cont : ContinuousAt f 0 := by
      have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
      have hball := hh.2.2 0 h0
      have hline_an : AnalyticAt ℂ (fun w : ℂ => w • a) 0 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight a).analyticAt 0
      have hconn (p q : Index) :
          AnalyticAt ℂ (fun w : ℂ =>
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (w • a) p q m) 0 :=
        AnalyticAt.comp_of_eq
          (g := fun y : Point =>
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y p q m)
          (f := fun w : ℂ => w • a)
          (sp_analyticAt_connection h 0 hball.1 hball.2.1 p q m)
          hline_an (zero_smul ℂ a)
      have han : AnalyticAt ℂ f 0 :=
        Finset.analyticAt_fun_sum _ fun p _ =>
          Finset.analyticAt_fun_sum _ fun q _ =>
            ((hconn p q).fun_mul analyticAt_const).fun_mul analyticAt_const
      exact han.continuousAt
    have hlineT : Tendsto (fun w : ℂ => w • a) (𝓝 (0 : ℂ)) (𝓝 (0 : Point)) := by
      have hc : ContinuousAt (fun w : ℂ => w • a) (0 : ℂ) := by fun_prop
      have ht := hc.tendsto
      rw [zero_smul] at ht
      exact ht
    have hopen : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), w • a ∈ Metric.ball (0 : Point) ρ :=
      hlineT.eventually (Metric.ball_mem_nhds (0 : Point) hh.1)
    have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), f w = 0 := by
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hwa hwn
      exact hne w hwn hwa
    have ht1 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hw => hw.symm)
    exact tendsto_nhds_unique ht1 ht2
  · exact hne z hz0 hz

private theorem sp_radial_frameCovariantDeriv_zero (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (z : ℂ) (hz : z • a ∈ Metric.ball (0 : Point) ρ) :
    frameCovariantDeriv h E (z • a) a = 0 := by
  ext m k
  let f : ℂ → ℂ := fun w => frameCovariantDeriv h E (w • a) a m k
  have hne : ∀ w : ℂ, w ≠ 0 → w • a ∈ Metric.ball (0 : Point) ρ → f w = 0 := by
    intro w hw hwa
    have hrad := (hE.2 (w • a) hwa).2.2 m k
    have hfac :
        fderiv ℂ (fun y => E y m k) (w • a) (w • a) +
          (∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (w • a) p q m * (w • a) p * E (w • a) q k) =
        w * f w := by
      simp only [f, frameCovariantDeriv, map_smul, smul_eq_mul, Pi.smul_apply,
        mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      ring
    rw [hfac] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left hw
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
    have hball := hh.2.2 0 h0
    have hEball := hE.2 0 h0
    have hline_an : AnalyticAt ℂ (fun w : ℂ => w • a) 0 :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight a).analyticAt 0
    have hconn (p q : Index) :
        AnalyticAt ℂ (fun w : ℂ =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m) 0 :=
      AnalyticAt.comp_of_eq
        (g := fun y : Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y p q m)
        (f := fun w : ℂ => w • a)
        (sp_analyticAt_connection h 0 hball.1 hball.2.1 p q m)
        hline_an (zero_smul ℂ a)
    have hfd : AnalyticAt ℂ (fun w : ℂ => fderiv ℂ (fun y => E y m k) (w • a) a) 0 := by
      have h1 : AnalyticAt ℂ (fun y : Point => fderiv ℂ (fun z => E z m k) y) 0 :=
        (hEball.1 m k).fderiv
      have h2 : AnalyticAt ℂ (fun w : ℂ => fderiv ℂ (fun z => E z m k) (w • a)) 0 :=
        AnalyticAt.comp_of_eq
          (g := fun y : Point => fderiv ℂ (fun z => E z m k) y)
          (f := fun w : ℂ => w • a) h1 hline_an (zero_smul ℂ a)
      exact AnalyticAt.comp (f := fun w : ℂ => fderiv ℂ (fun z => E z m k) (w • a)) (x := (0 : ℂ))
        ((ContinuousLinearMap.apply ℂ ℂ a).analyticAt _) h2
    have han : AnalyticAt ℂ f 0 := by
      apply hfd.fun_add
      apply Finset.analyticAt_fun_sum; intro p _
      apply Finset.analyticAt_fun_sum; intro q _
      exact ((hconn p q).fun_mul analyticAt_const).fun_mul
        (AnalyticAt.comp_of_eq (g := fun y : Point => E y q k) (f := fun w : ℂ => w • a)
          (hEball.1 q k) hline_an (zero_smul ℂ a))
    have hlineT : Tendsto (fun w : ℂ => w • a) (𝓝 (0 : ℂ)) (𝓝 (0 : Point)) := by
      have hc : ContinuousAt (fun w : ℂ => w • a) (0 : ℂ) := by fun_prop
      have ht := hc.tendsto
      rw [zero_smul] at ht
      exact ht
    have hopen : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), w • a ∈ Metric.ball (0 : Point) ρ :=
      hlineT.eventually (Metric.ball_mem_nhds (0 : Point) hh.1)
    have hev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), f w = 0 := by
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with w hwa hwn
      exact hne w hwn hwa
    have ht1 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) :=
      han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hw => hw.symm)
    exact tendsto_nhds_unique ht1 ht2
  · exact hne z hz0 hz

private theorem sp_radial_velocity_invariance (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (z₀ : ℂ) (hz₀ : z₀ • a ∈ Metric.ball (0 : Point) ρ) :
    (E (z₀ • a)).mulVec a = a := by
  have hz_norm : ‖z₀ • a‖ < ρ := mem_ball_zero_iff.mp hz₀
  let r : ℝ := ‖z₀‖ + (ρ - ‖z₀ • a‖) / (‖a‖ + 1)
  have hr_def : r = ‖z₀‖ + (ρ - ‖z₀ • a‖) / (‖a‖ + 1) := rfl
  have hr_pos : 0 < r := by
    have h1 : 0 < (ρ - ‖z₀ • a‖) / (‖a‖ + 1) := div_pos (by linarith) (by positivity)
    linarith [norm_nonneg z₀]
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    have h1 : 0 < (ρ - ‖z₀ • a‖) / (‖a‖ + 1) := div_pos (by linarith) (by positivity)
    linarith
  have hmem_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, w • a ∈ Metric.ball (0 : Point) ρ := by
    intro w hw
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    rw [mem_ball_zero_iff, norm_smul]
    have hfrac : ((ρ - ‖z₀ • a‖) / (‖a‖ + 1)) * ‖a‖ ≤ ρ - ‖z₀ • a‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖a‖ + 1)]
      nlinarith [norm_nonneg a]
    have hza : ‖z₀‖ * ‖a‖ = ‖z₀ • a‖ := (norm_smul z₀ a).symm
    by_cases ha0 : ‖a‖ = 0
    · rw [ha0, mul_zero]; exact hh.1
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      have hstrict : ‖w‖ * ‖a‖ < r * ‖a‖ := mul_lt_mul_of_pos_right hw_lt ha_pos
      rw [hr_def] at hstrict
      calc
        ‖w‖ * ‖a‖ < (‖z₀‖ + (ρ - ‖z₀ • a‖) / (‖a‖ + 1)) * ‖a‖ := hstrict
        _ = ‖z₀‖ * ‖a‖ + ((ρ - ‖z₀ • a‖) / (‖a‖ + 1)) * ‖a‖ := add_mul _ _ _
        _ ≤ ‖z₀ • a‖ + (ρ - ‖z₀ • a‖) := by rw [hza]; linarith
        _ = ρ := by ring
  let A : ℂ → Point →L[ℂ] Point := fun w =>
    LinearMap.toContinuousLinearMap
      { toFun := fun u m => ∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * u q
        map_add' := fun u₁ u₂ => by
          funext m
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          funext m
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          ring }
  have hA_cont : ContinuousOn A (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hwa := hmem_ball w hw
    have hball := hh.2.2 (w • a) hwa
    have hline_an : AnalyticAt ℂ (fun z : ℂ => z • a) w :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight a).analyticAt w
    have hconn (p q m : Index) :
        AnalyticAt ℂ (fun z : ℂ =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (z • a) p q m) w :=
      AnalyticAt.comp
        (g := fun y : Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y p q m)
        (f := fun z : ℂ => z • a) (x := w)
        (sp_analyticAt_connection h (w • a) hball.1 hball.2.1 p q m) hline_an
    let matOf : (Index → Index → ℂ) →L[ℂ] (Point →L[ℂ] Point) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => LinearMap.toContinuousLinearMap
            { toFun := fun u m => ∑ q : Index, M m q * u q
              map_add' := fun u₁ u₂ => by funext m; simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c u => by
                funext m; simp [Finset.mul_sum, mul_left_comm] }
          map_add' := fun M₁ M₂ => by
            apply ContinuousLinearMap.ext; intro u; funext m
            change ∑ q, (M₁ m q + M₂ m q) * u q = (∑ q, M₁ m q * u q) + ∑ q, M₂ m q * u q
            simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c M => by
            apply ContinuousLinearMap.ext; intro u; funext m
            change ∑ q, (c * M m q) * u q = c * ∑ q, M m q * u q
            simp [Finset.mul_sum, mul_assoc] }
    have hA_eq : A = fun z => matOf (fun m q => ∑ p : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (z • a) p q m * a p) := by
      funext z; apply ContinuousLinearMap.ext; intro u; funext m
      change (∑ p, ∑ q, connection h _ (z • a) p q m * a p * u q) =
        ∑ q, (∑ p, connection h _ (z • a) p q m * a p) * u q
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [hA_eq]
    have hmat_an : AnalyticAt ℂ (fun z : ℂ => (fun m q => ∑ p : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (z • a) p q m * a p : Index → Index → ℂ)) w :=
      AnalyticAt.pi fun m => AnalyticAt.pi fun q =>
        Finset.analyticAt_fun_sum Finset.univ fun p _ => (hconn p q m).fun_mul analyticAt_const
    exact (ContinuousAt.comp (g := matOf) (x := w)
      matOf.continuous.continuousAt hmat_an.continuousAt).continuousWithinAt
  let f : ℂ → Point := fun w => (E (w • a)).mulVec a - a
  have hf0 : f 0 = 0 := by
    simp only [f, zero_smul, hE.1, Matrix.one_mulVec, sub_self]
  have hfD : ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt f (-(A w (f w))) w := by
    intro w hw
    have hwa := hmem_ball w hw
    have hEball := hE.2 (w • a) hwa
    have hcov0 := sp_radial_frameCovariantDeriv_zero Λ h ρ E hh hE a w hwa
    have hrad0 := sp_radial_connection_zero Λ h ρ hh a w hwa
    refine sp_hasDerivAt_point fun m => ?_
    have h1 : HasDerivAt (fun z : ℂ => ∑ k : Index, E (z • a) m k * a k - a m)
        (∑ k : Index, fderiv ℂ (fun y => E y m k) (w • a) a * a k) w := by
      have hline : HasDerivAt (fun z : ℂ => z • a) a w := by
        have h := (hasDerivAt_id w).smul_const a
        rw [one_smul] at h
        exact h
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        (((hEball.1 m k).differentiableAt.hasFDerivAt.comp_hasDerivAt w hline).mul_const (a k)))
      exact hs.sub_const (a m)
    apply h1.congr_deriv
    have hfd_eq (k : Index) :
        fderiv ℂ (fun y => E y m k) (w • a) a =
          -(∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (w • a) p q m * a p * E (w • a) q k) := by
      have hc := congrArg (fun M : Matrix Index Index ℂ => M m k) hcov0
      exact eq_neg_of_add_eq_zero_left hc
    simp_rw [hfd_eq]
    have hleft :
        (∑ k : Index, -(∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * E (w • a) q k) * a k) =
        -(∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * ((E (w • a)).mulVec a) q) := by
      simp only [neg_mul, Finset.sum_neg_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro k _
      ring
    rw [hleft]
    change -(∑ p : Index, ∑ q : Index,
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (w • a) p q m * a p * ((E (w • a)).mulVec a) q) =
      -(∑ p : Index, ∑ q : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (w • a) p q m * a p * (((E (w • a)).mulVec a) q - a q))
    have hsub :
        (∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * (((E (w • a)).mulVec a) q - a q)) =
        (∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * ((E (w • a)).mulVec a) q) -
        (∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (w • a) p q m * a p * a q) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hrad0 m, sub_zero]
  have hz := LinearCartanDefectUniqueness.zero_on_ball A f r hA_cont hfD hf0 z₀ hz₀_mem
  exact sub_eq_zero.mp hz

private theorem sp_smul_mem_ball_of_Icc {ρ : ℝ} {a : Point} (ha : a ∈ Metric.ball (0 : Point) ρ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) • a ∈ Metric.ball (0 : Point) ρ := by
  rw [mem_ball_zero_iff] at ha ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)
    _ < ρ := by rw [one_mul]; exact ha

private theorem sp_radial_and_trivial_shifts (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (a : Point)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (ha : a ∈ Metric.ball (0 : Point) ρ) :
    (∀ z : ℂ, z • a ∈ Metric.ball (0 : Point) ρ → (E (z • a)).mulVec a = a) ∧
    IsGeodesicSegment h ρ 0 a (fun t => (t : ℂ) • a) (fun _ => a) ∧
    IsSpinTransportAlong h E (fun t => (t : ℂ) • a) (fun _ => a) (fun _ => 1) ∧
    IsDoubleShift h ρ E 0 a a 1 ∧
    IsGeodesicSegment h ρ a (-a) (fun t => ((1 - t : ℝ) : ℂ) • a) (fun _ => -a) ∧
    IsSpinTransportAlong h E (fun t => ((1 - t : ℝ) : ℂ) • a) (fun _ => -a) (fun _ => 1) ∧
    IsDoubleShift h ρ E a (-a) 0 1 ∧
    IsDoubleShift h ρ E a 0 a 1 := by
  have hinv := sp_radial_velocity_invariance Λ h ρ E hh hE a
  have hEa : (E a).mulVec a = a := by
    have h1 := hinv 1 (by rw [one_smul]; exact ha)
    rwa [one_smul] at h1
  have hEna : (E a).mulVec (-a) = -a := by
    rw [Matrix.mulVec_neg, hEa]
  have hfwd_geo : IsGeodesicSegment h ρ 0 a (fun t => (t : ℂ) • a) (fun _ => a) := by
    refine ⟨by simp, rfl, fun t ht => ?_⟩
    have hta := sp_smul_mem_ball_of_Icc ha ht
    refine ⟨hta, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) • a) a t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const a
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h
        exact h
      exact h1.hasDerivWithinAt
    · have h0 : (fun m => -(∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            ((t : ℂ) • a) p q m * a p * a q)) = 0 := by
        funext m
        rw [sp_radial_connection_zero Λ h ρ hh a (t : ℂ) hta m, neg_zero]
        rfl
      rw [h0]
      exact hasDerivWithinAt_const t _ a
  have hfwd_spin : IsSpinTransportAlong h E (fun t => (t : ℂ) • a) (fun _ => a) (fun _ => 1) := by
    refine ⟨rfl, fun t ht => (hfwd_geo.2.2 t ht).2.1, ?_, ?_⟩
    · intro t ht i j
      have hta := sp_smul_mem_ball_of_Icc ha ht
      have hcov0 := sp_radial_frameCovariantDeriv_zero Λ h ρ E hh hE a (t : ℂ) hta
      have hfc0 : orthonormalFrameConnection h E ((t : ℂ) • a) a = 0 := by
        unfold orthonormalFrameConnection
        rw [hcov0, Matrix.mul_zero]
      have hp0 : spinConnectionPlus h E ((t : ℂ) • a) a = 0 := by
        ext p q
        unfold spinConnectionPlus SpinConnectionAlgebra.alpha
        rw [hfc0]
        simp
      rw [hp0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
      exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).1.val i j)
    · intro t ht i j
      have hta := sp_smul_mem_ball_of_Icc ha ht
      have hcov0 := sp_radial_frameCovariantDeriv_zero Λ h ρ E hh hE a (t : ℂ) hta
      have hfc0 : orthonormalFrameConnection h E ((t : ℂ) • a) a = 0 := by
        unfold orthonormalFrameConnection
        rw [hcov0, Matrix.mul_zero]
      have hm0 : spinConnectionMinus h E ((t : ℂ) • a) a = 0 := by
        ext p q
        unfold spinConnectionMinus SpinConnectionAlgebra.beta
        rw [hfc0]
        simp
      rw [hm0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
      exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).2.val i j)
  have hfwd_ds : IsDoubleShift h ρ E 0 a a 1 := by
    refine ⟨Metric.mem_ball_self hh.1, fun t => (t : ℂ) • a, fun _ => a, fun _ => 1,
      ?_, hfwd_spin, by simp, rfl⟩
    rw [hE.1, Matrix.one_mulVec]
    exact hfwd_geo
  have hrev_geo : IsGeodesicSegment h ρ a (-a)
      (fun t => ((1 - t : ℝ) : ℂ) • a) (fun _ => -a) := by
    refine ⟨by simp, rfl, fun t ht => ?_⟩
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hta := sp_smul_mem_ball_of_Icc ha h1t
    refine ⟨hta, ?_, ?_⟩
    · have hc : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ)) (-1 : ℂ) t := by
        have h := (hasDerivAt_const t (1 : ℂ)).fun_sub (Complex.ofRealCLM.hasDerivAt (x := t))
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_sub] at h
        exact h
      have h1 : HasDerivAt (fun s : ℝ => ((1 : ℂ) - (s : ℂ)) • a) (-a) t := by
        have h := hc.smul_const a
        rw [neg_one_smul] at h
        exact h
      have hfun : (fun s : ℝ => ((1 - s : ℝ) : ℂ) • a) = fun s : ℝ => ((1 : ℂ) - (s : ℂ)) • a := by
        funext s; rw [Complex.ofReal_sub, Complex.ofReal_one]
      rw [hfun]
      exact h1.hasDerivWithinAt
    · have h0 : (fun m => -(∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (((1 - t : ℝ) : ℂ) • a) p q m * (-a) p * (-a) q)) = 0 := by
        funext m
        have heq : (∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (((1 - t : ℝ) : ℂ) • a) p q m * (-a) p * (-a) q) =
          ∑ p : Index, ∑ q : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              (((1 - t : ℝ) : ℂ) • a) p q m * a p * a q := by
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          simp only [Pi.neg_apply]; ring
        rw [heq, sp_radial_connection_zero Λ h ρ hh a ((1 - t : ℝ) : ℂ) hta m, neg_zero]
        rfl
      rw [h0]
      exact hasDerivWithinAt_const t _ (-a)
  have hrev_spin : IsSpinTransportAlong h E (fun t => ((1 - t : ℝ) : ℂ) • a)
      (fun _ => -a) (fun _ => 1) := by
    refine ⟨rfl, fun t ht => (hrev_geo.2.2 t ht).2.1, ?_, ?_⟩
    · intro t ht i j
      have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hta := sp_smul_mem_ball_of_Icc ha h1t
      have hcov0 := sp_radial_frameCovariantDeriv_zero Λ h ρ E hh hE a ((1 - t : ℝ) : ℂ) hta
      have hcov_neg : frameCovariantDeriv h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        ext p q
        have hc := congrArg (fun M : Matrix Index Index ℂ => M p q) hcov0
        simp only [frameCovariantDeriv, map_neg, Pi.neg_apply, Matrix.zero_apply] at hc ⊢
        have hsum :
            (∑ r : Index, ∑ s : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (((1 - t : ℝ) : ℂ) • a) r s p * (-a r) * E (((1 - t : ℝ) : ℂ) • a) s q) =
            -(∑ r : Index, ∑ s : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (((1 - t : ℝ) : ℂ) • a) r s p * a r * E (((1 - t : ℝ) : ℂ) • a) s q) := by
          simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
        rw [hsum]
        linear_combination -hc
      have hfc0 : orthonormalFrameConnection h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        unfold orthonormalFrameConnection
        rw [hcov_neg, Matrix.mul_zero]
      have hp0 : spinConnectionPlus h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        ext p q
        unfold spinConnectionPlus SpinConnectionAlgebra.alpha
        rw [hfc0]
        simp
      rw [hp0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
      exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).1.val i j)
    · intro t ht i j
      have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hta := sp_smul_mem_ball_of_Icc ha h1t
      have hcov0 := sp_radial_frameCovariantDeriv_zero Λ h ρ E hh hE a ((1 - t : ℝ) : ℂ) hta
      have hcov_neg : frameCovariantDeriv h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        ext p q
        have hc := congrArg (fun M : Matrix Index Index ℂ => M p q) hcov0
        simp only [frameCovariantDeriv, map_neg, Pi.neg_apply, Matrix.zero_apply] at hc ⊢
        have hsum :
            (∑ r : Index, ∑ s : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (((1 - t : ℝ) : ℂ) • a) r s p * (-a r) * E (((1 - t : ℝ) : ℂ) • a) s q) =
            -(∑ r : Index, ∑ s : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (((1 - t : ℝ) : ℂ) • a) r s p * a r * E (((1 - t : ℝ) : ℂ) • a) s q) := by
          simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
        rw [hsum]
        linear_combination -hc
      have hfc0 : orthonormalFrameConnection h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        unfold orthonormalFrameConnection
        rw [hcov_neg, Matrix.mul_zero]
      have hm0 : spinConnectionMinus h E (((1 - t : ℝ) : ℂ) • a) (-a) = 0 := by
        ext p q
        unfold spinConnectionMinus SpinConnectionAlgebra.beta
        rw [hfc0]
        simp
      rw [hm0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
      exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).2.val i j)
  have hrev_ds : IsDoubleShift h ρ E a (-a) 0 1 := by
    refine ⟨ha, fun t => ((1 - t : ℝ) : ℂ) • a, fun _ => -a, fun _ => 1,
      ?_, hrev_spin, by simp, rfl⟩
    rw [hEna]
    exact hrev_geo
  have hzero_ds : IsDoubleShift h ρ E a 0 a 1 := by
    refine ⟨ha, fun _ => a, fun _ => 0, fun _ => 1, ?_, ?_, rfl, rfl⟩
    · refine ⟨rfl, by simp, fun t _ => ⟨ha, hasDerivWithinAt_const t _ a, ?_⟩⟩
      have h0 : (fun m => -(∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            a p q m * (0 : Point) p * (0 : Point) q)) = 0 := by
        funext m; simp
      rw [h0]
      exact hasDerivWithinAt_const t _ 0
    · refine ⟨rfl, fun t _ => hasDerivWithinAt_const t _ a, ?_, ?_⟩
      · intro t _ i j
        have hcov0 : frameCovariantDeriv h E a 0 = 0 := by
          ext p q; simp [frameCovariantDeriv]
        have hfc0 : orthonormalFrameConnection h E a 0 = 0 := by
          unfold orthonormalFrameConnection
          rw [hcov0, Matrix.mul_zero]
        have hp0 : spinConnectionPlus h E a 0 = 0 := by
          ext p q
          unfold spinConnectionPlus SpinConnectionAlgebra.alpha
          rw [hfc0]
          simp
        rw [hp0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
        exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).1.val i j)
      · intro t _ i j
        have hcov0 : frameCovariantDeriv h E a 0 = 0 := by
          ext p q; simp [frameCovariantDeriv]
        have hfc0 : orthonormalFrameConnection h E a 0 = 0 := by
          unfold orthonormalFrameConnection
          rw [hcov0, Matrix.mul_zero]
        have hm0 : spinConnectionMinus h E a 0 = 0 := by
          ext p q
          unfold spinConnectionMinus SpinConnectionAlgebra.beta
          rw [hfc0]
          simp
        rw [hm0, Matrix.zero_mul, Matrix.zero_apply, neg_zero]
        exact hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : FullSpinGroup.Spin).2.val i j)
  exact ⟨hinv, hfwd_geo, hfwd_spin, hfwd_ds, hrev_geo, hrev_spin, hrev_ds, hzero_ds⟩

/-! ### Part 6: Double-shift uniqueness and local jointly analytic existence -/

private theorem sp_connection_translate (h : MetricField) (a x : Point) (p q m : Index) :
    connection (fun y => h (a + y))
        (GenericAnalyticGeodesic.inverseField (fun b y => h (b + y)) a) x p q m =
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (a + x) p q m := by
  have hpart (b c r : Index) :
      coordPartial r (fun y => h (a + y) b c) x = coordPartial r (fun y => h y b c) (a + x) := by
    unfold coordPartial
    have heq : (fun t : ℂ => h (a + shift x r t) b c) =
        fun t : ℂ => h (shift (a + x) r t) b c := by
      funext t
      congr 1
      funext j
      change a j + (x j + if j = r then t else 0) = (a j + x j) + if j = r then t else 0
      ring
    exact congrArg (fun f : ℂ → ℂ => deriv f 0) heq
  unfold connection metricFirst CoordinateCurvature.lowerConnection
    GenericAnalyticGeodesic.inverseField
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
  simp only [Matrix.mulVec, dotProduct, hpart]

private def sp_spinMulOp :
    (SpinIndex → SpinIndex → ℂ) →L[ℂ]
      ((SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → SpinIndex → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun Y i j => ∑ k : SpinIndex, A i k * Y k j
          map_add' := fun Y₁ Y₂ => by
            funext i j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c Y => by
            funext i j
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring }
      map_add' := fun A₁ A₂ => by
        apply ContinuousLinearMap.ext; intro Y; funext i j
        change ∑ k, (A₁ i k + A₂ i k) * Y k j =
          (∑ k, A₁ i k * Y k j) + ∑ k, A₂ i k * Y k j
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext; intro Y; funext i j
        change ∑ k, (c * A i k) * Y k j = c * ∑ k, A i k * Y k j
        simp only [Finset.mul_sum, mul_assoc] }

private def sp_dsScaled (E : Point → Matrix Index Index ℂ) (τ₀ : ℝ) (p : Point × Point) : Point :=
  ((τ₀ : ℂ)⁻¹) • (E p.1).mulVec p.2

private def sp_dsGamma (E : Point → Matrix Index Index ℂ) (τ₀ : ℝ)
    (X : GenericAnalyticGeodesic.Launch Point × ℂ → Point) (q : (Point × Point) × ℂ) : Point :=
  q.1.1 + X ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2)

private def sp_dsVel (E : Point → Matrix Index Index ℂ) (τ₀ : ℝ)
    (V : GenericAnalyticGeodesic.Launch Point × ℂ → Point) (q : (Point × Point) × ℂ) : Point :=
  (τ₀ : ℂ) • V ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2)

private def sp_dsAp (h : MetricField) (E : Point → Matrix Index Index ℂ) (τ₀ : ℝ)
    (X V : GenericAnalyticGeodesic.Launch Point × ℂ → Point) (q : (Point × Point) × ℂ) :
    (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → SpinIndex → ℂ) :=
  sp_spinMulOp (fun i j => spinConnectionPlus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j)

private def sp_dsAm (h : MetricField) (E : Point → Matrix Index Index ℂ) (τ₀ : ℝ)
    (X V : GenericAnalyticGeodesic.Launch Point × ℂ → Point) (q : (Point × Point) × ℂ) :
    (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → SpinIndex → ℂ) :=
  sp_spinMulOp (fun i j => spinConnectionMinus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j)

private theorem sp_double_shift_unique (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a c h₁ h₂ : Point) (K₁ K₂ : FullSpinGroup.Spin)
    (hd₁ : IsDoubleShift h ρ E a c h₁ K₁) (hd₂ : IsDoubleShift h ρ E a c h₂ K₂) :
    h₁ = h₂ ∧ K₁ = K₂ := by
  rcases hd₁ with ⟨_, γ₁, vel₁, S₁, hgeo₁, hsp₁, rfl, rfl⟩
  rcases hd₂ with ⟨_, γ₂, vel₂, S₂, hgeo₂, hsp₂, rfl, rfl⟩
  have hγ := sp_geodesic_segment_unique hFlow Λ h ρ a ((E a).mulVec c)
    γ₁ vel₁ γ₂ vel₂ hh hgeo₁ hgeo₂
  have hγ1 : γ₁ 1 = γ₂ 1 := (hγ 1 ⟨zero_le_one, le_rfl⟩).1
  have hsp₂' : IsSpinTransportAlong h E γ₁ vel₁ S₂ := by
    refine ⟨hsp₂.1, fun t ht => (hgeo₁.2.2 t ht).2.1, ?_, ?_⟩
    · intro t ht i j
      have heq := hγ t ht
      rw [heq.1, heq.2]
      exact hsp₂.2.2.1 t ht i j
    · intro t ht i j
      have heq := hγ t ht
      rw [heq.1, heq.2]
      exact hsp₂.2.2.2 t ht i j
  have hv1c : ContinuousOn vel₁ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hgeo₁.2.2 t ht).2.2.continuousWithinAt
  have hS := (sp_transport_vector_and_unique Λ h ρ E γ₁ vel₁ hh hE
    (fun t ht => (hgeo₁.2.2 t ht).1) hv1c).2 S₁ S₂ hsp₁ hsp₂' 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨hγ1, hS⟩

private theorem sp_double_shift_point_nhd
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a₀ : Point) (ha₀ : a₀ ∈ Metric.ball (0 : Point) ρ)
    (r τ₀ : ℝ) (X V : GenericAnalyticGeodesic.Launch Point × ℂ → Point)
    (hX : AnalyticOnNhd ℂ X (Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r))
    (hV : AnalyticOnNhd ℂ V (Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r))
    (s : ℝ)
    (hbase_mem : ((a₀, (0 : Point)), (τ₀ : ℂ) * (s : ℂ)) ∈
      Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r)
    (hbase_const : sp_dsGamma E τ₀ X ((a₀, 0), (s : ℂ)) = a₀ ∧
      sp_dsVel E τ₀ V ((a₀, 0), (s : ℂ)) = 0) :
    ∃ ε > 0, ∀ p ∈ Metric.ball a₀ ε ×ˢ Metric.ball (0 : Point) ε,
      ∀ z ∈ Metric.ball (s : ℂ) ε,
        p.1 ∈ Metric.ball (0 : Point) ρ ∧
        ((p.1, sp_dsScaled E τ₀ p), (τ₀ : ℂ) * z) ∈
          Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r ∧
        sp_dsGamma E τ₀ X (p, z) ∈ Metric.ball (0 : Point) ρ ∧
        AnalyticAt ℂ (sp_dsGamma E τ₀ X) (p, z) ∧
        AnalyticAt ℂ (sp_dsAp h E τ₀ X V) (p, z) ∧ ‖sp_dsAp h E τ₀ X V (p, z)‖ ≤ 1 / 2 ∧
        AnalyticAt ℂ (sp_dsAm h E τ₀ X V) (p, z) ∧ ‖sp_dsAm h E τ₀ X V (p, z)‖ ≤ 1 / 2 := by
  have hvScaled_an : AnalyticAt ℂ (sp_dsScaled E τ₀) (a₀, 0) := by
    apply AnalyticAt.pi; intro m
    change AnalyticAt ℂ (fun q : Point × Point =>
      (τ₀ : ℂ)⁻¹ * ∑ k : Index, E q.1 m k * q.2 k) (a₀, 0)
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum; intro k _
    exact (AnalyticAt.comp (g := fun y : Point => E y m k) (f := Prod.fst) (x := (a₀, (0 : Point)))
      ((hE.2 a₀ ha₀).1 m k) analyticAt_fst).fun_mul
      (AnalyticAt.comp (f := Prod.snd) (x := (a₀, (0 : Point)))
        ((ContinuousLinearMap.proj k : Point →L[ℂ] ℂ).analyticAt 0) analyticAt_snd)
  have h11 : AnalyticAt ℂ (fun q : (Point × Point) × ℂ => q.1.1) ((a₀, 0), (s : ℂ)) :=
    AnalyticAt.comp (g := Prod.fst) (f := Prod.fst) (x := ((a₀, 0), (s : ℂ)))
      analyticAt_fst analyticAt_fst
  have hvs : AnalyticAt ℂ (fun q : (Point × Point) × ℂ => sp_dsScaled E τ₀ q.1)
      ((a₀, 0), (s : ℂ)) :=
    AnalyticAt.comp (g := sp_dsScaled E τ₀) (f := Prod.fst) (x := ((a₀, 0), (s : ℂ)))
      hvScaled_an analyticAt_fst
  have harg_an : AnalyticAt ℂ (fun q : (Point × Point) × ℂ =>
      ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2)) ((a₀, 0), (s : ℂ)) :=
    (h11.prod hvs).prod (analyticAt_const.fun_mul analyticAt_snd)
  have harg0 : ((a₀, sp_dsScaled E τ₀ (a₀, 0)), (τ₀ : ℂ) * (s : ℂ)) =
      ((a₀, 0), (τ₀ : ℂ) * (s : ℂ)) := by simp [sp_dsScaled]
  have hγ_an0 : AnalyticAt ℂ (sp_dsGamma E τ₀ X) ((a₀, 0), (s : ℂ)) := by
    have hX0 := hX _ hbase_mem
    exact h11.fun_add (AnalyticAt.comp_of_eq (g := X)
      (f := fun q : (Point × Point) × ℂ => ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2))
      hX0 harg_an harg0)
  have hvel_an0 : AnalyticAt ℂ (sp_dsVel E τ₀ V) ((a₀, 0), (s : ℂ)) := by
    have hV0 := hV _ hbase_mem
    have hVcomp : AnalyticAt ℂ (fun q : (Point × Point) × ℂ =>
        V ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2)) ((a₀, 0), (s : ℂ)) :=
      AnalyticAt.comp_of_eq (g := V)
        (f := fun q : (Point × Point) × ℂ => ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2))
        hV0 harg_an harg0
    apply AnalyticAt.pi; intro m
    change AnalyticAt ℂ (fun q : (Point × Point) × ℂ =>
      (τ₀ : ℂ) * V ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2) m) ((a₀, 0), (s : ℂ))
    exact analyticAt_const.fun_mul
      (AnalyticAt.comp (f := fun q : (Point × Point) × ℂ =>
        V ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2)) (x := ((a₀, 0), (s : ℂ)))
        ((ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).analyticAt _) hVcomp)
  have hAp_an0 : AnalyticAt ℂ (sp_dsAp h E τ₀ X V) ((a₀, 0), (s : ℂ)) := by
    have hsp := (sp_analyticAt_spinConnections Λ h ρ E hh hE a₀ 0 ha₀).1
    have hmat : AnalyticAt ℂ (fun q : (Point × Point) × ℂ =>
        (fun i j => spinConnectionPlus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j :
          SpinIndex → SpinIndex → ℂ)) ((a₀, 0), (s : ℂ)) := by
      apply AnalyticAt.pi; intro i; apply AnalyticAt.pi; intro j
      exact AnalyticAt.comp_of_eq
        (g := fun p : Point × Point => spinConnectionPlus h E p.1 p.2 i j)
        (f := fun q : (Point × Point) × ℂ => (sp_dsGamma E τ₀ X q, sp_dsVel E τ₀ V q))
        (hsp i j) (hγ_an0.prod hvel_an0)
        (Prod.ext hbase_const.1 hbase_const.2)
    exact AnalyticAt.comp
      (g := sp_spinMulOp)
      (f := fun q : (Point × Point) × ℂ =>
        (fun i j => spinConnectionPlus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j :
          SpinIndex → SpinIndex → ℂ))
      (x := ((a₀, 0), (s : ℂ)))
      (sp_spinMulOp.analyticAt _) hmat
  have hAm_an0 : AnalyticAt ℂ (sp_dsAm h E τ₀ X V) ((a₀, 0), (s : ℂ)) := by
    have hsp := (sp_analyticAt_spinConnections Λ h ρ E hh hE a₀ 0 ha₀).2
    have hmat : AnalyticAt ℂ (fun q : (Point × Point) × ℂ =>
        (fun i j => spinConnectionMinus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j :
          SpinIndex → SpinIndex → ℂ)) ((a₀, 0), (s : ℂ)) := by
      apply AnalyticAt.pi; intro i; apply AnalyticAt.pi; intro j
      exact AnalyticAt.comp_of_eq
        (g := fun p : Point × Point => spinConnectionMinus h E p.1 p.2 i j)
        (f := fun q : (Point × Point) × ℂ => (sp_dsGamma E τ₀ X q, sp_dsVel E τ₀ V q))
        (hsp i j) (hγ_an0.prod hvel_an0)
        (Prod.ext hbase_const.1 hbase_const.2)
    exact AnalyticAt.comp
      (g := sp_spinMulOp)
      (f := fun q : (Point × Point) × ℂ =>
        (fun i j => spinConnectionMinus h E (sp_dsGamma E τ₀ X q) (sp_dsVel E τ₀ V q) i j :
          SpinIndex → SpinIndex → ℂ))
      (x := ((a₀, 0), (s : ℂ)))
      (sp_spinMulOp.analyticAt _) hmat
  have hcov0 : frameCovariantDeriv h E a₀ 0 = 0 := by ext p q; simp [frameCovariantDeriv]
  have hfc0 : orthonormalFrameConnection h E a₀ 0 = 0 := by
    unfold orthonormalFrameConnection
    rw [hcov0, Matrix.mul_zero]
  have hAp0 : sp_dsAp h E τ₀ X V ((a₀, 0), (s : ℂ)) = 0 := by
    unfold sp_dsAp
    rw [hbase_const.1, hbase_const.2]
    have hp0 : (fun i j => spinConnectionPlus h E a₀ 0 i j) = (0 : SpinIndex → SpinIndex → ℂ) := by
      funext i j
      unfold spinConnectionPlus SpinConnectionAlgebra.alpha
      rw [hfc0]
      simp
    rw [hp0, map_zero]
  have hAm0 : sp_dsAm h E τ₀ X V ((a₀, 0), (s : ℂ)) = 0 := by
    unfold sp_dsAm
    rw [hbase_const.1, hbase_const.2]
    have hm0 : (fun i j => spinConnectionMinus h E a₀ 0 i j) = (0 : SpinIndex → SpinIndex → ℂ) := by
      funext i j
      unfold spinConnectionMinus SpinConnectionAlgebra.beta
      rw [hfc0]
      simp
    rw [hm0, map_zero]
  have h1 : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      q.1.1 ∈ Metric.ball (0 : Point) ρ :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds ha₀)
  have h2 : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2) ∈
        Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r := by
    have ht := harg_an.continuousAt.tendsto
    rw [harg0] at ht
    exact ht.eventually (Metric.isOpen_ball.mem_nhds hbase_mem)
  have h3 : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      sp_dsGamma E τ₀ X q ∈ Metric.ball (0 : Point) ρ := by
    have ht := hγ_an0.continuousAt.tendsto
    rw [hbase_const.1] at ht
    exact ht.eventually (Metric.isOpen_ball.mem_nhds ha₀)
  have h4 : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      ‖sp_dsAp h E τ₀ X V q‖ < 1 / 2 := by
    have ht := hAp_an0.continuousAt.norm.tendsto
    rw [hAp0, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h5 : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      ‖sp_dsAm h E τ₀ X V q‖ < 1 / 2 := by
    have ht := hAm_an0.continuousAt.norm.tendsto
    rw [hAm0, norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((a₀, 0), (s : ℂ)),
      q.1.1 ∈ Metric.ball (0 : Point) ρ ∧
      ((q.1.1, sp_dsScaled E τ₀ q.1), (τ₀ : ℂ) * q.2) ∈
        Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r ∧
      sp_dsGamma E τ₀ X q ∈ Metric.ball (0 : Point) ρ ∧
      AnalyticAt ℂ (sp_dsGamma E τ₀ X) q ∧
      AnalyticAt ℂ (sp_dsAp h E τ₀ X V) q ∧ ‖sp_dsAp h E τ₀ X V q‖ ≤ 1 / 2 ∧
      AnalyticAt ℂ (sp_dsAm h E τ₀ X V) q ∧ ‖sp_dsAm h E τ₀ X V q‖ ≤ 1 / 2 := by
    filter_upwards [h1, h2, h3, hγ_an0.eventually_analyticAt, hAp_an0.eventually_analyticAt,
      h4, hAm_an0.eventually_analyticAt, h5] with q h1q h2q h3q hγq hApq h4q hAmq h5q
    exact ⟨h1q, h2q, h3q, hγq, hApq, h4q.le, hAmq, h5q.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun p hp z hz => hball (y := (p, z)) ?_⟩
  rw [dist_eq_norm]
  change max (max ‖p.1 - a₀‖ ‖p.2 - 0‖) ‖z - (s : ℂ)‖ < ε
  have hp1 : ‖p.1 - a₀‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hp.1
  have hp2 : ‖p.2 - 0‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hp.2
  have hz' : ‖z - (s : ℂ)‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  exact max_lt (max_lt hp1 hp2) hz'

private theorem sp_double_shift_build_ode
    (hOde : T_holo_linear_ode_family)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a₀ : Point) (r τ₀ δ : ℝ) (hτ₀_ne : (τ₀ : ℂ) ≠ 0) (hδ_pos : 0 < δ)
    (X V : GenericAnalyticGeodesic.Launch Point × ℂ → Point)
    (hprop : ∀ y ∈ Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r,
      X (y.1, 0) = 0 ∧ V (y.1, 0) = y.1.2 ∧
      HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
      HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
        (GenericAnalyticGeodesic.acceleration (fun a x => h (a + x)) y.1.1 (X y) (V y)) y.2)
    (hunif : ∀ p ∈ Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        p.1 ∈ Metric.ball (0 : Point) ρ ∧
        ((p.1, sp_dsScaled E τ₀ p), (τ₀ : ℂ) * (s : ℂ)) ∈
          Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r ∧
        sp_dsGamma E τ₀ X (p, (s : ℂ)) ∈ Metric.ball (0 : Point) ρ ∧
        AnalyticAt ℂ (sp_dsGamma E τ₀ X) (p, (s : ℂ)) ∧
        AnalyticAt ℂ (sp_dsAp h E τ₀ X V) (p, (s : ℂ)) ∧
        ‖sp_dsAp h E τ₀ X V (p, (s : ℂ))‖ ≤ 1 / 2 ∧
        AnalyticAt ℂ (sp_dsAm h E τ₀ X V) (p, (s : ℂ)) ∧
        ‖sp_dsAm h E τ₀ X V (p, (s : ℂ))‖ ≤ 1 / 2) :
    ∃ (hMap : Point × Point → Point) (KMap : Point × Point → FullSpinGroup.Spin),
      Metric.ball a₀ δ ⊆ Metric.ball (0 : Point) ρ ∧
      AnalyticOnNhd ℂ hMap (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).1.val i j)
        (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).2.val i j)
        (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
      ∀ a ∈ Metric.ball a₀ δ, ∀ c ∈ Metric.ball (0 : Point) δ,
        IsDoubleShift h ρ E a c (hMap (a, c)) (KMap (a, c)) := by
  classical
  let W : Set (Point × Point) := Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ
  obtain ⟨U_sol, hU_an, hU_prop⟩ := hOde (Point × Point) (SpinIndex → SpinIndex → ℂ)
    W (sp_dsAp h E τ₀ X V) (1 : Matrix SpinIndex SpinIndex ℂ)
    (fun p hp s hs => ⟨(hunif p hp s hs).2.2.2.2.1, (hunif p hp s hs).2.2.2.2.2.1⟩)
  obtain ⟨V_sol, hV_an, hV_prop⟩ := hOde (Point × Point) (SpinIndex → SpinIndex → ℂ)
    W (sp_dsAm h E τ₀ X V) (1 : Matrix SpinIndex SpinIndex ℂ)
    (fun p hp s hs => ⟨(hunif p hp s hs).2.2.2.2.2.2.1, (hunif p hp s hs).2.2.2.2.2.2.2⟩)
  have hU_entry_deriv (p : Point × Point) (hp : p ∈ W) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (i j : SpinIndex) :
      HasDerivWithinAt (fun t => U_sol p t i j)
        (-((spinConnectionPlus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
            (sp_dsVel E τ₀ V (p, (s : ℂ))) * Matrix.of (U_sol p s)) i j))
        (Set.Icc (0 : ℝ) 1) s := by
    have hd := (hU_prop p hp).2.1 s hs
    have hproj := ((((ContinuousLinearMap.proj j : (SpinIndex → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i :
        (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ))).restrictScalars ℝ).hasFDerivAt
      (x := U_sol p s))
    exact (hproj.comp_hasDerivWithinAt s hd).congr_deriv (by
      change -(∑ k : SpinIndex,
        spinConnectionPlus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
          (sp_dsVel E τ₀ V (p, (s : ℂ))) i k * U_sol p s k j) = _
      rw [Matrix.mul_apply]
      rfl)
  have hV_entry_deriv (p : Point × Point) (hp : p ∈ W) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (i j : SpinIndex) :
      HasDerivWithinAt (fun t => V_sol p t i j)
        (-((spinConnectionMinus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
            (sp_dsVel E τ₀ V (p, (s : ℂ))) * Matrix.of (V_sol p s)) i j))
        (Set.Icc (0 : ℝ) 1) s := by
    have hd := (hV_prop p hp).2.1 s hs
    have hproj := ((((ContinuousLinearMap.proj j : (SpinIndex → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i :
        (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ))).restrictScalars ℝ).hasFDerivAt
      (x := V_sol p s))
    exact (hproj.comp_hasDerivWithinAt s hd).congr_deriv (by
      change -(∑ k : SpinIndex,
        spinConnectionMinus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
          (sp_dsVel E τ₀ V (p, (s : ℂ))) i k * V_sol p s k j) = _
      rw [Matrix.mul_apply]
      rfl)
  have htr (p : Point × Point) (hp : p ∈ W) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      SpinConnectionAlgebra.TraceFree
        (spinConnectionPlus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
          (sp_dsVel E τ₀ V (p, (s : ℂ)))) ∧
      SpinConnectionAlgebra.TraceFree
        (spinConnectionMinus h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
          (sp_dsVel E τ₀ V (p, (s : ℂ)))) := by
    have hmem := (hunif p hp s hs).2.2.1
    have hsym : ∀ᶠ y in 𝓝 (sp_dsGamma E τ₀ X (p, (s : ℂ))), ∀ i j, h y i j = h y j i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      exact (hh.2.2 y hy).2.2.1
    have hGram : ∀ᶠ y in 𝓝 (sp_dsGamma E τ₀ X (p, (s : ℂ))), (E y)ᵀ * h y * E y = metric := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      exact (hE.2 y hy).2.1
    have hd := sp_eta_skew_and_decomp h E (sp_dsGamma E τ₀ X (p, (s : ℂ)))
      (sp_dsVel E τ₀ V (p, (s : ℂ)))
      (hh.2.2 _ hmem).1 hsym (hh.2.2 _ hmem).2.1 (hE.2 _ hmem).1 hGram
    exact ⟨hd.2.2.1, hd.2.2.2.1⟩
  have hdetU (p : Point × Point) (hp : p ∈ W) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (Matrix.of (U_sol p s)).det = 1 :=
    sp_det_eq_one_on_Icc (fun t => Matrix.of (U_sol p t))
      (fun t => spinConnectionPlus h E (sp_dsGamma E τ₀ X (p, (t : ℂ)))
        (sp_dsVel E τ₀ V (p, (t : ℂ))))
      (fun t ht => (htr p hp t ht).1) (hU_entry_deriv p hp) (congrArg Matrix.of (hU_prop p hp).1) s hs
  have hdetV (p : Point × Point) (hp : p ∈ W) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (Matrix.of (V_sol p s)).det = 1 :=
    sp_det_eq_one_on_Icc (fun t => Matrix.of (V_sol p t))
      (fun t => spinConnectionMinus h E (sp_dsGamma E τ₀ X (p, (t : ℂ)))
        (sp_dsVel E τ₀ V (p, (t : ℂ))))
      (fun t ht => (htr p hp t ht).2) (hV_entry_deriv p hp) (congrArg Matrix.of (hV_prop p hp).1) s hs
  let hMap : Point × Point → Point := fun p => sp_dsGamma E τ₀ X (p, 1)
  let KMap : Point × Point → FullSpinGroup.Spin := fun p =>
    if hp : p ∈ W then
      (⟨Matrix.of (U_sol p 1), hdetU p hp 1 ⟨zero_le_one, le_rfl⟩⟩,
        ⟨Matrix.of (V_sol p 1), hdetV p hp 1 ⟨zero_le_one, le_rfl⟩⟩)
    else 1
  have hKMap (q : Point × Point) (hq : q ∈ W) :
      KMap q = (⟨Matrix.of (U_sol q 1), hdetU q hq 1 ⟨zero_le_one, le_rfl⟩⟩,
        ⟨Matrix.of (V_sol q 1), hdetV q hq 1 ⟨zero_le_one, le_rfl⟩⟩) := by
    dsimp only [KMap]
    split_ifs
    rfl
  have hW_open : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  refine ⟨hMap, KMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (hunif (a, 0) ⟨ha, Metric.mem_ball_self hδ_pos⟩ 0 ⟨le_rfl, zero_le_one⟩).1
  · intro p hp
    have hγ1 := (hunif p hp 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
    rw [Complex.ofReal_one] at hγ1
    exact AnalyticAt.comp (g := sp_dsGamma E τ₀ X)
      (f := fun q : Point × Point => (q, (1 : ℂ))) (x := p)
      hγ1 (analyticAt_id.prod analyticAt_const)
  · intro i j p hp
    have he : (fun q => (KMap q).1.val i j) =ᶠ[𝓝 p] (fun q => U_sol q 1 i j) := by
      filter_upwards [hW_open.mem_nhds hp] with q hq
      rw [hKMap q hq]
      rfl
    have han : AnalyticAt ℂ (fun q => U_sol q 1 i j) p :=
      AnalyticAt.comp (f := fun q : Point × Point => U_sol q 1) (x := p)
        (((ContinuousLinearMap.proj j : (SpinIndex → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.proj i :
            (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ))).analyticAt _)
        (hU_an p hp)
    exact han.congr he.symm
  · intro i j p hp
    have he : (fun q => (KMap q).2.val i j) =ᶠ[𝓝 p] (fun q => V_sol q 1 i j) := by
      filter_upwards [hW_open.mem_nhds hp] with q hq
      rw [hKMap q hq]
      rfl
    have han : AnalyticAt ℂ (fun q => V_sol q 1 i j) p :=
      AnalyticAt.comp (f := fun q : Point × Point => V_sol q 1) (x := p)
        (((ContinuousLinearMap.proj j : (SpinIndex → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.proj i :
            (SpinIndex → SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ))).analyticAt _)
        (hV_an p hp)
    exact han.congr he.symm
  · intro a ha c hc
    have hpW : (a, c) ∈ W := ⟨ha, hc⟩
    have haρ : a ∈ Metric.ball (0 : Point) ρ :=
      (hunif (a, c) hpW 0 ⟨le_rfl, zero_le_one⟩).1
    let γp : ℝ → Point := fun t => sp_dsGamma E τ₀ X ((a, c), (t : ℂ))
    let velp : ℝ → Point := fun t => sp_dsVel E τ₀ V ((a, c), (t : ℂ))
    let Sp : ℝ → FullSpinGroup.Spin := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        (⟨Matrix.of (U_sol (a, c) t), hdetU (a, c) hpW t ht⟩,
          ⟨Matrix.of (V_sol (a, c) t), hdetV (a, c) hpW t ht⟩)
      else 1
    have hSp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        Sp s = (⟨Matrix.of (U_sol (a, c) s), hdetU (a, c) hpW s hs⟩,
          ⟨Matrix.of (V_sol (a, c) s), hdetV (a, c) hpW s hs⟩) := by
      dsimp only [Sp]
      split_ifs
      rfl
    have hgeo : IsGeodesicSegment h ρ a ((E a).mulVec c) γp velp := by
      have hmem0 := (hunif (a, c) hpW 0 ⟨le_rfl, zero_le_one⟩).2.1
      rw [Complex.ofReal_zero, mul_zero] at hmem0
      rcases hprop ((a, sp_dsScaled E τ₀ (a, c)), 0) hmem0 with ⟨hX0, hV0, _, _⟩
      refine ⟨?_, ?_, ?_⟩
      · change a + X ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (0 : ℂ)) = a
        rw [mul_zero, hX0, add_zero]
      · change (τ₀ : ℂ) • V ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (0 : ℂ)) = (E a).mulVec c
        rw [mul_zero, hV0]
        simp only [sp_dsScaled, smul_smul, mul_inv_cancel₀ hτ₀_ne, one_smul]
      · intro t ht
        rcases hprop ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ))
          (hunif (a, c) hpW t ht).2.1 with ⟨_, _, hXd, hVd⟩
        have hlin : HasDerivAt (fun s : ℝ => (τ₀ : ℂ) * (s : ℂ)) (τ₀ : ℂ) t := by
          have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_smul (τ₀ : ℂ)
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, smul_eq_mul, mul_one] at h
          exact h
        refine ⟨(hunif (a, c) hpW t ht).2.2.1, ?_, ?_⟩
        · have hd := (hXd.scomp t hlin).const_add a
          exact hd.hasDerivWithinAt
        · have hd := (hVd.scomp t hlin).const_smul (τ₀ : ℂ)
          apply hd.hasDerivWithinAt.congr_deriv
          funext m
          change (τ₀ : ℂ) * ((τ₀ : ℂ) * (-(∑ p : Index, ∑ q : Index,
            connection (fun y => h (a + y))
              (GenericAnalyticGeodesic.inverseField (fun b y => h (b + y)) a)
              (X ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ))) p q m *
              V ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ)) p *
              V ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ)) q))) =
            -(∑ p : Index, ∑ q : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (a + X ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ))) p q m *
                ((τ₀ : ℂ) * V ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ)) p) *
                ((τ₀ : ℂ) * V ((a, sp_dsScaled E τ₀ (a, c)), (τ₀ : ℂ) * (t : ℂ)) q))
          simp_rw [sp_connection_translate]
          simp only [mul_neg, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          ring
    have hsp : IsSpinTransportAlong h E γp velp Sp := by
      refine ⟨?_, fun t ht => (hgeo.2.2 t ht).2.1, ?_, ?_⟩
      · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        apply Prod.ext
        · apply Subtype.ext
          rw [hSp 0 h0]
          exact congrArg Matrix.of (hU_prop (a, c) hpW).1
        · apply Subtype.ext
          rw [hSp 0 h0]
          exact congrArg Matrix.of (hV_prop (a, c) hpW).1
      · intro t ht i j
        have heq : Set.EqOn (fun s => (Sp s).1.val i j) (fun s => U_sol (a, c) s i j)
            (Set.Icc (0 : ℝ) 1) :=
          fun s hs => congrArg (fun g : FullSpinGroup.Spin => g.1.val i j) (hSp s hs)
        have hd := (hU_entry_deriv (a, c) hpW t ht i j).congr heq (heq ht)
        apply hd.congr_deriv
        rw [hSp t ht]
      · intro t ht i j
        have heq : Set.EqOn (fun s => (Sp s).2.val i j) (fun s => V_sol (a, c) s i j)
            (Set.Icc (0 : ℝ) 1) :=
          fun s hs => congrArg (fun g : FullSpinGroup.Spin => g.2.val i j) (hSp s hs)
        have hd := (hV_entry_deriv (a, c) hpW t ht i j).congr heq (heq ht)
        apply hd.congr_deriv
        rw [hSp t ht]
    refine ⟨haρ, γp, velp, Sp, hgeo, hsp, ?_, ?_⟩
    · change sp_dsGamma E τ₀ X ((a, c), 1) = sp_dsGamma E τ₀ X ((a, c), ((1 : ℝ) : ℂ))
      rw [Complex.ofReal_one]
    · rw [hKMap (a, c) hpW, hSp 1 ⟨zero_le_one, le_rfl⟩]

private theorem sp_double_shift_local_exists
    (hOde : T_holo_linear_ode_family)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a₀ : Point) (ha₀ : a₀ ∈ Metric.ball (0 : Point) ρ) :
    ∃ (δ : ℝ) (hMap : Point × Point → Point)
      (KMap : Point × Point → FullSpinGroup.Spin),
      0 < δ ∧
      Metric.ball a₀ δ ⊆ Metric.ball (0 : Point) ρ ∧
      AnalyticOnNhd ℂ hMap (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).1.val i j)
        (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p => (KMap p).2.val i j)
        (Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ)) ∧
      ∀ a ∈ Metric.ball a₀ δ, ∀ c ∈ Metric.ball (0 : Point) δ,
        IsDoubleShift h ρ E a c (hMap (a, c)) (KMap (a, c)) := by
  let gShift : Point → MetricField := fun a x => h (a + x)
  have hgShift : ∀ i j, AnalyticAt ℂ (fun y : Point × Point => gShift y.1 y.2 i j) (a₀, 0) := by
    intro i j
    have hadd : AnalyticAt ℂ (fun y : Point × Point => y.1 + y.2) (a₀, 0) :=
      analyticAt_fst.fun_add analyticAt_snd
    exact AnalyticAt.comp_of_eq (g := fun z : Point => h z i j)
      (f := fun y : Point × Point => y.1 + y.2)
      ((hh.2.2 a₀ ha₀).1 i j) hadd (add_zero a₀)
  have hdet0 : (gShift a₀ 0).det ≠ 0 := by
    change (h (a₀ + 0)).det ≠ 0
    rw [add_zero]
    exact (hh.2.2 a₀ ha₀).2.1
  obtain ⟨Y, U, X, V, r, rho, hr, hrho, _, _, hX, hV, hprop⟩ :=
    GenericAnalyticGeodesic.exists_analytic_geodesic gShift a₀ 0 0 hgShift hdet0
  let τ₀ : ℝ := r / 2
  have hτ₀_def : τ₀ = r / 2 := rfl
  have hτ₀_pos : 0 < τ₀ := half_pos hr
  have hτ₀_ne : (τ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ₀_pos)
  have hbase_mem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ((a₀, (0 : Point)), (τ₀ : ℂ) * (s : ℂ)) ∈
        Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖((a₀, (0 : Point)) - (a₀, (0 : Point)))‖ ‖(τ₀ : ℂ) * (s : ℂ) - 0‖ < r
    rw [sub_self, norm_zero, sub_zero, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ₀_pos, abs_of_nonneg hs.1]
    exact max_lt hr (by rw [hτ₀_def]; nlinarith [hs.2])
  have hbase_const : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      sp_dsGamma E τ₀ X ((a₀, 0), (s : ℂ)) = a₀ ∧
      sp_dsVel E τ₀ V ((a₀, 0), (s : ℂ)) = 0 := by
    intro s hs
    let y0 : GenericAnalyticGeodesic.Launch Point × ℂ := ((a₀, (0 : Point)), (τ₀ : ℂ) * (s : ℂ))
    let s1 : AnalyticRadialLift.Segment := ⟨1, zero_le_one, le_rfl⟩
    rcases hprop y0 (hbase_mem s hs) with
      ⟨_, _, hYs, hXV, _, _, _, _, _, _, _, hYuniq⟩
    have hzeroF : GenericAnalyticGeodesic.translatedVectorField gShift 0
        ((a₀, (0 : Point)), (0 : GenericAnalyticGeodesic.State)) = 0 := by
      apply Prod.ext
      · simp [GenericAnalyticGeodesic.translatedVectorField,
          GenericAnalyticGeodesic.vectorField]
      · funext m
        simp [GenericAnalyticGeodesic.translatedVectorField,
          GenericAnalyticGeodesic.vectorField, GenericAnalyticGeodesic.acceleration]
    have hEq0 : AnalyticNonlinearVolterraUniqueness.Equation
        (GenericAnalyticGeodesic.translatedVectorField gShift 0) 0 y0
        (ContinuousMap.const AnalyticRadialLift.Segment (0 : GenericAnalyticGeodesic.State)) := by
      intro u
      change (0 : GenericAnalyticGeodesic.State) =
        (0 : GenericAnalyticGeodesic.State) +
          ((τ₀ : ℂ) * (s : ℂ)) •
            ∫ _ : ℝ in (0 : ℝ)..(u : ℝ),
              GenericAnalyticGeodesic.translatedVectorField gShift 0
                ((a₀, (0 : Point)), (0 : GenericAnalyticGeodesic.State))
      simp [hzeroF]
    have hY0 : ContinuousMap.const AnalyticRadialLift.Segment
        (0 : GenericAnalyticGeodesic.State) = Y y0 :=
      hYuniq (ContinuousMap.const AnalyticRadialLift.Segment 0)
        (Metric.mem_ball_self hrho) hEq0
    have hone := hYs s1
    have hts : AnalyticVolterraCommonBall.timeScale s1 y0 = y0 := by
      apply Prod.ext
      · rfl
      · change (1 : ℂ) * _ = _
        exact one_mul _
    rw [hts] at hone
    have hU0_val : U y0 = 0 := by
      have h0 := congrArg (fun f : AnalyticNonlinearVolterra.Path GenericAnalyticGeodesic.State =>
        f s1) hY0
      exact hone.symm.trans h0.symm
    have hU0 : (X y0, V y0) = (0, 0) := by
      rw [hU0_val, Prod.fst_zero, Prod.snd_zero, zero_add] at hXV
      exact hXV
    have hX0_eq : X y0 = 0 := (Prod.mk.inj hU0).1
    have hV0_eq : V y0 = 0 := (Prod.mk.inj hU0).2
    have hvsc0 : sp_dsScaled E τ₀ (a₀, 0) = 0 := by simp [sp_dsScaled]
    refine ⟨?_, ?_⟩
    · change a₀ + X ((a₀, sp_dsScaled E τ₀ (a₀, 0)), (τ₀ : ℂ) * (s : ℂ)) = a₀
      rw [hvsc0]
      change a₀ + X y0 = a₀
      rw [hX0_eq, add_zero]
    · change (τ₀ : ℂ) • V ((a₀, sp_dsScaled E τ₀ (a₀, 0)), (τ₀ : ℂ) * (s : ℂ)) = 0
      rw [hvsc0]
      change (τ₀ : ℂ) • V y0 = 0
      rw [hV0_eq, smul_zero]
  have hloc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ ε > 0, ∀ p ∈ Metric.ball a₀ ε ×ˢ Metric.ball (0 : Point) ε,
        ∀ z ∈ Metric.ball (s : ℂ) ε,
          p.1 ∈ Metric.ball (0 : Point) ρ ∧
          ((p.1, sp_dsScaled E τ₀ p), (τ₀ : ℂ) * z) ∈
            Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r ∧
          sp_dsGamma E τ₀ X (p, z) ∈ Metric.ball (0 : Point) ρ ∧
          AnalyticAt ℂ (sp_dsGamma E τ₀ X) (p, z) ∧
          AnalyticAt ℂ (sp_dsAp h E τ₀ X V) (p, z) ∧ ‖sp_dsAp h E τ₀ X V (p, z)‖ ≤ 1 / 2 ∧
          AnalyticAt ℂ (sp_dsAm h E τ₀ X V) (p, z) ∧ ‖sp_dsAm h E τ₀ X V (p, z)‖ ≤ 1 / 2 :=
    fun s hs => sp_double_shift_point_nhd Λ h ρ E hh hE a₀ ha₀ r τ₀ X V hX hV s
      (hbase_mem s hs) (hbase_const s hs)
  choose εfun hεfun_pos hεfun using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆
      ⋃ s : Set.Icc (0 : ℝ) 1, Metric.ball (s.1 : ℝ) (εfun s.1 s.2) := by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hεfun_pos s hs)⟩
  obtain ⟨F_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc (0 : ℝ) 1 => Metric.ball s.1 (εfun s.1 s.2))
    (fun _ => Metric.isOpen_ball) hcov
  have hF_ne : F_fin.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0in := hF_cov h0mem
    simp [hempty] at h0in
  let δ : ℝ := (F_fin.image (fun s : Set.Icc (0 : ℝ) 1 => εfun s.1 s.2)).min'
    (hF_ne.image _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    exact hεfun_pos s.1 s.2
  have hδ_le : ∀ s ∈ F_fin, δ ≤ εfun s.1 s.2 := fun s hs =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
  have hunif : ∀ p ∈ Metric.ball a₀ δ ×ˢ Metric.ball (0 : Point) δ,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        p.1 ∈ Metric.ball (0 : Point) ρ ∧
        ((p.1, sp_dsScaled E τ₀ p), (τ₀ : ℂ) * (s : ℂ)) ∈
          Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r ∧
        sp_dsGamma E τ₀ X (p, (s : ℂ)) ∈ Metric.ball (0 : Point) ρ ∧
        AnalyticAt ℂ (sp_dsGamma E τ₀ X) (p, (s : ℂ)) ∧
        AnalyticAt ℂ (sp_dsAp h E τ₀ X V) (p, (s : ℂ)) ∧
        ‖sp_dsAp h E τ₀ X V (p, (s : ℂ))‖ ≤ 1 / 2 ∧
        AnalyticAt ℂ (sp_dsAm h E τ₀ X V) (p, (s : ℂ)) ∧
        ‖sp_dsAm h E τ₀ X V (p, (s : ℂ))‖ ≤ 1 / 2 := by
    intro p hp s hs
    have hmem := hF_cov hs
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, htF, hst⟩ := hmem
    have hle := hδ_le t htF
    have hp' : p ∈ Metric.ball a₀ (εfun t.1 t.2) ×ˢ Metric.ball (0 : Point) (εfun t.1 t.2) :=
      ⟨Metric.ball_subset_ball hle hp.1, Metric.ball_subset_ball hle hp.2⟩
    have hsz : (s : ℂ) ∈ Metric.ball (t.1 : ℂ) (εfun t.1 t.2) := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      rwa [Metric.mem_ball, Real.dist_eq] at hst
    exact hεfun t.1 t.2 p hp' (s : ℂ) hsz
  have hprop_sub : ∀ y ∈ Metric.ball ((a₀, (0 : Point)), (0 : ℂ)) r,
      X (y.1, 0) = 0 ∧ V (y.1, 0) = y.1.2 ∧
      HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
      HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
        (GenericAnalyticGeodesic.acceleration (fun a x => h (a + x)) y.1.1 (X y) (V y)) y.2 := by
    intro y hy
    rcases hprop y hy with ⟨_, _, _, _, _, _, _, hX0, hV0, hXd, hVd, _⟩
    exact ⟨hX0, hV0, hXd, hVd⟩
  obtain ⟨hMap, KMap, hrest⟩ := sp_double_shift_build_ode hOde Λ h ρ E hh hE a₀ r τ₀ δ
    hτ₀_ne hδ_pos X V hprop_sub hunif
  exact ⟨δ, hMap, KMap, hδ_pos, hrest⟩

/-! ### Part 7: Central element, spin pullback algebra, and inverse involution -/

private theorem sp_central_and_algebra (hKer : T_2_4_spin_lift_kernel) :
    FullSpinGroup.central ≠ 1 ∧
    FullSpinGroup.vectorMatrix FullSpinGroup.central = 1 ∧
    (∀ U : Spinor.FreeLists ℂ, spinPullbackFreeLists 1 U = U) ∧
    (∀ U : Spinor.FreeLists ℂ, spinPullbackFreeLists FullSpinGroup.central U = U) ∧
    (∀ (A B : FullSpinGroup.Spin) (U : Spinor.FreeLists ℂ),
      spinPullbackFreeLists B (spinPullbackFreeLists A U) =
        spinPullbackFreeLists (A * B) U) ∧
    (∀ (a : Point) (A : FullSpinGroup.Spin),
      inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2 = (a, A)) := by
  have h1 : ∀ U : Spinor.FreeLists ℂ, spinPullbackFreeLists 1 U = U := by
    intro U; funext r
    apply Prod.ext
    · change FiniteSpinCovariantAction.changedFrame 1 (r + 4) r (U r).1 = (U r).1
      rw [FiniteSpinCovariantAction.changedFrame_one, LinearMap.id_apply]
    · change FiniteSpinCovariantAction.changedFrame 1 r (r + 4) (U r).2 = (U r).2
      rw [FiniteSpinCovariantAction.changedFrame_one, LinearMap.id_apply]
  have hmul : ∀ (A B : FullSpinGroup.Spin) (U : Spinor.FreeLists ℂ),
      spinPullbackFreeLists B (spinPullbackFreeLists A U) =
        spinPullbackFreeLists (A * B) U := by
    intro A B U; funext r
    apply Prod.ext
    · change (FiniteSpinCovariantAction.changedFrame B (r + 4) r)
          (FiniteSpinCovariantAction.changedFrame A (r + 4) r (U r).1) =
        FiniteSpinCovariantAction.changedFrame (A * B) (r + 4) r (U r).1
      rw [FiniteSpinCovariantAction.changedFrame_mul]
      rfl
    · change (FiniteSpinCovariantAction.changedFrame B r (r + 4))
          (FiniteSpinCovariantAction.changedFrame A r (r + 4) (U r).2) =
        FiniteSpinCovariantAction.changedFrame (A * B) r (r + 4) (U r).2
      rw [FiniteSpinCovariantAction.changedFrame_mul]
      rfl
  have hcentral_pull : ∀ U : Spinor.FreeLists ℂ,
      spinPullbackFreeLists FullSpinGroup.central U = U := by
    intro U; funext r
    have hsym_neg (n : ℕ) (ψ : Spinor.symmetricForms ℂ n) :
        FiniteSpinCovariantAction.symmetricPullback
          (FullSpinGroup.spinorAction FullSpinGroup.minusIdentity).toLinearMap n ψ =
        ((-1 : ℂ) ^ n) • ψ := by
      apply Subtype.ext; apply MultilinearMap.ext; intro v
      change ψ.val (fun i => FullSpinGroup.spinorAction FullSpinGroup.minusIdentity (v i)) =
        ((-1 : ℂ) ^ n) * ψ.val v
      have hv : (fun i => FullSpinGroup.spinorAction FullSpinGroup.minusIdentity (v i)) =
          fun i => (-1 : ℂ) • v i := by
        funext i
        rw [hKer.2.2.2, neg_one_smul]
      rw [hv, MultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hact (n m : ℕ) (k : ℕ) (hnm : n + m = 2 * k) (T : Spinor.MixedInput ℂ n m) :
        FiniteSpinCovariantAction.changedFrame FullSpinGroup.central n m T = T := by
      have hlin : FiniteSpinCovariantAction.changedFrame FullSpinGroup.central n m =
          LinearMap.id := by
        apply TensorProduct.ext'
        intro ψ φ
        change FiniteSpinCovariantAction.mixedPullback
          (FullSpinGroup.spinorAction FullSpinGroup.minusIdentity).toLinearMap
          (FullSpinGroup.spinorAction FullSpinGroup.minusIdentity).toLinearMap n m (ψ ⊗ₜ[ℂ] φ) =
          ψ ⊗ₜ[ℂ] φ
        rw [FiniteSpinCovariantAction.mixedPullback_tmul, hsym_neg n ψ, hsym_neg m φ,
          TensorProduct.smul_tmul, smul_smul, ← pow_add, hnm, pow_mul]
        have hone : ((-1 : ℂ) ^ 2) ^ k = 1 := by norm_num
        rw [hone, one_smul]
      exact congrArg (fun L => L T) hlin
    apply Prod.ext
    · exact hact (r + 4) r (r + 2) (by omega) (U r).1
    · exact hact r (r + 4) (r + 2) (by omega) (U r).2
  have hinv_inv : ∀ (a : Point) (A : FullSpinGroup.Spin),
      inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2 = (a, A) := by
    intro a A
    simp only [inverseInstruction, inv_inv, map_neg, neg_neg]
    have hact : FullSpinGroup.vectorAction A (FullSpinGroup.vectorAction A⁻¹ a) = a := by
      change (FullSpinGroup.vectorAction A * FullSpinGroup.vectorAction A⁻¹) a = a
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact Prod.ext hact rfl
  exact ⟨FullSpinGroup.central_ne_one, FullSpinGroup.vectorMatrix_central,
    h1, hcentral_pull, hmul, hinv_inv⟩

theorem S_8_3_spin_transport_and_lift_v1_v1
    (hOde : T_holo_linear_ode_family)
    (hFlow : T_4_1_flow_uniqueness)
    (hKer : T_2_4_spin_lift_kernel) :
    T_8_3_spin_transport_and_lift_v1 := by
  exact ⟨sp_eta_skew_and_decomp, sp_spin_lift_unique, sp_transport_vector_and_unique,
    sp_geodesic_segment_unique hFlow, sp_radial_and_trivial_shifts,
    fun Λ h ρ E hh hE =>
      ⟨sp_double_shift_unique hFlow Λ h ρ E hh hE,
        sp_double_shift_local_exists hOde Λ h ρ E hh hE⟩,
    sp_central_and_algebra hKer⟩

end ProjectiveTwistorEinsteinGerms.Cards
