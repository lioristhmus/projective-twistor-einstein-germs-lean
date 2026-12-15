module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_3_record_flow_convergence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_adapted_coordinates_change
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticGeneratorUniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFlowPolynomialEvaluation
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalPolynomialCurveGenerator
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNormalGermUniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalOrderedCurvature
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_8_3_record_flow_readout_v1` (Section 8.3, Block SP Part 2)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: `unitStadium` geometry, `HPoint` algebra, and `recordEvaluation` helpers -/

private theorem rf_unitStadium_open (ε : ℝ) : IsOpen (unitStadium ε) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨s, hs, hzs⟩
  refine ⟨ε - ‖z - (s : ℂ)‖, sub_pos.mpr hzs, ?_⟩
  intro w hw
  refine ⟨s, hs, ?_⟩
  have hwz : ‖w - z‖ < ε - ‖z - (s : ℂ)‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have htri : ‖w - (s : ℂ)‖ ≤ ‖w - z‖ + ‖z - (s : ℂ)‖ := by
    have heq : w - (s : ℂ) = (w - z) + (z - (s : ℂ)) := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith

private theorem rf_unitStadium_convex (ε : ℝ) : Convex ℝ (unitStadium ε) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨s₁, hs₁, h₁⟩
  rcases hz₂ with ⟨s₂, hs₂, h₂⟩
  refine ⟨a * s₁ + b * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩, ?_⟩
  have hsub : (a • z₁ + b • z₂) - ((a * s₁ + b * s₂ : ℝ) : ℂ) =
      a • (z₁ - (s₁ : ℂ)) + b • (z₂ - (s₂ : ℂ)) := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [hsub]
  have hle : ‖a • (z₁ - (s₁ : ℂ)) + b • (z₂ - (s₂ : ℂ))‖ ≤
      a * ‖z₁ - (s₁ : ℂ)‖ + b * ‖z₂ - (s₂ : ℂ)‖ := by
    calc ‖a • (z₁ - (s₁ : ℂ)) + b • (z₂ - (s₂ : ℂ))‖
        ≤ ‖a • (z₁ - (s₁ : ℂ))‖ + ‖b • (z₂ - (s₂ : ℂ))‖ := norm_add_le _ _
      _ = |a| * ‖z₁ - (s₁ : ℂ)‖ + |b| * ‖z₂ - (s₂ : ℂ)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖z₁ - (s₁ : ℂ)‖ + b * ‖z₂ - (s₂ : ℂ)‖ := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlt1 : a * ‖z₁ - (s₁ : ℂ)‖ < a * ε := mul_lt_mul_of_pos_left h₁ ha_pos
    have hle2 : b * ‖z₂ - (s₂ : ℂ)‖ ≤ b * ε := mul_le_mul_of_nonneg_left h₂.le hb
    have hab_eps : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith

private theorem rf_unitStadium_preconnected (ε : ℝ) : IsPreconnected (unitStadium ε) :=
  (rf_unitStadium_convex ε).isPreconnected

private theorem rf_unitStadium_zero_mem {ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ unitStadium ε :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [Complex.ofReal_zero, sub_zero, norm_zero]; exact hε⟩

private theorem rf_unitStadium_one_mem {ε : ℝ} (hε : 0 < ε) : (1 : ℂ) ∈ unitStadium ε :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [Complex.ofReal_one, sub_self, norm_zero]; exact hε⟩

private theorem rf_unitStadium_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    unitStadium ε₁ ⊆ unitStadium ε₂ := by
  rintro z ⟨s, hs, hzs⟩
  exact ⟨s, hs, hzs.trans_le h⟩

private theorem rf_unitStadium_norm_lt {ε : ℝ} {w : ℂ} (hw : w ∈ unitStadium ε) :
    ‖w‖ < 1 + ε := by
  rcases hw with ⟨s, hs, hws⟩
  have htri : ‖w‖ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ)‖ := by
    have heq : w = (w - (s : ℂ)) + (s : ℂ) := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hs_norm : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  linarith

private theorem rf_unitStadium_symm {ε : ℝ} {w : ℂ} (hw : w ∈ unitStadium ε) :
    1 - w ∈ unitStadium ε := by
  rcases hw with ⟨s, hs, hws⟩
  refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have heq : (1 - w) - ((1 - s : ℝ) : ℂ) = -(w - (s : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq, norm_neg]
  exact hws

private theorem rf_HPoint_zero (p : FiniteCurvature.RecordPolynomial) :
    OriginalRecordPointHorizontal.HPoint (0 : Point) p = 0 := by
  simp only [OriginalRecordPointHorizontal.HPoint, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rfl

private theorem rf_HPoint_smul (c : ℂ) (a : Point) (p : FiniteCurvature.RecordPolynomial) :
    OriginalRecordPointHorizontal.HPoint (c • a) p =
      c • OriginalRecordPointHorizontal.HPoint a p := by
  simp only [OriginalRecordPointHorizontal.HPoint, Pi.smul_apply, smul_eq_mul,
    _root_.sum_apply, Derivation.smul_apply, mul_smul, Finset.smul_sum]

private theorem rf_HPoint_neg (a : Point) (p : FiniteCurvature.RecordPolynomial) :
    OriginalRecordPointHorizontal.HPoint (-a) p =
      -OriginalRecordPointHorizontal.HPoint a p := by
  simp only [OriginalRecordPointHorizontal.HPoint, Pi.neg_apply, _root_.sum_apply,
    Derivation.smul_apply, neg_smul, Finset.sum_neg_distrib]

private theorem rf_HPoint_cosmological_zero (a : Point) :
    OriginalRecordPointHorizontal.HPoint a FiniteCurvature.cosmologicalVariable = 0 := by
  simp only [OriginalRecordPointHorizontal.HPoint, _root_.sum_apply, Derivation.smul_apply,
    OriginalRecordHorizontal.HRecord_cosmologicalVariable, smul_zero, Finset.sum_const_zero]

private theorem rf_recordEval_plus (U : Spinor.FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    FiniteCurvature.recordEvaluation U Λ (FiniteCurvature.originalRecordVariable r (0, k)) =
      Spinor.mixedComponent ℂ (r + 4) r k.1 k.2 (U r).1 := by
  simp only [FiniteCurvature.recordEvaluation, FiniteCurvature.originalRecordVariable,
    MvPolynomial.aeval_X, FiniteCurvature.recordAssignment]
  rfl

private theorem rf_recordEval_minus (U : Spinor.FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    FiniteCurvature.recordEvaluation U Λ (FiniteCurvature.originalRecordVariable r (1, k)) =
      Spinor.mixedComponent ℂ r (r + 4) k.2 k.1 (U r).2 := by
  simp only [FiniteCurvature.recordEvaluation, FiniteCurvature.originalRecordVariable,
    MvPolynomial.aeval_X, FiniteCurvature.recordAssignment]
  rfl

private theorem rf_freeLists_eq_of_eval (Λ : ℂ) (U₁ U₂ : Spinor.FreeLists ℂ)
    (h : ∀ (r : ℕ) (q : FiniteCurvature.ProjectionRow r),
      FiniteCurvature.recordEvaluation U₁ Λ (FiniteCurvature.originalRecordVariable r q) =
      FiniteCurvature.recordEvaluation U₂ Λ (FiniteCurvature.originalRecordVariable r q)) :
    U₁ = U₂ := by
  funext r
  apply Prod.ext
  · apply Spinor.mixedComponent_ext
    intro i j
    have hij := h r (0, (i, j))
    rw [rf_recordEval_plus, rf_recordEval_plus] at hij
    exact hij
  · apply Spinor.mixedComponent_ext
    intro i j
    have hij := h r (1, (j, i))
    rw [rf_recordEval_minus, rf_recordEval_minus] at hij
    exact hij

private theorem rf_freeAction_inv (A : FullSpinGroup.Spin) (U : Spinor.FreeLists ℂ) :
    SameMetricRealPrefixSpinCandidate.freeAction A⁻¹ U = spinPullbackFreeLists A U := by
  funext r
  apply Prod.ext
  · simp only [SameMetricRealPrefixSpinCandidate.freeAction, spinPullbackFreeLists,
      FiniteSpinCovariantAction.active, inv_inv]
  · simp only [SameMetricRealPrefixSpinCandidate.freeAction, spinPullbackFreeLists,
      FiniteSpinCovariantAction.active, inv_inv]

private theorem rf_iteratedDeriv_const_succ (c : ℂ) :
    ∀ (n : ℕ) (z : ℂ), iteratedDeriv (n + 1) (fun _ : ℂ => c) z = 0 := by
  intro n
  induction n with
  | zero =>
    intro z
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 0 (fun _ : ℂ => c) =ᶠ[𝓝 z] (fun _ : ℂ => c) :=
      Filter.Eventually.of_forall (fun _ => by simp only [iteratedDeriv_zero])
    rw [heq.deriv_eq]
    exact (hasDerivAt_const z c).deriv
  | succ m ih =>
    intro z
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (m + 1) (fun _ : ℂ => c) =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℂ)) :=
      Filter.Eventually.of_forall (fun w => ih w)
    rw [heq.deriv_eq]
    exact (hasDerivAt_const z (0 : ℂ)).deriv

private theorem rf_analytic_const_of_deriv_zero {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hderiv : ∀ z ∈ U, HasDerivAt f 0 z) :
    ∀ z ∈ U, f z = f z₀ := by
  have hiter : ∀ n : ℕ, ∀ z ∈ U, iteratedDeriv n f z = if n = 0 then f z else 0 := by
    intro n
    induction n with
    | zero =>
      intro z _
      simp only [iteratedDeriv_zero, ↓reduceIte]
    | succ n ih =>
      intro z hz
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [iteratedDeriv_succ]
      cases n with
      | zero =>
        have heq : iteratedDeriv 0 f =ᶠ[𝓝 z] f :=
          Filter.Eventually.of_forall (fun _ => by simp only [iteratedDeriv_zero])
        rw [heq.deriv_eq, (hderiv z hz).deriv]
      | succ m =>
        have heq : iteratedDeriv (m + 1) f =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
          filter_upwards [hU.mem_nhds hz] with w hw
          have hm := ih w hw
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hm
          exact hm
        rw [heq.deriv_eq]
        exact (hasDerivAt_const z (0 : ℂ)).deriv
  have hjet : ∀ n : ℕ, iteratedDeriv n f z₀ = iteratedDeriv n (fun _ : ℂ => f z₀) z₀ := by
    intro n
    rw [hiter n z₀ hz₀]
    cases n with
    | zero => simp only [↓reduceIte, iteratedDeriv_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact (rf_iteratedDeriv_const_succ (f z₀) m z₀).symm
  have hev : f =ᶠ[𝓝 z₀] (fun _ : ℂ => f z₀) :=
    AnalyticGeneratorUniqueness.eventuallyEq_of_analytic_jets f (fun _ => f z₀) z₀
      (hf z₀ hz₀) analyticAt_const hjet
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hconn hz₀ hev

/-! ### Part 1: Horizontal record flow and source-arrow uniqueness -/

private theorem rf_flow_eval_poly_analytic (Λ : ℂ) (a : Point) (ε : ℝ)
    (X : ℂ → Spinor.FreeLists ℂ) (hX : IsHorizontalRecordFlowCurve Λ a ε X)
    (P : FiniteCurvature.RecordPolynomial) :
    AnalyticOnNhd ℂ (fun w => FiniteCurvature.recordEvaluation (X w) Λ P) (unitStadium ε) := by
  refine MvPolynomial.induction_on
    (motive := fun P => AnalyticOnNhd ℂ
      (fun w => FiniteCurvature.recordEvaluation (X w) Λ P) (unitStadium ε)) P ?_ ?_ ?_
  · intro c w _
    have hfun : (fun z => FiniteCurvature.recordEvaluation (X z) Λ (MvPolynomial.C c)) =
        fun _ => c := by
      funext z
      exact (FiniteCurvature.recordEvaluation (X z) Λ).commutes c
    rw [hfun]
    exact analyticAt_const
  · intro p q hp hq w hw
    have hfun : (fun z => FiniteCurvature.recordEvaluation (X z) Λ (p + q)) =
        fun z => FiniteCurvature.recordEvaluation (X z) Λ p +
          FiniteCurvature.recordEvaluation (X z) Λ q := by
      funext z
      exact map_add _ _ _
    rw [hfun]
    exact (hp w hw).fun_add (hq w hw)
  · intro p x hp w hw
    have hx : AnalyticAt ℂ (fun z => FiniteCurvature.recordEvaluation (X z) Λ (MvPolynomial.X x)) w := by
      rcases x with u | ⟨r, q⟩
      · cases u
        have hfun : (fun z => FiniteCurvature.recordEvaluation (X z) Λ
            (MvPolynomial.X (.inl ()))) = fun _ => Λ := by
          funext z
          simp only [FiniteCurvature.recordEvaluation, MvPolynomial.aeval_X,
            FiniteCurvature.recordAssignment]
        rw [hfun]
        exact analyticAt_const
      · exact hX.2.1 r q w hw
    have hfun : (fun z => FiniteCurvature.recordEvaluation (X z) Λ (p * MvPolynomial.X x)) =
        fun z => FiniteCurvature.recordEvaluation (X z) Λ p *
          FiniteCurvature.recordEvaluation (X z) Λ (MvPolynomial.X x) := by
      funext z
      exact map_mul _ _ _
    rw [hfun]
    exact (hp w hw).fun_mul hx

private theorem rf_flow_eval_poly_hasDerivAt (Λ : ℂ) (a : Point) (ε : ℝ)
    (X : ℂ → Spinor.FreeLists ℂ) (hX : IsHorizontalRecordFlowCurve Λ a ε X)
    (w : ℂ) (hw : w ∈ unitStadium ε) (P : FiniteCurvature.RecordPolynomial) :
    HasDerivAt (fun z => FiniteCurvature.recordEvaluation (X z) Λ P)
      (FiniteCurvature.recordEvaluation (X w) Λ (OriginalRecordPointHorizontal.HPoint a P)) w := by
  refine OriginalFlowPolynomialEvaluation.polynomial_hasDerivAt_of_variables
    (fun z => FiniteCurvature.recordEvaluation (X z) Λ)
    (OriginalRecordPointHorizontal.HPoint a) w ?_ P
  intro x
  rcases x with u | ⟨r, q⟩
  · cases u
    have hfun : (fun z => FiniteCurvature.recordEvaluation (X z) Λ
        (MvPolynomial.X (.inl ()))) = fun _ => Λ := by
      funext z
      simp only [FiniteCurvature.recordEvaluation, MvPolynomial.aeval_X,
        FiniteCurvature.recordAssignment]
    have hd : HasDerivAt (fun _ : ℂ => Λ) 0 w := hasDerivAt_const w Λ
    rw [← hfun] at hd
    apply hd.congr_deriv
    change (0 : ℂ) = FiniteCurvature.recordEvaluation (X w) Λ
      (OriginalRecordPointHorizontal.HPoint a FiniteCurvature.cosmologicalVariable)
    rw [rf_HPoint_cosmological_zero, map_zero]
  · exact hX.2.2 w hw r q

private theorem rf_flow_unique (Λ : ℂ) (a : Point) (ε₁ ε₂ : ℝ)
    (X₁ X₂ : ℂ → Spinor.FreeLists ℂ)
    (h₁ : IsHorizontalRecordFlowCurve Λ a ε₁ X₁)
    (h₂ : IsHorizontalRecordFlowCurve Λ a ε₂ X₂)
    (h0 : X₁ 0 = X₂ 0) :
    ∀ w ∈ unitStadium (min ε₁ ε₂), X₁ w = X₂ w := by
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min h₁.1 h₂.1
  have hsub₁ : unitStadium ε ⊆ unitStadium ε₁ := rf_unitStadium_mono (min_le_left _ _)
  have hsub₂ : unitStadium ε ⊆ unitStadium ε₂ := rf_unitStadium_mono (min_le_right _ _)
  have hEq := AnalyticGeneratorUniqueness.analytic_generator_family_unique
    (OriginalRecordPointHorizontal.HPoint a)
    (fun P z => FiniteCurvature.recordEvaluation (X₁ z) Λ P)
    (fun P z => FiniteCurvature.recordEvaluation (X₂ z) Λ P)
    (unitStadium ε) (rf_unitStadium_open ε) (rf_unitStadium_preconnected ε)
    (rf_unitStadium_zero_mem hε)
    (fun P => (rf_flow_eval_poly_analytic Λ a ε₁ X₁ h₁ P).mono hsub₁)
    (fun P => (rf_flow_eval_poly_analytic Λ a ε₂ X₂ h₂ P).mono hsub₂)
    (fun P w hw => rf_flow_eval_poly_hasDerivAt Λ a ε₁ X₁ h₁ w (hsub₁ hw) P)
    (fun P w hw => rf_flow_eval_poly_hasDerivAt Λ a ε₂ X₂ h₂ w (hsub₂ hw) P)
    (fun P => by rw [h0])
  intro w hw
  exact rf_freeLists_eq_of_eval Λ (X₁ w) (X₂ w)
    (fun r q => hEq (FiniteCurvature.originalRecordVariable r q) hw)

private theorem rf_sourceArrow_unique (Λ : ℂ) (U : Spinor.FreeLists ℂ) (a : Point)
    (A : FullSpinGroup.Spin) (V₁ V₂ : Spinor.FreeLists ℂ)
    (h₁ : IsSourceArrow Λ U a A V₁) (h₂ : IsSourceArrow Λ U a A V₂) :
    V₁ = V₂ := by
  rcases h₁ with ⟨ε₁, X₁, hX₁, h0₁, rfl⟩
  rcases h₂ with ⟨ε₂, X₂, hX₂, h0₂, rfl⟩
  have h1 : X₁ 1 = X₂ 1 :=
    rf_flow_unique Λ a ε₁ ε₂ X₁ X₂ hX₁ hX₂ (h0₁.trans h0₂.symm) 1
      (rf_unitStadium_one_mem (lt_min hX₁.1 hX₂.1))
  rw [h1]

/-! ### Part 2: Identity, central arrow, spin equivariance, and unconditional inverse -/

private theorem rf_sourceArrow_zero (Λ : ℂ) (U : Spinor.FreeLists ℂ) (A : FullSpinGroup.Spin) :
    IsSourceArrow Λ U 0 A (spinPullbackFreeLists A U) := by
  refine ⟨1, fun _ => U, ⟨zero_lt_one, ?_, ?_⟩, rfl, rfl⟩
  · intro r q _ _
    exact analyticAt_const
  · intro w _ r q
    have hd : HasDerivAt (fun _ : ℂ => FiniteCurvature.recordEvaluation U Λ
        (FiniteCurvature.originalRecordVariable r q)) 0 w := hasDerivAt_const w _
    apply hd.congr_deriv
    rw [rf_HPoint_zero, map_zero]

private theorem rf_spin_flow_pullback (Λ : ℂ) (a : Point) (ε : ℝ)
    (X : ℂ → Spinor.FreeLists ℂ) (B : FullSpinGroup.Spin)
    (hX : IsHorizontalRecordFlowCurve Λ a ε X) :
    IsHorizontalRecordFlowCurve Λ (FullSpinGroup.vectorAction B⁻¹ a) ε
      (fun z => spinPullbackFreeLists B (X z)) := by
  refine ⟨hX.1, ?_, ?_⟩
  · intro r q w hw
    rcases q with ⟨t, k⟩
    fin_cases t
    · change AnalyticAt ℂ (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (0, k))) w
      have hfun : (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (0, k))) =
          fun z => ∑ j : Fin ((r + 4) + 1) × Fin (r + 1),
            FiniteCurvature.recordEvaluation (X z) Λ
              (FiniteCurvature.originalRecordVariable r (0, j)) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ (r + 4) r (Pi.single j (1 : ℂ)) k := by
        funext z
        rw [rf_recordEval_plus, ← rf_freeAction_inv]
        change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2
            (FiniteSpinCovariantAction.active B⁻¹ (r + 4) r (X z r).1) = _
        rw [OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ (r + 4) r (X z r).1 k]
        apply Finset.sum_congr rfl; intro j _
        rw [rf_recordEval_plus]
      rw [hfun]
      apply Finset.analyticAt_fun_sum; intro j _
      exact (hX.2.1 r (0, j) w hw).fun_mul analyticAt_const
    · change AnalyticAt ℂ (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (1, k))) w
      have hfun : (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (1, k))) =
          fun z => ∑ j : Fin (r + 1) × Fin ((r + 4) + 1),
            FiniteCurvature.recordEvaluation (X z) Λ
              (FiniteCurvature.originalRecordVariable r (1, (j.2, j.1))) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ r (r + 4) (Pi.single j (1 : ℂ))
              (k.2, k.1) := by
        funext z
        rw [rf_recordEval_minus, ← rf_freeAction_inv]
        change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1
            (FiniteSpinCovariantAction.active B⁻¹ r (r + 4) (X z r).2) = _
        rw [OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ r (r + 4) (X z r).2 (k.2, k.1)]
        apply Finset.sum_congr rfl; intro j _
        rw [rf_recordEval_minus]
      rw [hfun]
      apply Finset.analyticAt_fun_sum; intro j _
      exact (hX.2.1 r (1, (j.2, j.1)) w hw).fun_mul analyticAt_const
  · intro w hw r q
    rcases q with ⟨t, k⟩
    fin_cases t
    · change HasDerivAt (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (0, k)))
        (FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X w)) Λ
          (OriginalRecordPointHorizontal.HPoint (FullSpinGroup.vectorAction B⁻¹ a)
            (FiniteCurvature.originalRecordVariable r (0, k)))) w
      have hfun : (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (0, k))) =
          fun z => ∑ j : Fin ((r + 4) + 1) × Fin (r + 1),
            FiniteCurvature.recordEvaluation (X z) Λ
              (FiniteCurvature.originalRecordVariable r (0, j)) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ (r + 4) r (Pi.single j (1 : ℂ)) k := by
        funext z
        rw [rf_recordEval_plus, ← rf_freeAction_inv]
        change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2
            (FiniteSpinCovariantAction.active B⁻¹ (r + 4) r (X z r).1) = _
        rw [OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ (r + 4) r (X z r).1 k]
        apply Finset.sum_congr rfl; intro j _
        rw [rf_recordEval_plus]
      rw [hfun]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (hX.2.2 w hw r (0, j)).mul_const
          (OriginalComplexSpinCandidate.recordAction B⁻¹ (r + 4) r (Pi.single j (1 : ℂ)) k))
      apply hd.congr_deriv
      calc ∑ j : Fin ((r + 4) + 1) × Fin (r + 1),
            FiniteCurvature.recordEvaluation (X w) Λ
              (OriginalRecordPointHorizontal.HPoint a
                (FiniteCurvature.originalRecordVariable r (0, j))) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ (r + 4) r (Pi.single j (1 : ℂ)) k
          = ∑ j : Fin ((r + 4) + 1) × Fin (r + 1),
            Spinor.mixedComponent ℂ (r + 4) r j.1 j.2
              (OriginalHorizontalQSpinCovariance.horizontalValue a (X w) Λ r).1 *
            OriginalComplexSpinCandidate.recordAction B⁻¹ (r + 4) r (Pi.single j (1 : ℂ)) k := by
            apply Finset.sum_congr rfl; intro j _
            rw [OriginalHorizontalQSpinCovariance.horizontalValue_plus_component]
        _ = Spinor.mixedComponent ℂ (r + 4) r k.1 k.2
            (FiniteSpinCovariantAction.active B⁻¹ (r + 4) r
              (OriginalHorizontalQSpinCovariance.horizontalValue a (X w) Λ r).1) :=
            (OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ (r + 4) r _ k).symm
        _ = Spinor.mixedComponent ℂ (r + 4) r k.1 k.2
            (OriginalHorizontalQSpinCovariance.horizontalValue
              (FullSpinGroup.vectorAction B⁻¹ a)
              (SameMetricRealPrefixSpinCandidate.freeAction B⁻¹ (X w)) Λ r).1 := by
            rw [OriginalHorizontalQSpinCovariance.horizontalValue_active]
        _ = FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X w)) Λ
            (OriginalRecordPointHorizontal.HPoint (FullSpinGroup.vectorAction B⁻¹ a)
              (FiniteCurvature.originalRecordVariable r (0, k))) := by
            rw [OriginalHorizontalQSpinCovariance.horizontalValue_plus_component, rf_freeAction_inv]
    · change HasDerivAt (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (1, k)))
        (FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X w)) Λ
          (OriginalRecordPointHorizontal.HPoint (FullSpinGroup.vectorAction B⁻¹ a)
            (FiniteCurvature.originalRecordVariable r (1, k)))) w
      have hfun : (fun z => FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X z)) Λ
          (FiniteCurvature.originalRecordVariable r (1, k))) =
          fun z => ∑ j : Fin (r + 1) × Fin ((r + 4) + 1),
            FiniteCurvature.recordEvaluation (X z) Λ
              (FiniteCurvature.originalRecordVariable r (1, (j.2, j.1))) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ r (r + 4) (Pi.single j (1 : ℂ))
              (k.2, k.1) := by
        funext z
        rw [rf_recordEval_minus, ← rf_freeAction_inv]
        change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1
            (FiniteSpinCovariantAction.active B⁻¹ r (r + 4) (X z r).2) = _
        rw [OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ r (r + 4) (X z r).2 (k.2, k.1)]
        apply Finset.sum_congr rfl; intro j _
        rw [rf_recordEval_minus]
      rw [hfun]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        (hX.2.2 w hw r (1, (j.2, j.1))).mul_const
          (OriginalComplexSpinCandidate.recordAction B⁻¹ r (r + 4) (Pi.single j (1 : ℂ))
            (k.2, k.1)))
      apply hd.congr_deriv
      calc ∑ j : Fin (r + 1) × Fin ((r + 4) + 1),
            FiniteCurvature.recordEvaluation (X w) Λ
              (OriginalRecordPointHorizontal.HPoint a
                (FiniteCurvature.originalRecordVariable r (1, (j.2, j.1)))) *
            OriginalComplexSpinCandidate.recordAction B⁻¹ r (r + 4) (Pi.single j (1 : ℂ))
              (k.2, k.1)
          = ∑ j : Fin (r + 1) × Fin ((r + 4) + 1),
            Spinor.mixedComponent ℂ r (r + 4) j.1 j.2
              (OriginalHorizontalQSpinCovariance.horizontalValue a (X w) Λ r).2 *
            OriginalComplexSpinCandidate.recordAction B⁻¹ r (r + 4) (Pi.single j (1 : ℂ))
              (k.2, k.1) := by
            apply Finset.sum_congr rfl; intro j _
            rw [← OriginalHorizontalQSpinCovariance.horizontalValue_minus_component a (X w) Λ r (j.2, j.1)]
        _ = Spinor.mixedComponent ℂ r (r + 4) k.2 k.1
            (FiniteSpinCovariantAction.active B⁻¹ r (r + 4)
              (OriginalHorizontalQSpinCovariance.horizontalValue a (X w) Λ r).2) :=
            (OriginalComplexSpinCandidate.recordAction_coordinates B⁻¹ r (r + 4) _ (k.2, k.1)).symm
        _ = Spinor.mixedComponent ℂ r (r + 4) k.2 k.1
            (OriginalHorizontalQSpinCovariance.horizontalValue
              (FullSpinGroup.vectorAction B⁻¹ a)
              (SameMetricRealPrefixSpinCandidate.freeAction B⁻¹ (X w)) Λ r).2 := by
            rw [OriginalHorizontalQSpinCovariance.horizontalValue_active]
        _ = FiniteCurvature.recordEvaluation (spinPullbackFreeLists B (X w)) Λ
            (OriginalRecordPointHorizontal.HPoint (FullSpinGroup.vectorAction B⁻¹ a)
              (FiniteCurvature.originalRecordVariable r (1, k))) := by
            rw [OriginalHorizontalQSpinCovariance.horizontalValue_minus_component, rf_freeAction_inv]

private theorem rf_flow_reverse (Λ : ℂ) (a : Point) (ε : ℝ)
    (X : ℂ → Spinor.FreeLists ℂ) (hX : IsHorizontalRecordFlowCurve Λ a ε X) :
    IsHorizontalRecordFlowCurve Λ (-a) ε (fun z => X (1 - z)) := by
  refine ⟨hX.1, ?_, ?_⟩
  · intro r q w hw
    have han : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.fun_sub analyticAt_id
    exact AnalyticAt.comp
      (g := fun z => FiniteCurvature.recordEvaluation (X z) Λ
        (FiniteCurvature.originalRecordVariable r q))
      (f := fun z : ℂ => 1 - z) (x := w)
      (hX.2.1 r q (1 - w) (rf_unitStadium_symm hw)) han
  · intro w hw r q
    have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) w := by
      have h := (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
      rw [zero_sub] at h
      exact h
    have hc := HasDerivAt.comp w (hX.2.2 (1 - w) (rf_unitStadium_symm hw) r q) hsub
    apply hc.congr_deriv
    rw [mul_neg_one, rf_HPoint_neg, map_neg]

private theorem rf_sourceArrow_inverse (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
    (h : IsSourceArrow Λ U a A V) :
    IsSourceArrow Λ V (inverseInstruction a A).1 (inverseInstruction a A).2 U := by
  rcases h with ⟨ε, X, hX, h0, rfl⟩
  have hY : IsHorizontalRecordFlowCurve Λ (-(FullSpinGroup.vectorAction A⁻¹ a)) ε
      (fun z => spinPullbackFreeLists A (X (1 - z))) :=
    rf_flow_reverse Λ (FullSpinGroup.vectorAction A⁻¹ a) ε
      (fun z => spinPullbackFreeLists A (X z))
      (rf_spin_flow_pullback Λ a ε X A hX)
  refine ⟨ε, fun z => spinPullbackFreeLists A (X (1 - z)), hY, ?_, ?_⟩
  · simp only [sub_zero]
  · simp only [sub_self, h0, inverseInstruction]
    rw [hSP1.2.2.2.2.2.2.2.2.2.2.1 A A⁻¹ U, mul_inv_cancel, hSP1.2.2.2.2.2.2.2.2.1 U]

/-! ### Part 3: Moving-point spin-frame reading and pullback identification -/

private theorem rf_riemannJet_germ_congr (g₁ g₂ : MetricField) (x : Point)
    (hg : g₁ =ᶠ[𝓝 x] g₂) (r : ℕ) :
    ActualFullRiemannJets.riemannJet g₁ r =ᶠ[𝓝 x] ActualFullRiemannJets.riemannJet g₂ r := by
  have hfirst : ∀ᶠ y in 𝓝 x, metricFirst g₁ y = metricFirst g₂ y := by
    filter_upwards [hg.eventually_nhds] with y hy
    funext a b c
    exact ActualCoordinateCalculus.coordPartial_congr
      (hy.mono fun z hz => congrArg (fun M : Matrix Index Index ℂ => M b c) hz) a
  have hconn : ∀ᶠ y in 𝓝 x,
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y =
      connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) y := by
    filter_upwards [hg, hfirst] with y hy hfy
    funext a b m
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hy, hfy]
  induction r with
  | zero =>
    filter_upwards [hg, hconn, hconn.eventually_nhds] with y hy hcy hcy_nhds
    funext v
    change curvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) =
      curvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
    unfold curvature raisedCurvature
    rw [hy]
    apply Finset.sum_congr rfl; intro m _
    congr 1
    have hp1 : coordPartial (v (.inr 0))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 1)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 0))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 1)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    have hp2 : coordPartial (v (.inr 1))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 0)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 1))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 0)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    rw [hp1, hp2, hcy]
  | succ r ih =>
    filter_upwards [hconn, ih, ih.eventually_nhds] with y hcy hry hry_nhds
    funext v
    change CoordinateCovariantJets.step g₁
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        (ActualFullRiemannJets.riemannJet g₁ r) y v =
      CoordinateCovariantJets.step g₂
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        (ActualFullRiemannJets.riemannJet g₂ r) y v
    unfold CoordinateCovariantJets.step
    have hp := ActualCoordinateCalculus.coordPartial_congr
      (hry_nhds.mono fun z hz => congrFun hz (CoordinateCovariantJets.tail v)) (v (.inl 0))
    rw [hp, hcy, hry]

private theorem rf_germRecordPair_germ_congr (Λ : ℂ) (g₁ g₂ : MetricField)
    (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    germRecordPair Λ g₁ = germRecordPair Λ g₂ := by
  funext r
  have hfam : ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₁) 0 =
      ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₂) 0 := by
    unfold ActualPointMarkedScalarProjection.framedFamily
    congr 1
    funext k
    congr 1
    funext D a b c d
    rw [(rf_riemannJet_germ_congr g₁ g₂ 0 hg k).self_of_nhds]
  unfold germRecordPair
  rw [hfam]

private def rf_matrixEquiv (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    Point ≃ₗ[ℂ] Point :=
  LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.toLin'_one])

private theorem rf_matrixEquiv_frameMatrix (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    ActualPointMarkedContraction.frameMatrix (rf_matrixEquiv M hdet) = M := by
  change LinearMap.toMatrix' (Matrix.toLin' M) = M
  exact LinearMap.toMatrix'_toLin' M

private theorem rf_matrixEquiv_toCLM (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    (rf_matrixEquiv M hdet).toContinuousLinearEquiv.toContinuousLinearMap =
      (Matrix.toLin' M).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro v; rfl

private theorem rf_matrixEquiv_basis (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0) :
    (fun i : Index => rf_matrixEquiv M hdet (Pi.single i (1 : ℂ))) = fun i p => M p i := by
  funext i p
  change (M.mulVec (Pi.single i (1 : ℂ))) p = M p i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem rf_framedFamily_eq_matrixFramedRaw (M : Matrix Index Index ℂ) (hdet : M.det ≠ 0)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) :
    ActualPointMarkedScalarProjection.framedFamily (rf_matrixEquiv M hdet) J x =
      matrixFramedRaw M J x := by
  unfold ActualPointMarkedScalarProjection.framedFamily matrixFramedRaw
  congr 1
  funext r
  congr 1
  funext D a b c d
  rw [rf_matrixEquiv_basis M hdet]

private theorem rf_germRecordPairAt_origin (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (hE : IsRadialFrameOn h ρ E) :
    germRecordPairAt Λ h E 0 1 = germRecordPair Λ h := by
  funext r
  unfold germRecordPairAt germRecordPairAtMatrix germRecordPair
  congr 1
  have hM : E 0 * FullSpinGroup.vectorMatrix 1 = 1 := by
    rw [hE.1, FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
  rw [hM]
  unfold matrixFramedRaw ActualPointMarkedScalarProjection.framedFamily
  congr 1
  funext k
  congr 1
  funext D a b c d
  have h1 : (fun i p : Index => (1 : Matrix Index Index ℂ) p i) =
      fun i : Index => (LinearEquiv.refl ℂ Point) (Pi.single i (1 : ℂ)) := by
    funext i p
    simp only [Matrix.one_apply, LinearEquiv.refl_apply, Pi.single_apply, eq_comm]
  rw [h1]

private theorem rf_frame_spin_gram_det
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin) :
    (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a * (E a * FullSpinGroup.vectorMatrix A) = metric ∧
    (E a * FullSpinGroup.vectorMatrix A).det ≠ 0 := by
  have hAgram : (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A = metric := by
    have hg := FiniteSpinOriginalSourceProjection.vectorAction_gram A
    rwa [FiniteSpinOriginalSourceProjection.frameMatrix_vectorAction] at hg
  have hgram : (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a *
      (E a * FullSpinGroup.vectorMatrix A) = metric := by
    calc (E a * FullSpinGroup.vectorMatrix A)ᵀ * h a * (E a * FullSpinGroup.vectorMatrix A)
        = (FullSpinGroup.vectorMatrix A)ᵀ * ((E a)ᵀ * h a * E a) *
            FullSpinGroup.vectorMatrix A := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A := by
          rw [(hE.2 a ha).2.1]
      _ = metric := hAgram
  have hdet_metric : metric.det ≠ 0 := by
    have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
    rw [← hh.2.1]
    exact (hh.2.2 0 h0).2.1
  have hdet : (E a * FullSpinGroup.vectorMatrix A).det ≠ 0 := by
    have hmul := congrArg Matrix.det hgram
    simp only [Matrix.det_mul, Matrix.det_transpose] at hmul
    intro hzero
    rw [Matrix.det_mul] at hzero
    rw [hzero, zero_mul, mul_zero] at hmul
    exact hdet_metric hmul.symm
  exact ⟨hgram, hdet⟩

private theorem rf_vectorAction_eq_mulVec (A : FullSpinGroup.Spin) (y : Point) :
    FullSpinGroup.vectorAction A y = (FullSpinGroup.vectorMatrix A).mulVec y := by
  have hy : y = ∑ i : Index, y i • Pi.single i (1 : ℂ) := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  funext p
  conv_lhs => rw [hy]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    FiniteSpinOriginalSourceProjection.vectorAction_basis_entry, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem rf_germRecordPair_pullback_eq_at
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin)
    (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = a)
    (hDχ : HasFDerivAt χ
      (Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) :
    germRecordPair Λ (ActualNonlinearMetricPullback.pullback χ h) =
      germRecordPairAt Λ h E a A := by
  obtain ⟨hgram, hdet⟩ := rf_frame_spin_gram_det Λ h ρ E hh hE a ha A
  let M : Matrix Index Index ℂ := E a * FullSpinGroup.vectorMatrix A
  let EM : Point ≃ₗ[ℂ] Point := rf_matrixEquiv M hdet
  have hDM : HasFDerivAt χ EM.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [rf_matrixEquiv_toCLM]
    exact hDχ
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix EM).transpose * h a *
      ActualMarkedMetricTaylor.frameMatrix EM = metric := by
    change (ActualPointMarkedContraction.frameMatrix EM).transpose * h a *
      ActualPointMarkedContraction.frameMatrix EM = metric
    rw [rf_matrixEquiv_frameMatrix]
    exact hgram
  have hsym : ∀ᶠ y in 𝓝 a, ∀ i j, h y i j = h y j i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hdp : (ActualNonlinearMetricPullback.pullback χ h 0).det ≠ 0 :=
    ActualNonlinearMetricPullback.pullback_origin_det_ne_zero χ h a EM hχ0 hDM hG0
  have hjet (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
      ActualFullRiemannJets.riemannJet (ActualNonlinearMetricPullback.pullback χ h) k 0 v =
        FrameContraction.transform (fun i p => M p i) (ActualFullRiemannJets.riemannJet h k a) v := by
    rw [ActualFullJetCoordinateNaturality.riemannJet_marked_origin χ h a hχ hχ0
      (hh.2.2 a ha).1 hsym hdp EM hDM k v, rf_matrixEquiv_basis]
  funext r
  unfold germRecordPair germRecordPairAt germRecordPairAtMatrix
  congr 1
  unfold ActualPointMarkedScalarProjection.framedFamily matrixFramedRaw
  congr 1
  funext k
  congr 1
  funext D b c d e
  simp only [LinearEquiv.refl_apply]
  rw [FrameContraction.transform_identity]
  exact hjet k (Sum.elim D ![b, c, d, e])

private theorem rf_germRecordPairAt_spin
    (h24 : T_2_4_adapted_coordinates_change)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin) :
    germRecordPairAt Λ h E a A = spinPullbackFreeLists A (germRecordPairAt Λ h E a 1) := by
  obtain ⟨hgram1, hdet1⟩ := rf_frame_spin_gram_det Λ h ρ E hh hE a ha 1
  have hE1 : E a * FullSpinGroup.vectorMatrix 1 = E a := by
    rw [FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
  rw [hE1] at hgram1 hdet1
  let φ : Point → Point := fun y => a + (E a).mulVec y
  let E1 : Point ≃ₗ[ℂ] Point := rf_matrixEquiv (E a) hdet1
  have hφ_an : AnalyticAt ℂ φ 0 :=
    analyticAt_const.fun_add ((Matrix.toLin' (E a)).toContinuousLinearMap.analyticAt 0)
  have hφ0 : φ 0 = a := by simp only [φ, Matrix.mulVec_zero, add_zero]
  have hDφ : HasFDerivAt φ (Matrix.toLin' (E a)).toContinuousLinearMap 0 := by
    have hd := ((Matrix.toLin' (E a)).toContinuousLinearMap.hasFDerivAt (x := (0 : Point))).const_add a
    exact hd
  have hDφE : HasFDerivAt φ E1.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [rf_matrixEquiv_toCLM]; exact hDφ
  have hsym : ∀ᶠ y in 𝓝 a, ∀ i j, h y i j = h y j i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hG0 : (ActualMarkedMetricTaylor.frameMatrix E1).transpose * h a *
      ActualMarkedMetricTaylor.frameMatrix E1 = metric := by
    change (ActualPointMarkedContraction.frameMatrix E1).transpose * h a *
      ActualPointMarkedContraction.frameMatrix E1 = metric
    rw [rf_matrixEquiv_frameMatrix]; exact hgram1
  have hdp : (ActualNonlinearMetricPullback.pullback φ h 0).det ≠ 0 :=
    ActualNonlinearMetricPullback.pullback_origin_det_ne_zero φ h a E1 hφ0 hDφE hG0
  have hφ_ein : IsMarkedEinsteinGerm Λ (ActualNonlinearMetricPullback.pullback φ h) := by
    have hT : Tendsto φ (𝓝 (0 : Point)) (𝓝 a) := by
      have ht := hφ_an.continuousAt.tendsto
      rw [hφ0] at ht
      exact ht
    have hha : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (φ 0) := by
      rw [hφ0]; exact (hh.2.2 a ha).1
    have hsym' : ∀ᶠ y in 𝓝 (φ 0), ∀ p q, h y p q = h y q p := by
      rw [hφ0]; exact hsym
    refine ⟨ActualNonlinearMetricPullback.pullback_analytic φ hφ_an h a hφ0 (hh.2.2 a ha).1,
      ActualNonlinearMetricPullback.pullback_symmetric_germ φ hφ_an h a hφ0 hsym,
      ActualNonlinearMetricPullback.pullback_origin φ h a E1 hφ0 hDφE hG0, ?_⟩
    filter_upwards [ActualDoubleCovariantNaturality.coordinate_hypotheses φ h 0 hφ_an hha hsym' hdp,
      hT.eventually (Metric.isOpen_ball.mem_nhds ha)] with y hy hyb
    exact fun b c => ActualRicciCoordinateNaturality.einstein_pullback φ h y
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 Λ (hh.2.2 (φ y) hyb).2.2.2.1 b c
  have hrec1 : germRecordPair Λ (ActualNonlinearMetricPullback.pullback φ h) =
      germRecordPairAt Λ h E a 1 := by
    apply rf_germRecordPair_pullback_eq_at Λ h ρ E hh hE a ha 1 φ hφ_an hφ0
    rw [hE1]
    exact hDφ
  let ψ : Point → Point := fun y => a + (E a * FullSpinGroup.vectorMatrix A).mulVec y
  have hψ_eq : (fun y => φ (FullSpinGroup.vectorAction A y)) = ψ := by
    funext y
    change a + (E a).mulVec (FullSpinGroup.vectorAction A y) =
      a + (E a * FullSpinGroup.vectorMatrix A).mulVec y
    rw [rf_vectorAction_eq_mulVec, Matrix.mulVec_mulVec]
  have hψ_an : AnalyticAt ℂ ψ 0 :=
    analyticAt_const.fun_add
      ((Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.analyticAt 0)
  have hψ0 : ψ 0 = a := by simp only [ψ, Matrix.mulVec_zero, add_zero]
  have hDψ : HasFDerivAt ψ
      (Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 :=
    ((Matrix.toLin' (E a * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.hasFDerivAt
      (x := (0 : Point))).const_add a
  have hrecA : germRecordPair Λ (ActualNonlinearMetricPullback.pullback ψ h) =
      germRecordPairAt Λ h E a A :=
    rf_germRecordPair_pullback_eq_at Λ h ρ E hh hE a ha A ψ hψ_an hψ0 hDψ
  have hcomp_germ : ActualNonlinearMetricPullback.pullback ψ h =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback (⇑(FullSpinGroup.vectorAction A))
        (ActualNonlinearMetricPullback.pullback φ h) := by
    have hAa : AnalyticAt ℂ (⇑(FullSpinGroup.vectorAction A)) 0 :=
      (FullSpinGroup.vectorAction A).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0
    have hAT : Tendsto (⇑(FullSpinGroup.vectorAction A)) (𝓝 (0 : Point)) (𝓝 0) := by
      have ht := hAa.continuousAt.tendsto
      rw [map_zero] at ht
      exact ht
    filter_upwards [hAa.eventually_analyticAt, hAT.eventually hφ_an.eventually_analyticAt]
      with y h1y h2y
    rw [← hψ_eq]
    exact OriginalAnalyticFormalRealization.pullback_comp
      (⇑(FullSpinGroup.vectorAction A)) φ h y h1y.differentiableAt h2y.differentiableAt
  have h24_rec := ((h24 Λ A (ActualNonlinearMetricPullback.pullback φ h)
    (ActualNonlinearMetricPullback.pullback φ h)).1 hφ_ein).2
  rw [← hrecA, rf_germRecordPair_germ_congr Λ _ _ hcomp_germ]
  funext r
  apply Prod.ext
  · change germPlusRecord Λ _ r =
      FiniteSpinCovariantAction.changedFrame A (r + 4) r (germRecordPairAt Λ h E a 1 r).1
    rw [(h24_rec r).1, ← hrec1]
    rfl
  · change germMinusRecord Λ _ r =
      FiniteSpinCovariantAction.changedFrame A r (r + 4) (germRecordPairAt Λ h E a 1 r).2
    rw [(h24_rec r).2, ← hrec1]
    rfl

/-! ### Part 4: Moving-point horizontal record flow readout (`T_8_3_record_flow_readout`) -/

private theorem rf_chiralCoord_analyticAt {r : ℕ} (neg : Bool)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex)
    (J : ℂ → HighestCurvature.Jet r) (w : ℂ)
    (hJ : ∀ v a b c d, AnalyticAt ℂ (fun z => J z v a b c d) w) :
    AnalyticAt ℂ (fun z => FiniteCurvature.chiralCoordinate neg u p (J z)) w := by
  cases neg
  · change AnalyticAt ℂ (fun z => -(1 / 4 : ℂ) *
      ∑ a', ∑ b', ∑ c', ∑ d',
        (epsilonUpper a' b' * epsilonUpper c' d') *
          J z (fun i => (u (.inl i), p i))
            (u (.inr 0), a') (u (.inr 1), b') (u (.inr 2), c') (u (.inr 3), d')) w
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum; intro a' _
    apply Finset.analyticAt_fun_sum; intro b' _
    apply Finset.analyticAt_fun_sum; intro c' _
    apply Finset.analyticAt_fun_sum; intro d' _
    exact analyticAt_const.fun_mul (hJ _ _ _ _ _)
  · change AnalyticAt ℂ (fun z => -(1 / 4 : ℂ) *
      ∑ a', ∑ b', ∑ c', ∑ d',
        (epsilonUpper a' b' * epsilonUpper c' d') *
          J z (fun i => (p i, u (.inl i)))
            (a', u (.inr 0)) (b', u (.inr 1)) (c', u (.inr 2)) (d', u (.inr 3))) w
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum; intro a' _
    apply Finset.analyticAt_fun_sum; intro b' _
    apply Finset.analyticAt_fun_sum; intro c' _
    apply Finset.analyticAt_fun_sum; intro d' _
    exact analyticAt_const.fun_mul (hJ _ _ _ _ _)

private theorem rf_projCoord_analyticAt {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1))
    (J : ℂ → HighestCurvature.Jet r) (w : ℂ)
    (hJ : ∀ v a b c d, AnalyticAt ℂ (fun z => J z v a b c d) w) :
    AnalyticAt ℂ (fun z => FiniteCurvature.projectionCoordinate neg k (J z)) w := by
  have hfun : (fun z => FiniteCurvature.projectionCoordinate neg k (J z)) =
      fun z => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
          FiniteCurvature.chiralCoordinate neg
            (HighestSpinor.canonical k.1 ∘ σ) (Spinor.canonicalSlots k.2 ∘ τ) (J z) := by
    funext z
    simp only [FiniteCurvature.projectionCoordinate, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul]
  rw [hfun]
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum; intro σ _
  apply Finset.analyticAt_fun_sum; intro τ _
  exact rf_chiralCoord_analyticAt neg _ _ J w hJ

private theorem rf_chiralCoord_hasDerivAt {r : ℕ} (neg : Bool)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex)
    (J : ℂ → HighestCurvature.Jet r) (dJ : HighestCurvature.Jet r) (w : ℂ)
    (hJ : ∀ v a b c d, HasDerivAt (fun z => J z v a b c d) (dJ v a b c d) w) :
    HasDerivAt (fun z => FiniteCurvature.chiralCoordinate neg u p (J z))
      (FiniteCurvature.chiralCoordinate neg u p dJ) w := by
  cases neg
  · have hfun (F : HighestCurvature.Jet r) :
        FiniteCurvature.chiralCoordinate false u p F =
          -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
            (epsilonUpper a' b' * epsilonUpper c' d') *
              F (fun i => (u (.inl i), p i))
                (u (.inr 0), a') (u (.inr 1), b') (u (.inr 2), c') (u (.inr 3), d') := by
      simp only [FiniteCurvature.chiralCoordinate, Bool.false_eq_true, ↓reduceIte,
        LinearMap.smul_apply, LinearMap.sum_apply, FiniteCurvature.coordinate,
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    simp_rw [hfun]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum; intro a' _
    apply HasDerivAt.fun_sum; intro b' _
    apply HasDerivAt.fun_sum; intro c' _
    apply HasDerivAt.fun_sum; intro d' _
    exact (hJ _ _ _ _ _).const_mul _
  · have hfun (F : HighestCurvature.Jet r) :
        FiniteCurvature.chiralCoordinate true u p F =
          -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
            (epsilonUpper a' b' * epsilonUpper c' d') *
              F (fun i => (p i, u (.inl i)))
                (a', u (.inr 0)) (b', u (.inr 1)) (c', u (.inr 2)) (d', u (.inr 3)) := by
      simp only [FiniteCurvature.chiralCoordinate, ↓reduceIte,
        LinearMap.smul_apply, LinearMap.sum_apply, FiniteCurvature.coordinate,
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    simp_rw [hfun]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum; intro a' _
    apply HasDerivAt.fun_sum; intro b' _
    apply HasDerivAt.fun_sum; intro c' _
    apply HasDerivAt.fun_sum; intro d' _
    exact (hJ _ _ _ _ _).const_mul _

private theorem rf_projCoord_hasDerivAt {r : ℕ} (neg : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1))
    (J : ℂ → HighestCurvature.Jet r) (dJ : HighestCurvature.Jet r) (w : ℂ)
    (hJ : ∀ v a b c d, HasDerivAt (fun z => J z v a b c d) (dJ v a b c d) w) :
    HasDerivAt (fun z => FiniteCurvature.projectionCoordinate neg k (J z))
      (FiniteCurvature.projectionCoordinate neg k dJ) w := by
  have hfun (F : HighestCurvature.Jet r) :
      FiniteCurvature.projectionCoordinate neg k F =
        (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
          ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
            FiniteCurvature.chiralCoordinate neg
              (HighestSpinor.canonical k.1 ∘ σ) (Spinor.canonicalSlots k.2 ∘ τ) F := by
    simp only [FiniteCurvature.projectionCoordinate, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul]
  simp_rw [hfun]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum; intro σ _
  apply HasDerivAt.fun_sum; intro τ _
  exact rf_chiralCoord_hasDerivAt neg _ _ J dJ w hJ

private theorem rf_recordEval_at_eq_proj (Λ : ℂ) (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (x : Point) (r : ℕ)
    (t : Fin 2) (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    FiniteCurvature.recordEvaluation (germRecordPairAt Λ h E x 1) Λ
        (FiniteCurvature.originalRecordVariable r (t, k)) =
      FiniteCurvature.projectionCoordinate (t != 0) k
        (fun D b c d e =>
          FrameContraction.transform (fun i p => E x p i)
            (ActualFullRiemannJets.riemannJet h r x) (Sum.elim D ![b, c, d, e])) -
      FiniteCurvature.projectionCoordinate (t != 0) k (FiniteCurvature.scalarJet r Λ) := by
  have hM : E x * FullSpinGroup.vectorMatrix 1 = E x := by
    rw [FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
  have hat : FiniteCurvature.atOrderJet r
      (matrixFramedRaw (E x) (ActualFullRiemannJets.riemannJet h) x) =
      fun D b c d e => FrameContraction.transform (fun i p => E x p i)
        (ActualFullRiemannJets.riemannJet h r x) (Sum.elim D ![b, c, d, e]) := by
    funext D b c d e
    simp only [FiniteCurvature.atOrderJet, matrixFramedRaw, TensorCurvature.rawOfFamily_ofFn,
      TensorCurvature.components_tensor]
  fin_cases t
  · change FiniteCurvature.recordEvaluation (germRecordPairAt Λ h E x 1) Λ
        (FiniteCurvature.originalRecordVariable r (0, k)) = _
    rw [rf_recordEval_plus]
    change Spinor.mixedComponent ℂ (r + 4) r k.1 k.2
        (FiniteCurvature.sourceProjection r Λ
          (matrixFramedRaw (E x * FullSpinGroup.vectorMatrix 1)
            (ActualFullRiemannJets.riemannJet h) x)).1 = _
    rw [hM, FiniteCurvature.sourceProjection, hat,
      ← FiniteCurvature.coefficientMap_projection_plus, map_sub]
    rfl
  · change FiniteCurvature.recordEvaluation (germRecordPairAt Λ h E x 1) Λ
        (FiniteCurvature.originalRecordVariable r (1, k)) = _
    rw [rf_recordEval_minus]
    change Spinor.mixedComponent ℂ r (r + 4) k.2 k.1
        (FiniteCurvature.sourceProjection r Λ
          (matrixFramedRaw (E x * FullSpinGroup.vectorMatrix 1)
            (ActualFullRiemannJets.riemannJet h) x)).2 = _
    rw [hM, FiniteCurvature.sourceProjection, hat,
      ← FiniteCurvature.coefficientMap_projection_minus, map_sub]
    rfl

private theorem rf_frameCovariantDeriv_radial_zero (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (w : ℂ) (hw : w • a ∈ Metric.ball (0 : Point) ρ) (m k : Index) :
    frameCovariantDeriv h E (w • a) a m k = 0 := by
  have hnonzero (z : ℂ) (hz0 : z ≠ 0) (hz : z • a ∈ Metric.ball (0 : Point) ρ) :
      frameCovariantDeriv h E (z • a) a m k = 0 := by
    have hrad := (hE.2 (z • a) hz).2.2 m k
    have hlin : fderiv ℂ (fun y => E y m k) (z • a) (z • a) +
        ∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (z • a) p q m * (z • a) p * E (z • a) q k =
        z * frameCovariantDeriv h E (z • a) a m k := by
      unfold frameCovariantDeriv
      rw [map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      change connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          (z • a) p q m * (z * a p) * E (z • a) q k = _
      ring
    rw [hlin] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left hz0
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (0 : Point) ∈ Metric.ball (0 : Point) ρ := Metric.mem_ball_self hh.1
    let g : ℂ → ℂ := fun z => frameCovariantDeriv h E (z • a) a m k
    have hlin_an : AnalyticAt ℂ (fun z : ℂ => z • a) 0 :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight a).analyticAt 0
    have hf1 : AnalyticAt ℂ (fun z : ℂ => fderiv ℂ (fun y => E y m k) (z • a) a) 0 := by
      have hfd : AnalyticAt ℂ (fun y : Point => fderiv ℂ (fun u => E u m k) y) 0 :=
        ((hE.2 0 h0).1 m k).fderiv
      have happ : AnalyticAt ℂ (fun y : Point => fderiv ℂ (fun u => E u m k) y a) 0 :=
        AnalyticAt.comp (f := fun y : Point => fderiv ℂ (fun u => E u m k) y) (x := (0 : Point))
          ((ContinuousLinearMap.apply ℂ ℂ a).analyticAt _) hfd
      exact AnalyticAt.comp_of_eq (g := fun y : Point => fderiv ℂ (fun u => E u m k) y a)
        (f := fun z : ℂ => z • a) (x := (0 : ℂ)) happ hlin_an (zero_smul _ _)
    have hf2 : AnalyticAt ℂ (fun z : ℂ =>
        ∑ p : Index, ∑ q : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            (z • a) p q m * a p * E (z • a) q k) 0 := by
      apply Finset.analyticAt_fun_sum; intro p _
      apply Finset.analyticAt_fun_sum; intro q _
      have hc := AnalyticAt.comp_of_eq
        (g := fun y : Point =>
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y p q m)
        (f := fun z : ℂ => z • a) (x := (0 : ℂ))
        (ActualMetricCovariantSlotCommutator.analyticAt_connection h 0 (hh.2.2 0 h0).1
          (hh.2.2 0 h0).2.1 p q m) hlin_an (zero_smul _ _)
      have hEan := AnalyticAt.comp_of_eq
        (g := fun y : Point => E y q k) (f := fun z : ℂ => z • a) (x := (0 : ℂ))
        ((hE.2 0 h0).1 q k) hlin_an (zero_smul _ _)
      exact (hc.fun_mul analyticAt_const).fun_mul hEan
    have hg_cont : ContinuousAt g 0 := (hf1.fun_add hf2).continuousAt
    let c : ℝ := ρ / (2 * (‖a‖ + 1))
    have hc_pos : 0 < c := div_pos hh.1 (by positivity)
    let seq : ℕ → ℂ := fun n => (((c / ((n : ℝ) + 1)) : ℝ) : ℂ)
    have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hcomp
      exact hcomp
    have hseq_zero : ∀ n : ℕ, g (seq n) = 0 := by
      intro n
      have hpos : 0 < c / ((n : ℝ) + 1) := div_pos hc_pos (by positivity)
      have hne : seq n ≠ 0 := by
        change (((c / ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0
        exact_mod_cast ne_of_gt hpos
      have hmem : seq n • a ∈ Metric.ball (0 : Point) ρ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
        have hle1 : c / ((n : ℝ) + 1) ≤ c := div_le_self hc_pos.le (by linarith)
        have hca : c * ‖a‖ < ρ := by
          have h1 : ‖a‖ < 2 * (‖a‖ + 1) := by linarith [norm_nonneg a]
          have hden : (0 : ℝ) < 2 * (‖a‖ + 1) := by positivity
          calc c * ‖a‖ = ρ * (‖a‖ / (2 * (‖a‖ + 1))) := by dsimp only [c]; ring
            _ < ρ * 1 := by
              apply mul_lt_mul_of_pos_left _ hh.1
              exact (div_lt_one hden).mpr h1
            _ = ρ := mul_one ρ
        exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg a)).trans_lt hca
      exact hnonzero (seq n) hne hmem
    have hlim1 : Tendsto (fun n => g (seq n)) atTop (𝓝 (g 0)) := hg_cont.tendsto.comp hseq_tendsto
    have hlim2 : Tendsto (fun n => g (seq n)) atTop (𝓝 (0 : ℂ)) := by
      simp_rw [hseq_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  · exact hnonzero w hw0 hw

private theorem rf_hasDerivAt_line_dir (f : Point → ℂ) (x a : Point)
    (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun s : ℂ => f (x + s • a)) (∑ b : Index, a b * coordPartial b f x) 0 := by
  have hline : HasDerivAt (fun s : ℂ => x + s • a) a 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add x
    rw [one_smul] at h
    exact h
  have hcomp : HasDerivAt (fun s : ℂ => f (x + s • a)) (fderiv ℂ f x a) 0 := by
    have hfd : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • a) := by
      rw [zero_smul, add_zero]
      exact hf.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  apply hcomp.congr_deriv
  have ha_exp : a = ∑ b : Index, a b • Pi.single b (1 : ℂ) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [ha_exp]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [map_smul, smul_eq_mul]
  congr 1
  have hshift_eq : (fun t : ℂ => f (shift x b t)) = fun t : ℂ => f (x + t • Pi.single b (1 : ℂ)) := by
    funext t
    congr 1
    funext i
    simp only [shift, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  have hd1 := ActualTensorCoordinateNaturality.line_hasDerivAt f x hf b
  have hd2 : HasDerivAt (fun t : ℂ => f (x + t • Pi.single b (1 : ℂ)))
      (fderiv ℂ f x (Pi.single b (1 : ℂ))) 0 := by
    have hline_b : HasDerivAt (fun t : ℂ => x + t • Pi.single b (1 : ℂ)) (Pi.single b (1 : ℂ)) 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single b (1 : ℂ))).const_add x
      rw [one_smul] at h
      exact h
    have hfd : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • Pi.single b (1 : ℂ)) := by
      rw [zero_smul, add_zero]
      exact hf.differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline_b
  rw [← hshift_eq] at hd2
  exact hd2.unique hd1

private theorem rf_transform_riemannJet_eq_candidate
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (x : Point) (hx : x ∈ Metric.ball (0 : Point) ρ) (k : ℕ)
    (v : CoordinateCovariantJets.Slots k → Index) :
    FrameContraction.transform (fun i p => E x p i) (ActualFullRiemannJets.riemannJet h k x) v =
      FiniteCurvature.candidateJet (germRecordPairAt Λ h E x 1) Λ k
        (fun q => v (.inl q)) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) := by
  obtain ⟨hgram1, hdet1⟩ := rf_frame_spin_gram_det Λ h ρ E hh hE x hx 1
  have hE1 : E x * FullSpinGroup.vectorMatrix 1 = E x := by
    rw [FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
  rw [hE1] at hgram1 hdet1
  let τ : Point → Point := fun y => x + y
  have hτ_an : AnalyticAt ℂ τ 0 := analyticAt_const.fun_add analyticAt_id
  have hτ0 : τ 0 = x := add_zero x
  have hDτ : HasFDerivAt τ (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    have h : HasFDerivAt τ (ContinuousLinearMap.id ℂ Point) 0 := (hasFDerivAt_id (0 : Point)).const_add x
    have hid : (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by
      apply ContinuousLinearMap.ext; intro u; rfl
    rw [hid]
    exact h
  have hpull_eq : ActualNonlinearMetricPullback.pullback τ h = fun y => h (x + y) := by
    funext y
    have hfd : fderiv ℂ τ y = ContinuousLinearMap.id ℂ Point :=
      ((hasFDerivAt_id y).const_add x).fderiv
    have hj : ActualNonlinearMetricPullback.jacobian τ y = 1 := by
      change LinearMap.toMatrix' (fderiv ℂ τ y).toLinearMap = 1
      rw [hfd]
      exact LinearMap.toMatrix'_id
    change (ActualNonlinearMetricPullback.jacobian τ y).transpose * h (τ y) *
        ActualNonlinearMetricPullback.jacobian τ y = h (x + y)
    rw [hj, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  let gx : MetricField := fun y => h (x + y)
  have hsym : ∀ᶠ y in 𝓝 x, ∀ i j, h y i j = h y j i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hgx_an : ∀ i j, AnalyticAt ℂ (fun y => gx y i j) 0 := by
    intro i j
    exact AnalyticAt.comp_of_eq (g := fun y => h y i j) (f := τ) (x := (0 : Point))
      ((hh.2.2 x hx).1 i j) hτ_an hτ0
  have hgx_sym : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j, gx y i j = gx y j i := by
    have hT : Tendsto τ (𝓝 (0 : Point)) (𝓝 x) := by
      have ht := hτ_an.continuousAt.tendsto; rw [hτ0] at ht; exact ht
    exact hT.eventually hsym
  have hdp : (ActualNonlinearMetricPullback.pullback τ h 0).det ≠ 0 := by
    rw [hpull_eq]
    change (h (x + 0)).det ≠ 0
    rw [add_zero]
    exact (hh.2.2 x hx).2.1
  have hgx_ein : ∀ᶠ y in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci gx (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gx) y b c =
        Λ * gx y b c := by
    have hT : Tendsto τ (𝓝 (0 : Point)) (𝓝 x) := by
      have ht := hτ_an.continuousAt.tendsto; rw [hτ0] at ht; exact ht
    have hha : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (τ 0) := by
      rw [hτ0]; exact (hh.2.2 x hx).1
    have hsym' : ∀ᶠ y in 𝓝 (τ 0), ∀ p q, h y p q = h y q p := by
      rw [hτ0]; exact hsym
    have hgx_eq : gx = ActualNonlinearMetricPullback.pullback τ h := hpull_eq.symm
    rw [hgx_eq]
    filter_upwards [ActualDoubleCovariantNaturality.coordinate_hypotheses τ h 0 hτ_an hha hsym' hdp,
      hT.eventually (Metric.isOpen_ball.mem_nhds hx)] with y hy hyb
    exact fun b c => ActualRicciCoordinateNaturality.einstein_pullback τ h y
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 Λ (hh.2.2 (τ y) hyb).2.2.2.1 b c
  have hgx_jet (n : ℕ) : ActualFullRiemannJets.riemannJet gx n 0 =
      ActualFullRiemannJets.riemannJet h n x := by
    funext w
    have hgx_eq : gx = ActualNonlinearMetricPullback.pullback τ h := hpull_eq.symm
    rw [hgx_eq, ActualFullJetCoordinateNaturality.riemannJet_marked_origin τ h x
      hτ_an hτ0 (hh.2.2 x hx).1 hsym hdp (LinearEquiv.refl ℂ Point) hDτ n w]
    simp only [LinearEquiv.refl_apply]
    exact FrameContraction.transform_identity _ _
  let Ex : Point ≃ₗ[ℂ] Point := rf_matrixEquiv (E x) hdet1
  have hGramEx : (ActualPointMarkedContraction.frameMatrix Ex).transpose * gx 0 *
      ActualPointMarkedContraction.frameMatrix Ex = metric := by
    rw [rf_matrixEquiv_frameMatrix]
    change (E x)ᵀ * h (x + 0) * E x = metric
    rw [add_zero]
    exact hgram1
  have hSource (n : ℕ) : FiniteCurvature.sourceProjection n Λ
      (ActualPointMarkedScalarProjection.framedFamily Ex (ActualFullRiemannJets.riemannJet gx) 0) =
      germRecordPairAt Λ h E x 1 n := by
    unfold germRecordPairAt germRecordPairAtMatrix
    rw [hE1, rf_framedFamily_eq_matrixFramedRaw]
    congr 1
    unfold matrixFramedRaw
    congr 1
    funext m
    congr 1
    funext D a b c d
    rw [hgx_jet m]
  have hcomp := OriginalNormalGermUniqueness.framed_completed_origin gx Ex
    (germRecordPairAt Λ h E x 1) Λ hgx_an hgx_sym hgx_ein hGramEx hSource k v
  rw [rf_matrixEquiv_basis, hgx_jet k, FormalOriginalCompletedCurvature.completedC_complex] at hcomp
  exact hcomp

private theorem rf_moving_jet_hasDerivAt (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (w : ℂ) (hw : w • a ∈ Metric.ball (0 : Point) ρ)
    (r : ℕ) (D : Fin r → Index) (b c d e : Index) :
    HasDerivAt
      (fun z : ℂ => FrameContraction.transform (fun i p => E (z • a) p i)
        (ActualFullRiemannJets.riemannJet h r (z • a)) (Sum.elim D ![b, c, d, e]))
      (OriginalRecordPointHorizontal.prePoint a r
        (FiniteCurvature.candidateJet (germRecordPairAt Λ h E (w • a) 1) Λ (r + 1)) D b c d e)
      w := by
  let x : Point := w • a
  let M : ℂ → Index → Point := fun s i p => E (x + s • a) p i
  let T : ℂ → (CoordinateCovariantJets.Slots r → Index) → ℂ :=
    fun s u => ActualFullRiemannJets.riemannJet h r (x + s • a) u
  let Γa : Index → Index → ℂ := fun m p =>
    ∑ j : Index, a j *
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x j m p
  let dM : Index → Point := fun i p => -(∑ m : Index, Γa m p * M 0 i m)
  let dT : (CoordinateCovariantJets.Slots r → Index) → ℂ := fun u =>
    ∑ j : Index, a j * coordPartial j (fun y => ActualFullRiemannJets.riemannJet h r y u) x
  have hM0 (i p : Index) : M 0 i p = E x p i := by
    simp only [M, zero_smul, add_zero]
  have hT0 (u : CoordinateCovariantJets.Slots r → Index) :
      T 0 u = ActualFullRiemannJets.riemannJet h r x u := by
    simp only [T, zero_smul, add_zero]
  have hMd (i p : Index) : HasDerivAt (fun s : ℂ => M s i p) (dM i p) 0 := by
    have hline : HasDerivAt (fun s : ℂ => x + s • a) a 0 := by
      have h0 := ((hasDerivAt_id (0 : ℂ)).smul_const a).const_add x
      rw [one_smul] at h0
      exact h0
    have hfd : HasFDerivAt (fun y : Point => E y p i)
        (fderiv ℂ (fun y : Point => E y p i) x) (x + (0 : ℂ) • a) := by
      rw [zero_smul, add_zero]
      exact ((hE.2 x hw).1 p i).differentiableAt.hasFDerivAt
    have hd := hfd.comp_hasDerivAt 0 hline
    apply hd.congr_deriv
    have hcov := rf_frameCovariantDeriv_radial_zero Λ h ρ E hh hE a w hw p i
    unfold frameCovariantDeriv at hcov
    have hneg : fderiv ℂ (fun y => E y p i) x a =
        -(∑ j : Index, ∑ m : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x j m p *
            a j * E x m i) := eq_neg_of_add_eq_zero_left hcov
    rw [hneg]
    dsimp only [dM, Γa]
    congr 1
    simp_rw [hM0, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro m _
    ring
  have hTd (u : CoordinateCovariantJets.Slots r → Index) : HasDerivAt (fun s : ℂ => T s u) (dT u) 0 :=
    rf_hasDerivAt_line_dir (fun y => ActualFullRiemannJets.riemannJet h r y u) x a
      (ActualFullRiemannJets.analyticAt_riemannJet h x (hh.2.2 x hw).1 (hh.2.2 x hw).2.1 r u)
  let v : CoordinateCovariantJets.Slots r → Index := Sum.elim D ![b, c, d, e]
  have htr0 := ActualTensorCoordinateNaturality.hasDerivAt_transform M T dM dT hMd hTd v
  have hshift : HasDerivAt (fun z : ℂ => z - w) 1 w := by
    have h0 := (hasDerivAt_id w).sub_const w
    exact h0
  have hcomp := HasDerivAt.comp w (by rw [sub_self]; exact htr0) hshift
  change HasDerivAt (fun z : ℂ => FormalFiniteCovariantTensor.transform (M (z - w)) (T (z - w)) v)
    ((FormalFiniteCovariantTensor.transform (M 0) dT v +
      FormalFiniteCovariantTensor.frameDerivative (M 0) dM (T 0) v) * 1) w at hcomp
  have hfun : (fun z : ℂ => FormalFiniteCovariantTensor.transform (M (z - w)) (T (z - w)) v) =
      fun z : ℂ => FrameContraction.transform (fun i p => E (z • a) p i)
        (ActualFullRiemannJets.riemannJet h r (z • a)) v := by
    funext z
    have hzw : x + (z - w) • a = z • a := by
      dsimp only [x]
      rw [sub_smul, add_sub_cancel]
    change FormalFiniteCovariantTensor.transform (fun i p => E (x + (z - w) • a) p i)
        (ActualFullRiemannJets.riemannJet h r (x + (z - w) • a)) v = _
    rw [hzw]
    rfl
  rw [hfun] at hcomp
  apply hcomp.congr_deriv
  rw [mul_one]
  have hcov_id := ActualTensorCoordinateNaturality.covariant_transform
    (M 0) dM Γa (0 : Index → Index → ℂ) (T 0) dT
    (fun i p => by
      dsimp only [dM]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub]) v
  have hzero_act : FormalFiniteCovariantTensor.connectionAction (0 : Index → Index → ℂ)
      (FormalFiniteCovariantTensor.transform (M 0) (T 0)) v = 0 := by
    simp only [FormalFiniteCovariantTensor.connectionAction, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
  rw [hzero_act, sub_zero] at hcov_id
  rw [hcov_id]
  have hinner : dT - FormalFiniteCovariantTensor.connectionAction Γa (T 0) =
      fun u => ∑ j : Index, a j *
        ActualFullRiemannJets.riemannJet h (r + 1) x (FormalOrderedTensorSlots.cons j u) := by
    funext u
    change dT u - FormalFiniteCovariantTensor.connectionAction Γa (T 0) u = _
    rw [ActualTensorCoordinateNaturality.connectionAction_weighted_sum a
      (fun j m p => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) x j m p)
      (T 0) u]
    dsimp only [dT]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_sub]
    congr 1
    have hT0_fun : T 0 = ActualFullRiemannJets.riemannJet h r x := funext hT0
    rw [hT0_fun]
    change ActualCovariantSlotCommutator.covariantDerivative
        (connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h))
        (ActualFullRiemannJets.riemannJet h r) j x u =
      CoordinateCovariantJets.step h
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        (ActualFullRiemannJets.riemannJet h r) x (FormalOrderedTensorSlots.cons j u)
    rw [ActualTensorCoordinateNaturality.ordered_step_eq_covariantField,
      FormalOrderedTensorSlots.cons_comp_slotEquiv]
    rfl
  rw [hinner, ActualTensorCoordinateNaturality.transform_sum]
  have hM0_fun : M 0 = fun i p => E x p i := by funext i p; exact hM0 i p
  rw [hM0_fun]
  have hEa : (E x).mulVec a = a := by
    by_cases hw0 : w = 0
    · dsimp only [x]
      rw [hw0, zero_smul, hE.1, Matrix.one_mulVec]
    · have ha_ball : (w • a) ∈ Metric.ball (0 : Point) ρ := hw
      have hrad := (hSP1.2.2.2.2.1 Λ h ρ E (w • a) hh hE ha_ball).1 1 (by rw [one_smul]; exact hw)
      rw [one_smul] at hrad
      have hsmul : w • (E x).mulVec a = w • a := by
        rw [← Matrix.mulVec_smul]
        exact hrad
      funext m
      exact mul_left_cancel₀ hw0 (congrFun hsmul m)
  calc ∑ j : Index, FormalFiniteCovariantTensor.transform (fun i p => E x p i)
        (fun u => a j * ActualFullRiemannJets.riemannJet h (r + 1) x
          (FormalOrderedTensorSlots.cons j u)) v
      = ∑ j : Index, a j * FormalFiniteCovariantTensor.transform (fun i p => E x p i)
          (fun u => ActualFullRiemannJets.riemannJet h (r + 1) x
            (FormalOrderedTensorSlots.cons j u)) v := by
        apply Finset.sum_congr rfl; intro j _
        exact FormalFiniteCovariantTensor.transform_const_mul _ _ _ v
    _ = ∑ j : Index, (∑ l : Index, E x j l * a l) *
          FormalFiniteCovariantTensor.transform (fun i p => E x p i)
            (fun u => ActualFullRiemannJets.riemannJet h (r + 1) x
              (FormalOrderedTensorSlots.cons j u)) v := by
        apply Finset.sum_congr rfl; intro j _
        have hj := congrFun hEa j
        change (∑ l : Index, E x j l * a l) = a j at hj
        rw [hj]
    _ = ∑ l : Index, a l *
          (∑ j : Index, E x j l *
            FormalFiniteCovariantTensor.transform (fun i p => E x p i)
              (fun u => ActualFullRiemannJets.riemannJet h (r + 1) x
                (FormalOrderedTensorSlots.cons j u)) v) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro j _
        ring
    _ = ∑ l : Index, a l *
          FormalFiniteCovariantTensor.transform (fun i p => E x p i)
            (ActualFullRiemannJets.riemannJet h (r + 1) x) (FormalOrderedTensorSlots.cons l v) := by
        apply Finset.sum_congr rfl; intro l _
        rw [OriginalHorizontalOrderedCurvature.transform_cons]
    _ = OriginalRecordPointHorizontal.prePoint a r
          (FiniteCurvature.candidateJet (germRecordPairAt Λ h E x 1) Λ (r + 1)) D b c d e := by
        unfold OriginalRecordPointHorizontal.prePoint
        apply Finset.sum_congr rfl; intro l _
        congr 1
        exact rf_transform_riemannJet_eq_candidate Λ h ρ E hh hE x hw (r + 1)
          (FormalOrderedTensorSlots.cons l v)

private theorem rf_moving_flow_curve (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ) :
    ∃ ε > 0, (∀ w ∈ unitStadium ε, w • a ∈ Metric.ball (0 : Point) ρ) ∧
      IsHorizontalRecordFlowCurve Λ a ε (fun w => germRecordPairAt Λ h E (w • a) 1) := by
  have ha_lt : ‖a‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  let ε : ℝ := (ρ - ‖a‖) / (2 * (‖a‖ + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr ha_lt) (by positivity)
  have hball : ∀ w ∈ unitStadium ε, w • a ∈ Metric.ball (0 : Point) ρ := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right, norm_smul]
    have hw_lt : ‖w‖ < 1 + ε := rf_unitStadium_norm_lt hw
    have hεa : ε * ‖a‖ ≤ (ρ - ‖a‖) / 2 := by
      have hden : (0 : ℝ) < 2 * (‖a‖ + 1) := by positivity
      have hle : ‖a‖ / (2 * (‖a‖ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        linarith [norm_nonneg a]
      calc ε * ‖a‖ = (ρ - ‖a‖) * (‖a‖ / (2 * (‖a‖ + 1))) := by dsimp only [ε]; ring
        _ ≤ (ρ - ‖a‖) * (1 / 2) := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ha_lt.le)
        _ = (ρ - ‖a‖) / 2 := by ring
    have hprod : ‖w‖ * ‖a‖ ≤ (1 + ε) * ‖a‖ := mul_le_mul_of_nonneg_right hw_lt.le (norm_nonneg a)
    linarith
  refine ⟨ε, hε, hball, hε, ?_, ?_⟩
  · intro r q w hw
    rcases q with ⟨t, k⟩
    have hfun : (fun z : ℂ => FiniteCurvature.recordEvaluation (germRecordPairAt Λ h E (z • a) 1) Λ
        (FiniteCurvature.originalRecordVariable r (t, k))) =
        fun z : ℂ => FiniteCurvature.projectionCoordinate (t != 0) k
          (fun D b c d e => FrameContraction.transform (fun i p => E (z • a) p i)
            (ActualFullRiemannJets.riemannJet h r (z • a)) (Sum.elim D ![b, c, d, e])) -
          FiniteCurvature.projectionCoordinate (t != 0) k (FiniteCurvature.scalarJet r Λ) := by
      funext z
      exact rf_recordEval_at_eq_proj Λ h E (z • a) r t k
    rw [hfun]
    apply AnalyticAt.fun_sub _ analyticAt_const
    apply rf_projCoord_analyticAt
    intro D b c d e
    have hlin : AnalyticAt ℂ (fun z : ℂ => z • a) w :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight a).analyticAt w
    have hmem := hball w hw
    change AnalyticAt ℂ (fun z : ℂ =>
      ∑ u : CoordinateCovariantJets.Slots r → Index,
        (∏ s : CoordinateCovariantJets.Slots r, E (z • a) (u s) ((Sum.elim D ![b, c, d, e]) s)) *
          ActualFullRiemannJets.riemannJet h r (z • a) u) w
    apply Finset.analyticAt_fun_sum; intro u _
    have hprod : AnalyticAt ℂ (fun z : ℂ =>
        ∏ s : CoordinateCovariantJets.Slots r, E (z • a) (u s) ((Sum.elim D ![b, c, d, e]) s)) w :=
      Finset.analyticAt_fun_prod Finset.univ (fun s _ =>
        AnalyticAt.comp (g := fun y : Point => E y (u s) ((Sum.elim D ![b, c, d, e]) s))
          (f := fun z : ℂ => z • a) (x := w)
          ((hE.2 (w • a) hmem).1 _ _) hlin)
    have hjet : AnalyticAt ℂ (fun z : ℂ => ActualFullRiemannJets.riemannJet h r (z • a) u) w :=
      AnalyticAt.comp (g := fun y : Point => ActualFullRiemannJets.riemannJet h r y u)
        (f := fun z : ℂ => z • a) (x := w)
        (ActualFullRiemannJets.analyticAt_riemannJet h (w • a)
          (hh.2.2 (w • a) hmem).1 (hh.2.2 (w • a) hmem).2.1 r u) hlin
    exact hprod.fun_mul hjet
  · intro w hw r q
    rcases q with ⟨t, k⟩
    have hfun : (fun z : ℂ => FiniteCurvature.recordEvaluation (germRecordPairAt Λ h E (z • a) 1) Λ
        (FiniteCurvature.originalRecordVariable r (t, k))) =
        fun z : ℂ => FiniteCurvature.projectionCoordinate (t != 0) k
          (fun D b c d e => FrameContraction.transform (fun i p => E (z • a) p i)
            (ActualFullRiemannJets.riemannJet h r (z • a)) (Sum.elim D ![b, c, d, e])) -
          FiniteCurvature.projectionCoordinate (t != 0) k (FiniteCurvature.scalarJet r Λ) := by
      funext z
      exact rf_recordEval_at_eq_proj Λ h E (z • a) r t k
    rw [hfun]
    have hd := (rf_projCoord_hasDerivAt (t != 0) k
      (fun z D b c d e => FrameContraction.transform (fun i p => E (z • a) p i)
        (ActualFullRiemannJets.riemannJet h r (z • a)) (Sum.elim D ![b, c, d, e]))
      (OriginalRecordPointHorizontal.prePoint a r
        (FiniteCurvature.candidateJet (germRecordPairAt Λ h E (w • a) 1) Λ (r + 1))) w
      (fun D b c d e => rf_moving_jet_hasDerivAt hSP1 Λ h ρ E hh hE a w (hball w hw) r D b c d e)).sub_const
      (FiniteCurvature.projectionCoordinate (t != 0) k (FiniteCurvature.scalarJet r Λ))
    apply hd.congr_deriv
    rw [OriginalHorizontalQSpinCovariance.HPoint_originalRecord_evaluation]
    rfl

private theorem rf_record_flow_readout (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (h24 : T_2_4_adapted_coordinates_change)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (a : Point) (ha : a ∈ Metric.ball (0 : Point) ρ)
    (A : FullSpinGroup.Spin) (V : Spinor.FreeLists ℂ) :
    IsSourceArrow Λ (germRecordPair Λ h) a A V ↔ V = germRecordPairAt Λ h E a A := by
  obtain ⟨ε, _, _, hcurve⟩ := rf_moving_flow_curve hSP1 Λ h ρ E hh hE a ha
  have hcan : IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPairAt Λ h E a A) := by
    refine ⟨ε, fun w => germRecordPairAt Λ h E (w • a) 1, hcurve, ?_, ?_⟩
    · change germRecordPairAt Λ h E ((0 : ℂ) • a) 1 = germRecordPair Λ h
      rw [zero_smul]
      exact rf_germRecordPairAt_origin Λ h ρ E hE
    · change germRecordPairAt Λ h E a A =
        spinPullbackFreeLists A (germRecordPairAt Λ h E ((1 : ℂ) • a) 1)
      rw [one_smul]
      exact rf_germRecordPairAt_spin h24 Λ h ρ E hh hE a ha A
  constructor
  · intro hV
    exact rf_sourceArrow_unique Λ (germRecordPair Λ h) a A V (germRecordPairAt Λ h E a A) hV hcan
  · rintro rfl
    exact hcan

/-! ### Part 5: Theorem 3.3 compatibility and small-ball existence -/

private theorem rf_theorem33_compatible {B A M R : ℝ} {n : ℕ}
    (D : OriginalRecordFlowPacket.Domains B A M R n)
    (hPrim : OriginalTheorem33.PrimitiveLaw D)
    (X₀ : ActualGroupedAnalyticRecordSpace.Record R)
    (a : EuclideanSpace ℂ Index) (z : ℂ) (S : FullSpinGroup.Spin)
    (hX₀ : ‖X₀‖ ≤ M) (ha : ‖a‖ ≤ A) (hz : ‖z‖ < D.time) :
    IsSourceArrow
      (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
      (ActualRecordOriginalField.freeFields (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
      (z • ActualOriginalLeadingFamily.tangentPoint a) S
      (spinPullbackFreeLists S
        (ActualRecordOriginalField.freeFields
          (ActualGroupedAnalyticRecordSpace.toFamily D.primitive.radius
            (OriginalJointRecordSeries.jointSum R D.primitive.radius ((X₀, a), z))))) := by
  obtain ⟨hinit, hstep⟩ := hPrim X₀ a hX₀ ha
  let Λ : ℂ := ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily R X₀)
  let t : ℝ := D.primitive.radius
  let Y : ℂ → ActualGroupedAnalyticRecordSpace.Record t :=
    fun w => OriginalJointRecordSeries.jointSum R t ((X₀, a), z * w)
  let X : ℂ → Spinor.FreeLists ℂ :=
    fun w => ActualRecordOriginalField.freeFields (ActualGroupedAnalyticRecordSpace.toFamily t (Y w))
  let ε : ℝ := (D.time - ‖z‖) / (2 * (‖z‖ + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hz) (by positivity)
  have hzw_lt : ∀ w ∈ unitStadium ε, ‖z * w‖ < D.time := by
    intro w hw
    rw [norm_mul]
    have hw_lt : ‖w‖ < 1 + ε := rf_unitStadium_norm_lt hw
    have hεz : ε * ‖z‖ ≤ (D.time - ‖z‖) / 2 := by
      have hden : (0 : ℝ) < 2 * (‖z‖ + 1) := by positivity
      have hle : ‖z‖ / (2 * (‖z‖ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        linarith [norm_nonneg z]
      calc ε * ‖z‖ = (D.time - ‖z‖) * (‖z‖ / (2 * (‖z‖ + 1))) := by dsimp only [ε]; ring
        _ ≤ (D.time - ‖z‖) * (1 / 2) := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hz.le)
        _ = (D.time - ‖z‖) / 2 := by ring
    have hprod : ‖z‖ * ‖w‖ ≤ ‖z‖ * (1 + ε) := mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg z)
    linarith
  have hY_an : ∀ w ∈ unitStadium ε, AnalyticAt ℂ Y w := by
    intro w hw
    have han := (hstep (z * w) (hzw_lt w hw)).2.1
    have hparam : AnalyticAt ℂ (fun ζ : ℂ => ((X₀, a), z * ζ)) w :=
      analyticAt_const.prod (analyticAt_const.fun_mul analyticAt_id)
    exact AnalyticAt.comp (g := OriginalJointRecordSeries.jointSum R t)
      (f := fun ζ : ℂ => ((X₀, a), z * ζ)) (x := w) han hparam
  have hvar_deriv : ∀ w ∈ unitStadium ε, ∀ x : FiniteCurvature.RecordVariable,
      HasDerivAt (fun ζ => OriginalPolynomialCurveGenerator.curveEvaluation t Y (MvPolynomial.X x) ζ)
        (z * OriginalPolynomialCurveGenerator.curveEvaluation t Y
          (OriginalRecordPointHorizontal.HPoint
            (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x)) w) w := by
    intro w hw x
    obtain ⟨hur, htheta, hderiv⟩ := (hstep (z * w) (hzw_lt w hw)).2.2.1
    have hc := OriginalPolynomialCurveGenerator.curve_variable_hasDerivAt D.lower t
      D.lower_pos D.primitive.radius_pos hur
      (fun ζ => OriginalJointRecordSeries.jointSum R t ((X₀, a), ζ)) a (z * w) htheta hderiv x
    have hlin : HasDerivAt (fun ζ : ℂ => z * ζ) z w := by
      have h0 := (hasDerivAt_id w).const_mul z
      rw [mul_one] at h0
      exact h0
    have hcomp := HasDerivAt.comp w hc hlin
    apply hcomp.congr_deriv
    change OriginalPolynomialCurveGenerator.curveEvaluation t
        (fun ζ => OriginalJointRecordSeries.jointSum R t ((X₀, a), ζ))
        (OriginalRecordPointHorizontal.HPoint (ActualOriginalLeadingFamily.tangentPoint a)
          (MvPolynomial.X x)) (z * w) * z = _
    rw [mul_comm]
    rfl
  have hscalar_const : ∀ w ∈ unitStadium ε,
      ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily t (Y w)) = Λ := by
    let fS : ℂ → ℂ := fun w =>
      OriginalPolynomialCurveGenerator.curveEvaluation t Y FiniteCurvature.cosmologicalVariable w
    have hfS_eq (w : ℂ) :
        fS w = ActualRecordOriginalField.scalarField
          (ActualGroupedAnalyticRecordSpace.toFamily t (Y w)) := by
      simp only [fS, OriginalPolynomialCurveGenerator.curveEvaluation,
        FiniteCurvature.cosmologicalVariable, FiniteCurvature.recordEvaluation,
        MvPolynomial.aeval_X, FiniteCurvature.recordAssignment]
    have hfS_an : AnalyticOnNhd ℂ fS (unitStadium ε) := fun w hw =>
      OriginalPolynomialCurveGenerator.curveEvaluation_analyticAt t Y w (hY_an w hw)
        FiniteCurvature.cosmologicalVariable
    have hfS_deriv : ∀ w ∈ unitStadium ε, HasDerivAt fS 0 w := by
      intro w hw
      have hd := hvar_deriv w hw (.inl ())
      apply hd.congr_deriv
      change z * FiniteCurvature.recordEvaluation _ _
          (OriginalRecordPointHorizontal.HPoint (ActualOriginalLeadingFamily.tangentPoint a)
            FiniteCurvature.cosmologicalVariable) = 0
      rw [rf_HPoint_cosmological_zero, map_zero, mul_zero]
    have h0_eq : fS 0 = Λ := by
      rw [hfS_eq 0]
      change ActualRecordOriginalField.scalarField
          (ActualGroupedAnalyticRecordSpace.toFamily t
            (OriginalJointRecordSeries.jointSum R t ((X₀, a), z * 0))) = Λ
      rw [mul_zero, hinit]
    intro w hw
    rw [← hfS_eq w, ← h0_eq]
    exact rf_analytic_const_of_deriv_zero (rf_unitStadium_open ε)
      (rf_unitStadium_preconnected ε) (rf_unitStadium_zero_mem hε) hfS_an hfS_deriv w hw
  have hcurve : IsHorizontalRecordFlowCurve Λ (z • ActualOriginalLeadingFamily.tangentPoint a) ε X := by
    refine ⟨hε, ?_, ?_⟩
    · intro r q w hw
      have han := OriginalPolynomialCurveGenerator.curveEvaluation_analyticAt t Y w (hY_an w hw)
        (FiniteCurvature.originalRecordVariable r q)
      have hev : (fun ζ => OriginalPolynomialCurveGenerator.curveEvaluation t Y
            (FiniteCurvature.originalRecordVariable r q) ζ) =ᶠ[𝓝 w]
          (fun ζ => FiniteCurvature.recordEvaluation (X ζ) Λ
            (FiniteCurvature.originalRecordVariable r q)) := by
        filter_upwards [(rf_unitStadium_open ε).mem_nhds hw] with ζ hζ
        change FiniteCurvature.recordEvaluation (X ζ)
            (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily t (Y ζ)))
            (FiniteCurvature.originalRecordVariable r q) = _
        rw [hscalar_const ζ hζ]
      exact han.congr hev
    · intro w hw r q
      have hd := hvar_deriv w hw (.inr ⟨r, q⟩)
      have hev : (fun ζ => FiniteCurvature.recordEvaluation (X ζ) Λ
            (FiniteCurvature.originalRecordVariable r q)) =ᶠ[𝓝 w]
          (fun ζ => OriginalPolynomialCurveGenerator.curveEvaluation t Y
            (FiniteCurvature.originalRecordVariable r q) ζ) := by
        filter_upwards [(rf_unitStadium_open ε).mem_nhds hw] with ζ hζ
        change _ = FiniteCurvature.recordEvaluation (X ζ)
            (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily t (Y ζ)))
            (FiniteCurvature.originalRecordVariable r q)
        rw [hscalar_const ζ hζ]
      apply (hd.congr_of_eventuallyEq hev).congr_deriv
      change z * FiniteCurvature.recordEvaluation (X w)
          (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily t (Y w)))
          (OriginalRecordPointHorizontal.HPoint (ActualOriginalLeadingFamily.tangentPoint a)
            (FiniteCurvature.originalRecordVariable r q)) =
        FiniteCurvature.recordEvaluation (X w) Λ
          (OriginalRecordPointHorizontal.HPoint (z • ActualOriginalLeadingFamily.tangentPoint a)
            (FiniteCurvature.originalRecordVariable r q))
      rw [hscalar_const w hw, rf_HPoint_smul, map_smul, smul_eq_mul]
  refine ⟨ε, X, hcurve, ?_, ?_⟩
  · change ActualRecordOriginalField.freeFields
        (ActualGroupedAnalyticRecordSpace.toFamily t
          (OriginalJointRecordSeries.jointSum R t ((X₀, a), z * 0))) = _
    rw [mul_zero, hinit]
  · change _ = spinPullbackFreeLists S (ActualRecordOriginalField.freeFields
        (ActualGroupedAnalyticRecordSpace.toFamily t
          (OriginalJointRecordSeries.jointSum R t ((X₀, a), z * 1))))
    rw [mul_one]

private theorem rf_local_exists (h33 : T_3_3_record_flow_convergence)
    (R : ℝ) (hR : 0 < R) (X₀ : ActualGroupedAnalyticRecordSpace.Record R) :
    ∃ δ > 0, ∀ a ∈ Metric.ball (0 : Point) δ, ∀ S : FullSpinGroup.Spin,
      ∃ V : Spinor.FreeLists ℂ,
        IsSourceArrow
          (ActualRecordOriginalField.scalarField (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
          (ActualRecordOriginalField.freeFields (ActualGroupedAnalyticRecordSpace.toFamily R X₀))
          a S V := by
  obtain ⟨M, _, hM, hdom⟩ := h33 R hR {X₀} Bornology.isBounded_singleton
  obtain ⟨D, hConcl⟩ := hdom 1 1 zero_le_one zero_le_one 0
  let δ : ℝ := D.time / 4
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith [D.time_pos]
  refine ⟨δ, hδ, ?_⟩
  intro a ha S
  have ha_lt : ‖a‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  let z : ℂ := ((D.time / 2 : ℝ) : ℂ)
  have hz_pos : 0 < D.time / 2 := half_pos D.time_pos
  have hz_lt : ‖z‖ < D.time := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos]
    linarith [D.time_pos]
  let aEuc : EuclideanSpace ℂ Index := (((2 / D.time : ℝ) : ℂ) • WithLp.toLp 2 a)
  have haEuc_norm : ‖aEuc‖ ≤ 1 := by
    have hlp : ‖WithLp.toLp 2 a‖ ≤ 2 * ‖a‖ := by
      rw [EuclideanSpace.norm_eq]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Index, ‖(WithLp.toLp 2 a) i‖ ^ 2
          ≤ ∑ _i : Index, ‖a‖ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) 2
        _ = (4 : ℝ) * ‖a‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ]
            have hcard : Fintype.card Index = 4 := by decide
            rw [nsmul_eq_mul, hcard]
            norm_num
        _ = (2 * ‖a‖) ^ 2 := by ring
    dsimp only [aEuc]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num) D.time_pos)]
    have h2 : (2 / D.time) * (2 * ‖a‖) ≤ 1 := by
      have hdt : 0 < D.time := D.time_pos
      have h4 : 4 * ‖a‖ ≤ D.time := by
        dsimp only [δ] at ha_lt
        linarith
      calc (2 / D.time) * (2 * ‖a‖) = (4 * ‖a‖) / D.time := by ring
        _ ≤ D.time / D.time := div_le_div_of_nonneg_right h4 hdt.le
        _ = 1 := div_self (ne_of_gt hdt)
    exact (mul_le_mul_of_nonneg_left hlp (div_pos (by norm_num) D.time_pos).le).trans h2
  have hza : z • ActualOriginalLeadingFamily.tangentPoint aEuc = a := by
    funext i
    change ((D.time / 2 : ℝ) : ℂ) * (((2 / D.time : ℝ) : ℂ) * a i) = a i
    rw [← mul_assoc, ← Complex.ofReal_mul]
    have h1 : (D.time / 2) * (2 / D.time) = (1 : ℝ) := by
      field_simp [ne_of_gt D.time_pos]
    rw [h1, Complex.ofReal_one, one_mul]
  have harrow := rf_theorem33_compatible D hConcl.1 X₀ aEuc z S
    (hM X₀ (Set.mem_singleton X₀)) haEuc_norm hz_lt
  rw [hza] at harrow
  exact ⟨_, harrow⟩

/-! ### Main Theorem Assembly -/

theorem S_8_3_record_flow_readout_v1_v1
    (hSP1 : T_8_3_spin_transport_and_lift_v1)
    (h33 : T_3_3_record_flow_convergence)
    (h24 : T_2_4_adapted_coordinates_change) :
    T_8_3_record_flow_readout_v1 := by
  refine ⟨rf_flow_unique, rf_sourceArrow_unique, rf_sourceArrow_zero, ?_, ?_, ?_,
    rf_sourceArrow_inverse hSP1, rf_germRecordPair_germ_congr, ?_, ?_,
    fun D hP => rf_theorem33_compatible D hP, rf_local_exists h33⟩
  · intro Λ U
    refine ⟨?_, ?_⟩
    · have h := rf_sourceArrow_zero Λ U 1
      rw [hSP1.2.2.2.2.2.2.2.2.1 U] at h
      exact h
    · have h := rf_sourceArrow_zero Λ U FullSpinGroup.central
      rw [hSP1.2.2.2.2.2.2.2.2.2.1 U] at h
      exact h
  · intro Λ U V a A B h
    rcases h with ⟨ε, X, hX, h0, rfl⟩
    exact ⟨ε, X, hX, h0, hSP1.2.2.2.2.2.2.2.2.2.2.1 A B (X 1)⟩
  · intro Λ U V a A B h
    rcases h with ⟨ε, X, hX, h0, rfl⟩
    refine ⟨ε, fun z => spinPullbackFreeLists B (X z), rf_spin_flow_pullback Λ a ε X B hX, ?_, ?_⟩
    · change spinPullbackFreeLists B (X 0) = spinPullbackFreeLists B U
      rw [h0]
    · change spinPullbackFreeLists A (X 1) =
        spinPullbackFreeLists (B⁻¹ * A) (spinPullbackFreeLists B (X 1))
      rw [hSP1.2.2.2.2.2.2.2.2.2.2.1 B (B⁻¹ * A) (X 1), ← mul_assoc, mul_inv_cancel, one_mul]
  · intro Λ h ρ E hh hE
    exact ⟨rf_germRecordPairAt_origin Λ h ρ E hE,
      fun a ha A => rf_germRecordPairAt_spin h24 Λ h ρ E hh hE a ha A,
      fun a A χ ha hχ hχ0 hDχ =>
        rf_germRecordPair_pullback_eq_at Λ h ρ E hh hE a ha A χ hχ hχ0 hDχ⟩
  · intro Λ h ρ E hh hE a ha
    exact ⟨rf_moving_flow_curve hSP1 Λ h ρ E hh hE a ha,
      fun A V => rf_record_flow_readout hSP1 h24 Λ h ρ E hh hE a ha A V⟩

end ProjectiveTwistorEinsteinGerms.Cards
