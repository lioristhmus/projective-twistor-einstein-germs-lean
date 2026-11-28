module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanStandardExtension
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanNativeAnchorExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanChart

open FixedTangent PlaneWaves Spinor FiniteCurvature SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds ActualRecordNonlinearMajorantSum
open OriginalFiniteStepDomains OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalStrictFiniteDomains OriginalNormalFiniteDomains
open OriginalCartanTransport OriginalCartanColumnExtension OriginalCartanNativePrimitives
open OriginalCartanNativeAnchorExtension CartanFiniteCoordinates OriginalCartanStandardExtension
open OriginalFlowPolynomialEvaluation DirectionalDerivatives
open OriginalSpinExponential OriginalSpinExponentialBound OriginalSpinInfinitesimalTangentAction
open scoped Topology BigOperators

def horizontalBudget : ℝ := ‖fun a : Index => basisDirection a‖

theorem horizontalBudget_nonneg : 0 ≤ horizontalBudget := norm_nonneg _

theorem horizontalBudget_bound (a : Index) : ‖basisDirection a‖ ≤ horizontalBudget :=
  norm_le_pi_norm (fun a : Index => basisDirection a) a

def verticalEntries (s : Fin 3 ⊕ Fin 3) (i j : SpinIndex) : ℂ × ℂ :=
  (alpha (LinearMap.toMatrix' (verticalFrame s)) i j,
    beta (LinearMap.toMatrix' (verticalFrame s)) i j)

def verticalBudget : ℝ := ‖verticalEntries‖

theorem verticalBudget_nonneg : 0 ≤ verticalBudget := norm_nonneg _

theorem verticalBudget_bounds (s : Fin 3 ⊕ Fin 3) (i j : SpinIndex) :
    ‖alpha (LinearMap.toMatrix' (verticalFrame s)) i j‖ ≤ verticalBudget ∧
      ‖beta (LinearMap.toMatrix' (verticalFrame s)) i j‖ ≤ verticalBudget := by
  have h := (norm_le_pi_norm (verticalEntries s i) j).trans
    ((norm_le_pi_norm (verticalEntries s) i).trans (norm_le_pi_norm verticalEntries s))
  exact ⟨(norm_fst_le (verticalEntries s i j)).trans h,
    (norm_snd_le (verticalEntries s i j)).trans h⟩

theorem strict_snoc {A R M : ℝ} {n : ℕ} (p : Plan 2 A n R M) :
    Strict p → ∀ d : StepDomain 2 A (outputBound p) (outputRadius p),
      d.radius*d.K^2 < outputRadius p → Strict (snocPlan p d) := by
  induction p with
  | nil hR hM =>
    intro _ d hd
    exact ⟨hd, True.intro⟩
  | cons a q ih =>
    intro hp d hd
    exact ⟨hp.1, ih hp.2 d hd⟩

theorem extensionLaw_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {n : Fin 10} {e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ}
    {b : E → Fin m → Column} {v : Fin m → E} {q₀ : E}
    {a : E × ℂ → Fin (m+1) → Column} {r s : ℝ}
    (h : ExtensionLaw n e b v q₀ a r) (hs : s ≤ r) : ExtensionLaw n e b v q₀ a s := by
  have hsub : Metric.ball (q₀, (0 : ℂ)) s ⊆ Metric.ball (q₀, 0) r := Metric.ball_subset_ball hs
  exact ⟨h.1.mono hsub, (fun y hy => h.2.1 y (hsub hy)),
    (fun y hy => h.2.2.1 y (hsub hy)),
    (fun i y hy => h.2.2.2.1 i y (hsub hy)),
    (fun y hy j p => h.2.2.2.2 y (hsub hy) j p)⟩

/-- Constructed native prefix data. The Plan, actual Record map and columns
are outputs of the eventual existence theorem. Physical native equality uses
the SAME output radius; coordinate-dependent instruction times stay bounded
under every subsequent finite common-time shrink. -/
structure Chart {n : ℕ} (A R M : ℝ) (w : Fin n → Fin 10) (X₀ : Record R) where
  plan : Plan 2 A n R M
  strict : Strict plan
  radius : ℝ
  radius_pos : 0 < radius
  radius_time : radius ≤ commonTime plan
  U : (Fin n → ℂ) → Record (outputRadius plan)
  columns : (Fin n → ℂ) → Fin n → Column
  word : (Fin n → ℂ) → Fin n → Instruction
  coordinate_allowed : ∀ x ∈ Metric.ball (0 : Fin n → ℂ) radius,
    ∀ t : ℝ, ‖x‖ < t → WordBounded 2 A t (word x)
  native : ∀ (x : Fin n → ℂ) (hx : x ∈ Metric.ball 0 radius),
    toFamily (outputRadius plan) (U x) = toFamily (outputRadius plan)
      (eval plan (word x) (by
        have hnorm : ‖x‖ < radius := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        exact coordinate_allowed x hx _ (hnorm.trans_le radius_time)) X₀)
  analytic_record : AnalyticOnNhd ℂ U (Metric.ball 0 radius)
  analytic_columns : AnalyticOnNhd ℂ columns (Metric.ball 0 radius)
  mark_evaluation : ∀ p : RecordPolynomial,
    evaluation (outputRadius plan) (U 0) p = evaluation R X₀ p
  mark_columns : ∀ i : Fin n, columns 0 i = Pi.single (w i) (1 : ℂ)
  anchor : ∀ x ∈ Metric.ball (0 : Fin n → ℂ) radius, ∀ (i : Fin n) (p : RecordPolynomial),
    directional (Pi.single i (1 : ℂ)) (fun y => evaluation (outputRadius plan) (U y) p) x =
      ∑ k : Fin 10, columns x i k * evaluation (outputRadius plan) (U x) (direction k p)

theorem chart_native_eq {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (x : Fin n → ℂ) (hx : x ∈ Metric.ball 0 C.radius) :
    C.U x = eval C.plan (C.word x) (C.coordinate_allowed x hx _ (by
      have hnorm : ‖x‖ < C.radius := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      exact hnorm.trans_le C.radius_time)) X₀ :=
  record_toFamily_injective _ (outputRadius_pos C.plan) (C.native x hx)

theorem chart_norm_bound {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (hX₀ : ‖X₀‖ ≤ M) (x : Fin n → ℂ)
    (hx : x ∈ Metric.ball 0 C.radius) : ‖C.U x‖ ≤ outputBound C.plan := by
  rw [chart_native_eq C x hx]
  exact eval_norm C.plan _ _ X₀ hX₀

def base_chart (A R M : ℝ) (w : Fin 0 → Fin 10) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) : Chart A R M w X₀ where
  plan := .nil hR hM
  strict := True.intro
  radius := 1
  radius_pos := zero_lt_one
  radius_time := le_rfl
  U := fun _ => X₀
  columns := fun _ => 0
  word := fun _ i => Fin.elim0 i
  coordinate_allowed := by intro _ _ _ _ i; exact Fin.elim0 i
  native := by intro _ _; rfl
  analytic_record := by intro x _; exact analyticAt_const
  analytic_columns := by intro x _; exact analyticAt_const
  mark_evaluation := by intro p; rfl
  mark_columns := by intro i; exact Fin.elim0 i
  anchor := by intro _ _ i _; exact Fin.elim0 i

/-- Retain the actual append construction, not just its final anchors. This
keeps the initialized old-column ODEs, literal new column and exact instruction
labels available to the subsequent coframe-defect induction. -/
inductive Constructed {A R M : ℝ} {X₀ : Record R} :
    {n : ℕ} → {w : Fin n → Fin 10} → Chart A R M w X₀ → Prop
  | base (w : Fin 0 → Fin 10) (hR : 0 < R) (hM : 0 ≤ M) :
      Constructed (base_chart A R M w hR hM X₀)
  | horizontal {n : ℕ} {w : Fin n → Fin 10} (C : Chart A R M w X₀)
      (previous : Constructed C)
      (d : StepDomain 2 A (outputBound C.plan) (outputRadius C.plan))
      (hd : d.radius*d.K^2 < outputRadius C.plan) (a : Index)
      (c : (Fin n → ℂ) × ℂ → Fin (n+1) → Column) (r : ℝ)
      (hr : 0 < r) (hrC : r ≤ C.radius)
      (extension : ExtensionLaw (horizontalIndex a) (horizontalEvaluation d a C.U)
        C.columns (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c r)
      (Cnext : Chart A R M (Fin.snoc w (horizontalIndex a)) X₀)
      (plan_eq : Cnext.plan = snocPlan C.plan d) (radius_le : Cnext.radius ≤ r)
      (record_eq : Cnext.U = fun x => horizontalStep d a (C.U (Fin.init x)) (x (Fin.last n)))
      (columns_eq : Cnext.columns = fun x => c ((snocIso n).symm x))
      (word_eq : Cnext.word = fun x =>
        Fin.snoc (C.word (Fin.init x)) (.horizontal (basisDirection a) (x (Fin.last n)))) :
      Constructed Cnext
  | vertical {n : ℕ} {w : Fin n → Fin 10} (C : Chart A R M w X₀)
      (previous : Constructed C)
      (d : StepDomain 2 A (outputBound C.plan) (outputRadius C.plan))
      (hd : d.radius*d.K^2 < outputRadius C.plan) (s : Fin 3 ⊕ Fin 3)
      (D F : SpinMatrix) (hD : TraceFree D) (hF : TraceFree F)
      (generator : tangentAction D F = verticalFrame s)
      (c : (Fin n → ℂ) × ℂ → Fin (n+1) → Column) (r : ℝ)
      (hr : 0 < r) (hrC : r ≤ C.radius)
      (extension : ExtensionLaw (verticalIndex s) (verticalEvaluation d D F hD hF C.U)
        C.columns (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c r)
      (Cnext : Chart A R M (Fin.snoc w (verticalIndex s)) X₀)
      (plan_eq : Cnext.plan = snocPlan C.plan d) (radius_le : Cnext.radius ≤ r)
      (record_eq : Cnext.U = fun x => verticalStep d D F hD hF (C.U (Fin.init x)) (x (Fin.last n)))
      (columns_eq : Cnext.columns = fun x => c ((snocIso n).symm x))
      (word_eq : Cnext.word = fun x =>
        Fin.snoc (C.word (Fin.init x)) (.spin (spinExp D F hD hF (x (Fin.last n)))⁻¹)) :
      Constructed Cnext

theorem init_norm_le {n : ℕ} (x : Fin (n+1) → ℂ) : ‖Fin.init x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  exact norm_le_pi_norm x i.castSucc

theorem analyticAt_standardize {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (Fin n → ℂ) × ℂ → F) (x : Fin (n+1) → ℂ)
    (hf : AnalyticAt ℂ f ((snocIso n).symm x)) :
    AnalyticAt ℂ (fun y => f (Fin.init y, y (Fin.last n))) x := by
  have h := AnalyticAt.comp (f := fun y : Fin (n+1) → ℂ => (snocIso n).symm y)
    (g := f) hf ((snocIso n).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt x)
  simpa only [Function.comp_def, snocIso_symm_apply] using h

theorem horizontal_chart_step {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (hC : Constructed C) (hX₀ : ‖X₀‖ ≤ M)
    (d : StepDomain 2 A (outputBound C.plan) (outputRadius C.plan))
    (hd : d.radius*d.K^2 < outputRadius C.plan)
    (u : ℝ) (hu : 0 < u) (hur : u < d.radius)
    (hcap : theta groupedB u d.bound < 1) (a : Index) (ha : ‖basisDirection a‖ ≤ A) :
    ∃ C' : Chart A R M (Fin.snoc w (horizontalIndex a)) X₀, Constructed C' := by
  let P := snocPlan C.plan d
  obtain ⟨c, r, hr, hrC, hc⟩ := exists_horizontal_extension d u hu hur hcap a ha C.U 0
    C.radius C.radius_pos C.analytic_record
    (fun q hq => chart_norm_bound C hX₀ q hq) C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ))
    (C.analytic_columns 0 (Metric.mem_ball_self C.radius_pos))
    (fun i q hq f => C.anchor q hq i f)
  let s := min r (min d.time (commonTime P))
  have hs : 0 < s := lt_min hr (lt_min d.time_pos (commonTime_pos P))
  have hsr : s ≤ r := min_le_left _ _
  have hsC : s ≤ C.radius := hsr.trans hrC
  have hst : s ≤ d.time := (min_le_right _ _).trans (min_le_left _ _)
  have hsP : s ≤ commonTime P := (min_le_right _ _).trans (min_le_right _ _)
  have hprod (y : (Fin n → ℂ) × ℂ) (hy : y ∈ Metric.ball (0, 0) s) :
      y.1 ∈ Metric.ball 0 C.radius ∧ ‖y.2‖ < d.time := by
    have h := ball_projections (0 : Fin n → ℂ) s y hy
    exact ⟨Metric.ball_subset_ball hsC h.1, h.2.trans_le hst⟩
  have hdom (x : Fin (n+1) → ℂ) (hx : x ∈ Metric.ball 0 s) :
      (snocIso n).symm x ∈ Metric.ball (0, 0) s := (snocIso_symm_mem_ball n s x).mpr hx
  have he : ∀ f, AnalyticOnNhd ℂ (fun y => horizontalEvaluation d a C.U y f)
      (Metric.ball (0, 0) s) := by
    intro f y hy
    have hrec : AnalyticAt ℂ
        (fun z : (Fin n → ℂ) × ℂ => horizontalStep d a (C.U z.1) z.2) y :=
      horizontalStep_joint_analyticAt (E := Fin n → ℂ) d a C.U y
        (C.analytic_record y.1 (hprod y hy).1)
        (chart_norm_bound C hX₀ y.1 (hprod y hy).1) ha (hprod y hy).2
    exact evaluation_analyticAt d.radius
      (fun z : (Fin n → ℂ) × ℂ => horizontalStep d a (C.U z.1) z.2) y hrec f
  have hstd := extension_to_standard (horizontalIndex a) (horizontalEvaluation d a C.U)
    C.columns c s he (extensionLaw_mono hc hsr)
  let U' : (Fin (n+1) → ℂ) → Record d.radius :=
    fun x => horizontalStep d a (C.U (Fin.init x)) (x (Fin.last n))
  let a' : (Fin (n+1) → ℂ) → Fin (n+1) → Column := fun x => c ((snocIso n).symm x)
  let W : (Fin (n+1) → ℂ) → Fin (n+1) → Instruction := fun x =>
    Fin.snoc (C.word (Fin.init x)) (.horizontal (basisDirection a) (x (Fin.last n)))
  have hallowed : ∀ x ∈ Metric.ball (0 : Fin (n+1) → ℂ) s,
      ∀ t : ℝ, ‖x‖ < t → WordBounded 2 A t (W x) := by
    intro x hx t ht i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [W, Fin.snoc_last, Allowed] using
        And.intro ha ((norm_le_pi_norm x (Fin.last n)).trans_lt ht)
    · simpa only [W, Fin.snoc_castSucc] using
        C.coordinate_allowed (Fin.init x) (hprod _ (hdom x hx)).1 t
          ((init_norm_le x).trans_lt ht) j
  refine ⟨{
    plan := P
    strict := by exact strict_snoc C.plan C.strict d hd
    radius := s
    radius_pos := hs
    radius_time := hsP
    U := U'
    columns := a'
    word := W
    coordinate_allowed := hallowed
    native := ?_
    analytic_record := ?_
    analytic_columns := hstd.1
    mark_evaluation := ?_
    mark_columns := ?_
    anchor := ?_ }, ?_⟩
  · intro x hx
    have hold := chart_native_eq C (Fin.init x) (hprod _ (hdom x hx)).1
    have hnorm : ‖x‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hB := hallowed x hx (commonTime P) (hnorm.trans_le hsP)
    change toFamily (outputRadius (snocPlan C.plan d)) (U' x) =
      toFamily (outputRadius (snocPlan C.plan d)) (eval (snocPlan C.plan d) (W x) hB X₀)
    rw [outputRadius_snocPlan, eval_snocPlan]
    simp only [W, Fin.init_snoc, Fin.snoc_last]
    rw [← hold]
    rfl
  · intro x hx
    have hy := hprod _ (hdom x hx)
    have h := horizontalStep_joint_analyticAt (E := Fin n → ℂ) d a C.U ((snocIso n).symm x)
      (C.analytic_record _ hy.1) (chart_norm_bound C hX₀ _ hy.1) ha hy.2
    exact analyticAt_standardize
      (fun y : (Fin n → ℂ) × ℂ => horizontalStep d a (C.U y.1) y.2) x h
  · intro f
    change evaluation (outputRadius (snocPlan C.plan d)) (U' 0) f = _
    rw [outputRadius_snocPlan]
    change evaluation d.radius (horizontalStep d a (C.U 0) 0) f = _
    rw [horizontalStep_initial d a (C.U 0)
      (chart_norm_bound C hX₀ 0 (Metric.mem_ball_self C.radius_pos)) ha f]
    exact C.mark_evaluation f
  · intro i
    have hinit := hc.2.1 (0 : (Fin n → ℂ) × ℂ) (Metric.mem_ball_self hr)
    have ha0 : a' 0 = Fin.snoc (C.columns 0) (Pi.single (horizontalIndex a) (1 : ℂ)) := by
      simpa [a'] using! hinit
    rw [ha0]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.snoc_castSucc] using C.mark_columns j
  · intro x hx i f
    change directional (Pi.single i (1 : ℂ))
      (fun y => evaluation (outputRadius (snocPlan C.plan d)) (U' y) f) x = _
    rw [outputRadius_snocPlan]
    simpa only [a', U', horizontalEvaluation, snocIso_symm_apply] using hstd.2.2.2.2 x hx i f
  · exact Constructed.horizontal C hC d hd a c r hr hrC hc _ rfl hsr rfl rfl rfl

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanChart
