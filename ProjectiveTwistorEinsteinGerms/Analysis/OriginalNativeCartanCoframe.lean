module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanCoframeExtension
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanExistence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanCoframe

open FixedTangent FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalCartanTransport OriginalCartanColumnExtension OriginalCartanCoframeDefect
open OriginalCartanCoframeExtension DirectionalDerivatives CartanFiniteCoordinates
open OriginalNativeCartanChart OriginalNativeCartanExistence
open OriginalCartanNativePrimitives OriginalCartanNativeAnchorExtension
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open scoped Topology

/-- Coframe equations of the actual native Chart, in its standard coordinate
model and at its exact physical output radius. This is a derived property. -/
def HasCoframe {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) : Prop :=
  ∀ x ∈ Metric.ball (0 : Fin n → ℂ) C.radius, ∀ i j,
    defect (fun y => evaluation (outputRadius C.plan) (C.U y)) C.columns
      (fun i : Fin n => Pi.single i (1 : ℂ)) i j x = 0

/-- Actual Frechet chain rule transfers the whole defect, not merely values
of columns or the anchor, through a continuous linear coordinate map. -/
theorem defect_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℕ}
    (L : E →L[ℂ] F) (e : F → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : F → Fin N → Column) (v : Fin N → E) (i j : Fin N) (x : E)
    (ha : AnalyticAt ℂ a (L x)) :
    defect (fun y => e (L y)) (fun y => a (L y)) v i j x =
      defect e a (fun i => L (v i)) i j (L x) := by
  funext k
  simp only [defect]
  rw [directional_comp_clm L (fun y => a y j k) x (v i)
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha j) k),
    directional_comp_clm L (fun y => a y i k) x (v j)
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) k)]

/-- Apply the initialized actual extension, then transfer through the snoc
isometry. No further radius shrink or coframe input for the new Chart. -/
theorem append_coframe {n : ℕ} {A R M : ℝ}
    {w : Fin n → Fin 10} {w' : Fin (n+1) → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (C' : Chart A R M w' X₀) (label : Fin 10)
    (e : (Fin n → ℂ) × ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (c : (Fin n → ℂ) × ℂ → Fin (n+1) → Column) (r : ℝ)
    (hC : HasCoframe C) (hrC : r ≤ C.radius) (hs : C'.radius ≤ r)
    (hext : ExtensionLaw label e C.columns (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c r)
    (hcolumns : C'.columns = fun x => c ((snocIso n).symm x))
    (heval : (fun x => evaluation (outputRadius C'.plan) (C'.U x)) =
      fun x => e ((snocIso n).symm x))
    (h0 : ∀ q ∈ Metric.ball (0 : Fin n → ℂ) C'.radius, ∀ p,
      e (q, 0) p = evaluation (outputRadius C.plan) (C.U q) p) : HasCoframe C' := by
  have hsmall := extensionLaw_mono hext hs
  have hdom (x : Fin (n+1) → ℂ) (hx : x ∈ Metric.ball 0 C'.radius) :
      (snocIso n).symm x ∈ Metric.ball (0, 0) C'.radius :=
    (snocIso_symm_mem_ball n C'.radius x).mpr hx
  have heq : e = fun y => evaluation (outputRadius C'.plan) (C'.U (snocIso n y)) := by
    funext y
    have hh := congrFun heval (snocIso n y)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hh.symm
  have he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (0, 0) C'.radius) := by
    intro p y hy
    have hx : snocIso n y ∈ Metric.ball (0 : Fin (n+1) → ℂ) C'.radius := by
      have hy' : (snocIso n).symm (snocIso n y) ∈
          Metric.ball ((0 : Fin n → ℂ), (0 : ℂ)) C'.radius := by
        simpa only [LinearIsometryEquiv.symm_apply_apply] using! hy
      exact (snocIso_symm_mem_ball n C'.radius (snocIso n y)).mp hy'
    rw [heq]
    exact AnalyticAt.comp (f := fun z => snocIso n z)
      (g := fun z => evaluation (outputRadius C'.plan) (C'.U z) p)
      (evaluation_analyticAt (outputRadius C'.plan) C'.U _ (C'.analytic_record _ hx) p)
      ((snocIso n).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y)
  have hprev : ∀ q ∈ Metric.ball (0 : Fin n → ℂ) C'.radius, ∀ i j,
      defect (fun y => evaluation (outputRadius C.plan) (C.U y)) C.columns
        (fun i : Fin n => Pi.single i (1 : ℂ)) i j q = 0 := by
    intro q hq
    exact hC q (Metric.ball_subset_ball (hs.trans hrC) hq)
  have hprod := extension_all_defects_zero label e
    (fun q => evaluation (outputRadius C.plan) (C.U q)) C.columns
    (fun i : Fin n => Pi.single i (1 : ℂ)) 0 c C'.radius he hsmall h0 hprev
  intro x hx i j
  rw [heval,hcolumns]
  have hc := defect_comp_clm (snocIso n).symm.toContinuousLinearEquiv.toContinuousLinearMap
    e c (fun i : Fin (n+1) => Pi.single i (1 : ℂ)) i j x (hsmall.1 _ (hdom x hx))
  change defect (fun z => e ((snocIso n).symm z)) (fun z => c ((snocIso n).symm z))
    (fun i : Fin (n+1) => Pi.single i (1 : ℂ)) i j x =
    defect e c (fun i => (snocIso n).symm (Pi.single i (1 : ℂ))) i j ((snocIso n).symm x) at hc
  simp_rw [snocIso_symm_direction] at hc
  exact hc.trans (hprod _ (hdom x hx) i j)

/-- Retained native construction history supplies the genuine zero-time
evaluation and eliminates every preceding coframe induction hypothesis. -/
theorem constructed_coframe {n : ℕ} {A R M : ℝ} {w : Fin n → Fin 10} {X₀ : Record R}
    (C : Chart A R M w X₀) (hC : Constructed C) (hX₀ : ‖X₀‖ ≤ M) : HasCoframe C := by
  induction hC with
  | base w hR hM =>
    intro x hx i j
    exact Fin.elim0 i
  | @horizontal n w C previous d hd a c r hr hrC hext Cnext hp hs hU hcolumns hword ih =>
    have hrad : outputRadius Cnext.plan = d.radius := by rw [hp,outputRadius_snocPlan]
    have heval : (fun x => evaluation (outputRadius Cnext.plan) (Cnext.U x)) =
        fun x => horizontalEvaluation d a C.U ((snocIso n).symm x) := by
      funext x
      rw [hrad,hU]
      rfl
    have hadir : ‖basisDirection a‖ ≤ A := by
      have hh := Cnext.coordinate_allowed 0 (Metric.mem_ball_self Cnext.radius_pos)
        1 (by simp) (Fin.last n)
      rw [hword] at hh
      simp only [Fin.snoc_last] at hh
      change ‖basisDirection a‖ ≤ A ∧ ‖(0 : ℂ)‖ < 1 at hh
      exact hh.1
    apply append_coframe C Cnext (horizontalIndex a) (horizontalEvaluation d a C.U)
      c r ih hrC hs hext hcolumns heval
    intro q hq p
    exact horizontalStep_initial d a (C.U q)
      (chart_norm_bound C hX₀ q (Metric.ball_subset_ball (hs.trans hrC) hq)) hadir p
  | @vertical n w C previous d hd s D F hD hF generator c r hr hrC hext Cnext hp hs hU hcolumns hword ih =>
    have hrad : outputRadius Cnext.plan = d.radius := by rw [hp,outputRadius_snocPlan]
    have heval : (fun x => evaluation (outputRadius Cnext.plan) (Cnext.U x)) =
        fun x => verticalEvaluation d D F hD hF C.U ((snocIso n).symm x) := by
      funext x
      rw [hrad,hU]
      rfl
    apply append_coframe C Cnext (verticalIndex s) (verticalEvaluation d D F hD hF C.U)
      c r ih hrC hs hext hcolumns heval
    intro q hq p
    exact verticalStep_initial d hd D F hD hF (C.U q) p

/-- Source-only finite native coframe construction. No Chart, flow, column
solution, zero initial defect, coframe or faithful anchor is an input. -/
theorem exists_native_coframe_chart (n : ℕ) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) (w : Fin n → Fin 10) :
    ∃ C : Chart horizontalBudget R M w X₀, Constructed C ∧ HasCoframe C := by
  obtain ⟨C, hC⟩ := exists_native_chart n R M hR hM X₀ hX₀ w
  exact ⟨C,hC,constructed_coframe C hC hX₀⟩

theorem exists_original_ten_coframe_chart (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C :=
  exists_native_coframe_chart 10 R M hR hM X₀ hX₀ (fun i => i)

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanCoframe
