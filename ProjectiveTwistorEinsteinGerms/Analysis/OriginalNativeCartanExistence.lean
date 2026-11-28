module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCartanVerticalChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCartanExistence

open FixedTangent FiniteCurvature ActualGroupedAnalyticRecordSpace
open OriginalFiniteWords OriginalNormalFiniteDomains
open OriginalRadiusLossBanachFlow
open OriginalIndexSpinTenCoefficientBasisR1 OriginalCartanNativePrimitives
open OriginalNativeCartanChart OriginalNativeCartanVerticalChart

/-- No chart,flow or column solution is an input. Every finite original label
word is constructed from constant U_0 by the actual native primitives, retaining
all initialization/ODE/label history needed by the later coframe induction. -/
theorem exists_native_chart (n : ℕ) :
    ∀ (R M : ℝ), 0 < R → 0 ≤ M → ∀ X₀ : Record R, ‖X₀‖ ≤ M →
      ∀ w : Fin n → Fin 10, ∃ C : Chart horizontalBudget R M w X₀, Constructed C := by
  induction n with
  | zero =>
    intro R M hR hM X₀ _ w
    exact ⟨base_chart horizontalBudget R M w hR hM X₀, Constructed.base w hR hM⟩
  | succ n ih =>
    intro R M hR hM X₀ hX₀ w
    obtain ⟨C, hC⟩ := ih R M hR hM X₀ hX₀ (Fin.init w)
    obtain ⟨d, hd, _⟩ := nonempty_normal_strict_stepDomain 2 horizontalBudget
      (outputBound C.plan) (outputRadius C.plan) (by norm_num) horizontalBudget_nonneg
      (outputBound_nonneg C.plan) (outputRadius_pos C.plan)
    cases hkind : tenSlotEquiv.symm (w (Fin.last n)) with
    | inl a =>
      have hlabel : horizontalIndex a = w (Fin.last n) := by
        unfold horizontalIndex
        rw [← hkind]
        exact tenSlotEquiv.apply_symm_apply _
      obtain ⟨u, hu, hur, hcap⟩ := common_output_radius d.radius d.bound d.radius_pos
      obtain ⟨C', hC'⟩ := horizontal_chart_step C hC hX₀ d hd u hu hur hcap a
        (horizontalBudget_bound a)
      have hw : Fin.snoc (Fin.init w) (horizontalIndex a) = w := by
        rw [hlabel]
        exact Fin.snoc_init_self w
      exact Eq.mp (congrArg (fun σ : Fin (n+1) → Fin 10 =>
        ∃ C' : Chart horizontalBudget R M σ X₀, Constructed C') hw) ⟨C', hC'⟩
    | inr s =>
      have hlabel : verticalIndex s = w (Fin.last n) := by
        unfold verticalIndex
        rw [← hkind]
        exact tenSlotEquiv.apply_symm_apply _
      obtain ⟨C', hC'⟩ := vertical_chart_step C hC d hd s
      have hw : Fin.snoc (Fin.init w) (verticalIndex s) = w := by
        rw [hlabel]
        exact Fin.snoc_init_self w
      exact Eq.mp (congrArg (fun σ : Fin (n+1) → Fin 10 =>
        ∃ C' : Chart horizontalBudget R M σ X₀, Constructed C') hw) ⟨C', hC'⟩

/-- The actual ten-coordinate native anchor chart with the prescribed ordered
basis. This is the anchor/chart stage,not the subsequent coframe/metric theorem. -/
theorem exists_original_ten_chart (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀, Constructed C :=
  exists_native_chart 10 R M hR hM X₀ hX₀ (fun i => i)

theorem original_ten_mark_identity {R M : ℝ} {X₀ : Record R}
    (C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀) (i : Fin 10) :
    C.columns 0 i = Pi.single i (1 : ℂ) := C.mark_columns i

end ProjectiveTwistorEinsteinGerms.OriginalNativeCartanExistence
