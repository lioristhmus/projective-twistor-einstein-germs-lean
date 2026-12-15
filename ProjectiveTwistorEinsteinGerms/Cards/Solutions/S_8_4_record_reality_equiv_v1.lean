module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix ComplexConjugate TensorProduct

/-! ### Part 1: Componentwise formula and evaluation-norm isometry of `recordConj` -/

private theorem recordConjPlus_component (r : ℕ) (U : Spinor.FreeMinus ℂ r)
    (a : Fin (r + 4 + 1)) (j : Fin (r + 1)) :
    Spinor.mixedComponent ℂ (r + 4) r a j (recordConjPlus r U) =
      star (Spinor.mixedComponent ℂ r (r + 4) j a U) := by
  unfold recordConjPlus
  rw [Spinor.mixedComponent_inverse]
  exact (congrFun Complex.star_def _).symm

private theorem recordConjMinus_component (r : ℕ) (U : Spinor.FreePlus ℂ r)
    (j : Fin (r + 1)) (a : Fin (r + 4 + 1)) :
    Spinor.mixedComponent ℂ r (r + 4) j a (recordConjMinus r U) =
      star (Spinor.mixedComponent ℂ (r + 4) r a j U) := by
  unfold recordConjMinus
  rw [Spinor.mixedComponent_inverse]
  exact (congrFun Complex.star_def _).symm

private def conjSpin (ξ : Spinor.Space ℂ) : Spinor.Space ℂ := fun a => conj (ξ a)

private theorem conjSpin_conjSpin (ξ : Spinor.Space ℂ) : conjSpin (conjSpin ξ) = ξ := by
  funext a
  simp [conjSpin]

private theorem residueUnitBall_conjSpin (ξ : Spinor.Space ℂ) :
    ResidueUnitBall (conjSpin ξ) ↔ ResidueUnitBall ξ := by
  simp only [ResidueUnitBall, conjSpin, Complex.norm_conj]

private def conjSymForm (n : ℕ) (ψ : Spinor.symmetricForms ℂ n) : Spinor.symmetricForms ℂ n :=
  Spinor.fromRecord ℂ n (fun k => conj (Spinor.generalRecord ℂ ψ k))

private theorem conjSymForm_eval (n : ℕ) (ψ : Spinor.symmetricForms ℂ n) (ξ : Spinor.Space ℂ) :
    (conjSymForm n ψ).val (fun _ => conjSpin ξ) = conj (ψ.val (fun _ => ξ)) := by
  have hψ : ψ = Spinor.fromRecord ℂ n (Spinor.generalRecord ℂ ψ) :=
    (Spinor.fromRecord_generalRecord ℂ ψ).symm
  conv_rhs => rw [hψ]
  change Spinor.coordinateForm ℂ (fun w : Fin n → SpinIndex =>
      conj (Spinor.generalRecord ℂ ψ (Spinor.onesCount w))) (fun _ => conjSpin ξ) =
    conj (Spinor.coordinateForm ℂ (fun w : Fin n → SpinIndex =>
      Spinor.generalRecord ℂ ψ (Spinor.onesCount w)) (fun _ => ξ))
  simp only [Spinor.coordinateForm, _root_.sum_apply, _root_.smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply,
    smul_eq_mul, conjSpin, map_sum, map_mul, map_prod]

private theorem mixedEvaluation_conj (n m : ℕ) (U : Spinor.MixedInput ℂ n m)
    (ξ π : Spinor.Space ℂ) :
    Spinor.mixedEvaluation ℂ m n (conjSpin π) (conjSpin ξ)
        ((Spinor.mixedRecordLinearEquiv ℂ m n).symm
          (fun k => conj (Spinor.mixedComponent ℂ n m k.2 k.1 U))) =
      conj (Spinor.mixedEvaluation ℂ n m ξ π U) := by
  let κ : Spinor.MixedInput ℂ n m → Spinor.MixedInput ℂ m n := fun V =>
    (Spinor.mixedRecordLinearEquiv ℂ m n).symm
      (fun k => conj (Spinor.mixedComponent ℂ n m k.2 k.1 V))
  change Spinor.mixedEvaluation ℂ m n (conjSpin π) (conjSpin ξ) (κ U) =
    conj (Spinor.mixedEvaluation ℂ n m ξ π U)
  refine TensorProduct.inductionOn U ?_ ?_
  · intro ψ φ
    have htmul : κ (ψ ⊗ₜ[ℂ] φ) = conjSymForm m φ ⊗ₜ[ℂ] conjSymForm n ψ := by
      apply Spinor.mixedComponent_ext
      intro j a
      change Spinor.mixedComponent ℂ m n j a ((Spinor.mixedRecordLinearEquiv ℂ m n).symm _) = _
      rw [Spinor.mixedComponent_inverse, Spinor.mixedComponent_tmul, Spinor.mixedComponent_tmul,
        map_mul]
      simp only [conjSymForm, Spinor.generalRecord_fromRecord]
      exact mul_comm _ _
    rw [htmul, Spinor.mixedEvaluation_tmul, Spinor.mixedEvaluation_tmul,
      conjSymForm_eval, conjSymForm_eval, map_mul]
    exact mul_comm _ _
  · intro x y hx hy
    have hadd : κ (x + y) = κ x + κ y := by
      apply Spinor.mixedComponent_ext
      intro j a
      change Spinor.mixedComponent ℂ m n j a ((Spinor.mixedRecordLinearEquiv ℂ m n).symm _) =
        Spinor.mixedComponent ℂ m n j a (κ x + κ y)
      rw [Spinor.mixedComponent_inverse, map_add, map_add, map_add]
      change conj (Spinor.mixedComponent ℂ n m a j x) + conj (Spinor.mixedComponent ℂ n m a j y) =
        Spinor.mixedComponent ℂ m n j a ((Spinor.mixedRecordLinearEquiv ℂ m n).symm _) +
          Spinor.mixedComponent ℂ m n j a ((Spinor.mixedRecordLinearEquiv ℂ m n).symm _)
      rw [Spinor.mixedComponent_inverse, Spinor.mixedComponent_inverse]
    rw [hadd, map_add, map_add, map_add, hx, hy]

private def unitBallSwapConj :
    {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} ≃
    {p : Spinor.Space ℂ × Spinor.Space ℂ // ResidueUnitBall p.1 ∧ ResidueUnitBall p.2} where
  toFun p := ⟨(conjSpin p.1.2, conjSpin p.1.1),
    ⟨(residueUnitBall_conjSpin p.1.2).mpr p.2.2, (residueUnitBall_conjSpin p.1.1).mpr p.2.1⟩⟩
  invFun p := ⟨(conjSpin p.1.2, conjSpin p.1.1),
    ⟨(residueUnitBall_conjSpin p.1.2).mpr p.2.2, (residueUnitBall_conjSpin p.1.1).mpr p.2.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> exact conjSpin_conjSpin _
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> exact conjSpin_conjSpin _

private theorem residueEvNormMinus_recordConjMinus (r : ℕ) (U : Spinor.FreePlus ℂ r) :
    residueEvNormMinus r (recordConjMinus r U) = residueEvNormPlus r U := by
  unfold residueEvNormMinus residueEvNormPlus recordConjMinus
  rw [← unitBallSwapConj.iSup_comp]
  apply iSup_congr; intro p
  change ‖Spinor.mixedEvaluation ℂ r (r + 4) (conjSpin p.1.2) (conjSpin p.1.1) _‖ = _
  rw [mixedEvaluation_conj (r + 4) r U p.1.1 p.1.2, Complex.norm_conj]

private theorem residueEvNormPlus_recordConjPlus (r : ℕ) (U : Spinor.FreeMinus ℂ r) :
    residueEvNormPlus r (recordConjPlus r U) = residueEvNormMinus r U := by
  unfold residueEvNormPlus residueEvNormMinus recordConjPlus
  rw [← unitBallSwapConj.iSup_comp]
  apply iSup_congr; intro p
  change ‖Spinor.mixedEvaluation ℂ (r + 4) r (conjSpin p.1.2) (conjSpin p.1.1) _‖ = _
  rw [mixedEvaluation_conj r (r + 4) U p.1.1 p.1.2, Complex.norm_conj]

private theorem residueFactorialPlus_iff_minus (Up : (r : ℕ) → Spinor.FreePlus ℂ r) :
    ResidueFactorialPlus Up ↔ ResidueFactorialMinus (fun r => recordConjMinus r (Up r)) := by
  simp only [ResidueFactorialPlus, ResidueFactorialMinus, residueEvNormMinus_recordConjMinus]

private theorem residueFactorialMinus_iff_plus (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) :
    ResidueFactorialMinus Um ↔ ResidueFactorialPlus (fun r => recordConjPlus r (Um r)) := by
  simp only [ResidueFactorialMinus, ResidueFactorialPlus, residueEvNormPlus_recordConjPlus]

/-! ### Part 2: Bidirectional record reality equivalence on holomorphic Einstein germs -/

private theorem isMarkedEinsteinGerm_of_normal (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hN : IsMarkedNormalEinsteinOn Λ g ρ) : IsMarkedEinsteinGerm Λ g := by
  rcases hN with ⟨hρ, h0, hball⟩
  have hmem : Metric.ball (0 : Point) ρ ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hρ
  refine ⟨(hball 0 (Metric.mem_ball_self hρ)).1, ?_, h0, ?_⟩
  · filter_upwards [hmem] with x hx
    exact (hball x hx).2.2.1
  · filter_upwards [hmem] with x hx
    exact (hball x hx).2.2.2.1

private theorem isLorentzRealGerm_iff_recordPair_of_normal
    (hConj : T_8_4_conj_holomorphic)
    (hNormUniq : T_a_4_formal_marked_normal_uniqueness)
    (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hN : IsMarkedNormalEinsteinOn Λ g ρ) :
    IsLorentzRealGerm g ↔
      IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g) := by
  rcases hConj with ⟨_, hRealIff, _, hPlusMinus, _, _, _, hNormConj, _, hRecConj, hFwd⟩
  rcases hNormUniq with ⟨_, _, hGermUniq⟩
  have hE : IsMarkedEinsteinGerm Λ g := isMarkedEinsteinGerm_of_normal Λ g ρ hN
  constructor
  · intro hR
    exact hFwd Λ g hE hR
  · rintro ⟨hΛ, hU⟩
    have hNσ : IsMarkedNormalEinsteinOn Λ (conjMetric g) ρ := by
      have h := hNormConj Λ g ρ hN
      rwa [hΛ] at h
    have hEσ : IsMarkedEinsteinGerm Λ (conjMetric g) :=
      isMarkedEinsteinGerm_of_normal Λ (conjMetric g) ρ hNσ
    have hd0 : (g 0).det ≠ 0 := (hN.2.2 0 (Metric.mem_ball_self hN.1)).2.1
    have hrec (r : ℕ) : germRecordPair Λ (conjMetric g) r = germRecordPair Λ g r := by
      have hconj := hRecConj Λ g hE.1 hd0 r
      rw [hΛ] at hconj
      apply Prod.ext
      · change germPlusRecord Λ (conjMetric g) r = germPlusRecord Λ g r
        rw [hconj.1, hU r, hPlusMinus]
      · change germMinusRecord Λ (conjMetric g) r = germMinusRecord Λ g r
        rw [hconj.2, ← hU r]
    have hmem : Metric.ball (0 : Point) ρ ∈ 𝓝 (0 : Point) := Metric.ball_mem_nhds 0 hN.1
    have hRadg : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
        (∑ a : Index, ∑ b : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
            x a * x b) = 0 := by
      filter_upwards [hmem] with x hx
      exact (hN.2.2 x hx).2.2.2.2
    have hRadσ : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
        (∑ a : Index, ∑ b : Index,
          connection (conjMetric g)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (conjMetric g)) x a b m *
            x a * x b) = 0 := by
      filter_upwards [hmem] with x hx
      exact (hNσ.2.2 x hx).2.2.2.2
    have hEq : conjMetric g =ᶠ[𝓝 (0 : Point)] g :=
      hGermUniq (conjMetric g) g Λ
        hEσ.1 hE.1 hEσ.2.1 hE.2.1 hEσ.2.2.1 hE.2.2.1 hEσ.2.2.2 hE.2.2.2 hRadσ hRadg hrec
    exact (hRealIff g).mpr hEq

private theorem exists_normal_real_of_recordPair
    (hConj : T_8_4_conj_holomorphic)
    (hNormUniq : T_a_4_formal_marked_normal_uniqueness)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hMet : T_2_4_metric_level)
    (Λ : ℂ) (g : MetricField)
    (hE : IsMarkedEinsteinGerm Λ g)
    (hR : IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g)) :
    ∃ h : MetricField, ∃ ρ : ℝ,
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧
      IsLorentzRealGerm h ∧ FixedMarkIsometric g h ∧ FixedMarkIsometric h g := by
  obtain ⟨h, ρ, hhE, hhN, hgh, hhg⟩ := hExNorm Λ g hE
  obtain ⟨hp, hm⟩ := (hMet Λ).2.2.2 g h hE hhE hgh
  have hRh : IsLorentzRealRecordPair Λ (germPlusRecord Λ h) (germMinusRecord Λ h) := by
    rw [← hp, ← hm]; exact hR
  exact ⟨h, ρ, hhE, hhN,
    (isLorentzRealGerm_iff_recordPair_of_normal hConj hNormUniq Λ h ρ hhN).mpr hRh, hgh, hhg⟩

private theorem exists_real_isometric_iff_recordPair
    (hConj : T_8_4_conj_holomorphic)
    (hNormUniq : T_a_4_formal_marked_normal_uniqueness)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hMet : T_2_4_metric_level)
    (Λ : ℂ) (g : MetricField)
    (hE : IsMarkedEinsteinGerm Λ g) :
    (∃ h : MetricField, IsMarkedEinsteinGerm Λ h ∧ IsLorentzRealGerm h ∧
      FixedMarkIsometric g h) ↔
    IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g) := by
  constructor
  · rintro ⟨h, hhE, hhR, hgh⟩
    obtain ⟨hp, hm⟩ := (hMet Λ).2.2.2 g h hE hhE hgh
    rw [hp, hm]
    exact hConj.2.2.2.2.2.2.2.2.2.2 Λ h hhE hhR
  · intro hR
    obtain ⟨h, _, hhE, _, hhR, hgh, _⟩ :=
      exists_normal_real_of_recordPair hConj hNormUniq hExNorm hMet Λ g hE hR
    exact ⟨h, hhE, hhR, hgh⟩

theorem S_8_4_record_reality_equiv_v1
    (hConj : T_8_4_conj_holomorphic)
    (hNormUniq : T_a_4_formal_marked_normal_uniqueness)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hMet : T_2_4_metric_level) :
    T_8_4_record_reality_equiv :=
  ⟨recordConjPlus_component,
   recordConjMinus_component,
   residueEvNormMinus_recordConjMinus,
   residueEvNormPlus_recordConjPlus,
   residueFactorialPlus_iff_minus,
   residueFactorialMinus_iff_plus,
   isLorentzRealGerm_iff_recordPair_of_normal hConj hNormUniq,
   fun Λ g hE hR => hConj.2.2.2.2.2.2.2.2.2.2 Λ g hE hR,
   exists_normal_real_of_recordPair hConj hNormUniq hExNorm hMet,
   exists_real_isometric_iff_recordPair hConj hNormUniq hExNorm hMet⟩

end ProjectiveTwistorEinsteinGerms.Cards
