module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_finite_bianchi_step_v6
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualMarkedFrameSpinNaturality
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/- Calculus and alternating-trace computation localized from
S_7_3_neg_massless_free_records_v1. The subtraction formulas are from
S_7_4_ordinary_counits_and_cross_inverses_v1. Here the lower jet is
a parameter, the divergence is tested in a single degree, and no
continuation or induction on higher derivatives is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem nmfr_iteratedFDeriv_eq_sum_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℂ E F} {x : E}
    (hf : HasFPowerSeriesAt f p x) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℂ n f x v = ∑ σ : Equiv.Perm (Fin n), p n (v ∘ σ) := by
  obtain ⟨r, hr⟩ := hf
  simpa [Function.comp_def] using hr.iteratedFDeriv_eq_sum_of_completeSpace (n := n) v

private theorem nmfr_iteratedFDeriv_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℂ n f x (v ∘ σ) = iteratedFDeriv ℂ n f x v := by
  obtain ⟨p, hp⟩ := hf
  rw [nmfr_iteratedFDeriv_eq_sum_perm hp n (v ∘ σ), nmfr_iteratedFDeriv_eq_sum_perm hp n v]
  exact Fintype.sum_bijective (σ * ·)
    ⟨fun _ _ h => mul_left_cancel h, fun τ => ⟨σ⁻¹ * τ, by simp⟩⟩ _ _
    (fun τ => by congr 1)

private theorem nmfr_iteratedFDeriv_succ_right_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (n : ℕ) (v : Fin (n + 1) → E) :
    iteratedFDeriv ℂ (n + 1) f x v =
      iteratedFDeriv ℂ n (fun y => fderiv ℂ f y (v (Fin.last n))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  let ev : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (v (Fin.last n))
  have hcd : ContDiffAt ℂ n (fderiv ℂ f) x := hf.fderiv.contDiffAt.of_le le_top
  have hcomp := ev.iteratedFDeriv_comp_left hcd le_rfl
  have happ := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F => M (Fin.init v)) hcomp
  simpa [ev, Function.comp_def] using happ.symm

private theorem nmfr_iteratedFDeriv_eq_zero_of_basis {r : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ)
    (h : ∀ w : Fin r → Index, L (fun k => Pi.single (w k) (1 : ℂ)) = 0) :
    L = 0 := by
  ext v
  have hv : v = fun k => ∑ i : Index, v k i • (Pi.single i (1 : ℂ) : Point) := by
    funext k; ext j; simp [Pi.single_apply]
  rw [hv]
  change L.toMultilinearMap (fun k => ∑ i : Index, v k i • (Pi.single i (1 : ℂ) : Point)) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [MultilinearMap.map_smul_univ]
  change (∏ i, v i (w i)) • L (fun k => Pi.single (w k) (1 : ℂ)) = 0
  rw [h w, smul_zero]

private theorem nmfr_iteratedFDeriv_fun_sub_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {n : ℕ}
    (hf : ContDiffAt ℂ n f x) (hg : ContDiffAt ℂ n g x) (v : Fin n → E) :
    iteratedFDeriv ℂ n (fun y => f y - g y) x v =
      iteratedFDeriv ℂ n f x v - iteratedFDeriv ℂ n g x v := by
  have h1 : iteratedFDeriv ℂ n (f - g) x = iteratedFDeriv ℂ n f x - iteratedFDeriv ℂ n g x :=
    iteratedFDeriv_sub_apply hf hg
  exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ => M v) h1

private theorem nmfr_iteratedFDeriv_mul_zero_of_le :
    ∀ (m : ℕ) (a b : Point → ℂ), AnalyticAt ℂ a 0 → AnalyticAt ℂ b 0 →
      (∀ k ≤ m, iteratedFDeriv ℂ k b 0 = 0) →
      iteratedFDeriv ℂ m (fun x => a x * b x) 0 = 0
  | 0, a, b, _, _, hb => by
      ext v
      have h0 := congrArg (fun L : ContinuousMultilinearMap ℂ (fun _ : Fin 0 => Point) ℂ => L Fin.elim0)
        (hb 0 le_rfl)
      simp only [iteratedFDeriv_zero_apply, zero_apply] at h0 ⊢
      rw [h0, mul_zero]
  | m + 1, a, b, ha, hb, hbz => by
      ext v
      rw [nmfr_iteratedFDeriv_succ_right_eval (ha.fun_mul hb) m v]
      set w := v (Fin.last m)
      have hev : (fun y => fderiv ℂ (fun z => a z * b z) y w) =ᶠ[𝓝 (0 : Point)]
          fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w := by
        filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with y hay hby
        have hd := hay.differentiableAt.hasFDerivAt.fun_mul hby.differentiableAt.hasFDerivAt
        rw [hd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [(hev.iteratedFDeriv ℂ m).eq_of_nhds]
      have hfa : AnalyticAt ℂ (fun y => fderiv ℂ a y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp ha.fderiv
      have hfb : AnalyticAt ℂ (fun y => fderiv ℂ b y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hb.fderiv
      have h1_cd : ContDiffAt ℂ m (fun y => a y * fderiv ℂ b y w) 0 :=
        (ha.fun_mul hfb).contDiffAt.of_le le_top
      have h2_cd : ContDiffAt ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        (hb.fun_mul hfa).contDiffAt.of_le le_top
      have hadd_eq : iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w) 0 =
          iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w) 0 +
            iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        iteratedFDeriv_add_apply h1_cd h2_cd
      rw [hadd_eq]
      have hfb_zero : ∀ k ≤ m, iteratedFDeriv ℂ k (fun y => fderiv ℂ b y w) 0 = 0 := by
        intro k hk
        ext u
        have hsucc := nmfr_iteratedFDeriv_succ_right_eval hb k (Fin.snoc u w)
        simp only [Fin.snoc_last, Fin.init_snoc] at hsucc
        rw [← hsucc, hbz (k + 1) (Nat.succ_le_succ hk)]
        rfl
      have ht1 := nmfr_iteratedFDeriv_mul_zero_of_le m a (fun y => fderiv ℂ b y w) ha hfb hfb_zero
      have ht2 := nmfr_iteratedFDeriv_mul_zero_of_le m (fun y => fderiv ℂ a y w) b hfa hb
        (fun k hk => hbz k (hk.trans (Nat.le_succ m)))
      have ht2' : iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 = 0 := by
        have hcomm : (fun y => b y * fderiv ℂ a y w) = fun y => fderiv ℂ a y w * b y := by
          funext y; exact mul_comm _ _
        rw [hcomm]; exact ht2
      rw [ht1, ht2']
      simp

private theorem nmfr_iteratedFDeriv_mul_top :
    ∀ (m : ℕ) (a b : Point → ℂ), AnalyticAt ℂ a 0 → AnalyticAt ℂ b 0 →
      (∀ k < m, iteratedFDeriv ℂ k b 0 = 0) →
      ∀ v : Fin m → Point,
        iteratedFDeriv ℂ m (fun x => a x * b x) 0 v = a 0 * iteratedFDeriv ℂ m b 0 v
  | 0, a, b, _, _, _, v => by
      simp [iteratedFDeriv_zero_apply]
  | m + 1, a, b, ha, hb, hbz, v => by
      rw [nmfr_iteratedFDeriv_succ_right_eval (ha.fun_mul hb) m v,
        nmfr_iteratedFDeriv_succ_right_eval hb m v]
      set w := v (Fin.last m)
      have hev : (fun y => fderiv ℂ (fun z => a z * b z) y w) =ᶠ[𝓝 (0 : Point)]
          fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w := by
        filter_upwards [ha.eventually_analyticAt, hb.eventually_analyticAt] with y hay hby
        have hd := hay.differentiableAt.hasFDerivAt.fun_mul hby.differentiableAt.hasFDerivAt
        rw [hd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [(hev.iteratedFDeriv ℂ m).eq_of_nhds]
      have hfa : AnalyticAt ℂ (fun y => fderiv ℂ a y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp ha.fderiv
      have hfb : AnalyticAt ℂ (fun y => fderiv ℂ b y w) 0 :=
        ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hb.fderiv
      have h1_cd : ContDiffAt ℂ m (fun y => a y * fderiv ℂ b y w) 0 :=
        (ha.fun_mul hfb).contDiffAt.of_le le_top
      have h2_cd : ContDiffAt ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        (hb.fun_mul hfa).contDiffAt.of_le le_top
      have hadd_eq : iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w + b y * fderiv ℂ a y w) 0 =
          iteratedFDeriv ℂ m (fun y => a y * fderiv ℂ b y w) 0 +
            iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 :=
        iteratedFDeriv_add_apply h1_cd h2_cd
      rw [hadd_eq]
      have ht2 : iteratedFDeriv ℂ m (fun y => b y * fderiv ℂ a y w) 0 = 0 := by
        have hcomm : (fun y => b y * fderiv ℂ a y w) = fun y => fderiv ℂ a y w * b y := by
          funext y; exact mul_comm _ _
        rw [hcomm]
        exact nmfr_iteratedFDeriv_mul_zero_of_le m (fun y => fderiv ℂ a y w) b hfa hb
          (fun k hk => hbz k (Nat.lt_succ_of_le hk))
      have hfb_lt : ∀ k < m, iteratedFDeriv ℂ k (fun y => fderiv ℂ b y w) 0 = 0 := by
        intro k hk
        ext u
        have hsucc := nmfr_iteratedFDeriv_succ_right_eval hb k (Fin.snoc u w)
        simp only [Fin.snoc_last, Fin.init_snoc] at hsucc
        rw [← hsucc, hbz (k + 1) (Nat.succ_lt_succ hk)]
        rfl
      have ht1 := nmfr_iteratedFDeriv_mul_top m a (fun y => fderiv ℂ b y w) ha hfb hfb_lt (Fin.init v)
      rw [ht2]
      simp [ht1]

private theorem nmfr_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have h := FixedTangent.metric_mul_self
  have hdet : FixedTangent.metric.det * FixedTangent.metric.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

private theorem nmfr_frame_det_ne_zero {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {x : Point} (hGram : (E x)ᵀ * g x * E x = FixedTangent.metric) :
    (E x).det ≠ 0 := by
  have hdet : (E x).det * (g x).det * (E x).det = FixedTangent.metric.det := by
    have h := congrArg Matrix.det hGram
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  intro h0
  rw [h0, zero_mul, zero_mul] at hdet
  exact nmfr_metric_det_ne_zero hdet.symm

private theorem nmfr_matrix_inv_analyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : X → Matrix Index Index ℂ} {q₀ : X}
    (hM : ∀ i j : Index, AnalyticAt ℂ (fun q => M q i j) q₀)
    (hdet : (M q₀).det ≠ 0) :
    ∀ i j : Index, AnalyticAt ℂ (fun q => (M q)⁻¹ i j) q₀ := by
  have hdet_an : AnalyticAt ℂ (fun q => (M q).det) q₀ := by
    have hform : (fun z => (M z).det) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Index, M z (σ k) k := by
      funext z
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hform]
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => hM (σ k) k)
  have hadj_an : ∀ i j : Index, AnalyticAt ℂ (fun q => (M q).adjugate i j) q₀ := by
    intro i j
    have hform : (fun z => (M z).adjugate i j) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Index, (if σ k = j then (if k = i then (1 : ℂ) else 0) else M z (σ k) k) := by
      funext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      apply Finset.prod_congr rfl; intro k _
      by_cases h : σ k = j
      · subst h; simp [Matrix.updateRow_self, Pi.single_apply]
      · simp [h]
    rw [hform]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => ?_)
    by_cases h : σ k = j
    · simp [h, analyticAt_const]
    · simp only [h, ↓reduceIte]; exact hM (σ k) k
  intro i j
  have hinv_eq : (fun z => (M z)⁻¹ i j) = fun z => (M z).det⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_an.inv hdet).fun_mul (hadj_an i j)

private theorem dec_minusProjection_sub {r : ℕ} (T₁ T₂ : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (fun u p => T₁ u p - T₂ u p) =
      HighestSpinor.minusProjection T₁ - HighestSpinor.minusProjection T₂ := by
  have havg : HighestSpinor.average (fun u p => T₁ u p - T₂ u p) =
      fun u p => HighestSpinor.average T₁ u p - HighestSpinor.average T₂ u p := by
    funext u p
    unfold HighestSpinor.average
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hrec : HighestSpinor.record (HighestSpinor.average (fun u p => T₁ u p - T₂ u p)) =
      HighestSpinor.record (HighestSpinor.average T₁) -
        HighestSpinor.record (HighestSpinor.average T₂) := by
    funext k
    simp only [HighestSpinor.record, havg, Pi.sub_apply]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [hrec, map_sub, map_sub]

private theorem dec_negMasslessFreeRecord_sub
    {ρ₀ : ℝ} {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₁ x B) (ball (0 : Point) ρ₀))
    (h₂ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₂ x B) (ball (0 : Point) ρ₀)) (r : ℕ) :
    negMasslessFreeRecord (fun x B => ψ₁ x B - ψ₂ x B) r =
      negMasslessFreeRecord ψ₁ r - negMasslessFreeRecord ψ₂ r := by
  have harr : negMasslessArray (fun x B => ψ₁ x B - ψ₂ x B) r =
      fun u p => negMasslessArray ψ₁ r u p - negMasslessArray ψ₂ r u p := by
    funext u p
    unfold negMasslessArray
    have hcd1 : ContDiffAt ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 :=
      (h₁ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      (h₂ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hsub : iteratedFDeriv ℂ r ((fun x => ψ₁ x (fun i => u (Sum.inr i))) -
        fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 =
        iteratedFDeriv ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 -
          iteratedFDeriv ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      iteratedFDeriv_sub_apply hcd1 hcd2
    exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ =>
      M (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))) hsub
  unfold negMasslessFreeRecord
  rw [harr, dec_minusProjection_sub]

private theorem v6_finite_kernel
    {Λ : ℂ} {g : MetricField} {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ}
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    (r : ℕ)
    (hψ : (0 < δ ∧ (∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) δ)) ∧
    IsSymmSpin4 ψ (ball (0 : Point) δ) ∧
    ∀ m : ℕ, m + 1 = r → ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
      AnalyticAt ℂ (fun x => e1MasslessDiv g E ψ x A B) 0 ∧
      iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B) 0 = 0))
    (ih : ∀ k : ℕ, k < r → ∀ B, iteratedFDeriv ℂ k (fun x => ψ x B) 0 = 0)
    (hzero : negMasslessFreeRecord ψ r = 0) :
    ∀ B, iteratedFDeriv ℂ r (fun x => ψ x B) 0 = 0 := by
  have hδ := hψ.1
  have hComp : HighestSpinor.Compatible r (negMasslessArray ψ r) := by
    apply HighestCurvature.spinor_compatible_of_first_trace
    · intro τ u p
      unfold negMasslessArray
      have hev : (fun x => ψ x (fun i => u (Sum.inr (τ i)))) =ᶠ[𝓝 (0 : Point)]
          fun x => ψ x (fun i => u (Sum.inr i)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun x hx =>
          hψ.2.2.1 x hx (fun i => u (Sum.inr i)) τ
      have h1 := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ =>
          M (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ)))
        (hev.iteratedFDeriv ℂ r).eq_of_nhds
      simpa [Function.comp_def] using h1
    · intro σ u p
      unfold negMasslessArray
      simpa [Function.comp_def] using
        nmfr_iteratedFDeriv_perm (hψ.2.1 (fun i => u (Sum.inr i)) 0 (mem_ball_self hδ)) r σ
          (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))
    · intro i u p
      cases r with
      | zero => exact Fin.elim0 i
      | succ m =>
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
        have hswap_arr : ∀ (u' : HighestSpinor.Slots (m + 1) → SpinIndex),
            negMasslessArray ψ (m + 1) u' p =
              negMasslessArray ψ (m + 1) (u' ∘ Equiv.sumCongr σ (Equiv.refl (Fin 4))) (p ∘ σ) := by
          intro u'
          unfold negMasslessArray
          simpa [Function.comp_def] using
            (nmfr_iteratedFDeriv_perm (hψ.2.1 (fun k => u' (Sum.inr k)) 0 (mem_ball_self hδ))
              (m + 1) σ (fun k => Pi.single (p k, u' (Sum.inl k)) (1 : ℂ))).symm
        rw [Spinor.alternatingTrace_eq]
        set A : SpinIndex := p i
        set B_rest : Fin 3 → SpinIndex := fun j => u (Sum.inr j.succ)
        set v_init : Fin m → Point :=
          fun j => Pi.single (p (σ (Fin.castSucc j)), u (Sum.inl (σ (Fin.castSucc j)))) (1 : ℂ)
        have h0_it : iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B_rest) 0 v_init = 0 := by
          rw [(hψ.2.2.2 m rfl A B_rest).2]
          rfl
        have hgx0 := hg.2.2 0 (mem_ball_self hg.1)
        have hEx0 := hE.2 0 (mem_ball_self hg.1)
        have hE_an : ∀ p q : Index, AnalyticAt ℂ (fun y => E y p q) 0 := hEx0.1
        have hEinv_an : ∀ p q : Index, AnalyticAt ℂ (fun y => (E y)⁻¹ p q) 0 :=
          nmfr_matrix_inv_analyticAt hEx0.1 (nmfr_frame_det_ne_zero hEx0.2.1)
        have hginv_an : ∀ p q : Index,
            AnalyticAt ℂ (fun y => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y p q) 0 :=
          nmfr_matrix_inv_analyticAt hgx0.1 hgx0.2.1
        have hconn_an : ∀ a₁ b₁ c₁ : Index,
            AnalyticAt ℂ (fun y => connection g
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a₁ b₁ c₁) 0 := by
          intro a₁ b₁ c₁
          unfold connection CoordinateCurvature.lowerConnection metricFirst
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.analyticAt_fun_sum _ fun k _ => (hginv_an c₁ k).fun_mul ?_
          have hcp (i₁ j₁ k₁ : Index) : AnalyticAt ℂ (fun y => coordPartial i₁ (fun z => g z j₁ k₁) y) 0 := by
            have hev : (fun y => coordPartial i₁ (fun z => g z j₁ k₁) y) =ᶠ[𝓝 (0 : Point)]
                fun y => fderiv ℂ (fun z => g z j₁ k₁) y (Pi.single i₁ (1 : ℂ)) :=
              (hgx0.1 j₁ k₁).eventually_analyticAt.mono fun y hy =>
                ActualSpinTaylor.coordPartial_eq_fderiv _ y hy.differentiableAt i₁
            exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i₁ (1 : ℂ) : Point)).analyticAt _).comp
              (hgx0.1 j₁ k₁).fderiv).congr hev.symm
          exact (((hcp a₁ b₁ k).fun_add (hcp b₁ a₁ k)).fun_sub (hcp k a₁ b₁)).div analyticAt_const (by norm_num)
        have hBm_an : ∀ (A' : SpinIndex) (p' q' : SpinIndex),
            AnalyticAt ℂ (fun y => e1PrimedSpinConnDir g E y (e1FrameVec E y A A') p' q') 0 := by
          intro A' p' q'
          unfold e1PrimedSpinConnDir e1PrimedSpinConn SpinConnectionAlgebra.beta
          simp only [Matrix.sum_apply]
          refine Finset.analyticAt_fun_sum _ fun m _ => ?_
          have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' m) 0 := by
            unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
            exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an m k).fun_mul analyticAt_const
          refine hv_an.fun_mul (analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun c _ => ?_))
          unfold e1FrameConnMatrix
          simp only [Matrix.mul_apply, Matrix.add_apply]
          refine Finset.analyticAt_fun_sum _ fun k _ => (hEinv_an (c, p') k).fun_mul ?_
          have hdE_an : AnalyticAt ℂ (fun y => ActualMatrixGaugeCurvature.matrixPartial m E y k (c, q')) 0 := by
            have hev : (fun y => coordPartial m (fun z => E z k (c, q')) y) =ᶠ[𝓝 (0 : Point)]
                fun y => fderiv ℂ (fun z => E z k (c, q')) y (Pi.single m (1 : ℂ)) :=
              (hE_an k (c, q')).eventually_analyticAt.mono fun y hy =>
                ActualSpinTaylor.coordPartial_eq_fderiv _ y hy.differentiableAt m
            exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : Point)).analyticAt _).comp
              (hE_an k (c, q')).fderiv).congr hev.symm
          refine hdE_an.fun_add (Finset.analyticAt_fun_sum _ fun r' _ => ?_)
          exact (hconn_an m r' k).fun_mul (hE_an r' (c, q'))
        have hcov_eval : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
            iteratedFDeriv ℂ m (fun x => e1FrameCovDeriv g E ψ x A A' B') 0 v_init =
            iteratedFDeriv ℂ (m + 1) (fun x => ψ x B') 0
              (Fin.snoc v_init (Pi.single (A, A') (1 : ℂ))) := by
          intro A' B'
          have hψB_an : AnalyticAt ℂ (fun x => ψ x B') 0 := hψ.2.1 B' 0 (mem_ball_self hδ)
          have hterm1 : (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) =
              fun x => ∑ idx : Index, (e1FrameVec E x A A' idx) *
                fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ)) := by
            funext x
            have hvx : e1FrameVec E x A A' =
                ∑ idx : Index, (e1FrameVec E x A A' idx) • (Pi.single idx (1 : ℂ) : Point) := by
              ext j; simp [Pi.single_apply]
            conv_lhs => rw [hvx]
            rw [map_sum]
            apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
          have h1_cd : ContDiffAt ℂ m (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) 0 := by
            rw [hterm1]
            refine (Finset.analyticAt_fun_sum _ fun idx _ => ?_).contDiffAt.of_le le_top
            have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
              unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
              exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
            exact hv_an.fun_mul
              (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv)
          have h2_cd : ContDiffAt ℂ m (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
              e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                ψ x (Function.update B' k C')) 0 := by
            refine (Finset.analyticAt_fun_sum _ fun k _ =>
              Finset.analyticAt_fun_sum _ fun C' _ =>
                (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hδ))).contDiffAt.of_le le_top
          unfold e1FrameCovDeriv
          rw [nmfr_iteratedFDeriv_fun_sub_apply h1_cd h2_cd]
          have h2_zero : iteratedFDeriv ℂ m (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
              e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                ψ x (Function.update B' k C')) 0 v_init = 0 := by
            rw [iteratedFDeriv_fun_sum_apply (fun k _ =>
              (Finset.analyticAt_fun_sum _ fun C' _ =>
                (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hδ))).contDiffAt.of_le le_top),
              sum_apply]
            apply Finset.sum_eq_zero; intro k _
            rw [iteratedFDeriv_fun_sum_apply (fun C' _ =>
              ((hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hδ))).contDiffAt.of_le le_top),
              sum_apply]
            apply Finset.sum_eq_zero; intro C' _
            rw [nmfr_iteratedFDeriv_mul_zero_of_le m _ _ (hBm_an A' C' (B' k))
              (hψ.2.1 _ 0 (mem_ball_self hδ))
              (fun j hj => ih j (Nat.lt_succ_of_le hj) _)]
            rfl
          rw [h2_zero, sub_zero, hterm1]
          rw [iteratedFDeriv_fun_sum_apply (fun idx _ => by
            have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
              unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
              exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
            exact (hv_an.fun_mul (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp
              hψB_an.fderiv)).contDiffAt.of_le le_top),
            sum_apply]
          have hterm_top : ∀ idx : Index,
              iteratedFDeriv ℂ m (fun x => e1FrameVec E x A A' idx *
                fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ))) 0 v_init =
              e1FrameVec E 0 A A' idx *
                iteratedFDeriv ℂ (m + 1) (fun y => ψ y B') 0
                  (Fin.snoc v_init (Pi.single idx (1 : ℂ))) := by
            intro idx
            have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
              unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
              exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
            have hfb_an : AnalyticAt ℂ (fun y => fderiv ℂ (fun z => ψ z B') y (Pi.single idx (1 : ℂ))) 0 :=
              ((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv
            have hfb_lt : ∀ k < m, iteratedFDeriv ℂ k
                (fun y => fderiv ℂ (fun z => ψ z B') y (Pi.single idx (1 : ℂ))) 0 = 0 := by
              intro k hk
              ext w'
              have hs := nmfr_iteratedFDeriv_succ_right_eval hψB_an k (Fin.snoc w' (Pi.single idx (1 : ℂ)))
              simp only [Fin.snoc_last, Fin.init_snoc] at hs
              rw [← hs, ih (k + 1) (Nat.succ_lt_succ hk) B']
              rfl
            rw [nmfr_iteratedFDeriv_mul_top m _ _ hv_an hfb_an hfb_lt v_init]
            have hs := nmfr_iteratedFDeriv_succ_right_eval hψB_an m (Fin.snoc v_init (Pi.single idx (1 : ℂ)))
            simp only [Fin.snoc_last, Fin.init_snoc] at hs
            rw [hs]
          simp_rw [hterm_top]
          have hv0 : ∀ idx : Index, e1FrameVec E 0 A A' idx = if idx = (A, A') then 1 else 0 := by
            intro idx
            unfold e1FrameVec
            rw [hE.1, Matrix.one_mulVec, Pi.single_apply]
          simp_rw [hv0]
          simp
        have hcov_cd : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
            ContDiffAt ℂ m (fun x => e1FrameCovDeriv g E ψ x A A' B') 0 := by
          intro A' B'
          have hψB_an : AnalyticAt ℂ (fun x => ψ x B') 0 := hψ.2.1 B' 0 (mem_ball_self hδ)
          unfold e1FrameCovDeriv
          have h1 : AnalyticAt ℂ (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) 0 := by
            have heq : (fun x => fderiv ℂ (fun y => ψ y B') x (e1FrameVec E x A A')) =
                fun x => ∑ idx : Index, e1FrameVec E x A A' idx *
                  fderiv ℂ (fun y => ψ y B') x (Pi.single idx (1 : ℂ)) := by
              funext x
              have hvx : e1FrameVec E x A A' =
                  ∑ idx : Index, e1FrameVec E x A A' idx • (Pi.single idx (1 : ℂ) : Point) := by
                ext j; simp [Pi.single_apply]
              conv_lhs => rw [hvx]
              rw [map_sum]; apply Finset.sum_congr rfl; intro idx _; rw [map_smul, smul_eq_mul]
            rw [heq]
            refine Finset.analyticAt_fun_sum _ fun idx _ => ?_
            have hv_an : AnalyticAt ℂ (fun y => e1FrameVec E y A A' idx) 0 := by
              unfold e1FrameVec; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
              exact Finset.analyticAt_fun_sum _ fun k _ => (hE_an idx k).fun_mul analyticAt_const
            exact hv_an.fun_mul
              (((ContinuousLinearMap.apply ℂ ℂ (Pi.single idx (1 : ℂ) : Point)).analyticAt _).comp hψB_an.fderiv)
          have h2 : AnalyticAt ℂ (fun x => ∑ k : Fin 4, ∑ C' : SpinIndex,
              e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B' k) *
                ψ x (Function.update B' k C')) 0 :=
            Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun C' _ =>
              (hBm_an A' C' (B' k)).fun_mul (hψ.2.1 _ 0 (mem_ball_self hδ))
          exact (h1.fun_sub h2).contDiffAt.of_le le_top
        unfold e1MasslessDiv at h0_it
        rw [nmfr_iteratedFDeriv_fun_sub_apply (hcov_cd 1 (Matrix.vecCons 0 B_rest))
          (hcov_cd 0 (Matrix.vecCons 1 B_rest)), hcov_eval, hcov_eval] at h0_it
        have hmatch : ∀ (a b : SpinIndex),
            negMasslessArray ψ (m + 1)
              (Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) p =
            iteratedFDeriv ℂ (m + 1) (fun x => ψ x (Matrix.vecCons b B_rest)) 0
              (Fin.snoc v_init (Pi.single (A, a) (1 : ℂ))) := by
          intro a b
          rw [hswap_arr]
          unfold negMasslessArray
          have hfn : (fun k : Fin 4 =>
              ((Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) ∘
                Equiv.sumCongr σ (Equiv.refl (Fin 4))) (Sum.inr k)) =
              Matrix.vecCons b B_rest := by
            funext k; refine Fin.cases ?_ ?_ k
            · simp [Function.update]
            · intro j; simp [Function.update, B_rest]
          have hvec : (fun k : Fin (m + 1) =>
              (Pi.single ((p ∘ σ) k,
                ((Function.update (Function.update u (Sum.inl i) a) (Sum.inr 0) b) ∘
                  Equiv.sumCongr σ (Equiv.refl (Fin 4))) (Sum.inl k)) (1 : ℂ) : Point)) =
              Fin.snoc v_init (Pi.single (A, a) (1 : ℂ)) := by
            funext k
            refine Fin.lastCases ?_ ?_ k
            · simp [σ, A, Function.update]
            · intro j
              have hne : σ (Fin.castSucc j) ≠ i := by
                intro heq
                have : Fin.castSucc j = Fin.last m := by
                  apply σ.injective; rw [heq]; simp [σ]
                exact Fin.castSucc_ne_last j this
              simp [v_init, Fin.snoc_castSucc, Function.update_of_ne hne]
          rw [hfn, hvec]
        rw [hmatch 0 1, hmatch 1 0]
        linear_combination h0_it
  have havg_eq : HighestSpinor.average (negMasslessArray ψ r) = negMasslessArray ψ r :=
    HighestSpinor.average_eq hComp
  have hplus_zero : HighestSpinor.plusProjection (negMasslessArray ψ r) = 0 := by
    have hm := hzero
    unfold negMasslessFreeRecord HighestSpinor.minusProjection at hm
    exact (TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm.injective
      (hm.trans (map_zero _).symm)
  have harr_zero : negMasslessArray ψ r = 0 := by
    rw [← havg_eq, ← HighestSpinor.ofInput_plusProjection, hplus_zero]
    funext u p; simp [HighestSpinor.ofInput]
  intro B
  apply nmfr_iteratedFDeriv_eq_zero_of_basis
  intro w
  have h := congrFun (congrFun harr_zero (Sum.elim (fun k => (w k).2) B)) (fun k => (w k).1)
  simpa [negMasslessArray] using h

private theorem v6_cov_diff {h : MetricField} {E : Point → Matrix Index Index ℂ} {δ : ℝ}
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (h₁ : 0 < δ ∧ ∀ B, AnalyticOnNhd ℂ (fun x => ψ₁ x B) (ball (0 : Point) δ))
    (h₂ : 0 < δ ∧ ∀ B, AnalyticOnNhd ℂ (fun x => ψ₂ x B) (ball (0 : Point) δ))
    (A : SpinIndex) (B : Fin 3 → SpinIndex) :
    (fun x => e1MasslessDiv h E (fun x C => ψ₁ x C - ψ₂ x C) x A B) =ᶠ[𝓝 (0 : Point)]
      fun x => e1MasslessDiv h E ψ₁ x A B - e1MasslessDiv h E ψ₂ x A B := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h₁.1)] with x hx
  have hcov_sub : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
      e1FrameCovDeriv h E (fun y C => ψ₁ y C - ψ₂ y C) x A A' B' =
        e1FrameCovDeriv h E ψ₁ x A A' B' - e1FrameCovDeriv h E ψ₂ x A A' B' := by
    intro A' B'
    dsimp only [e1FrameCovDeriv]
    have hd1 : DifferentiableAt ℂ (fun y => ψ₁ y B') x := (h₁.2 B' x hx).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => ψ₂ y B') x := (h₂.2 B' x hx).differentiableAt
    have hfd : fderiv ℂ (fun y => ψ₁ y B' - ψ₂ y B') x =
        fderiv ℂ (fun y => ψ₁ y B') x - fderiv ℂ (fun y => ψ₂ y B') x :=
      (hd1.hasFDerivAt.fun_sub hd2.hasFDerivAt).fderiv
    rw [hfd, sub_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold e1MasslessDiv
  rw [hcov_sub, hcov_sub]
  ring

theorem S_7_3_finite_bianchi_step_v6_v1 : T_7_3_finite_bianchi_step_v6 := by
  intro Λ g ρ E hg hE
  let J := fun (r : ℕ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) =>
    fun B => iteratedFDeriv ℂ r (fun x => ψ x B) 0
  let Q := fun (r : ℕ) (δ : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) =>
    (0 < δ ∧ (∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) δ)) ∧
        IsSymmSpin4 ψ (ball (0 : Point) δ) ∧
        ∀ m : ℕ, m + 1 = r → ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
          AnalyticAt ℂ (fun x => e1MasslessDiv g E ψ x A B) 0 ∧
          iteratedFDeriv ℂ m (fun x => e1MasslessDiv g E ψ x A B) 0 = 0)
  let ok := fun (r : ℕ)
      (j : ∀ k : ℕ, k < r → (Fin 4 → SpinIndex) →
        ContinuousMultilinearMap ℂ (fun _ : Fin k => Point) ℂ)
      (u : Spinor.FreeMinus ℂ r)
      (D : (Fin 4 → SpinIndex) → ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ) =>
    ∃ δ ψ, Q r δ ψ ∧ (∀ k h, J k ψ = j k h) ∧ negMasslessFreeRecord ψ r = u ∧ J r ψ = D
  let step : ∀ r : ℕ, (∀ k : ℕ, k < r → (Fin 4 → SpinIndex) →
          ContinuousMultilinearMap ℂ (fun _ : Fin k => Point) ℂ) →
        Spinor.FreeMinus ℂ r → (Fin 4 → SpinIndex) → ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ :=
    fun r j u => if h : ∃ D, ok r j u D then h.choose else 0
  have agree : ∀ r δ ψ, Q r δ ψ →
      step r (fun k _ => J k ψ) (negMasslessFreeRecord ψ r) = J r ψ := by
    intro r δ ψ hψ
    have ha : ∃ D, ok r (fun k _ => J k ψ) (negMasslessFreeRecord ψ r) D :=
      ⟨J r ψ, δ, ψ, hψ, fun _ _ => rfl, rfl, rfl⟩
    rw [show step r (fun k _ => J k ψ) (negMasslessFreeRecord ψ r) = ha.choose from dite_eq_left ha]
    obtain ⟨ε, φ, hφ, hlo, hu, htop⟩ := ha.choose_spec
    rw [← htop]
    let s := min ε δ
    have hs : 0 < s := lt_min hφ.1 hψ.1
    have h1 : ∀ B, AnalyticOnNhd ℂ (fun x => φ x B) (ball (0 : Point) s) :=
      fun B => (hφ.2.1 B).mono (ball_subset_ball (min_le_left ε δ))
    have h2 : ∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (ball (0 : Point) s) :=
      fun B => (hψ.2.1 B).mono (ball_subset_ball (min_le_right ε δ))
    let Δ := fun x B => φ x B - ψ x B
    have hd : Q r s Δ := by
      refine ⟨hs, fun B x hx => (h1 B x hx).fun_sub (h2 B x hx), ?_, ?_⟩
      · intro x hx B σ
        dsimp only [Δ]
        rw [hφ.2.2.1 x (ball_subset_ball (min_le_left ε δ) hx) B σ,
            hψ.2.2.1 x (ball_subset_ball (min_le_right ε δ) hx) B σ]
      · intro m hm A B
        have e := v6_cov_diff (h := g) (E := E) (ψ₁ := φ) (ψ₂ := ψ) ⟨hs,h1⟩ ⟨hs,h2⟩ A B
        obtain ⟨ha₁,hz₁⟩ := hφ.2.2.2 m hm A B
        obtain ⟨ha₂,hz₂⟩ := hψ.2.2.2 m hm A B
        refine ⟨(ha₁.fun_sub ha₂).congr e.symm, ?_⟩
        rw [(e.iteratedFDeriv ℂ m).eq_of_nhds]
        exact (iteratedFDeriv_sub_apply (ha₁.contDiffAt.of_le le_top)
          (ha₂.contDiffAt.of_le le_top)).trans (by rw [hz₁, hz₂, sub_zero])
    have hsub (k : ℕ) (B : Fin 4 → SpinIndex) : J k Δ B = J k φ B - J k ψ B :=
      iteratedFDeriv_sub_apply ((h1 B 0 (mem_ball_self hs)).contDiffAt.of_le le_top)
        ((h2 B 0 (mem_ball_self hs)).contDiffAt.of_le le_top)
    have hv : ∀ k, k < r → ∀ B, J k Δ B = 0 := fun k hk B =>
      (hsub k B).trans (sub_eq_zero.mpr (congrFun (hlo k hk) B))
    have hw : negMasslessFreeRecord Δ r = 0 :=
      (dec_negMasslessFreeRecord_sub (ψ₁ := φ) (ψ₂ := ψ) hs h1 h2 r).trans (sub_eq_zero.mpr hu)
    funext B
    exact sub_eq_zero.mp ((hsub r B).symm.trans
      (v6_finite_kernel (ψ := Δ) hg hE r hd hv hw B))
  refine ⟨step, agree, ?_⟩
  intro δ ψ hψ r
  apply agree r δ ψ
  refine ⟨hψ.1, hψ.2.1, hψ.2.2.1, ?_⟩
  intro m _ A B
  have heq : (fun x => e1MasslessDiv g E ψ x A B) =ᶠ[𝓝 (0 : Point)] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hψ.1))
      fun x hx => hψ.2.2.2 x hx A B
  exact ⟨analyticAt_const.congr heq.symm, by rw [(heq.iteratedFDeriv ℂ m).eq_of_nhds]; simp⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
