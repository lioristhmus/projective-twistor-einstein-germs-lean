module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_joint_negative_field_bound_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

private theorem nmfr_norm_pi_single (i : Index) : ‖(Pi.single i (1 : ℂ) : Point)‖ = 1 := by
  rw [Pi.norm_def]
  have hsup : Finset.univ.sup (fun j : Index => ‖(Pi.single i (1 : ℂ) : Point) j‖₊) = 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · have hle := Finset.le_sup (f := fun j : Index => ‖(Pi.single i (1 : ℂ) : Point) j‖₊)
        (Finset.mem_univ i)
      simpa using hle
  simp [hsup]


private theorem nmfr_residueMinusComp_eq_average
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (r a j : ℕ) (ha : a ≤ r) (hj : j ≤ r + 4) :
    residueMinusComp r (negMasslessFreeRecord ψ r) a j =
      HighestSpinor.average (negMasslessArray ψ r)
        (HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le hj⟩)
        (Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le ha⟩) := by
  unfold residueMinusComp negMasslessFreeRecord
  rw [dite_eq_left ⟨ha, hj⟩]
  unfold HighestSpinor.minusProjection
  have hcomm := Spinor.mixedComponent_comm ℂ r (r + 4)
    ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm
      (HighestSpinor.plusProjection (negMasslessArray ψ r)))
    ⟨a, Nat.lt_succ_of_le ha⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  rw [LinearEquiv.apply_symm_apply] at hcomm
  rw [← hcomm]
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [Spinor.mixedComponent_inverse]
  rfl

private theorem jifc_vectorCauchyFDerivBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} {r C : ℝ}
    (hr : 0 < r) (hd : DifferentiableOn ℂ f (Metric.closedBall x r))
    (hb : ∀ y ∈ Metric.closedBall x r, ‖f y‖ ≤ C) : ‖fderiv ℂ f x‖ ≤ C / r := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x (Metric.mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC hr.le) fun v hv => ?_
  have hv0 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let L : ℂ → E := fun z => x + z • v
  have hL (z : ℂ) : HasDerivAt L v z := by
    simpa only [L, one_smul] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hmaps : MapsTo L (Metric.closedBall 0 (r / ‖v‖)) (Metric.closedBall x r) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖x + z • v - x‖ ≤ r
    rw [add_sub_cancel_left, norm_smul]
    exact (le_div_iff₀ hv0).mp hz
  have hdiff : DifferentiableOn ℂ (f ∘ L) (Metric.closedBall 0 (r / ‖v‖)) :=
    hd.comp (fun z _ => (hL z).differentiableAt.differentiableWithinAt) hmaps
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hv0)
    (hdiff.diffContOnCl_ball subset_rfl) (fun z hz => hb _ (hmaps (Metric.sphere_subset_closedBall hz)))
  have hf := hd.differentiableAt (Metric.closedBall_mem_nhds x hr)
  have hderiv := (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hL 0) (by simp [L])).deriv
  rw [hderiv, div_div_eq_mul_div] at hbound
  calc
    ‖fderiv ℂ f x v‖ ≤ C * ‖v‖ / r := hbound
    _ = (C / r) * ‖v‖ := by ring

private theorem jifc_orderedCauchyBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M s : ℝ) (hs : 0 < s)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) :
    ∀ k : ℕ, ∀ y : E, dist y x ≤ R - k * s → ∀ v : Fin k → E,
      ‖iteratedFDeriv ℂ k f y v‖ ≤ M * (s⁻¹) ^ k * ∏ i, ‖v i‖ := by
  intro k
  induction k with
  | zero =>
    intro y hy v
    rw [iteratedFDeriv_zero_apply, pow_zero, mul_one, Fin.prod_univ_zero, mul_one]
    exact hM y (Metric.mem_closedBall.mpr (by simpa only [Nat.cast_zero, zero_mul, sub_zero] using hy))
  | succ k ih =>
    intro y hy v
    have hks : (0 : ℝ) ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
    rw [Nat.cast_succ] at hy
    have hyΩ : y ∈ Ω := hR (Metric.mem_closedBall.mpr (by nlinarith))
    have hdk : ∀ z ∈ Ω, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) z := fun z hz =>
      ((hf.iteratedFDeriv k) z hz).differentiableAt
    have hdist : ∀ z ∈ Metric.closedBall y s, dist z x ≤ R - k * s := by
      intro z hz
      nlinarith [dist_triangle z y x, Metric.mem_closedBall.mp hz]
    have hsub : Metric.closedBall y s ⊆ Ω := fun z hz =>
      hR (Metric.mem_closedBall.mpr (by linarith [hdist z hz]))
    have hgd : DifferentiableOn ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v))
        (Metric.closedBall y s) := fun z hz =>
      ((hdk z (hsub hz)).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    have hgb : ∀ z ∈ Metric.closedBall y s, ‖iteratedFDeriv ℂ k f z (Fin.tail v)‖ ≤
        M * (s⁻¹) ^ k * ∏ i, ‖Fin.tail v i‖ := fun z hz => ih z (hdist z hz) (Fin.tail v)
    have hnorm := jifc_vectorCauchyFDerivBound hs hgd hgb
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hdk y hyΩ)]
    calc
      _ ≤ ‖fderiv ℂ (fun z => iteratedFDeriv ℂ k f z (Fin.tail v)) y‖ * ‖v 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (s⁻¹) ^ k * (∏ i, ‖Fin.tail v i‖) / s * ‖v 0‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = M * (s⁻¹) ^ (k + 1) * ∏ i, ‖v i‖ := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.tail]
        rw [div_eq_mul_inv]
        ring

private theorem jifc_pointBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Ω : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f Ω) (x : E) (R M : ℝ) (hR₀ : 0 < R) (hM₀ : 0 ≤ M)
    (hR : Metric.closedBall x R ⊆ Ω) (hM : ∀ y ∈ Metric.closedBall x R, ‖f y‖ ≤ M) (d : ℕ) :
    ‖iteratedFDeriv ℂ d f x‖ ≤ M * (((d + 1 : ℕ) : ℝ) / R) ^ d := by
  let s : ℝ := R / ((d + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hinv : s⁻¹ = ((d + 1 : ℕ) : ℝ) / R := by dsimp [s]; rw [inv_div]
  rw [← hinv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v =>
    jifc_orderedCauchyBound hf x R M s hs hR hM d x ?_ v
  rw [dist_self, sub_nonneg]
  dsimp [s]
  rw [mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_succ]
  nlinarith

private theorem ojFac (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
  have he : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h1 := Real.pow_div_factorial_le_exp (x := ((n + 1 : ℕ) : ℝ)) (by positivity) (n + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ,
    mul_comm (((n + 1 : ℕ) : ℝ)) ((n.factorial : ℕ) : ℝ),
    mul_div_mul_right _ _ (by positivity), he] at h1
  exact h1


private theorem jointRecords_compact_finset_norm_bound {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {K : Set E} (hK : IsCompact K) (F : ι → E → ℂ) (hC : ∀ i, ContinuousOn (F i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B := by
  by_cases hne : K.Nonempty
  · have h1 : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ K, ‖F i z‖ ≤ b := fun i => by
      obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne (hC i).norm
      exact ⟨‖F i z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
    choose b hb0 hble using h1
    refine ⟨∑ i : ι, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i z hz => ?_⟩
    exact (hble i z hz).trans (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i))
  · exact ⟨0, le_rfl, fun _ z hz => absurd ⟨z, hz⟩ hne⟩


private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

private theorem ojIta {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {f : P × Point → ℂ} (n : ℕ) (v : Fin n → Point) (t : P × Point)
    (ha : AnalyticAt ℂ f t) :
    AnalyticAt ℂ (fun y : P × Point => iteratedFDeriv ℂ n (fun x => f (y.1,x)) y.2 v) t := by
  induction n generalizing t with
  | zero => simpa only [iteratedFDeriv_zero_apply] using ha
  | succ n ih =>
    let H (y : P × Point) := iteratedFDeriv ℂ n (fun x => f (y.1,x)) y.2 (Fin.tail v)
    have hH : AnalyticAt ℂ H t := ih (Fin.tail v) t ha
    have hv : AnalyticAt ℂ (fun y => fderiv ℂ H y (0, v 0)) t :=
      ojApply hH.fderiv analyticAt_const
    apply hv.congr
    filter_upwards [ha.eventually_analyticAt, hH.eventually_analyticAt] with y hy hg
    have hf : AnalyticAt ℂ (fun x => f (y.1,x)) y.2 :=
      hy.comp (f := fun x => (y.1, x)) (analyticAt_const.prod analyticAt_id)
    have hd := hg.differentiableAt.hasFDerivAt.comp (f := fun z : Point => (y.1,z)) y.2
      (hasFDerivAt_prodMk_right y.1 y.2)
    have hp : AnalyticOnNhd ℂ (fun x => f (y.1,x)) {y.2} := by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hf
    rw [iteratedFDeriv_succ_apply_left,
        ← fderiv_continuousMultilinear_apply_const_apply
          (hp.iteratedFDeriv n _ (Set.mem_singleton _)).differentiableAt]
    exact congrArg (fun L : Point →L[ℂ] ℂ => L (v 0)) hd.fderiv.symm

theorem S_7_1_joint_negative_field_bound_v4_v1 (hEv : T_3_1_residue_component_ev_bounds) :
    T_7_1_joint_negative_field_bound_v4 := by
  intro k Ω K ρ ψ hK hsub hρ ha
  constructor
  · intro n a j p hp
    by_cases h : a ≤ n ∧ j ≤ n + 4
    · simp only [nmfr_residueMinusComp_eq_average _ n a j h.1 h.2, HighestSpinor.average]
      refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun τ _ => ?_)
      have hentry (u : HighestSpinor.Slots n → SpinIndex) (q : Fin n → SpinIndex) :
          AnalyticAt ℂ (fun p => negMasslessArray (ψ p) n u q) p :=
        (ojIta n (fun i => Pi.single (q i,u (Sum.inl i)) (1 : ℂ)) (p,0)
          (ha (fun i => u (Sum.inr i)) (p,0) ⟨hp,mem_ball_self hρ⟩)).comp
            (f := fun t => (t,0)) (analyticAt_id.prod analyticAt_const)
      exact hentry _ _
    · simp only [residueMinusComp, dite_eq_right h]
      exact analyticAt_const
  let d := ρ / 2
  have hd : 0 < d := half_pos hρ
  have hdc : closedBall (0 : Point) d ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨M,hM,hmb⟩ := jointRecords_compact_finset_norm_bound
    (hK.prod (isCompact_closedBall (0 : Point) d))
    (fun i u => ψ u.1 u.2 i) (fun i => (ha i).continuousOn.mono (prod_mono hsub hdc))
  let C := (M+1) * Real.exp 1
  let R := d / Real.exp 1
  have hC_pos : 0 < C := by unfold C; positivity
  have hR_pos : 0 < R := by unfold R; positivity
  refine ⟨4 * C, R / 2, by positivity, half_pos hR_pos, ?_⟩
  intro t ht r
  have harr_bd : ∀ (n : ℕ) (u : HighestSpinor.Slots n → SpinIndex) (q : Fin n → SpinIndex),
      ‖negMasslessArray (ψ t) n u q‖ ≤ C * (n.factorial : ℝ) * (R ^ n)⁻¹ := by
    intro n u q
    let i : Fin 4 → SpinIndex := fun j => u (Sum.inr j)
    let F := fun x => ψ t x i
    have han : AnalyticOnNhd ℂ F (ball 0 ρ) := fun x hx =>
      (ha i (t,x) ⟨hsub ht,hx⟩).comp (f := fun z => (t,z)) (analyticAt_const.prod analyticAt_id)
    have hest := jifc_pointBound han 0 d (M+1) hd (by positivity) hdc
      (fun x hx => (hmb i (t,x) ⟨ht,hx⟩).trans (le_add_of_nonneg_right zero_le_one)) n
    let v : Fin n → Point := fun j => Pi.single (q j,u (Sum.inl j)) (1 : ℂ)
    have hpn := (iteratedFDeriv ℂ n F 0).le_opNorm v
    simp only [v,nmfr_norm_pi_single, Finset.prod_const_one, mul_one] at hpn
    refine (hpn.trans hest).trans ?_
    rw [div_pow, div_eq_mul_inv, ← mul_assoc]
    have hle := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp (ojFac n)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ M+1)) (by positivity : 0 ≤ (d ^ n)⁻¹)).trans_eq ?_
    unfold C R
    rw [div_pow d (Real.exp 1), inv_div, pow_succ]
    ring
  have hcomp_bd : ∀ a j : ℕ, ‖residueMinusComp r (negMasslessFreeRecord (ψ t) r) a j‖ ≤
      C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
    intro a j
    by_cases h : a ≤ r ∧ j ≤ r + 4
    · rw [nmfr_residueMinusComp_eq_average (ψ t) r a j h.1 h.2]
      unfold HighestSpinor.average
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hsum_le :
          ‖∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
            negMasslessArray (ψ t) r ((HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le h.2⟩) ∘ σ)
              ((Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le h.1⟩) ∘ τ)‖ ≤
          ((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
        calc
          _ ≤ ∑ σ : Equiv.Perm (HighestSpinor.Slots r),
                ‖∑ τ : Equiv.Perm (Fin r),
                  negMasslessArray (ψ t) r ((HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le h.2⟩) ∘ σ)
                    ((Spinor.canonicalSlots ⟨a, Nat.lt_succ_of_le h.1⟩) ∘ τ)‖ := norm_sum_le _ _
          _ ≤ ∑ σ : Equiv.Perm (HighestSpinor.Slots r),
                ∑ τ : Equiv.Perm (Fin r), (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
              apply Finset.sum_le_sum; intro σ _
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => harr_bd r _ _)
          _ = ((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
                Fintype.card_fin, nsmul_eq_mul]
              ring
      have hn_pos : (0 : ℝ) < ((r + 4).factorial : ℝ) * (r.factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      calc
        _ ≤ (((r + 4).factorial : ℝ) * (r.factorial : ℝ))⁻¹ *
              (((r + 4).factorial : ℝ) * (r.factorial : ℝ) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hn_pos))
        _ = C * (r.factorial : ℝ) * (R ^ r)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn_pos), one_mul]
    · simp only [residueMinusComp, dite_eq_right h, norm_zero]
      positivity
  have hev := (hEv.2 r (negMasslessFreeRecord (ψ t) r)).2 (C * (r.factorial : ℝ) * (R ^ r)⁻¹) hcomp_bd
  have hpow : (2 : ℝ) ^ (r + 2) * (C * (r.factorial : ℝ) * (R ^ r)⁻¹) =
      4 * C * (r.factorial : ℝ) * ((R / 2) ^ r)⁻¹ := by
    rw [pow_add, div_pow R 2, inv_div]
    ring
  linarith

end ProjectiveTwistorEinsteinGerms.Cards
