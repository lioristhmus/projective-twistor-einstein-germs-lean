module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_ode_data_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_connection_analytic_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem j6_block4_smul (a : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 (a • A) (a • B) (a • C) (a • D) = a • i3Block4 A B C D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  have hEq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M y (σ i) i := by
    ext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hM (σ i) i)

private theorem j6_analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  have hEq : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    ext y
    exact Matrix.adjugate_apply (M y) i j
  rw [hEq]
  refine j6_analyticAt_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    have : (fun y => (M y).updateRow a (Pi.single i (1 : ℂ)) a b) =
        fun _ : E => (Pi.single i (1 : ℂ) : n → ℂ) b := by
      ext y; simp [Matrix.updateRow_self]
    rw [this]
    exact analyticAt_const
  · have : (fun y => (M y).updateRow j (Pi.single i (1 : ℂ)) a b) = fun y => M y a b := by
      ext y; simp [Matrix.updateRow_ne ha]
    rw [this]
    exact hM a b

private theorem j6_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  have hdetA : AnalyticAt ℂ (fun y => (M y).det) x := j6_analyticAt_det hM
  have hadjA : AnalyticAt ℂ (fun y => (M y).adjugate i j) x := j6_analyticAt_adjugate hM i j
  have hEv : (fun y => (M y)⁻¹ i j) =ᶠ[𝓝 x] fun y => ((M y).det)⁻¹ * (M y).adjugate i j := by
    filter_upwards [hdetA.continuousAt.eventually_ne hdet] with y _
    simp [Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((hdetA.inv hdet).mul hadjA).congr hEv.symm

private theorem j6_hit_geo {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    IsGeodesicFlowOn g R K T γ := h.2.2.2.2.2.2.1

private theorem j6_hit_kbound {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K := h.2.2.2.2.2.2.2.1

private theorem j6_hit_stay {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀ :=
  h.2.2.2.2.2.2.2.2.1

private theorem j6_hit_uniq {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (p : Index) (x k : Point), ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ →
      ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x k t p = γ x k t' p → t = t' :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem j6_analyticAt_block4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B C D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hA : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => A p a b) x)
    (hB : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => B p a b) x)
    (hC : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => C p a b) x)
    (hD : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => D p a b) x)
    (i j : Fin 4) : AnalyticAt ℂ (fun p => i3Block4 (A p) (B p) (C p) (D p) i j) x := by
  fin_cases i <;> fin_cases j <;> dsimp [i3Block4] <;>
    first | exact hA _ _ | exact hB _ _ | exact hC _ _ | exact hD _ _

private theorem j6_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point}
    (he : f₁ =ᶠ[𝓝 x] f₂) (a : Index) : coordPartial a f₁ x = coordPartial a f₂ x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem j6_hasDerivAt_pi {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ} {d : ι → ℂ} {x : ℂ} :
    HasDerivAt f d x ↔ ∀ i, HasDerivAt (fun z => f z i) (d i) x :=
  hasFDerivAtFilter_pi'

private theorem j6_hasDerivAt_shift (x : Point) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a (1 : ℂ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ))).const_add x
  convert h using 1
  · ext t b; by_cases hba : b = a <;> simp [shift, hba]
  · simp

private theorem j6_const_of_hasDerivAt_zero {D : Set ℂ} {f : ℂ → ℂ} {s0 t : ℂ}
    (hconv : Convex ℝ D) (hs0 : s0 ∈ D) (ht : t ∈ D)
    (hd : ∀ u ∈ D, HasDerivAt f 0 u) :
    f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) • s0) ((-1 : ℝ) • s0) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)).smul_const s0
    have h2 : HasDerivAt (fun x : ℝ => x • t) ((1 : ℝ) • t) u :=
      (hasDerivAt_id u).smul_const t
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := by
    intro u hu
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hfd := (hcomp u hu).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      rw [hfd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) u hu)]
      ext; simp)
    (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = t := by simp [γ]
  have h0 : γ 0 = s0 := by simp [γ]
  simpa only [Function.comp_apply, h1, h0] using hconst

private theorem j6_frame_det_ne_zero {M F : Matrix Index Index ℂ}
    (hGram : Fᵀ * M * F = FixedTangent.metric) : F.det ≠ 0 := by
  have hmet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  intro h0
  have hd := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
  exact hmet hd.symm

private theorem j6_frameConn_smul (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (y v : Point) (a : ℂ) :
    j6FrameConn g F y (a • v) = a • j6FrameConn g F y v := by
  unfold j6FrameConn
  dsimp only
  have hM : Matrix.of (fun m i =>
      (∑ b : Index, (a • v) b * coordPartial b (fun z => F z m i) y) +
      ∑ b : Index, ∑ n : Index,
        connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
            (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
          (a • v) b * F y n i) =
      a • Matrix.of (fun m i =>
        (∑ b : Index, v b * coordPartial b (fun z => F z m i) y) +
        ∑ b : Index, ∑ n : Index,
          connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
            v b * F y n i) := by
    ext m i
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_add,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hM, Matrix.mul_smul]

private theorem j6_analyticAt_comp_pair
    {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {h : F₁ × F₂ → G} {f₁ : E → F₁} {f₂ : E → F₂} {x : E} {y₁ : F₁} {y₂ : F₂}
    (hh : AnalyticAt ℂ h (y₁, y₂))
    (hf₁ : AnalyticAt ℂ f₁ x) (hf₂ : AnalyticAt ℂ f₂ x)
    (hy₁ : f₁ x = y₁) (hy₂ : f₂ x = y₂) :
    AnalyticAt ℂ (fun p => h (f₁ p, f₂ p)) x :=
  hh.comp_of_eq (hf₁.prod hf₂) (Prod.ext hy₁ hy₂)

private theorem j6_hasDerivAt_mat_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {dM : Matrix n n ℂ} {t : ℂ}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun s => M s i j) t)
    (hDet : (M t).det ≠ 0)
    (hDer : ∀ i j : n, HasDerivAt (fun s => M s i j) (dM i j) t) :
    ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (-((M t)⁻¹ * dM * (M t)⁻¹) i j) t := by
  have hInvAn : ∀ i j : n, AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t :=
    j6_analyticAt_inv hAn hDet
  let dMinv : Matrix n n ℂ := Matrix.of fun i j => deriv (fun s => (M s)⁻¹ i j) t
  have hInvDer : ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (dMinv i j) t :=
    fun i j => (hInvAn i j).differentiableAt.hasDerivAt
  have hDetCont : ContinuousAt (fun s => (M s).det) t := (j6_analyticAt_det hAn).continuousAt
  have hEvUnit : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    Filter.Eventually.mono (hDetCont.preimage_mem_nhds (isOpen_ne.mem_nhds hDet)) fun _ hs =>
      isUnit_iff_ne_zero.mpr hs
  have hProdEq : ∀ i j : n, (dM * (M t)⁻¹ + M t * dMinv) i j = 0 := by
    intro i j
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hDer i k).fun_mul (hInvDer k j))
    have hev : (fun s => ∑ k : n, M s i k * (M s)⁻¹ k j) =ᶠ[𝓝 t]
        (fun _ => (1 : Matrix n n ℂ) i j) :=
      hEvUnit.mono fun s hs => by
        have h1 := Matrix.mul_nonsing_inv (M s) hs
        simpa [Matrix.mul_apply] using congrArg (fun A : Matrix n n ℂ => A i j) h1
    have h0 := (hsum.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t _)
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, add_comm] using h0
  have hMatEq : dM * (M t)⁻¹ + M t * dMinv = 0 := Matrix.ext hProdEq
  have hL : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr hDet)
  have hdMinv : dMinv = -((M t)⁻¹ * dM * (M t)⁻¹) := by
    have h1 : (M t)⁻¹ * (dM * (M t)⁻¹ + M t * dMinv) = 0 := by rw [hMatEq, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  intro i j
  have h := hInvDer i j
  rw [hdMinv] at h
  exact h

private theorem j6_hasDerivAt_det2_ode
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hTr : SpinConnectionAlgebra.TraceFree U)
    (hDer : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t) :
    HasDerivAt (fun s => (A s).det) 0 t := by
  have hEq : (fun s => (A s).det) = fun s => A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0 := by
    funext s; exact Matrix.det_fin_two (A s)
  rw [hEq]
  have h := ((hDer 0 0).fun_mul (hDer 1 1)).fun_sub ((hDer 0 1).fun_mul (hDer 1 0))
  refine h.congr_deriv ?_
  have ht : U 0 0 + U 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hTr
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0) * ht

private theorem j6_sl2_inv_eq_adj {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) :
    A⁻¹ = i3Adjugate2 A := by
  apply Matrix.inv_eq_right_inv
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

private theorem j6_sl2_inv_hasDerivAt_ode
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hDetEv : ∀ᶠ s in 𝓝 t, (A s).det = 1)
    (hTr : SpinConnectionAlgebra.TraceFree U)
    (hDer : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t) :
    ∀ i j : Fin 2, HasDerivAt (fun s => (A s)⁻¹ i j) (((A t)⁻¹ * U) i j) t := by
  have ht : U 0 0 + U 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hTr
  have hDet_t : (A t).det = 1 := hDetEv.self_of_nhds
  intro i j
  have hEv : (fun s => (A s)⁻¹ i j) =ᶠ[𝓝 t] fun s => i3Adjugate2 (A s) i j :=
    hDetEv.mono fun s hs => by dsimp only; rw [j6_sl2_inv_eq_adj hs]
  rw [j6_sl2_inv_eq_adj hDet_t]
  fin_cases i <;> fin_cases j
  · refine ((hDer 1 1).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -A t 1 1 * ht
  · refine (((hDer 0 1).neg).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination A t 0 1 * ht
  · refine (((hDer 1 0).neg).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination A t 1 0 * ht
  · refine ((hDer 0 0).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -A t 0 0 * ht

private theorem j6_vectorMatrix_inv_hasDerivAt
    {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U V : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hDetA : ∀ᶠ s in 𝓝 t, (A s).det = 1) (hDetB : ∀ᶠ s in 𝓝 t, (B s).det = 1)
    (hTrU : SpinConnectionAlgebra.TraceFree U) (hTrV : SpinConnectionAlgebra.TraceFree V)
    (hDerA : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t)
    (hDerB : ∀ i j : Fin 2, HasDerivAt (fun s => B s i j) (-(V * B t) i j) t) :
    let Minv : ℂ → Matrix Index Index ℂ := fun s i j => (A s)⁻¹ i.1 j.1 * (B s)⁻¹ i.2 j.2
    ∀ i j : Index, HasDerivAt (fun s => Minv s i j)
      ((Minv t * SpinConnectionAlgebra.tensorSum U V) i j) t := by
  intro Minv i j
  have hA := j6_sl2_inv_hasDerivAt_ode hDetA hTrU hDerA i.1 j.1
  have hB := j6_sl2_inv_hasDerivAt_ode hDetB hTrV hDerB i.2 j.2
  refine (hA.fun_mul hB).congr_deriv ?_
  rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
  change (((A t)⁻¹ * U) a b * (B t)⁻¹ a' b' + (A t)⁻¹ a b * ((B t)⁻¹ * V) a' b') =
    (Minv t * SpinConnectionAlgebra.tensorSum U V) (a, a') (b, b')
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Minv, SpinConnectionAlgebra.tensorSum, mul_add, Finset.sum_add_distrib,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => by ring

private theorem j6_kron_one (a a' b b' : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) a b * (1 : Matrix (Fin 2) (Fin 2) ℂ) a' b' =
      (1 : Matrix Index Index ℂ) (a, a') (b, b') := by
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2]

private theorem j6_block4_diag_mul_topLeft (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    (i3Block4 U 0 0 V * P) (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      (U * Matrix.of (fun r s : Fin 2 => P (Fin.castAdd 2 r) (Fin.castAdd 2 s))) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem j6_block4_diag_mul_botRight (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    (i3Block4 U 0 0 V * P) (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      (V * Matrix.of (fun r s : Fin 2 => P (Fin.natAdd 2 r) (Fin.natAdd 2 s))) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem j6_smul_block4_diag (c : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 (c • U) 0 0 (c • V) = c • i3Block4 U 0 0 V := by
  simpa only [smul_zero] using j6_block4_smul c U 0 0 V

private theorem j6_lt_of_lt_div_five {a r : ℝ} (hr : 0 < r) (h : a < r / 5) : a < r := by
  linarith only [hr, h]

private theorem j6_scaled_ray_ode
    {Γ : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {G : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {A_ray : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {r_ode T_loc c : ℝ} {x k : Point}
    (hTloc_pos : 0 < T_loc) (hc_ne : (c : ℂ) ≠ 0)
    (hG_init : ∀ p ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode, G (p.1, 0) = 1)
    (hG_ode : ∀ p ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode, ∀ i j : Fin 4,
      HasDerivAt (fun ζ => G (p.1, ζ) i j) (-(Γ p * G p) i j) p.2)
    (hmem : ∀ t : ℂ, ‖t‖ < T_loc → ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode)
    (hΓ_sc : ∀ t : ℂ, ‖t‖ < T_loc → Γ ((x, (c : ℂ) • k), t / (c : ℂ)) = (c : ℂ) • A_ray t) :
    J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc) A_ray (fun t => G ((x, (c : ℂ) • k), t / (c : ℂ))) := by
  refine ⟨by simpa using hTloc_pos, ?_, ?_⟩
  · simpa only [zero_div] using hG_init ((x, (c : ℂ) • k), 0) (by simpa [zero_div] using hmem 0 (by simpa using hTloc_pos))
  · intro t ht i j
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hdG := hG_ode ((x, (c : ℂ) • k), t / (c : ℂ)) (hmem t ht') i j
    have hcomp := hdG.comp t ((hasDerivAt_id t).div_const (c : ℂ))
    refine hcomp.congr_deriv ?_
    change -(Γ ((x, (c : ℂ) • k), t / (c : ℂ)) * G ((x, (c : ℂ) • k), t / (c : ℂ))) i j * (1 / (c : ℂ)) =
      -(A_ray t * G ((x, (c : ℂ) • k), t / (c : ℂ))) i j
    rw [hΓ_sc t ht', Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hc_ne]

private theorem j6_curved_parallel_spinors
    (hLT : T_j_2_regular_connection_analytic_v6)
    {gE : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {R K T r_loc T_loc : ℝ} {P_spin_t : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {x k : Point} (κ₀ π₀ : Fin 2 → ℂ)
    (hTloc_pos : 0 < T_loc) (hrloc_le_R : r_loc ≤ R) (hTloc_le_T : T_loc ≤ T)
    (hx : ‖x‖ < r_loc) (hk : ‖k‖ < K) (hk_eq : k = (F x).mulVec (spinCovector κ₀ π₀))
    (hgRegR : ∀ y : Point, ‖y‖ < R → (∀ a b, AnalyticAt ℂ (fun z => gE z a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0)
    (hRadR : IsRadialFrameOn gE R F)
    (hγAn : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (hγGeo : IsGeodesicFlowOn gE R K T γ)
    (hγ_stay : ∀ t : ℂ, ‖t‖ < T_loc → ‖γ x k t‖ < R)
    (hPs_ode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
      (fun t => i3Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) 0 0
        (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))) P_spin_t) :
    let U_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    let V_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    ∃ κ π : ℂ → Fin 2 → ℂ,
      J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc) U_ray V_ray κ π ∧
      κ 0 = κ₀ ∧ π 0 = π₀ ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
        (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t) := by
  intro U_ray V_ray
  let As : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t i j => P_spin_t t (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let Bs : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t i j => P_spin_t t (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hAs0 : As 0 = 1 := by
    ext i j; simp only [As, hPs_ode.2.1, Matrix.one_apply, Fin.castAdd_inj]
  have hBs0 : Bs 0 = 1 := by
    ext i j; simp only [Bs, hPs_ode.2.1, Matrix.one_apply, Fin.natAdd_inj]
  have hAs_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i j : Fin 2,
      HasDerivAt (fun s => As s i j) (-(U_ray t * As t) i j) t := by
    intro t ht i j
    refine (hPs_ode.2.2 t ht (Fin.castAdd 2 i) (Fin.castAdd 2 j)).congr_deriv ?_
    exact congrArg Neg.neg (j6_block4_diag_mul_topLeft (U_ray t) (V_ray t) (P_spin_t t) i j)
  have hBs_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i j : Fin 2,
      HasDerivAt (fun s => Bs s i j) (-(V_ray t * Bs t) i j) t := by
    intro t ht i j
    refine (hPs_ode.2.2 t ht (Fin.natAdd 2 i) (Fin.natAdd 2 j)).congr_deriv ?_
    exact congrArg Neg.neg (j6_block4_diag_mul_botRight (U_ray t) (V_ray t) (P_spin_t t) i j)
  have hSkew : ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
      SpinConnectionAlgebra.TraceFree (U_ray t) ∧ SpinConnectionAlgebra.TraceFree (V_ray t) ∧
      j6FrameConn gE F (γ x k t) (deriv (γ x k) t) =
        SpinConnectionAlgebra.tensorSum (U_ray t) (V_ray t) := by
    intro t ht
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hs := hLT.2.1 (hγ_stay t ht') hgRegR hRadR (deriv (γ x k) t)
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hDetA : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, (As t).det = 1 := fun t ht => by
    have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht
      (fun s hs => j6_hasDerivAt_det2_ode (hSkew s hs).1 (hAs_der s hs))
    rwa [hAs0, Matrix.det_one] at h0
  have hDetB : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, (Bs t).det = 1 := fun t ht => by
    have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht
      (fun s hs => j6_hasDerivAt_det2_ode (hSkew s hs).2.1 (hBs_der s hs))
    rwa [hBs0, Matrix.det_one] at h0
  let κ : ℂ → Fin 2 → ℂ := fun t => (As t).mulVec κ₀
  let π : ℂ → Fin 2 → ℂ := fun t => (Bs t).mulVec π₀
  have hPar : J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc) U_ray V_ray κ π := by
    refine ⟨fun t ht => ⟨(hSkew t ht).1, (hSkew t ht).2.1⟩, fun t ht a => ⟨?_, ?_⟩⟩
    · have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hAs_der t ht a b).mul_const (κ₀ b))
      refine hs.congr_deriv ?_
      simp only [κ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hBs_der t ht a b).mul_const (π₀ b))
      refine hs.congr_deriv ?_
      simp only [π, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  refine ⟨κ, π, hPar, by simp [κ, hAs0], by simp [π, hBs0], ?_⟩
  let v_F : ℂ → Point := fun t => (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t)
  let Minv : ℂ → Matrix Index Index ℂ := fun t i j => (As t)⁻¹ i.1 j.1 * (Bs t)⁻¹ i.2 j.2
  have hγ_an_t : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, AnalyticAt ℂ (γ x k) t := by
    intro t ht
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hq : (x, k, t) ∈ flowDom R K T := ⟨hx.trans_le hrloc_le_R, hk, ht'.trans_le hTloc_le_T⟩
    have hinj : AnalyticAt ℂ (fun s : ℂ => (x, k, s)) t :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact (hγAn (x, k, t) hq).comp_of_eq hinj rfl
  have hvF_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i : Index,
      HasDerivAt (fun s => v_F s i) (-((j6FrameConn gE F (γ x k t) (deriv (γ x k) t)).mulVec (v_F t)) i) t := by
    intro t ht i
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hstay := hγ_stay t ht'
    have hstayB : γ x k t ∈ Metric.ball (0 : Point) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hstay
    have hF_an_t : ∀ m r, AnalyticAt ℂ (fun s => F (γ x k s) m r) t := fun m r =>
      ((hRadR.2 _ hstayB).1 m r).comp (hγ_an_t t ht)
    have hFdet_t : (F (γ x k t)).det ≠ 0 := j6_frame_det_ne_zero (hRadR.2 _ hstayB).2.1
    let dF : Matrix Index Index ℂ := Matrix.of fun m r =>
      ∑ a : Index, deriv (γ x k) t a * coordPartial a (fun z => F z m r) (γ x k t)
    have hF_der_t : ∀ m r, HasDerivAt (fun s => F (γ x k s) m r) (dF m r) t := by
      intro m r
      have hFfd := ((hRadR.2 _ hstayB).1 m r).differentiableAt.hasFDerivAt
      have hcomp := hFfd.comp_hasDerivAt t (hγ_an_t t ht).differentiableAt.hasDerivAt
      refine hcomp.congr_deriv ?_
      have hdecomp : deriv (γ x k) t = ∑ a : Index, deriv (γ x k) t a • Pi.single a (1 : ℂ) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      dsimp only [dF, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have hfd' : HasFDerivAt (fun z => F z m r) (fderiv ℂ (fun z => F z m r) (γ x k t)) (shift (γ x k t) a 0) := by
        simpa [shift_zero] using hFfd
      exact (hfd'.comp_hasDerivAt 0 (j6_hasDerivAt_shift (γ x k t) a)).deriv.symm
    have hFinv_der := j6_hasDerivAt_mat_inv hF_an_t hFdet_t hF_der_t
    have hγdd := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).2.2 t (ht'.trans_le hTloc_le_T)
    have hγd_der : ∀ m : Index, HasDerivAt (fun s => deriv (γ x k) s m)
        (-christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) m) t :=
      fun m => (j6_hasDerivAt_pi.mp hγdd) m
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
      (hFinv_der i m).fun_mul (hγd_der m))
    refine hsum.congr_deriv ?_
    have hFmul : F (γ x k t) * (F (γ x k t))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet_t)
    have hF_vF : (F (γ x k t)).mulVec (v_F t) = deriv (γ x k) t := by
      simp only [v_F, Matrix.mulVec_mulVec, hFmul, Matrix.one_mulVec]
    let gS : MetricField := fun z => (1 / 2 : ℂ) • (gE z + (gE z).transpose)
    have hgS_ev : gS =ᶠ[𝓝 (γ x k t)] gE :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hstayB) fun z hz => by
        have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        ext a b; simp [gS, (hgRegR z hz').2.1 a b]; ring
    have hconn_eq : ∀ a n m,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m =
        connection gE (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gE) (γ x k t) a n m := by
      intro a n m
      have hmf : metricFirst gS (γ x k t) = metricFirst gE (γ x k t) := by
        funext a' b' c'
        exact j6_coordPartial_congr (hgS_ev.mono fun z hz => congrFun (congrFun hz b') c') a'
      simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, hgS_ev.self_of_nhds]
    have hchr : christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) =
        (Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
          connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
            deriv (γ x k) t a * F (γ x k t) n r).mulVec (v_F t) := by
      funext m
      rw [← hF_vF]
      simp only [christoffelAction, Matrix.mulVec, dotProduct, Matrix.of_apply, hconn_eq,
        Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
    have hdF_vF : dF.mulVec (v_F t) = (dF * (F (γ x k t))⁻¹).mulVec (deriv (γ x k) t) := by
      simp [v_F, Matrix.mulVec_mulVec]
    have hRHS : -((j6FrameConn gE F (γ x k t) (deriv (γ x k) t)).mulVec (v_F t)) i =
        -(((F (γ x k t))⁻¹ * dF * (F (γ x k t))⁻¹).mulVec (deriv (γ x k) t) i +
          ((F (γ x k t))⁻¹.mulVec (christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t))) i) := by
      unfold j6FrameConn
      change -(((F (γ x k t))⁻¹ * (dF + Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
          deriv (γ x k) t a * F (γ x k t) n r)).mulVec (v_F t)) i = _
      rw [Matrix.mul_add, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdF_vF, ← hchr, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hRHS]
    simp only [Matrix.mulVec, dotProduct, neg_add, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_neg, neg_mul]
  have hConst : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i : Index,
      (Minv t).mulVec (v_F t) i = (Minv 0).mulVec (v_F 0) i := by
    intro t ht i
    refine j6_const_of_hasDerivAt_zero (f := fun s => (Minv s).mulVec (v_F s) i) (s0 := (0 : ℂ))
      (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht (fun s hs => ?_)
    have hMinv_der := j6_vectorMatrix_inv_hasDerivAt
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hDetA)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hDetB)
      (hSkew s hs).1 (hSkew s hs).2.1 (hAs_der s hs) (hBs_der s hs)
    have hprod := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hMinv_der i j).fun_mul (hvF_der s hs j))
    refine hprod.congr_deriv ?_
    rw [← (hSkew s hs).2.2]
    change (∑ j : Index, ((Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)) i j * v_F s j +
      Minv s i j * -((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) j))) = 0
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Index, (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)) i j * v_F s j) =
        (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) i := rfl
    have h2 : (∑ j : Index, Minv s i j * -((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) j)) =
        -((Minv s).mulVec ((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s)) i) := by
      simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    have h3 : (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) =
        (Minv s).mulVec ((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s)) := by
      rw [← Matrix.mulVec_mulVec]
    rw [h1, h2, h3, add_neg_cancel]
  intro t ht
  have hγ0 : γ x k 0 = x := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).1
  have hγd0 : deriv (γ x k) 0 = k := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).2.1
  have hF0_det : (F x).det ≠ 0 :=
    j6_frame_det_ne_zero (hRadR.2 x (by simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le hrloc_le_R)).2.1
  have hvF0 : v_F 0 = spinCovector κ₀ π₀ := by
    simp only [v_F, hγ0, hγd0]
    rw [hk_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF0_det), Matrix.one_mulVec]
  have h1inv2 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp
  have hMinv0 : Minv 0 = 1 := by
    ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    simp only [Minv, hAs0, hBs0, h1inv2]
    exact j6_kron_one a a' b b'
  have hEq0 : (Minv t).mulVec (v_F t) = spinCovector κ₀ π₀ := by
    funext i; rw [hConst t ht i, hMinv0, Matrix.one_mulVec, hvF0]
  let Mt : Matrix Index Index ℂ := fun i j => As t i.1 j.1 * Bs t i.2 j.2
  have hM_mul : Mt * Minv t = 1 := by
    have hAu : As t * (As t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hDetA t ht]; exact isUnit_one)
    have hBu : Bs t * (Bs t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hDetB t ht]; exact isUnit_one)
    ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hfact : (∑ x1 : Fin 2, ∑ x2 : Fin 2, Mt (a, a') (x1, x2) * Minv t (x1, x2) (b, b')) =
        (∑ x1 : Fin 2, As t a x1 * (As t)⁻¹ x1 b) * (∑ x2 : Fin 2, Bs t a' x2 * (Bs t)⁻¹ x2 b') := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      simp only [Mt, Minv]; ring
    rw [hfact]
    have h1 : (∑ x1 : Fin 2, As t a x1 * (As t)⁻¹ x1 b) = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
      simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a b) hAu
    have h2 : (∑ x2 : Fin 2, Bs t a' x2 * (Bs t)⁻¹ x2 b') = (1 : Matrix (Fin 2) (Fin 2) ℂ) a' b' := by
      simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a' b') hBu
    rw [h1, h2]
    exact j6_kron_one a a' b b'
  calc v_F t = (Mt * Minv t).mulVec (v_F t) := by rw [hM_mul, Matrix.one_mulVec]
    _ = Mt.mulVec (spinCovector κ₀ π₀) := by rw [← Matrix.mulVec_mulVec, hEq0]
    _ = spinCovector (κ t) (π t) := by
        funext i; rcases i with ⟨a, a'⟩
        simp only [Mt, κ, π, spinCovector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring

theorem S_j_2_regular_ode_data_v6_v1
    (hLT : T_j_2_regular_connection_analytic_v6)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (h42rep : T_4_2_flow_reparam) : T_j_2_regular_ode_data_v6 := by
  intro gE hg0 F γ ρ₀ R K T r_cap T_cap hRpos h3RT hRρ hKpos hrcap hTcap hgReg hFam hγAn hFClose hγVel hHitData
  have hRadR : IsRadialFrameOn gE R F := (hFam R T hRpos le_rfl le_rfl).1
  have hgRegR : ∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0 :=
    fun y hy => hgReg y (hy.trans hRρ)
  -- Analyticity of γ and deriv γ at ((0, 0), 0)
  let γ_pack : (Point × Point) × ℂ → Point := fun p => γ p.1.1 p.1.2 p.2
  have hT_pos : 0 < T := by linarith only [hRpos, h3RT]
  have h0_flow : ((0 : Point), (0 : Point), (0 : ℂ)) ∈ flowDom R K T := by
    simp only [flowDom, Set.mem_ofPred_eq, norm_zero]; exact ⟨hRpos, hKpos, hT_pos⟩
  have hγ_an0 : AnalyticAt ℂ γ_pack ((0, 0), 0) := by
    let swapCLM : ((Point × Point) × ℂ) →L[ℂ] (Point × Point × ℂ) :=
      ((ContinuousLinearMap.fst ℂ Point Point).comp (ContinuousLinearMap.fst ℂ (Point × Point) ℂ)).prod
        (((ContinuousLinearMap.snd ℂ Point Point).comp (ContinuousLinearMap.fst ℂ (Point × Point) ℂ)).prod
          (ContinuousLinearMap.snd ℂ (Point × Point) ℂ))
    exact (hγAn ((0 : Point), (0 : Point), (0 : ℂ)) h0_flow).comp_of_eq (swapCLM.analyticAt ((0, 0), 0)) rfl
  have hγ_deriv_an0 : AnalyticAt ℂ (fun p : (Point × Point) × ℂ => deriv (γ p.1.1 p.1.2) p.2) ((0, 0), 0) := by
    have hEv : (fun p : (Point × Point) × ℂ => deriv (γ p.1.1 p.1.2) p.2) =ᶠ[𝓝 ((0, 0), 0)]
        fun p => fderiv ℂ γ_pack p ((0, 0), 1) := by
      filter_upwards [hγ_an0.eventually_analyticAt] with p hp
      have hinj : HasDerivAt (fun s : ℂ => ((p.1.1, p.1.2), s)) ((0, 0), 1) p.2 :=
        (hasDerivAt_const p.2 (p.1.1, p.1.2)).prodMk (hasDerivAt_id p.2)
      exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hinj).deriv
    have hclm : AnalyticAt ℂ (fun L : ((Point × Point) × ℂ) →L[ℂ] Point => L (((0 : Point), (0 : Point)), (1 : ℂ)))
        (fderiv ℂ γ_pack ((0, 0), 0)) :=
      (ContinuousLinearMap.apply ℂ Point (((0 : Point), (0 : Point)), (1 : ℂ))).analyticAt _
    exact (hclm.comp hγ_an0.fderiv).congr hEv.symm
  have hγ0_val : γ (0 : Point) (0 : Point) 0 = 0 :=
    ((j6_hit_geo hHitData).2 0 0 (by simpa only [norm_zero] using hRpos) (by simpa only [norm_zero] using hKpos)).1
  have hγ0_der : deriv (γ (0 : Point) (0 : Point)) 0 = 0 :=
    ((j6_hit_geo hHitData).2 0 0 (by simpa only [norm_zero] using hRpos) (by simpa only [norm_zero] using hKpos)).2.1
  -- Solve both local-twistor ODE Γ and block-diagonal spinor ODE Γ_spin at ((0, 0), 0)
  let Γ : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun p => j2RegularLTConnV6 gE F (γ p.1.1 p.1.2 p.2) (deriv (γ p.1.1 p.1.2) p.2)
  have hΓ_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ p i j) ((0, 0), 0) := fun i j =>
    j6_analyticAt_comp_pair
      (h := fun q : Point × Point => j2RegularLTConnV6 gE F q.1 q.2 i j)
      ((hLT.2.2 hg0 hRpos hRadR).2 i j) hγ_an0 hγ_deriv_an0 hγ0_val hγ0_der
  let Γ_spin : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun p =>
    let ω := j6FrameConn gE F (γ p.1.1 p.1.2 p.2) (deriv (γ p.1.1 p.1.2) p.2)
    i3Block4 (SpinConnectionAlgebra.alpha ω) 0 0 (SpinConnectionAlgebra.beta ω)
  have hΓs_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ_spin p i j) ((0, 0), 0) := by
    have hfc := (hLT.2.2 hg0 hRpos hRadR).1
    have hU : ∀ a b, AnalyticAt ℂ (fun q : Point × Point =>
        SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2) a b) (0, 0) := fun a b =>
      analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc (a, r) (b, r))
    have hV : ∀ a b, AnalyticAt ℂ (fun q : Point × Point =>
        SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2) a b) (0, 0) := fun a b =>
      analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc (r, a) (r, b))
    have hBlk : ∀ i j : Fin 4, AnalyticAt ℂ (fun q : Point × Point =>
        i3Block4 (SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2)) 0 0
          (SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2)) i j) (0, 0) :=
      j6_analyticAt_block4 hU (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) hV
    intro i j
    exact j6_analyticAt_comp_pair
      (h := fun q : Point × Point => i3Block4 (SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2))
        0 0 (SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2)) i j)
      (hBlk i j) hγ_an0 hγ_deriv_an0 hγ0_val hγ0_der
  rcases hj2.1.1 ((0 : Point), (0 : Point)) Γ hΓ_an with ⟨G, r_ode, hG_trans, _, _⟩
  rcases hG_trans with ⟨hr_ode_pos, hG_an, hG_init, hG_ode⟩
  rcases hj2.1.1 ((0 : Point), (0 : Point)) Γ_spin hΓs_an with ⟨Gs, r_sode, hGs_trans, _, _⟩
  rcases hGs_trans with ⟨hr_sode_pos, hGs_an, hGs_init, hGs_ode⟩
  -- Common scaling c > 0 and shrunk radii r_loc, T_loc respecting r_cap, T_cap, and ball 0 R
  let r_ode' : ℝ := min r_ode r_sode
  have hr_ode'_pos : 0 < r_ode' := lt_min hr_ode_pos hr_sode_pos
  let c : ℝ := min (1 / 2) (r_ode' / (2 * K))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hr_ode'_pos (by linarith only [hKpos]))
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_div : c ≤ r_ode' / (2 * K) := min_le_right _ _
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let T_loc : ℝ := min (min T T_cap) (min (c * min T r_ode' / 2) (R / (4 * (K + 1))))
  have hTloc_pos : 0 < T_loc :=
    lt_min (lt_min hT_pos hTcap) (lt_min (div_pos (mul_pos hc_pos (lt_min hT_pos hr_ode'_pos)) (by norm_num))
      (div_pos hRpos (by linarith only [hKpos])))
  have hTloc_le_cap : T_loc ≤ min T T_cap := min_le_left _ _
  have hTloc_le_T : T_loc ≤ T := hTloc_le_cap.trans (min_le_left _ _)
  let r_loc : ℝ := min (min R r_cap) (min (r_ode' / 2) (min (T_loc / 3) (R / 4)))
  have hrloc_pos : 0 < r_loc :=
    lt_min (lt_min hRpos hrcap)
      (lt_min (by linarith only [hr_ode'_pos]) (lt_min (by linarith only [hTloc_pos]) (by linarith only [hRpos])))
  have hrloc_le_cap : r_loc ≤ min R r_cap := min_le_left _ _
  have hrloc_le_R : r_loc ≤ R := hrloc_le_cap.trans (min_le_left _ _)
  have h3rloc : 3 * r_loc ≤ T_loc := by
    have h1 : r_loc ≤ T_loc / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h1]
  have hrloc_lt_R : r_loc < R := by
    have h1 : r_loc ≤ R / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h1, hRpos]
  have hrloc_lt_rode' : r_loc < r_ode' := by
    have h1 : r_loc ≤ r_ode' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, hr_ode'_pos]
  have hTloc_div_c : T_loc / c < min T r_ode' := by
    have h1 : T_loc ≤ c * min T r_ode' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_lt_iff₀ hc_pos]
    have hpos : 0 < c * min T r_ode' := mul_pos hc_pos (lt_min hT_pos hr_ode'_pos)
    have hcomm : min T r_ode' * c = c * min T r_ode' := mul_comm _ _
    linarith only [h1, hpos, hcomm]
  -- Geodesics stay inside ball 0 R where F is analytic and gE-orthonormal
  have hγ_stay : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc → ‖γ x k t‖ < R := by
    intro x k t hx hk ht
    have hdiff_on : DifferentiableOn ℂ (γ x k) (Metric.ball (0 : ℂ) T) := by
      intro s hs
      have hq : (x, k, s) ∈ flowDom R K T :=
        ⟨hx.trans_le hrloc_le_R, hk, by simpa only [Metric.mem_ball, dist_zero_right] using hs⟩
      have hd := (hγAn (x, k, s) hq).differentiableAt
      have hinj : DifferentiableAt ℂ (fun u : ℂ => (x, k, u)) s :=
        differentiableAt_const _ |>.prodMk (differentiableAt_const _ |>.prodMk differentiableAt_id)
      exact (hd.comp s hinj).differentiableWithinAt
    have hbound : ∀ s ∈ Metric.ball (0 : ℂ) T, ‖deriv (γ x k) s‖ ≤ K + 1 := by
      intro s hs
      have hsT : ‖s‖ < T := by simpa only [Metric.mem_ball, dist_zero_right] using hs
      have hv := (hγVel x k s (hx.trans_le hrloc_le_R) hk hsT).1
      calc ‖deriv (γ x k) s‖ = ‖(deriv (γ x k) s - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ x k) s - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ 1 / 100 + K := by linarith only [hv, hk]
        _ ≤ K + 1 := by linarith only []
    have hmv : ‖γ x k t - γ x k 0‖ ≤ (K + 1) * ‖t - 0‖ :=
      (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hdiff_on s hs).differentiableAt (Metric.isOpen_ball.mem_nhds hs))
        hbound (Metric.mem_ball_self hT_pos)
        (by simpa only [Metric.mem_ball, dist_zero_right] using ht.trans_le hTloc_le_T)
    have hγ0 : γ x k 0 = x := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).1
    rw [hγ0, sub_zero] at hmv
    have hTbd : (K + 1) * ‖t‖ < R / 4 := by
      have h1 : T_loc ≤ R / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hK1 : (0 : ℝ) < K + 1 := by linarith only [hKpos]
      have h2 : (K + 1) * T_loc ≤ R / 4 := by
        rw [le_div_iff₀ (show (0 : ℝ) < 4 * (K + 1) by linarith only [hK1])] at h1
        linarith only [h1]
      exact (mul_lt_mul_of_pos_left ht hK1).trans_le h2
    have hxbd : ‖x‖ < R / 4 :=
      hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc ‖γ x k t‖ = ‖(γ x k t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ x k t - x‖ + ‖x‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith only [hmv, hTbd, hxbd]
      _ < R := by linarith only [hRpos]
  -- Scaled transports P_LT and P_spin
  let P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun x k t => G ((x, (c : ℂ) • k), t / (c : ℂ))
  let P_spin : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun x k t => Gs ((x, (c : ℂ) • k), t / (c : ℂ))
  have hmem_ball' : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode' := by
    intro x k t hx hk ht
    rw [Metric.mem_ball]
    change dist ((x, (c : ℂ) • k), t / (c : ℂ)) 0 < r_ode'
    rw [dist_zero_right]
    simp only [Prod.norm_def, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    refine max_lt (max_lt (hx.trans hrloc_lt_rode') ?_) ?_
    · calc c * ‖k‖ < c * K := mul_lt_mul_of_pos_left hk hc_pos
        _ ≤ (r_ode' / (2 * K)) * K := mul_le_mul_of_nonneg_right hc_le_div hKpos.le
        _ = r_ode' / 2 := by field_simp
        _ < r_ode' := by linarith only [hr_ode'_pos]
    · exact (div_lt_div_of_pos_right ht hc_pos).trans (hTloc_div_c.trans_le (min_le_right _ _))
  have hmem_ball : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode :=
    fun x k t hx hk ht => Metric.ball_subset_ball (min_le_left _ _) (hmem_ball' x k t hx hk ht)
  have hmem_sball : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_sode :=
    fun x k t hx hk ht => Metric.ball_subset_ball (min_le_right _ _) (hmem_ball' x k t hx hk ht)
  have hP_diff : ∀ a b : Fin 4,
      DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b) (flowDom r_loc K T_loc) := by
    intro a b q hq
    let Lmap : (Point × Point × ℂ) →L[ℂ] ((Point × Point) × ℂ) :=
      ((ContinuousLinearMap.fst ℂ Point (Point × ℂ)).prod
        ((c : ℂ) • ((ContinuousLinearMap.fst ℂ Point ℂ).comp
          (ContinuousLinearMap.snd ℂ Point (Point × ℂ))))).prod
      ((c : ℂ)⁻¹ • ((ContinuousLinearMap.snd ℂ Point ℂ).comp
        (ContinuousLinearMap.snd ℂ Point (Point × ℂ))))
    have hmapEq : (fun p : Point × Point × ℂ => ((p.1, (c : ℂ) • p.2.1), p.2.2 / (c : ℂ))) = Lmap := by
      funext p; exact Prod.ext rfl (by simp [Lmap, div_eq_inv_mul])
    have hmap : DifferentiableAt ℂ (fun p : Point × Point × ℂ => ((p.1, (c : ℂ) • p.2.1), p.2.2 / (c : ℂ))) q := by
      rw [hmapEq]; exact Lmap.differentiableAt
    exact ((hG_an a b _ (hmem_ball q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2)).differentiableAt.comp q hmap).differentiableWithinAt
  have hrep_c : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      γ x ((c : ℂ) • k) (t / (c : ℂ)) = γ x k t ∧
      deriv (γ x ((c : ℂ) • k)) (t / (c : ℂ)) = (c : ℂ) • deriv (γ x k) t := by
    intro x k t hx hk ht'
    have hck : ‖(c : ℂ) • k‖ < K := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖k‖ < c * K := mul_lt_mul_of_pos_left hk hc_pos
        _ ≤ (1 / 2) * K := mul_le_mul_of_nonneg_right hc_le_half hKpos.le
        _ < K := by linarith only [hKpos]
    have htc_T : ‖t / (c : ℂ)‖ < T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (div_lt_div_of_pos_right ht' hc_pos).trans (hTloc_div_c.trans_le (min_le_left _ _))
    have hγ0 : γ x k 0 = x := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).1
    have hγd0 : deriv (γ x k) 0 = k := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).2.1
    have hrep := h42rep gE γ ρ₀ R K T
      (fun y hy => ⟨(hgReg y hy).1, (hgReg y hy).2.2⟩)
      (j6_hit_geo hHitData) (j6_hit_stay hHitData)
      x k 0 (c : ℂ) (hx.trans_le hrloc_le_R) hk (by simpa only [norm_zero] using hT_pos)
      (by rw [hγ0]; exact hx.trans_le hrloc_le_R) (by rw [hγd0]; exact hck)
      (t / (c : ℂ)) htc_T (by rw [zero_add, mul_div_cancel₀ _ hc_ne]; exact ht'.trans_le hTloc_le_T)
    simpa only [hγ0, hγd0, zero_add, mul_div_cancel₀ _ hc_ne] using hrep
  have hP_ode : ∀ x k : Point, ‖x‖ < r_loc → ‖k‖ < K →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => j2RegularLTConnV6 gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) := by
    intro x k hx hk
    have hODE : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => j2RegularLTConnV6 gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) :=
      j6_scaled_ray_ode hTloc_pos hc_ne hG_init hG_ode (fun t ht' => hmem_ball x k t hx hk ht') (fun t ht' => by
        have hrep := hrep_c x k t hx hk ht'
        simp only [Γ, hrep.1, hrep.2]
        exact hLT.1 gE F (γ x k t) (deriv (γ x k) t) (c : ℂ))
    exact hODE
  have hParSpin : ∀ (x k : Point) (κ₀ π₀ : Fin 2 → ℂ),
      ‖x‖ < r_loc → ‖k‖ < K → k = (F x).mulVec (spinCovector κ₀ π₀) →
      ∃ κ π : ℂ → Fin 2 → ℂ,
        J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc)
          (fun t => SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))
          (fun t => SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) κ π ∧
        κ 0 = κ₀ ∧ π 0 = π₀ ∧
        ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
          (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t) := by
    intro x k κ₀ π₀ hx hk hk_eq
    have hPs_ode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => i3Block4
          (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) 0 0
          (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))))
        (fun t => P_spin x k t) :=
      j6_scaled_ray_ode hTloc_pos hc_ne hGs_init hGs_ode (fun t ht' => hmem_sball x k t hx hk ht') (fun t ht' => by
        have hrep := hrep_c x k t hx hk ht'
        simp only [Γ_spin, hrep.1, hrep.2, j6_frameConn_smul]
        have hUa : SpinConnectionAlgebra.alpha ((c : ℂ) • j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) =
            (c : ℂ) • SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) := by
          ext p q; simp only [SpinConnectionAlgebra.alpha, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        have hVa : SpinConnectionAlgebra.beta ((c : ℂ) • j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) =
            (c : ℂ) • SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) := by
          ext p q; simp only [SpinConnectionAlgebra.beta, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        rw [hUa, hVa]
        exact j6_smul_block4_diag (c : ℂ) _ _)
    exact j6_curved_parallel_spinors hLT κ₀ π₀ hTloc_pos hrloc_le_R hTloc_le_T
      hx hk hk_eq hgRegR hRadR hγAn (j6_hit_geo hHitData) (fun t ht' => hγ_stay x k t hx hk ht') hPs_ode
  have hHitLoc : IsHitFlowData gE F γ R r_loc K T_loc := by
    have hFamLoc := hFam r_loc T_loc hrloc_pos hrloc_le_R hTloc_le_T
    refine ⟨hrloc_pos, h3rloc, hrloc_lt_R, hKpos, hgRegR,
      hFamLoc.1, hFamLoc.2.1,
      fun d y z hy hz1 hz2 => hFamLoc.2.2.1 d y z hy hz1 hz2,
      hγ_stay,
      hγAn.mono (fun q hq => ⟨hq.1.trans_le hrloc_le_R, hq.2.1, hq.2.2.trans_le hTloc_le_T⟩),
      fun y hy => hFClose y (hy.trans_le hrloc_le_R),
      fun x k t hx hk ht => hγVel x k t (hx.trans_le hrloc_le_R) hk (ht.trans_le hTloc_le_T),
      fun p x k hx hk hkp t t' ht ht' =>
        j6_hit_uniq hHitData p x k (hx.trans_le hrloc_le_R) hk hkp t t'
          (ht.trans_le hTloc_le_T) (ht'.trans_le hTloc_le_T)⟩
  exact ⟨r_loc, T_loc, P_LT, hrloc_pos, hrloc_le_cap, hrloc_lt_R, h3rloc, hTloc_pos, hTloc_le_cap,
    hRadR, hgRegR, hHitLoc, hP_diff, hP_ode, hParSpin⟩


end ProjectiveTwistorEinsteinGerms.Cards

end
