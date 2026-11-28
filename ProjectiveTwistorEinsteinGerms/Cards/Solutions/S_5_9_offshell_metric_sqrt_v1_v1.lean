module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_metric_sqrt_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Solution card `S_5_9_offshell_metric_sqrt_v1_v1`

Proves `T_5_9_offshell_metric_sqrt_v1` (Block I-B Card B1a): global symmetry and exact flatness
at `ε = 0` of stage-`N` raw metrics on `ball 0 rPt`, together with the analytic symmetric
inverse-square-root pre-conjugation `Q(p, ε)` giving an exact-marked metric family `g_lin`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private abbrev Sym10 := Fin 10 → ℂ

private def b1a_symToMat (v : Sym10) : Matrix Index Index ℂ := fun a b =>
  match a, b with
  | (0, 0), (0, 0) => v 0
  | (0, 0), (1, 0) => v 1
  | (0, 0), (0, 1) => v 2
  | (0, 0), (1, 1) => v 3
  | (1, 0), (0, 0) => v 1
  | (1, 0), (1, 0) => v 4
  | (1, 0), (0, 1) => v 5
  | (1, 0), (1, 1) => v 6
  | (0, 1), (0, 0) => v 2
  | (0, 1), (1, 0) => v 5
  | (0, 1), (0, 1) => v 7
  | (0, 1), (1, 1) => v 8
  | (1, 1), (0, 0) => v 3
  | (1, 1), (1, 0) => v 6
  | (1, 1), (0, 1) => v 8
  | (1, 1), (1, 1) => v 9

private def b1a_matToSym (M : Matrix Index Index ℂ) : Sym10 :=
  ![M (0, 0) (0, 0), M (0, 0) (1, 0), M (0, 0) (0, 1), M (0, 0) (1, 1),
    M (1, 0) (1, 0), M (1, 0) (0, 1), M (1, 0) (1, 1),
    M (0, 1) (0, 1), M (0, 1) (1, 1), M (1, 1) (1, 1)]

private theorem b1a_continuousAt_sum {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Finset ι} {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i t hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem b1a_symToMat_symm (v : Sym10) : (b1a_symToMat v).transpose = b1a_symToMat v := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

private theorem b1a_symToMat_matToSym {M : Matrix Index Index ℂ}
    (hs : ∀ a b, M a b = M b a) : b1a_symToMat (b1a_matToSym M) = M := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [b1a_symToMat, b1a_matToSym, hs]

private theorem b1a_matToSym_symToMat (v : Sym10) : b1a_matToSym (b1a_symToMat v) = v := by
  funext i
  fin_cases i <;> rfl

private theorem b1a_symToMat_add (u v : Sym10) :
    b1a_symToMat (u + v) = b1a_symToMat u + b1a_symToMat v := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

private theorem b1a_matToSym_add (A B : Matrix Index Index ℂ) :
    b1a_matToSym (A + B) = b1a_matToSym A + b1a_matToSym B := by
  funext i
  fin_cases i <;> rfl

private theorem b1a_matToSym_smul (c : ℂ) (A : Matrix Index Index ℂ) :
    b1a_matToSym (c • A) = c • b1a_matToSym A := by
  funext i
  fin_cases i <;> rfl

private def b1a_sqMap (v : Sym10) : Sym10 :=
  b1a_matToSym (b1a_symToMat v * FixedTangent.metric * b1a_symToMat v)

private def b1a_S {k : ℕ} (sq : Sym10 → Sym10) (g_raw : GenerationParam k → ℂ → MetricField)
    (p : GenerationParam k) (ε : ℂ) : Matrix Index Index ℂ :=
  b1a_symToMat (sq (b1a_matToSym (g_raw p ε 0)))

private def b1a_Q {k : ℕ} (sq : Sym10 → Sym10) (g_raw : GenerationParam k → ℂ → MetricField)
    (p : GenerationParam k) (ε : ℂ) : Matrix Index Index ℂ :=
  (b1a_S sq g_raw p ε)⁻¹ * FixedTangent.metric

private def b1a_g_lin {k : ℕ} (Q : GenerationParam k → ℂ → Matrix Index Index ℂ)
    (g_raw : GenerationParam k → ℂ → MetricField) (p : GenerationParam k) (ε : ℂ) : MetricField :=
  ActualNonlinearMetricPullback.pullback (Q p ε).mulVec (g_raw p ε)

private theorem b1a_Q_inv_eq {k : ℕ} {sq : Sym10 → Sym10} {g_raw : GenerationParam k → ℂ → MetricField}
    {p : GenerationParam k} {ε : ℂ} (hSdet : (b1a_S sq g_raw p ε).det ≠ 0) :
    (b1a_Q sq g_raw p ε)⁻¹ = FixedTangent.metric * b1a_S sq g_raw p ε := by
  apply Matrix.inv_eq_right_inv
  unfold b1a_Q
  calc (b1a_S sq g_raw p ε)⁻¹ * FixedTangent.metric * (FixedTangent.metric * b1a_S sq g_raw p ε)
      = (b1a_S sq g_raw p ε)⁻¹ * (FixedTangent.metric * FixedTangent.metric) * b1a_S sq g_raw p ε := by
          noncomm_ring
    _ = (b1a_S sq g_raw p ε)⁻¹ * b1a_S sq g_raw p ε := by
          rw [FixedTangent.metric_mul_self, Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet)

private theorem b1a_symToMat_entry_analytic (a b : Index) (v : Sym10) :
    AnalyticAt ℂ (fun u : Sym10 => b1a_symToMat u a b) v := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 10 => ℂ) _).analyticAt v

private theorem b1a_sqMap_analytic (v : Sym10) : AnalyticAt ℂ b1a_sqMap v := by
  have hprod (a b : Index) :
      AnalyticAt ℂ (fun u : Sym10 => (b1a_symToMat u * FixedTangent.metric * b1a_symToMat u) a b) v := by
    change AnalyticAt ℂ (fun u : Sym10 => ∑ c : Index,
      (∑ d : Index, b1a_symToMat u a d * FixedTangent.metric d c) * b1a_symToMat u c b) v
    apply Finset.analyticAt_fun_sum
    intro c _
    apply AnalyticAt.fun_mul _ (b1a_symToMat_entry_analytic c b v)
    apply Finset.analyticAt_fun_sum
    intro d _
    exact (b1a_symToMat_entry_analytic a d v).fun_mul analyticAt_const
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;> exact hprod _ _

private theorem b1a_sqMap_fderiv_eta :
    let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
    HasFDerivAt b1a_sqMap ((2 : ℂ) • ContinuousLinearMap.id ℂ Sym10) v₀ := by
  let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
  have hv₀ : b1a_symToMat v₀ = FixedTangent.metric :=
    b1a_symToMat_matToSym FixedTangent.metric_symmetric
  have hL : ∀ u : Sym10,
      b1a_sqMap (v₀ + u) - b1a_sqMap v₀ - ((2 : ℂ) • ContinuousLinearMap.id ℂ Sym10) u =
        b1a_sqMap u := by
    intro u
    have hmul : b1a_symToMat (v₀ + u) * FixedTangent.metric * b1a_symToMat (v₀ + u) =
        FixedTangent.metric + (2 : ℂ) • b1a_symToMat u +
          b1a_symToMat u * FixedTangent.metric * b1a_symToMat u := by
      rw [b1a_symToMat_add, hv₀]
      have h1 : (FixedTangent.metric + b1a_symToMat u) * FixedTangent.metric *
          (FixedTangent.metric + b1a_symToMat u) =
          FixedTangent.metric * FixedTangent.metric * FixedTangent.metric +
          FixedTangent.metric * FixedTangent.metric * b1a_symToMat u +
          b1a_symToMat u * (FixedTangent.metric * FixedTangent.metric) +
          b1a_symToMat u * FixedTangent.metric * b1a_symToMat u := by
        noncomm_ring
      rw [h1, FixedTangent.metric_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hv0sq : b1a_sqMap v₀ = v₀ := by
      unfold b1a_sqMap
      rw [hv₀, FixedTangent.metric_mul_self, Matrix.one_mul]
    unfold b1a_sqMap
    rw [hmul, b1a_matToSym_add, b1a_matToSym_add, b1a_matToSym_smul, b1a_matToSym_symToMat]
    change (v₀ + (2 : ℂ) • u + b1a_sqMap u) - b1a_sqMap v₀ - (2 : ℂ) • u = b1a_sqMap u
    rw [hv0sq]
    abel
  have hnorm : ∀ u : Sym10, ‖b1a_sqMap u‖ ≤ 16 * ‖u‖ ^ 2 := by
    intro u
    have hent (a b : Index) : ‖b1a_symToMat u a b‖ ≤ ‖u‖ := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        exact norm_le_pi_norm u _
    have heta (a b : Index) : ‖FixedTangent.metric a b‖ ≤ 1 := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
    have hprod (a b : Index) :
        ‖(b1a_symToMat u * FixedTangent.metric * b1a_symToMat u) a b‖ ≤ 16 * ‖u‖ ^ 2 := by
      change ‖∑ c : Index, (∑ d : Index, b1a_symToMat u a d * FixedTangent.metric d c) *
        b1a_symToMat u c b‖ ≤ 16 * ‖u‖ ^ 2
      have h1 : ‖∑ c : Index, (∑ d : Index, b1a_symToMat u a d * FixedTangent.metric d c) *
          b1a_symToMat u c b‖ ≤
          ∑ _c : Index, ∑ _d : Index, ‖u‖ ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul]
        have hinner : ‖∑ d : Index, b1a_symToMat u a d * FixedTangent.metric d c‖ ≤
            ∑ _d : Index, ‖u‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [norm_mul]
          calc ‖b1a_symToMat u a d‖ * ‖FixedTangent.metric d c‖
              ≤ ‖u‖ * 1 := mul_le_mul (hent a d) (heta d c) (norm_nonneg _) (norm_nonneg _)
            _ = ‖u‖ := mul_one _
        calc ‖∑ d : Index, b1a_symToMat u a d * FixedTangent.metric d c‖ * ‖b1a_symToMat u c b‖
            ≤ (∑ _d : Index, ‖u‖) * ‖u‖ :=
              mul_le_mul hinner (hent c b) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          _ = ∑ _d : Index, ‖u‖ ^ 2 := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => (sq ‖u‖).symm
      have hcard : (∑ _ : Index, ∑ _ : Index, ‖u‖ ^ 2) = 16 * ‖u‖ ^ 2 := by
        simp [Fintype.card_prod]
        ring
      exact h1.trans hcard.le
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> exact hprod _ _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [ball_mem_nhds (0 : Sym10) (div_pos hc (by norm_num : (0 : ℝ) < 16))] with u hu
  have hun : ‖u‖ < c / 16 := by simpa only [mem_ball, dist_zero_right] using hu
  rw [hL u]
  calc ‖b1a_sqMap u‖ ≤ 16 * ‖u‖ ^ 2 := hnorm u
    _ = (16 * ‖u‖) * ‖u‖ := by ring
    _ ≤ c * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem b1a_exists_sym_sqrt :
    let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
    ∃ (sq : Sym10 → Sym10) (r_sq : ℝ), 0 < r_sq ∧
      AnalyticOnNhd ℂ sq (ball v₀ r_sq) ∧
      sq v₀ = v₀ ∧
      ∀ v ∈ ball v₀ r_sq,
        b1a_symToMat (sq v) * FixedTangent.metric * b1a_symToMat (sq v) = b1a_symToMat v ∧
        (b1a_symToMat (sq v)).det ≠ 0 := by
  let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
  have hv₀ : b1a_symToMat v₀ = FixedTangent.metric :=
    b1a_symToMat_matToSym FixedTangent.metric_symmetric
  have hsq0 : b1a_sqMap v₀ = v₀ := by
    unfold b1a_sqMap
    rw [hv₀, FixedTangent.metric_mul_self, Matrix.one_mul]
  let L2 : Sym10 →L[ℂ] Sym10 := (2 : ℂ) • ContinuousLinearMap.id ℂ Sym10
  let L2i : Sym10 →L[ℂ] Sym10 := (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Sym10
  let e2 : Sym10 ≃L[ℂ] Sym10 :=
    { toFun := L2
      invFun := L2i
      left_inv := fun x => by
        change (2 : ℂ)⁻¹ • ((2 : ℂ) • x) = x
        rw [smul_smul]; norm_num
      right_inv := fun x => by
        change (2 : ℂ) • ((2 : ℂ)⁻¹ • x) = x
        rw [smul_smul]; norm_num
      map_add' := L2.map_add
      map_smul' := L2.map_smul
      continuous_toFun := L2.continuous
      continuous_invFun := L2i.continuous }
  have hStrict : HasStrictFDerivAt b1a_sqMap (e2 : Sym10 →L[ℂ] Sym10) v₀ := by
    have h := (b1a_sqMap_analytic v₀).hasStrictFDerivAt
    have hd : fderiv ℂ b1a_sqMap v₀ = (e2 : Sym10 →L[ℂ] Sym10) := by
      rw [b1a_sqMap_fderiv_eta.fderiv]
      ext x i
      rfl
    exact h.congr_fderiv hd
  let e := hStrict.toOpenPartialHomeomorph b1a_sqMap
  have hsrc : v₀ ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have he0 : e v₀ = v₀ := hsq0
  have hinvA : AnalyticAt ℂ e.symm v₀ := by
    rw [← he0]
    exact e.analyticAt_symm' hsrc (b1a_sqMap_analytic v₀) hStrict.hasFDerivAt.fderiv
  have hsymm0 : e.symm v₀ = v₀ := by
    have h := e.left_inv hsrc
    rwa [he0] at h
  have hdetA : AnalyticAt ℂ (fun v : Sym10 => (b1a_symToMat (e.symm v)).det) v₀ :=
    AnalyticMatrixInverse.analyticAt_det (fun v => b1a_symToMat (e.symm v))
      (fun a b => (b1a_symToMat_entry_analytic a b (e.symm v₀)).comp (f := e.symm) (x := v₀) hinvA)
  have hdet0 : (b1a_symToMat (e.symm v₀)).det ≠ 0 := by
    rw [hsymm0, hv₀]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hRight : ∀ᶠ v in 𝓝 v₀, b1a_sqMap (e.symm v) = v := by
    have h := e.eventually_right_inverse' hsrc
    rw [he0] at h
    exact h
  have hAll : ∀ᶠ v in 𝓝 v₀, AnalyticAt ℂ e.symm v ∧ b1a_sqMap (e.symm v) = v ∧
      (b1a_symToMat (e.symm v)).det ≠ 0 :=
    hinvA.eventually_analyticAt.and (hRight.and (hdetA.continuousAt.eventually_ne hdet0))
  obtain ⟨r_sq, hr_sq, hball⟩ := Metric.eventually_nhds_iff.mp hAll
  refine ⟨e.symm, r_sq, hr_sq, fun v hv => (hball hv).1, hsymm0, fun v hv => ?_⟩
  refine ⟨?_, (hball hv).2.2⟩
  have hsqv := (hball hv).2.1
  have hsymProd : ∀ a b,
      (b1a_symToMat (e.symm v) * FixedTangent.metric * b1a_symToMat (e.symm v)) a b =
      (b1a_symToMat (e.symm v) * FixedTangent.metric * b1a_symToMat (e.symm v)) b a := by
    have ht : (b1a_symToMat (e.symm v) * FixedTangent.metric * b1a_symToMat (e.symm v)).transpose =
        b1a_symToMat (e.symm v) * FixedTangent.metric * b1a_symToMat (e.symm v) := by
      have hηt : FixedTangent.metric.transpose = FixedTangent.metric := by
        ext a b; exact FixedTangent.metric_symmetric b a
      simp only [Matrix.transpose_mul, b1a_symToMat_symm, hηt, Matrix.mul_assoc]
    intro a b
    exact congrArg (fun M : Matrix Index Index ℂ => M b a) ht
  have h1 := congrArg b1a_symToMat hsqv
  unfold b1a_sqMap at h1
  rw [b1a_symToMat_matToSym hsymProd] at h1
  exact h1

private theorem b1a_nine_null_metric_eq_eta {M : Matrix Index Index ℂ}
    (hsymm : ∀ a b, M a b = M b a)
    (htrace : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * M a b) = 4)
    (hnull : ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      let k : Index → ℂ := fun b =>
        if b = (0, 0) then 1 else if b = (1, 0) then u else if b = (0, 1) then v else u * v
      dotProduct k (M.mulVec k) = 0) :
    M = FixedTangent.metric := by
  have heval (u v : ℂ) (hu : u ∈ ({-1, 0, 1} : Set ℂ)) (hv : v ∈ ({-1, 0, 1} : Set ℂ)) :
      M (0, 0) (0, 0) + 2 * u * M (0, 0) (1, 0) + 2 * v * M (0, 0) (0, 1) +
      2 * u * v * (M (0, 0) (1, 1) + M (1, 0) (0, 1)) +
      u ^ 2 * M (1, 0) (1, 0) + v ^ 2 * M (0, 1) (0, 1) +
      2 * u ^ 2 * v * M (1, 0) (1, 1) + 2 * u * v ^ 2 * M (0, 1) (1, 1) +
      u ^ 2 * v ^ 2 * M (1, 1) (1, 1) = 0 := by
    have h := hnull u v hu hv
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    have s10 := hsymm (1, 0) (0, 0)
    have s01 := hsymm (0, 1) (0, 0)
    have s11 := hsymm (1, 1) (0, 0)
    have s0110 := hsymm (0, 1) (1, 0)
    have s1110 := hsymm (1, 1) (1, 0)
    have s1101 := hsymm (1, 1) (0, 1)
    simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ite_true, ite_false] at h
    linear_combination h - u * s10 - v * s01 - u * v * s11 - u * v * s0110 -
      u ^ 2 * v * s1110 - u * v ^ 2 * s1101
  have htr : 2 * M (0, 0) (1, 1) - 2 * M (1, 0) (0, 1) = 4 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric,
      FixedTangent.epsilonLower] at htrace
    norm_num at htrace
    linear_combination htrace - hsymm (1, 1) (0, 0) + hsymm (0, 1) (1, 0)
  have e00 := heval 0 0 (by simp) (by simp)
  have e10 := heval 1 0 (by simp) (by simp)
  have em10 := heval (-1) 0 (by simp) (by simp)
  have e01 := heval 0 1 (by simp) (by simp)
  have e0m1 := heval 0 (-1) (by simp) (by simp)
  have e11 := heval 1 1 (by simp) (by simp)
  have em11 := heval (-1) 1 (by simp) (by simp)
  have e1m1 := heval 1 (-1) (by simp) (by simp)
  have em1m1 := heval (-1) (-1) (by simp) (by simp)
  have m00 : M (0, 0) (0, 0) = 0 := by linear_combination e00
  have m01 : M (0, 0) (1, 0) = 0 := by linear_combination (e10 - em10) / 4
  have m11 : M (1, 0) (1, 0) = 0 := by linear_combination (e10 + em10 - 2 * e00) / 2
  have m02 : M (0, 0) (0, 1) = 0 := by linear_combination (e01 - e0m1) / 4
  have m22 : M (0, 1) (0, 1) = 0 := by linear_combination (e01 + e0m1 - 2 * e00) / 2
  have m33 : M (1, 1) (1, 1) = 0 := by
    linear_combination (e11 + em11 + e1m1 + em1m1) / 4 - m00 - m11 - m22
  have m13 : M (1, 0) (1, 1) = 0 := by
    linear_combination (e11 + em11 - e1m1 - em1m1) / 8 - m02
  have m23 : M (0, 1) (1, 1) = 0 := by
    linear_combination (e11 - em11 + e1m1 - em1m1) / 8 - m01
  have msum : M (0, 0) (1, 1) + M (1, 0) (0, 1) = 0 := by
    linear_combination (e11 - em11 - e1m1 + em1m1) / 8
  have m03 : M (0, 0) (1, 1) = 1 := by linear_combination (htr + 2 * msum) / 4
  have m12 : M (1, 0) (0, 1) = -1 := by linear_combination (-htr + 2 * msum) / 4
  have m10 : M (1, 0) (0, 0) = 0 := (hsymm (1, 0) (0, 0)).trans m01
  have m20 : M (0, 1) (0, 0) = 0 := (hsymm (0, 1) (0, 0)).trans m02
  have m30 : M (1, 1) (0, 0) = 1 := (hsymm (1, 1) (0, 0)).trans m03
  have m21 : M (0, 1) (1, 0) = -1 := (hsymm (0, 1) (1, 0)).trans m12
  have m31 : M (1, 1) (1, 0) = 0 := (hsymm (1, 1) (1, 0)).trans m13
  have m32 : M (1, 1) (0, 1) = 0 := (hsymm (1, 1) (0, 1)).trans m23
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [Fin.zero_eta, Fin.mk_one, FixedTangent.metric, FixedTangent.epsilonLower,
      m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33]

private theorem b1a_symm_and_flat {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {U : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    (hRes : T_6_jet_trunc_residue)
    (hM : HasMarkedReadoutMetrics a E)
    (hUnif : IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p))) :
    let g_raw : GenerationParam k → ℂ → MetricField := fun p => (E.readout N p).lift.rawMetric
    (∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
      ∀ i j : Index, g_raw p ε x i j = g_raw p ε x j i) ∧
    (∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt, g_raw p 0 x = FixedTangent.metric) := by
  dsimp only
  have hUbase : U ⊆ a.base := hUnif.2.1
  have hrPt : 0 < rPt := hUnif.2.2.2.2.2.1
  have hrDir : 1 < rDir := hUnif.2.2.2.2.2.2.1
  have hη : 0 < η := hUnif.2.2.2.2.2.2.2.1
  have hStage := hUnif.2.2.2.2.2.2.2.2.1
  have hRad := hUnif.2.2.2.2.2.2.2.2.2.1
  have hDens0 := hUnif.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraph0 := hUnif.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgRawA := hUnif.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSymmAll : ∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
      ∀ i j : Index, (E.readout N p).lift.rawMetric ε x i j =
        (E.readout N p).lift.rawMetric ε x j i := by
    intro p hp ε hε x hx i j
    have hA1 : AnalyticOnNhd ℂ (fun q : ℂ × MPt => (E.readout N p).lift.rawMetric q.1 q.2 i j)
        (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt) := fun q hq =>
      (hgRawA i j (p, q) ⟨hp, hq⟩).comp (f := fun w : ℂ × MPt => (p, w)) (x := q)
        (analyticAt_const.prod analyticAt_id)
    have hA2 : AnalyticOnNhd ℂ (fun q : ℂ × MPt => (E.readout N p).lift.rawMetric q.1 q.2 j i)
        (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt) := fun q hq =>
      (hgRawA j i (p, q) ⟨hp, hq⟩).comp (f := fun w : ℂ × MPt => (p, w)) (x := q)
        (analyticAt_const.prod analyticAt_id)
    have hev : (fun q : ℂ × MPt => (E.readout N p).lift.rawMetric q.1 q.2 i j) =ᶠ[𝓝 ((0 : ℂ), (0 : MPt))]
        (fun q : ℂ × MPt => (E.readout N p).lift.rawMetric q.1 q.2 j i) :=
      ((hM p (hUbase hp) N).1).mono fun q hq => hq i j
    have hconn : IsPreconnected (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt) :=
      ((convex_ball (0 : ℂ) η).prod (convex_ball (0 : MPt) rPt)).isPreconnected
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hconn
      ⟨mem_ball_self hη, mem_ball_self hrPt⟩ hev
      (show (ε, x) ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt from ⟨hε, hx⟩)
  refine ⟨hSymmAll, fun p hp x hx => ?_⟩
  have hCorr := (hStage p hp).2.1
  have hRead := hCorr.1.2.2.1
  have hxR : x ∈ ball (0 : MPt) (E.readout N p).pointRadius :=
    ball_subset_ball (hRad p hp).1 hx
  have hAuxEq : (E.readout N p).lift.auxMetric 0 x = (E.readout N p).lift.rawMetric 0 x := by
    ext i j
    have h := congrArg (residue N) ((hRead.2.2.2.1 x hxR).2 i j)
    rw [hRes N, hRes N, (hDens0 p hp x hx).2] at h
    simpa only [one_pow, one_mul] using h
  have hDet : ((E.readout N p).lift.rawMetric 0 x).det ≠ 0 := by
    rw [← hAuxEq]
    exact (hRead.2.1 x hxR).1
  let M : Matrix Index Index ℂ := ((E.readout N p).lift.rawMetric 0 x)⁻¹
  have hMsymm : ∀ a b, M a b = M b a := by
    have hgt : ((E.readout N p).lift.rawMetric 0 x).transpose =
        (E.readout N p).lift.rawMetric 0 x := by
      ext a b; exact hSymmAll p hp 0 (mem_ball_self hη) x hx b a
    have hmt : M.transpose = M := by
      dsimp only [M]
      rw [Matrix.transpose_nonsing_inv, hgt]
    intro a b
    exact congrArg (fun A : Matrix Index Index ℂ => A b a) hmt
  have hTrace : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * M a b) = 4 := by
    have h := congrArg (residue N) (hRead.2.1 x hxR).2.1
    rw [hRes N, hRes N, hAuxEq] at h
    exact h
  have hNull : ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      let k : Index → ℂ := fun b =>
        if b = (0, 0) then 1 else if b = (1, 0) then u else if b = (0, 1) then v else u * v
      dotProduct k (M.mulVec k) = 0 := by
    intro u v hu hv
    have huvNorm : ‖(![u, v] : K5Dir)‖ < (E.readout N p).directionRadius := by
      have hu1 : ‖u‖ ≤ 1 := by rcases hu with rfl | rfl | rfl <;> norm_num
      have hv1 : ‖v‖ ≤ 1 := by rcases hv with rfl | rfl | rfl <;> norm_num
      have hle : ‖(![u, v] : K5Dir)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        fin_cases j
        · simpa using hu1
        · simpa using hv1
      exact hle.trans_lt (hrDir.trans_le (hRad p hp).2)
    have hGraphEq : (fun y : MPt => (E.readout N p).lift.graph 0 (false, false) y ![u, v]) =ᶠ[𝓝 x]
        (fun y : MPt => ft2FlatScalar (false, false) y ![u, v]) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have hyR : y ∈ ball (0 : MPt) (E.readout N p).pointRadius :=
        ball_subset_ball (hRad p hp).1 hy
      have hg := congrArg (residue N) (hRead.1 (false, false) y hyR ![u, v] huvNorm)
      rw [hRes N, hGraph0 p hp y hy (false, false) ![u, v]] at hg
      exact hg.symm
    let k : Index → ℂ := fun b =>
      if b = (0, 0) then 1 else if b = (1, 0) then u else if b = (0, 1) then v else u * v
    have hFlatFderiv : ∀ b : Index,
        fderiv ℂ (fun y : MPt => (E.readout N p).lift.graph 0 (false, false) y ![u, v]) x
          (Pi.single b 1) = k b := by
      intro b
      rw [hGraphEq.fderiv_eq]
      let L : MPt →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (0, 0)) +
        u • (ContinuousLinearMap.proj (1, 0)) +
        v • (ContinuousLinearMap.proj (0, 1)) +
        (u * v) • (ContinuousLinearMap.proj (1, 1))
      have hL : (fun y : MPt => ft2FlatScalar (false, false) y ![u, v]) = L := by
        funext y
        simp [ft2FlatScalar, p1Hat, p1Other, L, mul_assoc]
      rw [hL, L.hasFDerivAt.fderiv]
      rcases b with ⟨b1, b2⟩
      fin_cases b1 <;> fin_cases b2 <;>
        simp [L, k, Fin.zero_eta, Fin.mk_one]
    have hNull0 := congrArg (residue N) ((hRead.2.1 x hxR).2.2 u v hu hv)
    rw [hRes N, map_zero, hAuxEq] at hNull0
    have hfn : (fun b => fderiv ℂ (fun y => (E.readout N p).lift.graph 0 (false, false) y ![u, v]) x
        (Pi.single b 1)) = k := funext hFlatFderiv
    rw [hfn] at hNull0
    exact hNull0
  have hMeq : M = FixedTangent.metric := b1a_nine_null_metric_eq_eta hMsymm hTrace hNull
  have hinv := Matrix.mul_nonsing_inv ((E.readout N p).lift.rawMetric 0 x)
    (isUnit_iff_ne_zero.mpr hDet)
  change (E.readout N p).lift.rawMetric 0 x * M = 1 at hinv
  rw [hMeq] at hinv
  calc (E.readout N p).lift.rawMetric 0 x
      = (E.readout N p).lift.rawMetric 0 x * (FixedTangent.metric * FixedTangent.metric) := by
        rw [FixedTangent.metric_mul_self, Matrix.mul_one]
    _ = ((E.readout N p).lift.rawMetric 0 x * FixedTangent.metric) * FixedTangent.metric := by
        rw [Matrix.mul_assoc]
    _ = FixedTangent.metric := by rw [hinv, Matrix.one_mul]

private theorem b1a_matrix_mulVec_norm_le (M : Matrix Index Index ℂ) (x : Point) :
    ‖M.mulVec x‖ ≤ (∑ a : Index, ∑ b : Index, ‖M a b‖) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))).2 fun a => ?_
  show ‖∑ b : Index, M a b * x b‖ ≤ _
  calc ‖∑ b : Index, M a b * x b‖
      ≤ ∑ b : Index, ‖M a b * x b‖ := norm_sum_le _ _
    _ ≤ ∑ b : Index, ‖M a b‖ * ‖x‖ := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x b) (norm_nonneg _)
    _ = (∑ b : Index, ‖M a b‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ c : Index, ∑ b : Index, ‖M c b‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun c => ∑ b : Index, ‖M c b‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
          (norm_nonneg _)

private theorem b1a_continuousOn_sum {α ι : Type} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem b1a_mulVec_norm_le_two {M : Matrix Index Index ℂ}
    (hM : (∑ i : Index, ∑ j : Index, ‖M i j - (1 : Matrix Index Index ℂ) i j‖) < 1)
    (x : Point) : ‖M.mulVec x‖ ≤ 2 * ‖x‖ := by
  have heq : M.mulVec x = (M - 1).mulVec x + x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  rw [heq]
  have hsum : (∑ i : Index, ∑ j : Index, ‖(M - 1) i j‖) < 1 := hM
  calc ‖(M - 1).mulVec x + x‖
      ≤ ‖(M - 1).mulVec x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ (∑ i : Index, ∑ j : Index, ‖(M - 1) i j‖) * ‖x‖ + ‖x‖ :=
        add_le_add (b1a_matrix_mulVec_norm_le (M - 1) x) le_rfl
    _ ≤ 1 * ‖x‖ + ‖x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hsum.le (norm_nonneg _)) le_rfl
    _ = 2 * ‖x‖ := by ring

private theorem b1a_Q_analytic_loc {k : ℕ} {sq : Sym10 → Sym10} {r_sq η rPt : ℝ}
    {U : Set (GenerationParam k)} {g_raw : GenerationParam k → ℂ → MetricField}
    (hrPt : 0 < rPt)
    (hsqA : AnalyticOnNhd ℂ sq (ball (b1a_matToSym FixedTangent.metric) r_sq))
    (hsqDet : ∀ v ∈ ball (b1a_matToSym FixedTangent.metric) r_sq, (b1a_symToMat (sq v)).det ≠ 0)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : GenerationParam k × ℂ × MPt => g_raw w.1 w.2.1 w.2.2 i j)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt)))
    {v : GenerationParam k × ℂ} (hv : v ∈ U ×ˢ ball (0 : ℂ) η)
    (hball : b1a_matToSym (g_raw v.1 v.2 0) ∈ ball (b1a_matToSym FixedTangent.metric) r_sq) :
    (∀ i j, AnalyticAt ℂ (fun w : GenerationParam k × ℂ => b1a_Q sq g_raw w.1 w.2 i j) v) ∧
    (∀ i j, AnalyticAt ℂ (fun w : GenerationParam k × ℂ => (b1a_Q sq g_raw w.1 w.2)⁻¹ i j) v) := by
  have hM0A : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => b1a_matToSym (g_raw w.1 w.2 0)) v := by
    rw [analyticAt_pi_iff]
    have hg0 (i j : Index) : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => g_raw w.1 w.2 0 i j) v :=
      (hgRawA i j (v.1, v.2, 0) ⟨hv.1, hv.2, mem_ball_self hrPt⟩).comp
        (f := fun w : GenerationParam k × ℂ => (w.1, w.2, (0 : MPt))) (x := v)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    intro c
    fin_cases c <;> exact hg0 _ _
  have hsqv : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => sq (b1a_matToSym (g_raw w.1 w.2 0))) v :=
    (hsqA _ hball).comp (f := fun w : GenerationParam k × ℂ => b1a_matToSym (g_raw w.1 w.2 0)) (x := v) hM0A
  have hSA (i j : Index) : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => b1a_S sq g_raw w.1 w.2 i j) v :=
    (b1a_symToMat_entry_analytic i j _).comp
      (f := fun w : GenerationParam k × ℂ => sq (b1a_matToSym (g_raw w.1 w.2 0))) (x := v) hsqv
  have hSdet : (b1a_S sq g_raw v.1 v.2).det ≠ 0 := hsqDet _ hball
  have hSinvA (i j : Index) :
      AnalyticAt ℂ (fun w : GenerationParam k × ℂ => (b1a_S sq g_raw w.1 w.2)⁻¹ i j) v :=
    AnalyticMatrixInverse.analyticAt_inverse_component
      (fun w : GenerationParam k × ℂ => b1a_S sq g_raw w.1 w.2) hSA hSdet i j
  have hQA (i j : Index) : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => b1a_Q sq g_raw w.1 w.2 i j) v := by
    have hQeq : (fun w : GenerationParam k × ℂ => b1a_Q sq g_raw w.1 w.2 i j) =
        fun w => ∑ m : Index, (b1a_S sq g_raw w.1 w.2)⁻¹ i m * FixedTangent.metric m j :=
      funext fun w => by unfold b1a_Q; simp only [Matrix.mul_apply]
    rw [hQeq]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (hSinvA i m).fun_mul analyticAt_const
  have hQinvA (i j : Index) :
      AnalyticAt ℂ (fun w : GenerationParam k × ℂ => (b1a_Q sq g_raw w.1 w.2)⁻¹ i j) v := by
    have hlin : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => (FixedTangent.metric * b1a_S sq g_raw w.1 w.2) i j) v := by
      have hlineq : (fun w : GenerationParam k × ℂ => (FixedTangent.metric * b1a_S sq g_raw w.1 w.2) i j) =
          fun w => ∑ m : Index, FixedTangent.metric i m * b1a_S sq g_raw w.1 w.2 m j :=
        funext fun w => by simp only [Matrix.mul_apply]
      rw [hlineq]
      exact Finset.analyticAt_fun_sum Finset.univ fun m _ => analyticAt_const.fun_mul (hSA m j)
    refine hlin.congr ?_
    filter_upwards [hM0A.continuousAt (isOpen_ball.mem_nhds hball)] with w hw
    exact (congrArg (fun M : Matrix Index Index ℂ => M i j) (b1a_Q_inv_eq (hsqDet _ hw))).symm
  exact ⟨hQA, hQinvA⟩

private theorem b1a_Q_setup {k : ℕ} {sq : Sym10 → Sym10} {r_sq η rPt : ℝ}
    {U U₁ : Set (GenerationParam k)} {g_raw : GenerationParam k → ℂ → MetricField}
    (hUopen : IsOpen U) (hU₁U : closure U₁ ⊆ U) (hK₁ : IsCompact (closure U₁))
    (hrPt : 0 < rPt) (hη : 0 < η) (hr_sq : 0 < r_sq)
    (hsqA : AnalyticOnNhd ℂ sq (ball (b1a_matToSym FixedTangent.metric) r_sq))
    (hsq0 : sq (b1a_matToSym FixedTangent.metric) = b1a_matToSym FixedTangent.metric)
    (hsqProp : ∀ v ∈ ball (b1a_matToSym FixedTangent.metric) r_sq,
      b1a_symToMat (sq v) * FixedTangent.metric * b1a_symToMat (sq v) = b1a_symToMat v ∧
      (b1a_symToMat (sq v)).det ≠ 0)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : GenerationParam k × ℂ × MPt => g_raw w.1 w.2.1 w.2.2 i j)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt)))
    (hSymmAll : ∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
      ∀ i j : Index, g_raw p ε x i j = g_raw p ε x j i)
    (hFlat0 : ∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt, g_raw p 0 x = FixedTangent.metric) :
    let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
    ∃ (W_ok : Set (GenerationParam k × ℂ)) (η_q : ℝ),
      IsOpen W_ok ∧ 0 < η_q ∧ η_q ≤ η ∧
      closure U₁ ×ˢ closedBall (0 : ℂ) η_q ⊆ W_ok ∧
      (∀ v ∈ W_ok, v ∈ U ×ˢ ball (0 : ℂ) η ∧ b1a_matToSym (g_raw v.1 v.2 0) ∈ ball v₀ r_sq) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun w : GenerationParam k × ℂ => b1a_Q sq g_raw w.1 w.2 i j) W_ok) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun w : GenerationParam k × ℂ => (b1a_Q sq g_raw w.1 w.2)⁻¹ i j) W_ok) ∧
      (∀ p ∈ closure U₁, b1a_Q sq g_raw p 0 = 1) ∧
      (∀ v ∈ W_ok,
        (b1a_Q sq g_raw v.1 v.2).det ≠ 0 ∧
        (b1a_Q sq g_raw v.1 v.2).transpose * g_raw v.1 v.2 0 * b1a_Q sq g_raw v.1 v.2 =
          FixedTangent.metric ∧
        ∀ x : Point, ‖(b1a_Q sq g_raw v.1 v.2).mulVec x‖ ≤ 2 * ‖x‖ ∧
          ‖(b1a_Q sq g_raw v.1 v.2)⁻¹.mulVec x‖ ≤ 2 * ‖x‖) := by
  let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
  have hsym0 : b1a_symToMat v₀ = FixedTangent.metric :=
    b1a_symToMat_matToSym FixedTangent.metric_symmetric
  have hM0A : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ => b1a_matToSym (g_raw v.1 v.2 0))
      (U ×ˢ ball (0 : ℂ) η) := by
    intro v hv
    rw [analyticAt_pi_iff]
    have hg0 (i j : Index) : AnalyticAt ℂ (fun w : GenerationParam k × ℂ => g_raw w.1 w.2 0 i j) v :=
      (hgRawA i j (v.1, v.2, 0) ⟨hv.1, hv.2, mem_ball_self hrPt⟩).comp
        (f := fun w : GenerationParam k × ℂ => (w.1, w.2, (0 : MPt))) (x := v)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    intro c
    fin_cases c <;> exact hg0 _ _
  have hQ0 : ∀ p ∈ closure U₁, b1a_matToSym (g_raw p 0 0) = v₀ ∧ b1a_Q sq g_raw p 0 = 1 := by
    intro p hp
    have h0 : g_raw p 0 0 = FixedTangent.metric := hFlat0 p (hU₁U hp) 0 (mem_ball_self hrPt)
    have hm : b1a_matToSym (g_raw p 0 0) = v₀ := by rw [h0]
    have hS0 : b1a_S sq g_raw p 0 = FixedTangent.metric := by
      unfold b1a_S; rw [hm, hsq0, hsym0]
    refine ⟨hm, ?_⟩
    unfold b1a_Q
    rw [hS0]
    exact Matrix.nonsing_inv_mul FixedTangent.metric
      (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  let W_ok : Set (GenerationParam k × ℂ) :=
    {v | v ∈ U ×ˢ ball (0 : ℂ) η ∧ b1a_matToSym (g_raw v.1 v.2 0) ∈ ball v₀ r_sq ∧
      (∑ i : Index, ∑ j : Index, ‖b1a_Q sq g_raw v.1 v.2 i j - (1 : Matrix Index Index ℂ) i j‖) < 1 ∧
      (∑ i : Index, ∑ j : Index, ‖(b1a_Q sq g_raw v.1 v.2)⁻¹ i j - (1 : Matrix Index Index ℂ) i j‖) < 1}
  have hQA_W : ∀ v ∈ W_ok,
      (∀ i j, AnalyticAt ℂ (fun w : GenerationParam k × ℂ => b1a_Q sq g_raw w.1 w.2 i j) v) ∧
      (∀ i j, AnalyticAt ℂ (fun w : GenerationParam k × ℂ => (b1a_Q sq g_raw w.1 w.2)⁻¹ i j) v) :=
    fun v hv => b1a_Q_analytic_loc hrPt hsqA (fun u hu => (hsqProp u hu).2) hgRawA hv.1 hv.2.1
  have hWopen : IsOpen W_ok := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have hUη : U ×ˢ ball (0 : ℂ) η ∈ 𝓝 v := (hUopen.prod isOpen_ball).mem_nhds hv.1
    have hb : ∀ᶠ w in 𝓝 v, b1a_matToSym (g_raw w.1 w.2 0) ∈ ball v₀ r_sq :=
      (hM0A v hv.1).continuousAt (isOpen_ball.mem_nhds hv.2.1)
    obtain ⟨hQA, hQinvA⟩ := hQA_W v hv
    have hC1 : ContinuousAt (fun w : GenerationParam k × ℂ =>
        ∑ i : Index, ∑ j : Index, ‖b1a_Q sq g_raw w.1 w.2 i j - (1 : Matrix Index Index ℂ) i j‖) v :=
      b1a_continuousAt_sum fun i _ => b1a_continuousAt_sum fun j _ =>
        ((hQA i j).continuousAt.sub continuousAt_const).norm
    have hC2 : ContinuousAt (fun w : GenerationParam k × ℂ =>
        ∑ i : Index, ∑ j : Index, ‖(b1a_Q sq g_raw w.1 w.2)⁻¹ i j - (1 : Matrix Index Index ℂ) i j‖) v :=
      b1a_continuousAt_sum fun i _ => b1a_continuousAt_sum fun j _ =>
        ((hQinvA i j).continuousAt.sub continuousAt_const).norm
    filter_upwards [hUη, hb, hC1 (isOpen_Iio.mem_nhds hv.2.2.1),
      hC2 (isOpen_Iio.mem_nhds hv.2.2.2)] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  have hSubW : closure U₁ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ W_ok := by
    rintro ⟨p, ε⟩ ⟨hp, hε⟩
    rw [mem_singleton_iff] at hε; subst hε
    obtain ⟨hm, hQp0⟩ := hQ0 p hp
    have hQinv0 : (b1a_Q sq g_raw p 0)⁻¹ = 1 := by
      rw [hQp0]; exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    refine ⟨⟨hU₁U hp, mem_ball_self hη⟩, by rw [hm]; exact mem_ball_self hr_sq, ?_, ?_⟩
    · simp [hQp0]
    · simp [hQinv0]
  obtain ⟨W₁, V₁, _, hV₁open, hK₁W₁, h0V₁, hWV⟩ :=
    generalized_tube_lemma hK₁ isCompact_singleton hWopen hSubW
  obtain ⟨η_raw, hη_raw, hη_ball⟩ := Metric.isOpen_iff.mp hV₁open 0 (h0V₁ (mem_singleton 0))
  let η_q : ℝ := min (η_raw / 2) (η / 2)
  have hη_q : 0 < η_q := lt_min (half_pos hη_raw) (half_pos hη)
  have hη_q_le : η_q ≤ η := (min_le_right _ _).trans (half_le_self hη.le)
  have hClosW : closure U₁ ×ˢ closedBall (0 : ℂ) η_q ⊆ W_ok := fun v hv =>
    hWV ⟨hK₁W₁ hv.1, hη_ball (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hη_raw)) hv.2)⟩
  refine ⟨W_ok, η_q, hWopen, hη_q, hη_q_le, hClosW,
    fun v hv => ⟨hv.1, hv.2.1⟩,
    fun i j v hv => (hQA_W v hv).1 i j,
    fun i j v hv => (hQA_W v hv).2 i j,
    fun p hp => (hQ0 p hp).2, fun v hv => ?_⟩
  obtain ⟨hSsq, hSdet⟩ := hsqProp _ hv.2.1
  have hSsymm : (b1a_S sq g_raw v.1 v.2).transpose = b1a_S sq g_raw v.1 v.2 := b1a_symToMat_symm _
  have hSg : b1a_S sq g_raw v.1 v.2 * FixedTangent.metric * b1a_S sq g_raw v.1 v.2 = g_raw v.1 v.2 0 :=
    hSsq.trans (b1a_symToMat_matToSym (hSymmAll v.1 hv.1.1 v.2 hv.1.2 0 (mem_ball_self hrPt)))
  have hSinvL : (b1a_S sq g_raw v.1 v.2)⁻¹ * b1a_S sq g_raw v.1 v.2 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSdet)
  have hSinvR : b1a_S sq g_raw v.1 v.2 * (b1a_S sq g_raw v.1 v.2)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdet)
  have hηt : FixedTangent.metric.transpose = FixedTangent.metric := by
    ext i j; exact FixedTangent.metric_symmetric j i
  have hQdet : (b1a_Q sq g_raw v.1 v.2).det ≠ 0 := by
    unfold b1a_Q
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hSdet)
      (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self))
  have hGram : (b1a_Q sq g_raw v.1 v.2).transpose * g_raw v.1 v.2 0 * b1a_Q sq g_raw v.1 v.2 =
      FixedTangent.metric := by
    unfold b1a_Q
    rw [Matrix.transpose_mul, hηt, Matrix.transpose_nonsing_inv, hSsymm, ← hSg]
    calc FixedTangent.metric * (b1a_S sq g_raw v.1 v.2)⁻¹ *
          (b1a_S sq g_raw v.1 v.2 * FixedTangent.metric * b1a_S sq g_raw v.1 v.2) *
          ((b1a_S sq g_raw v.1 v.2)⁻¹ * FixedTangent.metric)
        = FixedTangent.metric * ((b1a_S sq g_raw v.1 v.2)⁻¹ * b1a_S sq g_raw v.1 v.2) * FixedTangent.metric *
          (b1a_S sq g_raw v.1 v.2 * (b1a_S sq g_raw v.1 v.2)⁻¹) * FixedTangent.metric := by noncomm_ring
      _ = FixedTangent.metric * FixedTangent.metric * FixedTangent.metric := by
          rw [hSinvL, hSinvR, Matrix.mul_one, Matrix.mul_one]
      _ = FixedTangent.metric := by rw [FixedTangent.metric_mul_self, Matrix.one_mul]
  exact ⟨hQdet, hGram, fun x =>
    ⟨b1a_mulVec_norm_le_two hv.2.2.1 x, b1a_mulVec_norm_le_two hv.2.2.2 x⟩⟩

private theorem b1a_g_lin_eq {k : ℕ} (Q : GenerationParam k → ℂ → Matrix Index Index ℂ)
    (g_raw : GenerationParam k → ℂ → MetricField) (p : GenerationParam k) (ε : ℂ) (x : Point) :
    b1a_g_lin Q g_raw p ε x = (Q p ε).transpose * g_raw p ε ((Q p ε).mulVec x) * Q p ε := by
  let L : Point →L[ℂ] Point := (Matrix.mulVecLin (Q p ε)).toContinuousLinearMap
  have hJac : ActualNonlinearMetricPullback.jacobian (Q p ε).mulVec x = Q p ε := by
    have hL : (Q p ε).mulVec = L := rfl
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hL, L.hasFDerivAt.fderiv]
    ext i j
    simp [LinearMap.toMatrix'_apply, L, Matrix.mulVec, dotProduct, Pi.single_apply]
  unfold b1a_g_lin ActualNonlinearMetricPullback.pullback
  rw [hJac]

private theorem b1a_g_lin_analytic_W {k : ℕ} {η rPt : ℝ}
    {U : Set (GenerationParam k)} {W_ok : Set (GenerationParam k × ℂ)}
    {g_raw : GenerationParam k → ℂ → MetricField}
    {Q : GenerationParam k → ℂ → Matrix Index Index ℂ}
    (hWsub : ∀ v ∈ W_ok, v ∈ U ×ˢ ball (0 : ℂ) η)
    (hQA : ∀ i j, AnalyticOnNhd ℂ (fun w : GenerationParam k × ℂ => Q w.1 w.2 i j) W_ok)
    (hQbd : ∀ v ∈ W_ok, ∀ x : Point, ‖(Q v.1 v.2).mulVec x‖ ≤ 2 * ‖x‖)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : GenerationParam k × ℂ × MPt => g_raw w.1 w.2.1 w.2.2 i j)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))) :
    ∀ i j, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => b1a_g_lin Q g_raw v.1.1 v.1.2 v.2 i j)
      (W_ok ×ˢ ball (0 : Point) (rPt / 2)) := by
  intro i j ⟨v, x⟩ ⟨hv, hx⟩
  have hQx_mem : (Q v.1 v.2).mulVec x ∈ ball (0 : Point) rPt := by
    have hxn : ‖x‖ < rPt / 2 := by simpa only [mem_ball, dist_zero_right] using hx
    simp only [mem_ball, dist_zero_right]
    exact (hQbd v hv x).trans_lt (by linarith)
  have hQxA : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × Point => (Q w.1.1 w.1.2).mulVec w.2) (v, x) := by
    rw [analyticAt_pi_iff]
    intro a₁
    change AnalyticAt ℂ (fun w => ∑ b₁ : Index, Q w.1.1 w.1.2 a₁ b₁ * w.2 b₁) (v, x)
    exact Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
      ((hQA a₁ b₁ v hv).comp (f := Prod.fst) (x := (v, x)) analyticAt_fst).fun_mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b₁).analyticAt x).comp
          (f := Prod.snd) (x := (v, x)) analyticAt_snd)
  have hgf (a₁ b₁ : Index) :
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × Point =>
        g_raw w.1.1 w.1.2 ((Q w.1.1 w.1.2).mulVec w.2) a₁ b₁) (v, x) :=
    (hgRawA a₁ b₁ (v.1, v.2, (Q v.1 v.2).mulVec x) ⟨(hWsub v hv).1, (hWsub v hv).2, hQx_mem⟩).comp
      (f := fun w : (GenerationParam k × ℂ) × Point => (w.1.1, w.1.2, (Q w.1.1 w.1.2).mulVec w.2))
      (x := (v, x))
      ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod hQxA))
  have heq : (fun w : (GenerationParam k × ℂ) × Point => b1a_g_lin Q g_raw w.1.1 w.1.2 w.2 i j) =
      (fun w => ∑ b₁ : Index, (∑ a₁ : Index, Q w.1.1 w.1.2 a₁ i *
        g_raw w.1.1 w.1.2 ((Q w.1.1 w.1.2).mulVec w.2) a₁ b₁) * Q w.1.1 w.1.2 b₁ j) := by
    funext w
    rw [b1a_g_lin_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun b₁ _ =>
    (Finset.analyticAt_fun_sum Finset.univ fun a₁ _ =>
      ((hQA a₁ i v hv).comp (f := Prod.fst) (x := (v, x)) analyticAt_fst).fun_mul (hgf a₁ b₁)).fun_mul
      ((hQA b₁ j v hv).comp (f := Prod.fst) (x := (v, x)) analyticAt_fst)

private theorem b1a_g_lin_bounds {k : ℕ} {η η_q rPt : ℝ}
    {U U₁ : Set (GenerationParam k)} {W_ok : Set (GenerationParam k × ℂ)}
    {g_raw : GenerationParam k → ℂ → MetricField}
    {Q : GenerationParam k → ℂ → Matrix Index Index ℂ}
    (hWopen : IsOpen W_ok) (hU₁U : closure U₁ ⊆ U) (hK₁ : IsCompact (closure U₁))
    (hrPt : 0 < rPt) (hη_q : 0 < η_q) (hη_q_le : η_q ≤ η)
    (hClosW : closure U₁ ×ˢ closedBall (0 : ℂ) η_q ⊆ W_ok)
    (hWsub : ∀ v ∈ W_ok, v ∈ U ×ˢ ball (0 : ℂ) η)
    (hQA : ∀ i j, AnalyticOnNhd ℂ (fun w : GenerationParam k × ℂ => Q w.1 w.2 i j) W_ok)
    (hQ0 : ∀ p ∈ closure U₁, Q p 0 = 1)
    (hQprops : ∀ v ∈ W_ok,
      (Q v.1 v.2).det ≠ 0 ∧
      (Q v.1 v.2).transpose * g_raw v.1 v.2 0 * Q v.1 v.2 = FixedTangent.metric ∧
      ∀ x : Point, ‖(Q v.1 v.2).mulVec x‖ ≤ 2 * ‖x‖ ∧ ‖(Q v.1 v.2)⁻¹.mulVec x‖ ≤ 2 * ‖x‖)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : GenerationParam k × ℂ × MPt => g_raw w.1 w.2.1 w.2.2 i j)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt)))
    (hSymmAll : ∀ p ∈ U, ∀ ε ∈ ball (0 : ℂ) η, ∀ x ∈ ball (0 : MPt) rPt,
      ∀ i j : Index, g_raw p ε x i j = g_raw p ε x j i)
    (hFlat0 : ∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt, g_raw p 0 x = FixedTangent.metric) :
    ∃ (η_final r_lin B_lin : ℝ),
      0 < η_final ∧ η_final ≤ η_q ∧ η_final ≤ η ∧
      0 < r_lin ∧ 2 * r_lin ≤ rPt ∧ 0 < B_lin ∧
      (∀ i j : Index, AnalyticOnNhd ℂ
        (fun v : (GenerationParam k × ℂ) × Point => b1a_g_lin Q g_raw v.1.1 v.1.2 v.2 i j)
        ((U₁ ×ˢ ball (0 : ℂ) η_final) ×ˢ ball (0 : Point) r_lin)) ∧
      (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) r_lin, b1a_g_lin Q g_raw p 0 x = FixedTangent.metric) ∧
      (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_final,
        b1a_g_lin Q g_raw p ε 0 = FixedTangent.metric ∧
        ∀ x ∈ ball (0 : Point) r_lin,
          (∀ i j : Index, b1a_g_lin Q g_raw p ε x i j = b1a_g_lin Q g_raw p ε x j i) ∧
          (b1a_g_lin Q g_raw p ε x).det ≠ 0 ∧
          ∀ i j : Index, ‖b1a_g_lin Q g_raw p ε x i j‖ ≤ B_lin ∧ ‖(b1a_g_lin Q g_raw p ε x)⁻¹ i j‖ ≤ B_lin) := by
  let r_lin : ℝ := rPt / 4
  have hr_lin : 0 < r_lin := by dsimp only [r_lin]; linarith
  have h2r_lin : 2 * r_lin ≤ rPt := by dsimp only [r_lin]; linarith
  have hgLinA_W := b1a_g_lin_analytic_W hWsub hQA (fun v hv x => ((hQprops v hv).2.2 x).1) hgRawA
  have hgLinDet0 : ∀ p ∈ closure U₁, ∀ x ∈ closedBall (0 : Point) r_lin,
      b1a_g_lin Q g_raw p 0 x = FixedTangent.metric ∧ (b1a_g_lin Q g_raw p 0 x).det ≠ 0 := by
    intro p hp x hx
    have hxball : x ∈ ball (0 : Point) rPt :=
      closedBall_subset_ball (by dsimp only [r_lin]; linarith) hx
    have hg0 : b1a_g_lin Q g_raw p 0 x = FixedTangent.metric := by
      rw [b1a_g_lin_eq, hQ0 p hp, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
      exact hFlat0 p (hU₁U hp) x hxball
    exact ⟨hg0, by rw [hg0]; exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)⟩
  let W_det : Set ((GenerationParam k × ℂ) × Point) :=
    {w | w ∈ W_ok ×ˢ ball (0 : Point) (rPt / 2) ∧ (b1a_g_lin Q g_raw w.1.1 w.1.2 w.2).det ≠ 0}
  have hWdetOpen : IsOpen W_det := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hdetA : AnalyticAt ℂ
        (fun u : (GenerationParam k × ℂ) × Point => (b1a_g_lin Q g_raw u.1.1 u.1.2 u.2).det) w :=
      AnalyticMatrixInverse.analyticAt_det
        (fun u : (GenerationParam k × ℂ) × Point => b1a_g_lin Q g_raw u.1.1 u.1.2 u.2)
        (fun i j => hgLinA_W i j w hw.1)
    exact Filter.inter_mem ((hWopen.prod isOpen_ball).mem_nhds hw.1)
      (hdetA.continuousAt.eventually_ne hw.2)
  have hDetSub : (closure U₁ ×ˢ closedBall (0 : Point) r_lin) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆
      (fun u : (GenerationParam k × Point) × ℂ => ((u.1.1, u.2), u.1.2)) ⁻¹' W_det := by
    rintro ⟨⟨p, x⟩, ε⟩ ⟨⟨hp, hx⟩, hε⟩
    rw [mem_singleton_iff] at hε; subst hε
    exact ⟨⟨hClosW ⟨hp, mem_closedBall_self hη_q.le⟩,
      closedBall_subset_ball (by dsimp only [r_lin]; linarith) hx⟩, (hgLinDet0 p hp x hx).2⟩
  have hPreOpen : IsOpen ((fun u : (GenerationParam k × Point) × ℂ => ((u.1.1, u.2), u.1.2)) ⁻¹' W_det) :=
    hWdetOpen.preimage (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  obtain ⟨_, V₂, _, hV₂open, hK₂W₂, h0V₂, hWV₂⟩ :=
    generalized_tube_lemma (hK₁.prod (isCompact_closedBall (0 : Point) r_lin))
      isCompact_singleton hPreOpen hDetSub
  obtain ⟨η_d, hη_d, hη_dball⟩ := Metric.isOpen_iff.mp hV₂open 0 (h0V₂ (mem_singleton 0))
  let η_final : ℝ := min η_q (η_d / 2)
  have hη_final : 0 < η_final := lt_min hη_q (half_pos hη_d)
  have hη_final_q : η_final ≤ η_q := min_le_left _ _
  have hη_final_le : η_final ≤ η := hη_final_q.trans hη_q_le
  have hKfinal_sub : (closure U₁ ×ˢ closedBall (0 : ℂ) η_final) ×ˢ closedBall (0 : Point) r_lin ⊆ W_det := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    have hε' : ε ∈ V₂ :=
      hη_dball (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hη_d)) hε)
    have hmem : ((p, x), ε) ∈
        (fun u : (GenerationParam k × Point) × ℂ => ((u.1.1, u.2), u.1.2)) ⁻¹' W_det :=
      hWV₂ ⟨hK₂W₂ ⟨hp, hx⟩, hε'⟩
    exact hmem
  have hOpenW' : U₁ ×ˢ ball (0 : ℂ) η_final ⊆ W_ok := fun v hv =>
    hClosW ⟨subset_closure hv.1, closedBall_subset_closedBall hη_final_q (ball_subset_closedBall hv.2)⟩
  let K_lin : Set ((GenerationParam k × ℂ) × Point) :=
    (closure U₁ ×ˢ closedBall (0 : ℂ) η_final) ×ˢ closedBall (0 : Point) r_lin
  have hKlinComp : IsCompact K_lin :=
    (hK₁.prod (isCompact_closedBall (0 : ℂ) η_final)).prod (isCompact_closedBall (0 : Point) r_lin)
  have hgLinInvA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : (GenerationParam k × ℂ) × Point => (b1a_g_lin Q g_raw w.1.1 w.1.2 w.2)⁻¹ i j) W_det :=
    fun i j w hw => AnalyticMatrixInverse.analyticAt_inverse_component
      (fun u : (GenerationParam k × ℂ) × Point => b1a_g_lin Q g_raw u.1.1 u.1.2 u.2)
      (fun a₁ b₁ => hgLinA_W a₁ b₁ w hw.1) hw.2 i j
  let normFn : (GenerationParam k × ℂ) × Point → ℝ := fun w =>
    ∑ i : Index, ∑ j : Index, (‖b1a_g_lin Q g_raw w.1.1 w.1.2 w.2 i j‖ + ‖(b1a_g_lin Q g_raw w.1.1 w.1.2 w.2)⁻¹ i j‖)
  have hnormCont : ContinuousOn normFn K_lin := by
    apply b1a_continuousOn_sum
    intro i _
    apply b1a_continuousOn_sum
    intro j _
    exact ((hgLinA_W i j).continuousOn.mono (hKfinal_sub.trans fun _ hw => hw.1)).norm.add
      ((hgLinInvA i j).continuousOn.mono hKfinal_sub).norm
  obtain ⟨B₀, hB₀⟩ := hKlinComp.exists_bound_of_continuousOn hnormCont
  let B_lin : ℝ := max B₀ 1
  have hB_lin : 0 < B_lin := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨η_final, r_lin, B_lin, hη_final, hη_final_q, hη_final_le, hr_lin, h2r_lin, hB_lin,
    fun i j w hw => hgLinA_W i j w ⟨hOpenW' hw.1, ball_subset_ball (by dsimp only [r_lin]; linarith) hw.2⟩,
    fun p hp x hx => (hgLinDet0 p (subset_closure hp) x (ball_subset_closedBall hx)).1,
    fun p hp ε hε => ?_⟩
  have hWpe : (p, ε) ∈ W_ok := hOpenW' ⟨hp, hε⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [b1a_g_lin_eq, Matrix.mulVec_zero]
    exact (hQprops (p, ε) hWpe).2.1
  · have hKmem : ((p, ε), x) ∈ K_lin :=
      ⟨⟨subset_closure hp, ball_subset_closedBall hε⟩, ball_subset_closedBall hx⟩
    have hWdetMem : ((p, ε), x) ∈ W_det := hKfinal_sub hKmem
    have hQx_mem : (Q p ε).mulVec x ∈ ball (0 : Point) rPt := by
      have hxn : ‖x‖ < r_lin := by simpa only [mem_ball, dist_zero_right] using hx
      simp only [mem_ball, dist_zero_right]
      exact ((hQprops (p, ε) hWpe).2.2 x).1.trans_lt (by dsimp only [r_lin] at hxn; linarith)
    refine ⟨ActualNonlinearMetricPullback.pullback_symmetric_at (Q p ε).mulVec (g_raw p ε) x
        (hSymmAll p (hWsub _ hWpe).1 ε (hWsub _ hWpe).2 _ hQx_mem), hWdetMem.2, fun i j => ?_⟩
    have hnv : ‖normFn ((p, ε), x)‖ ≤ B₀ := hB₀ _ hKmem
    have hnn : 0 ≤ normFn ((p, ε), x) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn] at hnv
    have hsum_le : ‖b1a_g_lin Q g_raw p ε x i j‖ + ‖(b1a_g_lin Q g_raw p ε x)⁻¹ i j‖ ≤ normFn ((p, ε), x) :=
      le_trans
        (Finset.single_le_sum (f := fun b => ‖b1a_g_lin Q g_raw p ε x i b‖ + ‖(b1a_g_lin Q g_raw p ε x)⁻¹ i b‖)
          (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a => ∑ b : Index, (‖b1a_g_lin Q g_raw p ε x a b‖ + ‖(b1a_g_lin Q g_raw p ε x)⁻¹ a b‖))
          (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ i))
    exact ⟨((le_add_of_nonneg_right (norm_nonneg _)).trans (hsum_le.trans hnv)).trans (le_max_left _ _),
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_le.trans hnv)).trans (le_max_left _ _)⟩

private theorem b1a_Q_jet_eq {k N : ℕ} {sq : Sym10 → Sym10} {r_sq η η_final rPt : ℝ}
    {U U₁ : Set (GenerationParam k)} {g_raw : GenerationParam k → ℂ → MetricField}
    (hJC : T_5_ft14_step_jet_calculus_v1)
    (hCompCong : T_6_jet_multivariate_comp_congruent)
    (hU₁U : closure U₁ ⊆ U) (hrPt : 0 < rPt) (hη : 0 < η) (hη_final : 0 < η_final) (hr_sq : 0 < r_sq)
    (hsqA : AnalyticOnNhd ℂ sq (ball (b1a_matToSym FixedTangent.metric) r_sq))
    (hsq0 : sq (b1a_matToSym FixedTangent.metric) = b1a_matToSym FixedTangent.metric)
    (hsqDet : ∀ v ∈ ball (b1a_matToSym FixedTangent.metric) r_sq, (b1a_symToMat (sq v)).det ≠ 0)
    (hSball : ∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η_final,
      b1a_matToSym (g_raw p ε 0) ∈ ball (b1a_matToSym FixedTangent.metric) r_sq)
    (hgRawA : ∀ i j, AnalyticOnNhd ℂ
      (fun w : GenerationParam k × ℂ × MPt => g_raw w.1 w.2.1 w.2.2 i j)
      (U ×ˢ (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt)))
    (hFlat0 : ∀ p ∈ U, g_raw p 0 0 = FixedTangent.metric)
    (hMarkJet : ∀ p ∈ U, ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => g_raw p ε 0 a₁ b₁) = metricOver (JetAlgebra N) a₁ b₁)
    {p : GenerationParam k} (hp : p ∈ U₁) (i j : Index) :
    jetTrunc N (fun ε => b1a_Q sq g_raw p ε i j) =
      algebraMap ℂ _ ((1 : Matrix Index Index ℂ) i j) ∧
    jetTrunc N (fun ε => (b1a_Q sq g_raw p ε)⁻¹ i j) =
      algebraMap ℂ _ ((1 : Matrix Index Index ℂ) i j) := by
  let v₀ : Sym10 := b1a_matToSym FixedTangent.metric
  have hsym0 : b1a_symToMat v₀ = FixedTangent.metric :=
    b1a_symToMat_matToSym FixedTangent.metric_symmetric
  have hpU : p ∈ U := hU₁U (subset_closure hp)
  let Y : ℂ → Sym10 := fun ε => b1a_matToSym (g_raw p ε 0)
  let Z : ℂ → Sym10 := fun _ => v₀
  have hY0 : Y 0 = v₀ := by change b1a_matToSym (g_raw p 0 0) = v₀; rw [hFlat0 p hpU]
  have hYA : AnalyticAt ℂ Y 0 := by
    rw [analyticAt_pi_iff]
    have hg0 (a₁ b₁ : Index) : AnalyticAt ℂ (fun ε : ℂ => g_raw p ε 0 a₁ b₁) 0 :=
      (hgRawA a₁ b₁ (p, 0, 0) ⟨hpU, mem_ball_self hη, mem_ball_self hrPt⟩).comp
        (f := fun ε : ℂ => (p, ε, (0 : MPt))) (x := 0)
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    intro c
    fin_cases c <;> exact hg0 _ _
  have hJeq : jetTruncVec N Y = jetTruncVec N Z := by
    funext c
    change jetTrunc N (fun ε => Y ε c) = jetTrunc N (fun _ => v₀ c)
    have hconst (a₁ b₁ : Index) :
        jetTrunc N (fun ε => g_raw p ε 0 a₁ b₁) = jetTrunc N (fun _ => FixedTangent.metric a₁ b₁) :=
      (hMarkJet p hpU a₁ b₁).trans (hJC.1.2.2.1 N (FixedTangent.metric a₁ b₁)).symm
    fin_cases c <;> exact hconst _ _
  let Fq : ℂ × Sym10 → ℂ := fun w => ((b1a_symToMat (sq w.2))⁻¹ * FixedTangent.metric) i j
  let Fqi : ℂ × Sym10 → ℂ := fun w => (FixedTangent.metric * b1a_symToMat (sq w.2)) i j
  have hSqDet0 : (b1a_symToMat (sq v₀)).det ≠ 0 := hsqDet v₀ (mem_ball_self hr_sq)
  have hSqA0 (a₁ b₁ : Index) : AnalyticAt ℂ (fun v : Sym10 => b1a_symToMat (sq v) a₁ b₁) v₀ :=
    (b1a_symToMat_entry_analytic a₁ b₁ (sq v₀)).comp (f := sq) (x := v₀) (hsqA v₀ (mem_ball_self hr_sq))
  have hFqA : AnalyticAt ℂ Fq (0, Y 0) := by
    rw [hY0]
    have hFqeq : Fq = fun w : ℂ × Sym10 =>
        ∑ m : Index, (b1a_symToMat (sq w.2))⁻¹ i m * FixedTangent.metric m j :=
      funext fun w => by simp only [Fq, Matrix.mul_apply]
    rw [hFqeq]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      ((AnalyticMatrixInverse.analyticAt_inverse_component (fun v => b1a_symToMat (sq v))
        hSqA0 hSqDet0 i m).comp (f := Prod.snd) (x := (0, v₀)) analyticAt_snd).fun_mul analyticAt_const
  have hFqiA : AnalyticAt ℂ Fqi (0, Y 0) := by
    rw [hY0]
    have hFqieq : Fqi = fun w : ℂ × Sym10 =>
        ∑ m : Index, FixedTangent.metric i m * b1a_symToMat (sq w.2) m j :=
      funext fun w => by simp only [Fqi, Matrix.mul_apply]
    rw [hFqieq]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      analyticAt_const.fun_mul ((hSqA0 m j).comp (f := Prod.snd) (x := (0, v₀)) analyticAt_snd)
  have hq1 : jetTrunc N (fun ε => b1a_Q sq g_raw p ε i j) = jetTrunc N (fun _ => Fq (0, v₀)) :=
    hCompCong (Fin 10) N Fq Fq Y Z hYA analyticAt_const hFqA hFqA
      (Eventually.of_forall fun _ => rfl) hJeq
  have hFq0 : Fq (0, v₀) = (1 : Matrix Index Index ℂ) i j := by
    change ((b1a_symToMat (sq v₀))⁻¹ * FixedTangent.metric) i j = _
    rw [hsq0, hsym0, Matrix.nonsing_inv_mul FixedTangent.metric
      (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)]
  have hFqi0 : Fqi (0, v₀) = (1 : Matrix Index Index ℂ) i j := by
    change (FixedTangent.metric * b1a_symToMat (sq v₀)) i j = _
    rw [hsq0, hsym0, FixedTangent.metric_mul_self]
  have hQinvEq : (fun ε => (b1a_Q sq g_raw p ε)⁻¹ i j) =ᶠ[𝓝 (0 : ℂ)] (fun ε => Fqi (ε, Y ε)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hη_final] with ε hε
    exact congrArg (fun M : Matrix Index Index ℂ => M i j) (b1a_Q_inv_eq (hsqDet _ (hSball p hp ε hε)))
  have hqi1 : jetTrunc N (fun ε => Fqi (ε, Y ε)) = jetTrunc N (fun _ => Fqi (0, v₀)) :=
    hCompCong (Fin 10) N Fqi Fqi Y Z hYA analyticAt_const hFqiA hFqiA
      (Eventually.of_forall fun _ => rfl) hJeq
  refine ⟨?_, ?_⟩
  · rw [hq1, hFq0, hJC.1.2.2.1 N]
  · rw [hJC.1.2.1 N hQinvEq, hqi1, hFqi0, hJC.1.2.2.1 N]

theorem S_5_9_offshell_metric_sqrt_v1_v1
    (hJC : T_5_ft14_step_jet_calculus_v1)
    (hCompCong : T_6_jet_multivariate_comp_congruent)
    (hRes : T_6_jet_trunc_residue) :
    T_5_9_offshell_metric_sqrt_v1 := by
  intro k N P a E U U₀ δ R rPt rDir η _ _ _ hM _ hK₀ hU₀U hUnif
  dsimp only
  let g_raw : GenerationParam k → ℂ → MetricField := fun p => (E.readout N p).lift.rawMetric
  have hUopen : IsOpen U := hUnif.1
  have hUbase : U ⊆ a.base := hUnif.2.1
  have hrPt : 0 < rPt := hUnif.2.2.2.2.2.1
  have hη : 0 < η := hUnif.2.2.2.2.2.2.2.1
  have hgRawA := hUnif.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hSymmAll, hFlat0⟩ := b1a_symm_and_flat hRes hM hUnif
  obtain ⟨d, hd, hcthick⟩ := hK₀.exists_cthickening_subset_open hUopen hU₀U
  let U₁ : Set (GenerationParam k) := thickening (d / 2) (closure U₀)
  have hU₁open : IsOpen U₁ := isOpen_thickening
  have hU₀U₁ : closure U₀ ⊆ U₁ := self_subset_thickening (half_pos hd) _
  have hU₁U : closure U₁ ⊆ U :=
    (closure_thickening_subset_cthickening (d / 2) _).trans
      ((cthickening_mono (half_le_self hd.le) _).trans hcthick)
  have hK₁ : IsCompact (closure U₁) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      ((hK₀.isBounded.cthickening).subset
        ((closure_thickening_subset_cthickening (d / 2) _).trans (cthickening_mono (half_le_self hd.le) _)))
  obtain ⟨sq, r_sq, hr_sq, hsqA, hsq0, hsqProp⟩ := b1a_exists_sym_sqrt
  obtain ⟨W_ok, η_q, hWopen, hη_q, hη_q_le, hClosW, hWsub, hQA, hQinvA, hQ0, hQprops⟩ :=
    b1a_Q_setup hUopen hU₁U hK₁ hrPt hη hr_sq hsqA hsq0 hsqProp hgRawA hSymmAll hFlat0
  obtain ⟨η_final, r_lin, B_lin, hη_final, hη_final_q, hη_final_le, hr_lin, h2r_lin, hB_lin,
      hgLinA, hgLin0, hgLinProps⟩ :=
    b1a_g_lin_bounds hWopen hU₁U hK₁ hrPt hη_q hη_q_le hClosW (fun v hv => (hWsub v hv).1)
      hQA hQ0 hQprops hgRawA hSymmAll hFlat0
  have hOpenW' : U₁ ×ˢ ball (0 : ℂ) η_final ⊆ W_ok := fun v hv =>
    hClosW ⟨subset_closure hv.1, closedBall_subset_closedBall hη_final_q (ball_subset_closedBall hv.2)⟩
  refine ⟨U₁, η_final, r_lin, B_lin, b1a_Q sq g_raw,
    hU₁open, hU₀U₁, hU₁U, hK₁, hη_final, hη_final_le, hr_lin, h2r_lin, hB_lin,
    hSymmAll, hFlat0,
    fun i j => (hQA i j).mono hOpenW',
    fun i j => (hQinvA i j).mono hOpenW',
    fun p hp => hQ0 p (subset_closure hp),
    fun p hp i j => b1a_Q_jet_eq hJC hCompCong hU₁U hrPt hη hη_final hr_sq hsqA hsq0
      (fun v hv => (hsqProp v hv).2) (fun q hq ε hε => (hWsub (q, ε) (hOpenW' ⟨hq, hε⟩)).2)
      hgRawA (fun q hq => hFlat0 q hq 0 (mem_ball_self hrPt))
      (fun q hq => (hM q (hUbase hq) N).2) hp i j,
    fun p hp ε hε => hQprops (p, ε) (hOpenW' ⟨hp, hε⟩),
    hgLinA, hgLin0, hgLinProps⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
