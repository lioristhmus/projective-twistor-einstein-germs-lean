module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_variable_edge_h2_derivative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solution Card for S3 Helper S3.2a1 (`S_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1_v1`)

Proves `T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1`:
- **(1a)** Schwarz-reflection closure of `f4FamilyIsAnalytic` and `AnalyticOnNhd ℂ`;
- **(1b)** Local-to-global gluing of `f4FamilyIsAnalytic`;
- **(1c)** Preservation of `f4FamilyIsAnalytic` under `h4AdUnit`;
- **(1d-raw)** Raw shifted family sheaf-local contact quantization around arbitrary `(μ₀, y₀')`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part 1a: General Antilinear-Involution Schwarz Reflection & `f4FamilyIsAnalytic` Closure -/

private lemma s32a1_conjVec_add {n : ℕ} (x y : Fin n → ℂ) : conjVec (x + y) = conjVec x + conjVec y := by
  funext i; simp [conjVec]

private lemma s32a1_conjVec_smul {n : ℕ} (c : ℂ) (x : Fin n → ℂ) : conjVec (c • x) = star c • conjVec x := by
  funext i; simp [conjVec]

private lemma s32a1_conjVec_norm {n : ℕ} (x : Fin n → ℂ) : ‖conjVec x‖ = ‖x‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma s32a1_conjVec_invol {n : ℕ} (x : Fin n → ℂ) : conjVec (conjVec x) = x := by
  funext i; simp [conjVec]

private lemma s32a1_conjVec_cont {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun i => continuous_star.comp (continuous_apply i)

private lemma s32a1_conjParam_add {k : ℕ} (x y : H1PassiveParameterV1 k) :
    h4ConjParamV1 (x + y) = h4ConjParamV1 x + h4ConjParamV1 y :=
  Prod.ext (s32a1_conjVec_add x.1 y.1) (star_add x.2 y.2)

private lemma s32a1_conjParam_smul {k : ℕ} (c : ℂ) (x : H1PassiveParameterV1 k) :
    h4ConjParamV1 (c • x) = star c • h4ConjParamV1 x :=
  Prod.ext (s32a1_conjVec_smul c x.1) (by simp [h4ConjParamV1])

private lemma s32a1_conjParam_norm {k : ℕ} (x : H1PassiveParameterV1 k) : ‖h4ConjParamV1 x‖ = ‖x‖ := by
  simp only [Prod.norm_def, h4ConjParamV1, s32a1_conjVec_norm, norm_star]

private lemma s32a1_conjParam_invol {k : ℕ} (x : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 x) = x :=
  Prod.ext (s32a1_conjVec_invol x.1) (star_star x.2)

private lemma s32a1_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (s32a1_conjVec_cont.comp continuous_fst).prodMk (continuous_star.comp continuous_snd)

private lemma s32a1_conjPhase_add (x y : F1PhasePt) :
    g5ConjPhasePt (x + y) = g5ConjPhasePt x + g5ConjPhasePt y :=
  Prod.ext (s32a1_conjVec_add x.1 y.1) (s32a1_conjVec_add x.2 y.2)

private lemma s32a1_conjPhase_smul (c : ℂ) (x : F1PhasePt) :
    g5ConjPhasePt (c • x) = star c • g5ConjPhasePt x :=
  Prod.ext (s32a1_conjVec_smul c x.1) (s32a1_conjVec_smul c x.2)

private lemma s32a1_conjPhase_norm (x : F1PhasePt) : ‖g5ConjPhasePt x‖ = ‖x‖ := by
  simp only [Prod.norm_def, g5ConjPhasePt, s32a1_conjVec_norm]

private lemma s32a1_conjPhase_cont : Continuous g5ConjPhasePt :=
  (s32a1_conjVec_cont.comp continuous_fst).prodMk (s32a1_conjVec_cont.comp continuous_snd)

private theorem s32a1_conj_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : E → E)
    (hAdd : ∀ x y, τ (x + y) = τ x + τ y)
    (hSmul : ∀ (c : ℂ) (x : E), τ (c • x) = star c • τ x)
    (hNorm : ∀ x, ‖τ x‖ = ‖x‖)
    {f : E → ℂ} {x₀ : E} (hf : AnalyticAt ℂ f (τ x₀)) :
    AnalyticAt ℂ (fun x => star (f (τ x))) x₀ := by
  obtain ⟨p, r, hp⟩ := hf
  let pConj : FormalMultilinearSeries ℂ E ℂ := fun n =>
    MultilinearMap.mkContinuous
      { toFun := fun v => star (p n (fun i => τ (v i)))
        map_update_add' := fun v i x y => by
          have hupd : (fun j => τ (Function.update v i (x + y) j)) =
              Function.update (fun j => τ (v j)) i (τ x + τ y) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [hAdd]
            · simp [hj]
          have hupd1 : (fun j => τ (Function.update v i x j)) =
              Function.update (fun j => τ (v j)) i (τ x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          have hupd2 : (fun j => τ (Function.update v i y j)) =
              Function.update (fun j => τ (v j)) i (τ y) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd1, hupd2, (p n).map_update_add, star_add]
        map_update_smul' := fun v i c x => by
          have hupd : (fun j => τ (Function.update v i (c • x) j)) =
              Function.update (fun j => τ (v j)) i (star c • τ x) := by
            funext j; by_cases hj : j = i
            · subst hj; simp [hSmul]
            · simp [hj]
          have hupd1 : (fun j => τ (Function.update v i x j)) =
              Function.update (fun j => τ (v j)) i (τ x) := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd1, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
      ‖p n‖
      (fun v => by
        change ‖star (p n (fun i => τ (v i)))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
        rw [norm_star]
        calc ‖p n (fun i => τ (v i))‖ ≤ ‖p n‖ * ∏ i, ‖τ (v i)‖ := (p n).le_opNorm _
          _ = ‖p n‖ * ∏ i, ‖v i‖ := by simp_rw [hNorm])
  have hnorm_le : ∀ n, ‖pConj n‖ ≤ ‖p n‖ := fun n =>
    MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hrad : p.radius ≤ pConj.radius := by
    rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
    refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => ?_
    refine le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
    intro n
    exact (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
  refine ⟨pConj, r, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
  have hy' : τ y ∈ Metric.eball (0 : E) r := by
    rw [Metric.mem_eball, edist_zero_right] at hy ⊢
    have hnn : ‖τ y‖₊ = ‖y‖₊ := NNReal.coe_inj.mp (hNorm y)
    simpa [enorm_eq_nnnorm, hnn] using hy
  have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
  have hEq : ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => τ y)) =
      fun n => pConj n (fun _ => y) := funext fun _ => rfl
  rw [hEq, ← hAdd] at hsum
  exact hsum

private lemma s32a1_schwarz_f4 {k : ℕ} (d : ℤ) (Ω_m : Set (H1PassiveParameterV1 k))
    (U : Set F1PhasePt) (A : H1PassiveParameterV1 k → F1ZSym)
    (hΩ : IsOpen Ω_m) (hA : f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω_m) U A) :
    f4FamilyIsAnalytic d Ω_m (f1ConjPhaseSet U)
      (fun p : H1PassiveParameterV1 k => f1ZConj (A (h4ConjParamV1 p))) := by
  rcases hA with ⟨⟨_, hUo, hUc, hFil, hPieces⟩, hGev⟩
  have hCU_o : IsOpen (f1ConjPhaseSet U) := hUo.preimage s32a1_conjPhase_cont
  have hCU_c : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
    change g5ConjPhasePt (q.1, c • q.2) ∈ U
    have h1 : g5ConjPhasePt (q.1, c • q.2) = ((g5ConjPhasePt q).1, star c • (g5ConjPhasePt q).2) :=
      Prod.ext rfl (s32a1_conjVec_smul c q.2)
    rw [h1]; exact hUc (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
  refine ⟨⟨hΩ, hCU_o, hCU_c, ?_, fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · intro p hp m hm q hq
    simp only [f1ZConj, star_eq_zero]
    exact hFil (h4ConjParamV1 p) (by simpa [Set.mem_preimage, s32a1_conjParam_invol] using hp) m hm
      (g5ConjPhasePt q) hq
  · intro x hx
    let τ : H1PassiveParameterV1 k × F1PhasePt → H1PassiveParameterV1 k × F1PhasePt :=
      fun z => (h4ConjParamV1 z.1, g5ConjPhasePt z.2)
    have hτ_mem : τ x ∈ (h4ConjParamV1 ⁻¹' Ω_m) ×ˢ U :=
      ⟨by simpa [τ, Set.mem_preimage, s32a1_conjParam_invol] using hx.1, hx.2⟩
    exact s32a1_conj_analyticAt τ
      (fun a b => Prod.ext (s32a1_conjParam_add a.1 b.1) (s32a1_conjPhase_add a.2 b.2))
      (fun c a => Prod.ext (s32a1_conjParam_smul c a.1) (s32a1_conjPhase_smul c a.2))
      (fun a => by
        change ‖(h4ConjParamV1 a.1, g5ConjPhasePt a.2)‖ = ‖a‖
        rw [Prod.norm_def, s32a1_conjParam_norm, s32a1_conjPhase_norm, ← Prod.norm_def])
      ((hPieces r).1 (τ x) hτ_mem)
  · intro p hp q hq c hc
    have hH := (hPieces r).2 (h4ConjParamV1 p)
      (by simpa [Set.mem_preimage, s32a1_conjParam_invol] using hp)
      (g5ConjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
    simp only [f1ZPiece, f1ZConj] at hH ⊢
    rw [s32a1_conjVec_smul c q.2]
    change star (A (h4ConjParamV1 p) (d - ↑r) (g5ConjPhasePt q).1 (star c • (g5ConjPhasePt q).2)) =
      c ^ (d - ↑r) * star (A (h4ConjParamV1 p) (d - ↑r) (g5ConjPhasePt q).1 (g5ConjPhasePt q).2)
    rw [hH, star_mul', star_zpow₀, star_star]
  · intro S K hSc hS hKc hK
    obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev (h4ConjParamV1 '' S) (g5ConjPhasePt '' K)
      (hSc.image s32a1_conjParam_cont)
      (by rintro _ ⟨p, hp, rfl⟩; simpa [Set.mem_preimage, s32a1_conjParam_invol] using hS hp)
      (hKc.image s32a1_conjPhase_cont)
      (by rintro _ ⟨q, hq, rfl⟩; exact hK hq)
    refine ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => ?_⟩⟩
    simpa [f1ToDrop, f1ZConj, g5ConjPhasePt, norm_star] using
      (hBd (h4ConjParamV1 p) ⟨p, hp, rfl⟩).2.2 r (g5ConjPhasePt q) ⟨q, hq, rfl⟩

private lemma s32a1_schwarz_paramP9_complex {k : ℕ}
    (S : Set (H1PassiveParameterV1 k × P9Pt)) (f : H1PassiveParameterV1 k × P9Pt → ℂ)
    (hf : AnalyticOnNhd ℂ f
      ((fun z : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 z.1, conjVec z.2)) ⁻¹' S)) :
    AnalyticOnNhd ℂ
      (fun z : H1PassiveParameterV1 k × P9Pt => star (f (h4ConjParamV1 z.1, conjVec z.2))) S := by
  intro x hx
  let τ : H1PassiveParameterV1 k × P9Pt → H1PassiveParameterV1 k × P9Pt :=
    fun z => (h4ConjParamV1 z.1, conjVec z.2)
  have hτ_mem : τ x ∈ τ ⁻¹' S := by
    change (h4ConjParamV1 (h4ConjParamV1 x.1), conjVec (conjVec x.2)) ∈ S
    rwa [s32a1_conjParam_invol, s32a1_conjVec_invol]
  exact s32a1_conj_analyticAt τ
    (fun a b => Prod.ext (s32a1_conjParam_add a.1 b.1) (s32a1_conjVec_add a.2 b.2))
    (fun c a => Prod.ext (s32a1_conjParam_smul c a.1) (s32a1_conjVec_smul c a.2))
    (fun a => by
      change ‖(h4ConjParamV1 a.1, conjVec a.2)‖ = ‖a‖
      rw [Prod.norm_def, s32a1_conjParam_norm, s32a1_conjVec_norm, ← Prod.norm_def])
    (hf (τ x) hτ_mem)

private lemma s32a1_schwarz_paramP9_vec {k : ℕ}
    (S : Set (H1PassiveParameterV1 k × P9Pt)) (f : H1PassiveParameterV1 k × P9Pt → P9Pt)
    (hf : AnalyticOnNhd ℂ f
      ((fun z : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 z.1, conjVec z.2)) ⁻¹' S)) :
    AnalyticOnNhd ℂ
      (fun z : H1PassiveParameterV1 k × P9Pt => conjVec (f (h4ConjParamV1 z.1, conjVec z.2))) S :=
  fun x hx => AnalyticAt.pi fun i =>
    s32a1_schwarz_paramP9_complex S (fun z => f z i)
      (fun y hy => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt _).comp (hf y hy)) x hx

/-! ### Part 1b: Local-to-Global Gluing of `f4FamilyIsAnalytic` -/

private lemma s32a1_fold_max_base {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ s.fold max b f := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih => simp only [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private lemma s32a1_fold_max_mem {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) {y : α} (hy : y ∈ s) :
    f y ≤ s.fold max b f := by
  induction s using Finset.induction with
  | empty => simp at hy
  | insert a s' ha ih =>
    simp only [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_max_left _ _
    · exact le_trans (ih hy') (le_max_right _ _)

private lemma s32a1_f4_local_glue {k : ℕ} (d : ℤ)
    (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
    (A : H1PassiveParameterV1 k → F1ZSym)
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U)
    (hLoc : ∀ p ∈ Ω, ∀ q ∈ U, ∃ (Ω₁ : Set (H1PassiveParameterV1 k)) (U₁ : Set F1PhasePt),
      IsOpen Ω₁ ∧ p ∈ Ω₁ ∧ Ω₁ ⊆ Ω ∧ IsOpen U₁ ∧ f1IsConic U₁ ∧ q ∈ U₁ ∧ U₁ ⊆ U ∧
      f4FamilyIsAnalytic d Ω₁ U₁ A) :
    f4FamilyIsAnalytic d Ω U A := by
  refine ⟨⟨hΩ, hUo, hUc, ?_, fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · intro p hp m hm q hq
    obtain ⟨_, _, _, hp₁, _, _, _, hq₁, _, hAn⟩ := hLoc p hp q hq
    exact hAn.1.2.2.2.1 p hp₁ m hm q hq₁
  · intro x hx
    obtain ⟨_, _, _, hp₁, _, _, _, hq₁, _, hAn⟩ := hLoc x.1 hx.1 x.2 hx.2
    exact (hAn.1.2.2.2.2 r).1 x ⟨hp₁, hq₁⟩
  · intro p hp q hq c hc
    obtain ⟨_, _, _, hp₁, _, _, _, hq₁, _, hAn⟩ := hLoc p hp q hq
    exact (hAn.1.2.2.2.2 r).2 p hp₁ q hq₁ c hc
  · intro S K hSc hS hKc hK
    have hBox : ∀ x ∈ S ×ˢ K, ∃ (r₁ r₂ M_x A_x : ℝ), 0 < r₁ ∧ 0 < r₂ ∧
        0 ≤ M_x ∧ 0 < A_x ∧
        f1DropHasUniformGevrey (Metric.ball x.1 r₁) (Metric.ball x.2 r₂)
          (fun p => f1ToDrop d (A p)) M_x A_x := fun x hx => by
      obtain ⟨Ω₁, U₁, hΩ₁, hp₁, _, hU₁, _, hq₁, _, hAn⟩ := hLoc x.1 (hS hx.1) x.2 (hK hx.2)
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp hΩ₁ x.1 hp₁
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp hU₁ x.2 hq₁
      obtain ⟨M_x, A_x, hM, hA_pos, hBd⟩ := hAn.2 _ _
        (isCompact_closedBall _ _) ((Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hB₁)
        (isCompact_closedBall _ _) ((Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hB₂)
      exact ⟨r₁ / 2, r₂ / 2, M_x, A_x, half_pos hr₁, half_pos hr₂, hM, hA_pos, hM, hA_pos,
        fun p hp => ⟨hM, hA_pos, fun r q hq => (hBd p (Metric.ball_subset_closedBall hp)).2.2 r q
          (Metric.ball_subset_closedBall hq)⟩⟩
    choose r₁ r₂ M_x A_x hr₁ hr₂ hMx hAx hGevx using hBox
    let W : H1PassiveParameterV1 k × F1PhasePt → Set (H1PassiveParameterV1 k × F1PhasePt) :=
      fun x => if hx : x ∈ S ×ˢ K then Metric.ball x.1 (r₁ x hx) ×ˢ Metric.ball x.2 (r₂ x hx) else ∅
    obtain ⟨t, htSub, htFin, htCov⟩ := (hSc.prod hKc).elim_finite_subcover_image (c := W)
      (fun x hx => by simp only [W, hx, ↓reduceDIte]; exact Metric.isOpen_ball.prod Metric.isOpen_ball)
      (fun x hx => Set.mem_biUnion hx (by
        simp only [W, hx, ↓reduceDIte]; exact ⟨Metric.mem_ball_self (hr₁ x hx), Metric.mem_ball_self (hr₂ x hx)⟩))
    let tf : Finset (H1PassiveParameterV1 k × F1PhasePt) := htFin.toFinset
    let M_fin : ℝ := tf.fold max 0 (fun x => if hx : x ∈ S ×ˢ K then M_x x hx else 0)
    let A_fin : ℝ := tf.fold max 1 (fun x => if hx : x ∈ S ×ˢ K then A_x x hx else 1)
    have hMfin : 0 ≤ M_fin := s32a1_fold_max_base tf 0 _
    have hAfin : 0 < A_fin := lt_of_lt_of_le zero_lt_one (s32a1_fold_max_base tf 1 _)
    refine ⟨M_fin, A_fin, hMfin, hAfin, fun p hp => ⟨hMfin, hAfin, fun r q hq => ?_⟩⟩
    obtain ⟨x, hx_t, hx_W⟩ := Set.mem_iUnion₂.mp (htCov (show (p, q) ∈ S ×ˢ K from ⟨hp, hq⟩))
    have hx_tf : x ∈ tf := htFin.mem_toFinset.mpr hx_t
    have hx_SK : x ∈ S ×ˢ K := htSub hx_t
    simp only [W, hx_SK, ↓reduceDIte] at hx_W
    have hMx_le : M_x x hx_SK ≤ M_fin := by
      have h1 := s32a1_fold_max_mem tf 0 (fun z => if hz : z ∈ S ×ˢ K then M_x z hz else 0) hx_tf
      simp only [hx_SK, ↓reduceDIte] at h1
      exact h1
    have hAx_le : A_x x hx_SK ≤ A_fin := by
      have h1 := s32a1_fold_max_mem tf 1 (fun z => if hz : z ∈ S ×ˢ K then A_x z hz else 1) hx_tf
      simp only [hx_SK, ↓reduceDIte] at h1
      exact h1
    calc ‖f1ToDrop d (A p) r q.1 q.2‖
        ≤ M_x x hx_SK * A_x x hx_SK ^ r * (r.factorial : ℝ) := ((hGevx x hx_SK).2.2 p hx_W.1).2.2 r q hx_W.2
      _ ≤ M_fin * A_fin ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMx_le (pow_le_pow_left₀ (le_of_lt (hAx x hx_SK)) hAx_le r)
              (pow_nonneg (le_of_lt (hAx x hx_SK)) r) hMfin)
            (Nat.cast_nonneg _)

/-! ### Part 1c: `h4AdUnit` Preservation of `f4FamilyIsAnalytic` -/

private lemma s32a1_f1IterP_zero (a : Fin 3 → ℕ) (q : F1PhasePt) :
    f1IterP a (fun _ => (0 : ℂ)) q = 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (z : F1PhasePt), (f1DP i)^[n] (fun _ => (0 : ℂ)) z = 0 := fun i n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro z; rw [Function.iterate_succ_apply']
      have h0 : (f1DP i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
      rw [h0]; simp [f1DP]
  simp only [f1IterP]
  rw [show (f1DP 0)^[a 0] (fun _ => (0 : ℂ)) = fun _ => 0 from funext (hstep 0 _),
      show (f1DP 1)^[a 1] (fun _ => (0 : ℂ)) = fun _ => 0 from funext (hstep 1 _)]
  exact hstep 2 (a 2) q

private lemma s32a1_f1IterY_zero (a : Fin 3 → ℕ) (q : F1PhasePt) :
    f1IterY a (fun _ => (0 : ℂ)) q = 0 := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (z : F1PhasePt), (f1DY i)^[n] (fun _ => (0 : ℂ)) z = 0 := fun i n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro z; rw [Function.iterate_succ_apply']
      have h0 : (f1DY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
      rw [h0]; simp [f1DY]
  simp only [f1IterY]
  rw [show (f1DY 0)^[a 0] (fun _ => (0 : ℂ)) = fun _ => 0 from funext (hstep 0 _),
      show (f1DY 1)^[a 1] (fun _ => (0 : ℂ)) = fun _ => 0 from funext (hstep 1 _)]
  exact hstep 2 (a 2) q

private lemma s32a1_f1MultiSum_zero (n : ℕ) (f : (Fin 3 → ℕ) → ℂ) (hf : ∀ α, f α = 0) :
    f1MultiSum n f = 0 := by
  unfold f1MultiSum; simp [hf]

private lemma s32a1_f1ZProd_zero_left (m n : ℤ) (Q : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZProd m n f1ZZero Q d y p = 0 := by
  unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1ZZero
  split_ifs with h
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      s32a1_f1MultiSum_zero _ _ fun α => ?_
    change ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun _ => 0) (y, p) * _ = 0
    rw [s32a1_f1IterP_zero]; simp
  · rfl

private lemma s32a1_f1ZProd_zero_right (m n : ℤ) (P : F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1ZProd m n P f1ZZero d y p = 0 := by
  unfold f1ZProd f1OfDrop f1DropProd f1ToDrop f1ZZero
  split_ifs with h
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      s32a1_f1MultiSum_zero _ _ fun α => ?_
    change _ * f1IterY α (fun _ => 0) (y, p) = 0
    rw [s32a1_f1IterY_zero]; simp
  · rfl

private lemma s32a1_f1ZAdjoint_zero (m : ℤ) (d : ℤ) (y p : F1Coord) :
    f1ZAdjoint m f1ZZero d y p = 0 := by
  unfold f1ZAdjoint f1OfDrop f1DropAdjoint f1ToDrop f1ZZero
  split_ifs with h
  · refine Finset.sum_eq_zero fun r _ => s32a1_f1MultiSum_zero _ _ fun α => ?_
    have h0 : f1IterY α (f1NegMom (f1Piece (fun _ _ _ => (0 : ℂ)) r)) = fun _ => 0 :=
      funext (s32a1_f1IterY_zero α)
    rw [h0, s32a1_f1IterP_zero]; simp
  · rfl

private lemma s32a1_f4_lift_const_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m ((Set.univ : Set ℂ) ×ˢ Ω) U (fun x : ℂ × E => P x.2) := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨isOpen_univ.prod hΩ, hUo, hUc, fun x hx => hFil x.2 hx.2,
    fun r => ⟨fun x hx => ((hPieces r).1 (x.1.2, x.2) ⟨hx.1.2, hx.2⟩).comp
      (f := fun z : (ℂ × E) × F1PhasePt => (z.1.2, z.2))
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd),
      fun x hx => (hPieces r).2 x.2 hx.2⟩⟩, ?_⟩
  intro S K hSc hS hKc hK
  obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ :=
    hGev (Prod.snd '' S) K (hSc.image continuous_snd)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hS hx).2) hKc hK
  exact ⟨M, A_bd, hM, hA_pos, fun x hx => ⟨hM, hA_pos, fun r q hq => (hBd x.2 ⟨x, hx, rfl⟩).2.2 r q hq⟩⟩

private lemma s32a1_f4_eval_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : ℂ × E → F1ZSym}
    (hΩ : IsOpen Ω) (hP : f4FamilyIsAnalytic m ((Set.univ : Set ℂ) ×ˢ Ω) U P) :
    f4FamilyIsAnalytic m Ω U (fun μ : E => P (0, μ)) := by
  rcases hP with ⟨⟨_, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun μ hμ => hFil (0, μ) ⟨trivial, hμ⟩,
    fun r => ⟨fun x hx => ((hPieces r).1 (((0 : ℂ), x.1), x.2) ⟨⟨trivial, hx.1⟩, hx.2⟩).comp
      (f := fun z : E × F1PhasePt => (((0 : ℂ), z.1), z.2))
      (((analyticAt_const (v := (0 : ℂ))).prod analyticAt_fst).prod analyticAt_snd),
      fun μ hμ => (hPieces r).2 (0, μ) ⟨trivial, hμ⟩⟩⟩, ?_⟩
  intro S K hSc hS hKc hK
  obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ :=
    hGev ((fun μ : E => ((0 : ℂ), μ)) '' S) K
      (hSc.image (continuous_const.prodMk continuous_id))
      (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨trivial, hS hμ⟩) hKc hK
  exact ⟨M, A_bd, hM, hA_pos, fun μ hμ => ⟨hM, hA_pos, fun r q hq => (hBd (0, μ) ⟨μ, hμ, rfl⟩).2.2 r q hq⟩⟩

private lemma s32a1_h4AdUnit_f4 (hH3 : T_h_3_variable_edge_h2_derivative_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1)
    {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
    (P : H1PassiveParameterV1 k → F1ZSym)
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    (hP : f4FamilyIsAnalytic 0 Ω U P)
    (hPadj : f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (P p)))
    (hPu : ∀ p ∈ Ω, g5IsNormalizedUnitary U (P p))
    (m : ℤ) (Q : H1PassiveParameterV1 k → F1ZSym)
    (hQ : f4FamilyIsAnalytic m Ω U Q) :
    f4FamilyIsAnalytic m Ω U (fun p => h4AdUnit U (P p) (Q p)) := by
  have hIdLocal : f1IsLocalOpMap U U id id :=
    ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
     fun _ _ hA => ⟨hA, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have hZeroAn : f4FamilyIsAnalytic 1 ((Set.univ : Set ℂ) ×ˢ Ω) U
      (fun _ : ℂ × H1PassiveParameterV1 k => f1ZZero) :=
    ⟨⟨isOpen_univ.prod hΩ, hUo, hUc, fun _ _ _ _ _ _ => rfl,
      fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ _ _ => by simp [f1ZPiece, f1ZZero]⟩⟩,
     fun _ _ _ _ _ _ => ⟨0, 1, le_refl 0, zero_lt_one, fun _ _ => ⟨le_refl 0, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩⟩
  have hStep := hH3.2.1 (H1PassiveParameterV1 k) Set.univ Ω U U
    (fun _ _ => id) (fun _ p => h4AdUnit U (P p)) (fun _ _ => id)
    (fun _ _ => f1ZZero) (fun _ p => P p)
    isOpen_univ hΩ hUo hUc hUs hUo hUc hUs
    (fun _ _ _ _ => hIdLocal) (fun _ _ h => h) hZeroAn
    (fun _ _ _ _ d q _ => by
      rw [s32a1_f1ZAdjoint_zero]; simp [f1ZSmul, f1ZZero])
    (fun _ _ m' Q' hQ' s _ q hq d => by
      dsimp only [id]
      have hComm0 : f1ZComm 1 m' f1ZZero (Q' s) d q.1 q.2 = 0 := by
        simp [f1ZComm, f1ZSub, s32a1_f1ZProd_zero_left, s32a1_f1ZProd_zero_right]
      rw [hComm0, zero_add]
      by_cases hd : m' < d
      · have hconst : (fun u => Q' u d q.1 q.2) = fun _ => 0 :=
          funext fun u => hQ'.1.2.2.2.1 u trivial d hd q hq
        rw [hconst]; exact (differentiableAt_const _).hasDerivAt
      · push Not at hd
        let r : ℕ := (m' - d).toNat
        have hr : m' - (r : ℤ) = d := by omega
        have h2 := (hQ'.1.2.2.2.2 r).1 (s, q) ⟨trivial, hq⟩
        rw [hr] at h2
        have hG : AnalyticAt ℂ (fun u : ℂ => (u, q)) s := analyticAt_id.prod analyticAt_const
        exact (h2.comp (f := fun u : ℂ => (u, q)) hG).differentiableAt.hasDerivAt)
    (s32a1_f4_lift_const_fst hP) (s32a1_f4_lift_const_fst hPadj)
    (fun _ _ p hp => by
      have hu := hPu p hp
      refine ⟨hu.2.1, hu.2.2.1, hu.2.2.2, fun m' A' hA' => ?_⟩
      exact ((hA1.2.2.1 U (P p) hUo hUc hUs hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).2 U m' A' hUo hUc Set.Subset.rfl hA').1)
  exact s32a1_f4_eval_zero hΩ (hStep.2.2.1 m (fun x => Q x.2) (s32a1_f4_lift_const_fst hQ))

/-! ### Part 1d-raw: Raw Shifted Family Sheaf-Local Contact Quantization -/

private lemma s32a1_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma s32a1_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  exact Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma s32a1_p9ToH2_cle :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt, (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt,
      left_inv := s32a1_h2ToP9_p9ToH2, right_inv := s32a1_p9ToH2_h2ToP9,
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) },
   fun _ => rfl, fun _ => rfl⟩

private lemma s32a1_p9ToH2_analyticAt (y : P9Pt) : AnalyticAt ℂ p9ToH2Pt y := by
  obtain ⟨L, hL, _⟩ := s32a1_p9ToH2_cle
  simpa only [show (L : P9Pt → H2ContactPt) = p9ToH2Pt from funext hL] using L.analyticAt y

private lemma s32a1_h2ToP9_analyticAt (x : H2ContactPt) : AnalyticAt ℂ h2ToP9Pt x := by
  obtain ⟨L, _, hLsymm⟩ := s32a1_p9ToH2_cle
  simpa only [show (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt from funext hLsymm] using L.symm.analyticAt x

private lemma s32a1_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private lemma s32a1_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := s32a1_p9ToH2_cle
  rw [dist_eq_norm, ← s32a1_norm_p9ToH2, ← hL, map_sub, hL, hL]

private lemma s32a1_h2Alpha_eq_p81 (x v : H2ContactPt) :
    h2Alpha x v = p81ContactForm (h2ToP9Pt x) (h2ToP9Pt v) := by
  simp [h2Alpha, p81ContactForm, h2ToP9Pt]

private lemma s32a1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s32a1_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s32a1_h2ConicTube_open (a0 : H2ContactPt) (r : ℝ) : IsOpen (h2ConicTube a0 r) := by
  obtain ⟨L, hL, _⟩ := s32a1_p9ToH2_cle
  have hPC : ContinuousOn f1PhaseToContact f1ConicSector := fun q hq =>
    continuousWithinAt_pi.mpr fun i => by
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_fst).continuousWithinAt
      · exact ((continuous_apply 1).comp continuous_fst).continuousWithinAt
      · exact ((continuous_apply 1).comp continuous_snd).continuousWithinAt.div
          ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
      · exact ((continuous_apply 2).comp continuous_snd).continuousWithinAt.div
          ((continuous_apply 0).comp continuous_snd).continuousWithinAt hq
      · exact ((continuous_apply 2).comp continuous_fst).continuousWithinAt
  have hCont : ContinuousOn (fun q : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact q) - a0‖) f1ConicSector := by
    have hLcont : Continuous p9ToH2Pt := by simpa only [show (L : P9Pt → H2ContactPt) = p9ToH2Pt from funext hL] using L.continuous
    exact ((hLcont.continuousOn.comp hPC (fun _ _ => Set.mem_univ _)).sub continuousOn_const).norm
  have hSec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  exact isOpen_iff_mem_nhds.mpr fun q ⟨hqS, hqR⟩ => by
    filter_upwards [hSec.mem_nhds hqS,
      ((hCont q hqS).continuousAt (hSec.mem_nhds hqS)).eventually (isOpen_Iio.mem_nhds hqR)]
      with z hzS hzR using ⟨hzS, hzR⟩

private lemma s32a1_h2ConicTube_conic (a0 : H2ContactPt) (r : ℝ) : f1IsConic (h2ConicTube a0 r) := by
  intro q ⟨hq0, hqR⟩ c hc
  have hpc : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  exact ⟨mul_ne_zero hc hq0, by simpa [hpc] using hqR⟩

private lemma s32a1_h2ContactTransPhase_homog (a : H2ContactPt) (q : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase a (q.1, c • q.2) = ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) :=
  Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [h2ContactTransPhase, Pi.smul_apply, smul_eq_mul] <;> ring)

private lemma s32a1_h2ContactTransPhase_symplect (a : H2ContactPt) {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    h2ContactTransPhase a q =
      f1ContactSymplect (fun y => h2ToP9Pt (h2ContactTrans a (p9ToH2Pt y))) (fun _ => 1) q :=
  Prod.ext (funext fun i => by
      fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase, f1ContactSymplect,
        f1ContactToPhase, h2ToP9Pt, h2ContactTrans, p9ToH2Pt, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;>
        simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt, h2ContactTrans,
          p9ToH2Pt, f1PhaseToContact] <;>
      · rw [mul_add, mul_div_cancel₀ _ hq]; ring)

private lemma s32a1_h2ContactTransPhase_cont (a : H2ContactPt) : Continuous (h2ContactTransPhase a) := by
  unfold h2ContactTransPhase h2ContactTransBase
  exact Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private lemma s32a1_h2ContactTransPhase_an (a : H2ContactPt) :
    AnalyticOnNhd ℂ (h2ContactTransPhase a) Set.univ := fun q _ => by
  unfold h2ContactTransPhase h2ContactTransBase
  have hpi : ∀ (j : Fin 3), AnalyticAt ℂ (fun x : F1PhasePt => x.1 j) q := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hqi : ∀ (j : Fin 3), AnalyticAt ℂ (fun x : F1PhasePt => x.2 j) q := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  refine AnalyticAt.prod (AnalyticAt.pi fun i => ?_) (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact ((hpi 0).add analyticAt_const).sub ((analyticAt_const.mul (hpi 1)).add (analyticAt_const.mul (hpi 2)))
    · exact (hpi 1).add analyticAt_const
    · exact (hpi 2).add analyticAt_const
  · fin_cases i
    · exact hqi 0
    · exact (hqi 1).add (analyticAt_const.mul (hqi 0))
    · exact (hqi 2).add (analyticAt_const.mul (hqi 0))

private lemma s32a1_h2ContactTransOpLift_f4 {k : ℕ} (a : H2ContactPt)
    {m : ℤ} {Ω : Set (H1PassiveParameterV1 k)} {V_src V_tgt : Set F1PhasePt}
    {P : H1PassiveParameterV1 k → F1ZSym}
    (hVto : IsOpen V_tgt) (hVtc : f1IsConic V_tgt)
    (hMap : Set.MapsTo (h2ContactTransPhase a) V_tgt V_src)
    (hP : f4FamilyIsAnalytic m Ω V_src P) :
    f4FamilyIsAnalytic m Ω V_tgt (fun μ => h2ContactTransOpLift a (P μ)) := by
  rcases hP with ⟨⟨hΩ, _, _, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hVto, hVtc, fun μ hμ d hd q hq => hFil μ hμ d hd _ (hMap hq),
    fun r => ⟨fun x hx => ((hPieces r).1 (x.1, h2ContactTransPhase a x.2) ⟨hx.1, hMap hx.2⟩).comp
        (f := fun z : H1PassiveParameterV1 k × F1PhasePt => (z.1, h2ContactTransPhase a z.2))
        (analyticAt_fst.prod ((s32a1_h2ContactTransPhase_an a x.2 trivial).comp analyticAt_snd)),
      fun μ hμ q hq c hc => by
        have hH := (hPieces r).2 μ hμ (h2ContactTransPhase a q) (hMap hq) c hc
        change P μ (m - ↑r) (h2ContactTransPhase a (q.1, c • q.2)).1 (h2ContactTransPhase a (q.1, c • q.2)).2 = _
        rw [s32a1_h2ContactTransPhase_homog]; exact hH⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S (h2ContactTransPhase a '' K) hSc hS
        (hKc.image (s32a1_h2ContactTransPhase_cont a)) (by rintro _ ⟨q, hq, rfl⟩; exact hMap (hK hq))
      exact ⟨M, A_bd, hM, hA_pos, fun μ hμ => ⟨hM, hA_pos, fun r q hq =>
        (hBd μ hμ).2.2 r (h2ContactTransPhase a q) ⟨q, hq, rfl⟩⟩⟩⟩

private lemma s32a1_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 Φ12 : F1PhasePt → F1PhasePt}
    (hMap2 : Set.MapsTo Φ2 V3 V2) (hComp : ∀ q ∈ V3, Φ1 (Φ2 q) = Φ12 q)
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q))) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ12 q)) :=
  ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
   fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
   fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
   fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
   fun m P hP =>
     let a1 := h1.2.2.2.2.1 m P hP
     let a2 := h2.2.2.2.2.1 m _ a1.1
     ⟨a2.1, fun q hq => by dsimp only; rw [a2.2 q hq]; dsimp only; rw [a1.2 _ (hMap2 hq)]; dsimp only; rw [hComp q hq]⟩,
   fun m n P Q hP hQ d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
       (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma s32a1_h2ContactTrans_sheafLocal (hH2 : T_h_2_contact_factor_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (a : H2ContactPt) (U V : Set F1PhasePt) (hUs : U ⊆ f1ConicSector)
    (_hMap : Set.MapsTo (h2ContactTransPhase a) V U) :
    f1IsSheafLocalOpMap U V (h2ContactTransOpLift a) (h2ContactTransPhase a) := by
  intro V_src V_tgt hVso hVsc hVs hVto hVtc _ hMv
  have hLoc := ((hH2.1 a).2.2.2.2.2 V_src hVso hVsc (hVs.trans hUs)).2.2.2.1
  have hSub : V_tgt ⊆ h2ContactTransPhase a ⁻¹' V_src := fun _ h => hMv h
  have hMono : ∀ m P, f1ZIsAnalytic m (h2ContactTransPhase a ⁻¹' V_src) P → f1ZIsAnalytic m V_tgt P :=
    fun m P hP => hB2a.2.2.2.2.2.2.2.2.2.2.1 m _ _ P hVto hVtc hSub hP
  have hEqM : ∀ {P Q}, f1ZEqOn (h2ContactTransPhase a ⁻¹' V_src) P Q → f1ZEqOn V_tgt P Q :=
    fun h d q hq => h d q (hSub hq)
  exact ⟨fun P Q hPQ => hEqM (hLoc.1 P Q hPQ), hEqM hLoc.2.1,
    fun P Q => hEqM (hLoc.2.2.1 P Q), fun c P => hEqM (hLoc.2.2.2.1 c P),
    fun m P hP => ⟨hMono m _ (hLoc.2.2.2.2.1 m P hP).1, fun q hq => (hLoc.2.2.2.2.1 m P hP).2 q (hSub hq)⟩,
    fun m n P Q hP hQ => hEqM (hLoc.2.2.2.2.2.1 m n P Q hP hQ),
    fun m P hP => hEqM (hLoc.2.2.2.2.2.2 m P hP)⟩

private lemma s32a1_f1ContactSymplect_comp (Φ₁ Φ₂ : P9Pt → P9Pt) (c₁ c₂ : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q.2 0 ≠ 0) (hc₂ : c₂ (f1PhaseToContact q) ≠ 0) :
    f1ContactSymplect Φ₁ c₁ (f1ContactSymplect Φ₂ c₂ q) =
      f1ContactSymplect (fun y => Φ₁ (Φ₂ y)) (fun y => c₁ (Φ₂ y) * c₂ y) q := by
  have hne : (c₂ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc₂) hq
  unfold f1ContactSymplect; rw [s32a1_phaseToContact_contactToPhase _ hne]
  simp only [f1ContactToPhase, Matrix.cons_val_zero, mul_inv, mul_assoc]

private lemma s32a1_h2ContactTrans_cont (a : H2ContactPt) : Continuous (h2ContactTrans a) := by
  unfold h2ContactTrans
  exact Continuous.prodMk (by fun_prop)
    (Continuous.prodMk (continuous_pi fun i => by fun_prop) (continuous_pi fun i => by fun_prop))

private lemma s32a1_shifted_quant_setup (hH2 : T_h_2_contact_factor_v1)
    {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
    (y₀' : P9Pt) (r₀ : ℝ)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (hΩ : IsOpen Ω_μ) (hμ₀ : μ₀ ∈ Ω_μ) (hr₀ : 0 < r₀)
    (hΦ : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hΦInv : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀))
    (hc : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hc₀ : c μ₀ y₀' ≠ 0)
    (hContact : ∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
      p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v)
    (hInvL : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) :
    let a₀ : H2ContactPt := p9ToH2Pt y₀'
    let a₀Inv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Phi_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
      fun μ x => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ x)))
    let PhiInv_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
      fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv μ (h2ToP9Pt z)))
    let c_s : H1PassiveParameterV1 k → H2ContactPt → ℂ := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
    ∃ (Ω_pre : Set (H1PassiveParameterV1 k)) (r_s : ℝ),
      IsOpen Ω_pre ∧ μ₀ ∈ Ω_pre ∧ Ω_pre ⊆ Ω_μ ∧ 0 < r_s ∧ r_s ≤ r₀ ∧
      (∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s,
        let y := h2ToP9Pt (h2ContactTrans a₀ x)
        y ∈ Metric.ball y₀' r₀ ∧ ΦInv μ (Φ μ y) = y ∧ c μ y ≠ 0) ∧
      (∀ μ ∈ Ω_pre, ∀ z ∈ Metric.ball (Φ μ₀ y₀') r_s,
        Φ μ (ΦInv μ z) = z ∧ c μ (ΦInv μ z) ≠ 0) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => Phi_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (0 : H2ContactPt) r_s) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => PhiInv_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (Phi_s μ₀ 0) r_s) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => c_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (0 : H2ContactPt) r_s) ∧
      (∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s, ∀ v : H2ContactPt,
        h2Alpha (Phi_s μ x) (fderiv ℂ (Phi_s μ) x v) = c_s μ x * h2Alpha x v) ∧
      (∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, (0 : H2ContactPt)),
        PhiInv_s p.1 (Phi_s p.1 p.2) = p.2) ∧
      (∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, Phi_s μ₀ 0),
        Phi_s p.1 (PhiInv_s p.1 p.2) = p.2) := by
  obtain ⟨L, hL, hLsymm⟩ := s32a1_p9ToH2_cle
  let a₀ : H2ContactPt := p9ToH2Pt y₀'
  let a₀Inv : H2ContactPt :=
    (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
  have hT := hH2.1 a₀
  have hTa0 : h2ContactTrans a₀ 0 = a₀ := hT.1
  have hT_invL : ∀ x, h2ContactTrans a₀Inv (h2ContactTrans a₀ x) = x := fun x => (hT.2.1 x).1
  have hT_invR : ∀ x, h2ContactTrans a₀ (h2ContactTrans a₀Inv x) = x := fun x => (hT.2.1 x).2
  have hTa_cont : Continuous (h2ContactTrans a₀) := s32a1_h2ContactTrans_cont a₀
  have hc_ev : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), c p.1 p.2 ≠ 0 :=
    (hc (μ₀, y₀') ⟨hμ₀, Metric.mem_ball_self hr₀⟩).continuousAt.eventually (isOpen_ne.mem_nhds hc₀)
  have hLsymm_cont : Continuous h2ToP9Pt := by
    simpa only [show (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt from funext hLsymm] using L.symm.continuous
  have hEvL : ∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, (0 : H2ContactPt)),
      let y := h2ToP9Pt (h2ContactTrans a₀ p.2)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv p.1 (Φ p.1 y) = y ∧ c p.1 y ≠ 0 := by
    have hAt : (μ₀, h2ToP9Pt (h2ContactTrans a₀ 0)) = (μ₀, y₀') := by simp [hTa0, a₀, s32a1_h2ToP9_p9ToH2]
    have hC2 : ContinuousAt (fun p : H1PassiveParameterV1 k × H2ContactPt =>
        h2ToP9Pt (h2ContactTrans a₀ p.2)) (μ₀, 0) :=
      (hLsymm_cont.comp hTa_cont).continuousAt.comp continuousAt_snd
    have hC : ContinuousAt (fun p : H1PassiveParameterV1 k × H2ContactPt =>
        (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2))) (μ₀, 0) :=
      continuousAt_fst.prodMk hC2
    have hBall0 : Metric.ball y₀' r₀ ∈ 𝓝 (h2ToP9Pt (h2ContactTrans a₀ 0)) :=
      Metric.isOpen_ball.mem_nhds (by simpa [hTa0, a₀, s32a1_h2ToP9_p9ToH2] using Metric.mem_ball_self (x := y₀') hr₀)
    filter_upwards [hC2.eventually hBall0, hC.eventually (hAt ▸ hInvL), hC.eventually (hAt ▸ hc_ev)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'),
      Φ p.1 (ΦInv p.1 p.2) = p.2 ∧ c p.1 (ΦInv p.1 p.2) ≠ 0 := by
    have hAt : ΦInv μ₀ (Φ μ₀ y₀') = y₀' := hInvL.self_of_nhds
    have hC : ContinuousAt (fun p : H1PassiveParameterV1 k × P9Pt => (p.1, ΦInv p.1 p.2)) (μ₀, Φ μ₀ y₀') :=
      continuousAt_fst.prodMk (hΦInv (μ₀, Φ μ₀ y₀') ⟨hμ₀, Metric.mem_ball_self hr₀⟩).continuousAt
    filter_upwards [hInvR, hC.eventually (by simpa [hAt] using hc_ev)] with p h1 h2 using ⟨h1, h2⟩
  have hEvL' : ∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 μ₀ ×ˢ 𝓝 (0 : H2ContactPt),
      let y := h2ToP9Pt (h2ContactTrans a₀ p.2)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv p.1 (Φ p.1 y) = y ∧ c p.1 y ≠ 0 := by rwa [← nhds_prod_eq]
  have hEvR' : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 μ₀ ×ˢ 𝓝 (Φ μ₀ y₀'),
      Φ p.1 (ΦInv p.1 p.2) = p.2 ∧ c p.1 (ΦInv p.1 p.2) ≠ 0 := by rwa [← nhds_prod_eq]
  obtain ⟨P1, hP1, Q1, hQ1, hPQ1⟩ := Filter.eventually_prod_iff.mp hEvL'
  obtain ⟨P2, hP2, Q2, hQ2, hPQ2⟩ := Filter.eventually_prod_iff.mp hEvR'
  obtain ⟨r1, hr1, hB1⟩ := Metric.mem_nhds_iff.mp hQ1
  obtain ⟨r2, hr2, hB2⟩ := Metric.mem_nhds_iff.mp hQ2
  let Ω_pre : Set (H1PassiveParameterV1 k) := Ω_μ ∩ interior {μ | P1 μ} ∩ interior {μ | P2 μ}
  have hΩ_pre_o : IsOpen Ω_pre := (hΩ.inter isOpen_interior).inter isOpen_interior
  have hμ₀_pre : μ₀ ∈ Ω_pre := ⟨⟨hμ₀, mem_interior_iff_mem_nhds.mpr hP1⟩, mem_interior_iff_mem_nhds.mpr hP2⟩
  have hΩ_pre_sub : Ω_pre ⊆ Ω_μ := fun _ h => h.1.1
  let r_s : ℝ := min r₀ (min r1 r2)
  have hr_s : 0 < r_s := lt_min hr₀ (lt_min hr1 hr2)
  have hr_s_le : r_s ≤ r₀ := min_le_left _ _
  have hPreL : ∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s,
      let y := h2ToP9Pt (h2ContactTrans a₀ x)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv μ (Φ μ y) = y ∧ c μ y ≠ 0 := fun μ hμ x hx =>
    hPQ1 (interior_subset hμ.1.2) (hB1 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx))
  have hPreR : ∀ μ ∈ Ω_pre, ∀ z ∈ Metric.ball (Φ μ₀ y₀') r_s,
      Φ μ (ΦInv μ z) = z ∧ c μ (ΦInv μ z) ≠ 0 := fun μ hμ z hz =>
    hPQ2 (interior_subset hμ.2) (hB2 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz))
  have hAn_Ta : ∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a₀) x := hT.2.2.1
  have hAn_TaInv : ∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a₀Inv) x := (hH2.1 a₀Inv).2.2.1
  refine ⟨Ω_pre, r_s, hΩ_pre_o, hμ₀_pre, hΩ_pre_sub, hr_s, hr_s_le, hPreL, hPreR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hT2 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) p :=
      (hAn_Ta p.2).comp (f := Prod.snd) analyticAt_snd
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt (h2ContactTrans a₀ z.2)) p :=
      (s32a1_h2ToP9_analyticAt (h2ContactTrans a₀ p.2)).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) hT2
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) p := analyticAt_fst.prod hP9
    have hMid : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        Φ z.1 (h2ToP9Pt (h2ContactTrans a₀ z.2))) p :=
      (hΦ (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2)) ⟨hΩ_pre_sub hp.1, (hPreL p.1 hp.1 p.2 hp.2).1⟩).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) hG
    exact (s32a1_p9ToH2_analyticAt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ p.2)))).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => Φ z.1 (h2ToP9Pt (h2ContactTrans a₀ z.2))) hMid
  · intro p hp
    have hmem : h2ToP9Pt p.2 ∈ Metric.ball (Φ μ₀ y₀') r₀ := by
      rw [Metric.mem_ball, s32a1_dist_eq_h2Norm, s32a1_p9ToH2_h2ToP9]
      have h2 : ‖p.2 - p9ToH2Pt (Φ μ₀ y₀')‖ < r_s := by
        simpa [hTa0, a₀, s32a1_h2ToP9_p9ToH2, Metric.mem_ball, dist_eq_norm] using hp.2
      exact lt_of_lt_of_le h2 hr_s_le
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt z.2) p :=
      (s32a1_h2ToP9_analyticAt p.2).comp (f := Prod.snd) analyticAt_snd
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt z.2)) p :=
      analyticAt_fst.prod hP9
    have hΦI : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => ΦInv z.1 (h2ToP9Pt z.2)) p :=
      (hΦInv (p.1, h2ToP9Pt p.2) ⟨hΩ_pre_sub hp.1, hmem⟩).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt z.2)) hG
    have hH2m : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        p9ToH2Pt (ΦInv z.1 (h2ToP9Pt z.2))) p :=
      (s32a1_p9ToH2_analyticAt (ΦInv p.1 (h2ToP9Pt p.2))).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => ΦInv z.1 (h2ToP9Pt z.2)) hΦI
    exact (hAn_TaInv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt p.2)))).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => p9ToH2Pt (ΦInv z.1 (h2ToP9Pt z.2))) hH2m
  · intro p hp
    have hT2 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) p :=
      (hAn_Ta p.2).comp (f := Prod.snd) analyticAt_snd
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt (h2ContactTrans a₀ z.2)) p :=
      (s32a1_h2ToP9_analyticAt (h2ContactTrans a₀ p.2)).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) hT2
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) p := analyticAt_fst.prod hP9
    exact (hc (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2)) ⟨hΩ_pre_sub hp.1, (hPreL p.1 hp.1 p.2 hp.2).1⟩).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) hG
  · intro μ hμ x hx v
    have hM := (hPreL μ hμ x hx).1
    have hdΦ : DifferentiableAt ℂ (Φ μ) (h2ToP9Pt (h2ContactTrans a₀ x)) :=
      ((hΦ (μ, h2ToP9Pt (h2ContactTrans a₀ x)) ⟨hΩ_pre_sub hμ, hM⟩).comp
        (f := fun z : P9Pt => (μ, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hdT : DifferentiableAt ℂ (h2ContactTrans a₀) x := (hAn_Ta x).differentiableAt
    have hcomp : (fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) =
        (L : P9Pt → H2ContactPt) ∘ (Φ μ) ∘ (L.symm : H2ContactPt → P9Pt) ∘
        (h2ContactTrans a₀) := by funext z; simp [hL, hLsymm]
    change h2Alpha ((fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) x)
      (fderiv ℂ (fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) x v) = _
    rw [hcomp]
    have hdΦ' : DifferentiableAt ℂ (Φ μ) (((L.symm : H2ContactPt → P9Pt) ∘ h2ContactTrans a₀) x) := by
      simpa [Function.comp_apply, hLsymm] using hdΦ
    have hda := L.symm.differentiableAt.comp x hdT
    have hdb := hdΦ'.comp x hda
    rw [fderiv_comp x L.differentiableAt hdb, fderiv_comp x hdΦ' hda,
      fderiv_comp x L.symm.differentiableAt hdT, L.fderiv, L.symm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL, hLsymm,
      s32a1_h2Alpha_eq_p81, Function.comp_apply, s32a1_h2ToP9_p9ToH2]
    rw [hContact μ (hΩ_pre_sub hμ) _ hM _, ← s32a1_h2Alpha_eq_p81, hT.2.2.2.1 x v, s32a1_h2Alpha_eq_p81]
  · filter_upwards [(hΩ_pre_o.prod Metric.isOpen_ball).mem_nhds ⟨hμ₀_pre, Metric.mem_ball_self hr_s⟩] with p hp
    change h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt (p9ToH2Pt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ p.2))))))) = p.2
    rw [s32a1_h2ToP9_p9ToH2, (hPreL p.1 hp.1 p.2 hp.2).2.1, s32a1_p9ToH2_h2ToP9, hT_invL]
  · filter_upwards [(hΩ_pre_o.prod Metric.isOpen_ball).mem_nhds ⟨hμ₀_pre, Metric.mem_ball_self hr_s⟩] with p hp
    have hmem : h2ToP9Pt p.2 ∈ Metric.ball (Φ μ₀ y₀') r_s := by
      rw [Metric.mem_ball, s32a1_dist_eq_h2Norm, s32a1_p9ToH2_h2ToP9]
      simpa [hTa0, a₀, s32a1_h2ToP9_p9ToH2, Metric.mem_ball, dist_eq_norm] using hp.2
    change p9ToH2Pt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ (h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt p.2))))))) = p.2
    rw [hT_invR, s32a1_h2ToP9_p9ToH2, (hPreR p.1 hp.1 _ hmem).1, s32a1_p9ToH2_h2ToP9]

private lemma s32a1_shifted_quant_raw (hA2 : T_h_4a_sheaf_contact_quant_v1)
    (hH2 : T_h_2_contact_factor_v1) (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
    (y₀' : P9Pt) (r₀ : ℝ)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (hΩ : IsOpen Ω_μ) (hμ₀ : μ₀ ∈ Ω_μ) (hr₀ : 0 < r₀)
    (hΦ : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hΦInv : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀))
    (hc : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hc₀ : c μ₀ y₀' ≠ 0)
    (hContact : ∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
      p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v)
    (hInvL : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r_in r_src_in : ℝ)
      (U_src U_tgt U_rev U_inv : Set F1PhasePt) (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ => f1ContactSymplect (Φ μ) (c μ)
      let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      0 < r_in ∧ r_in ≤ r₀ ∧ 0 < r_src_in ∧ r_src_in ≤ r₀ ∧
      IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r₀ ∧
      IsOpen U_tgt ∧ f1IsConic U_tgt ∧ U_tgt ⊆ h2ConicTube (p9ToH2Pt y₀') r₀ ∧
      IsOpen U_rev ∧ f1IsConic U_rev ∧ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r_src_in ⊆ U_rev ∧ U_rev ⊆ U_src ∧
      IsOpen U_inv ∧ f1IsConic U_inv ∧ h2ConicTube (p9ToH2Pt y₀') r_in ⊆ U_inv ∧ U_inv ⊆ U_tgt ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
      (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
      (∀ μ ∈ Ω', ∀ q ∈ U_tgt, ΦInv_sym μ (Φ_sym μ q) = q) ∧
      (∀ μ ∈ Ω', ∀ z ∈ U_src, Φ_sym μ (ΦInv_sym μ z) = z) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (kQ μ) (Φ_sym μ)) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
      (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
        Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (kQ μ P)) P) ∧
      (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
        Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ μ (kInv μ P)) P) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω' V_src P →
        f4FamilyIsAnalytic m Ω' V_tgt (fun μ => kQ μ (P μ))) ∧
      (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω' V_tgt P →
        f4FamilyIsAnalytic m Ω' V_rev (fun μ => kInv μ (P μ))) := by
  let a₀ : H2ContactPt := p9ToH2Pt y₀'
  let a₀Inv : H2ContactPt :=
    (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
  let Phi_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
    fun μ x => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ x)))
  let PhiInv_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
    fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv μ (h2ToP9Pt z)))
  let c_s : H1PassiveParameterV1 k → H2ContactPt → ℂ := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
  have hT := hH2.1 a₀
  have hTa0 : h2ContactTrans a₀ 0 = a₀ := hT.1
  have hT_invL : ∀ x, h2ContactTrans a₀Inv (h2ContactTrans a₀ x) = x := fun x => (hT.2.1 x).1
  have hT_invR : ∀ x, h2ContactTrans a₀ (h2ContactTrans a₀Inv x) = x := fun x => (hT.2.1 x).2
  have hTaInv_cont : Continuous (h2ContactTrans a₀Inv) := s32a1_h2ContactTrans_cont a₀Inv
  have hPhi_s_0 : Phi_s μ₀ 0 = p9ToH2Pt (Φ μ₀ y₀') := by simp [Phi_s, hTa0, a₀, s32a1_h2ToP9_p9ToH2]
  obtain ⟨Ω_pre, r_s, hΩ_pre_o, hμ₀_pre, hΩ_pre_sub, hr_s, hr_s_le, hPreL, hPreR,
    hPhi_s_an, hPhiInv_s_an, hc_s_an, hContact_s, hInvL_s, hInvR_s⟩ :=
    s32a1_shifted_quant_setup hH2 Ω_μ μ₀ y₀' r₀ Φ ΦInv c hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hContact hInvL hInvR
  obtain ⟨Ω₁, r_src0, r_tgt0, r_rev0, r_inv0, k₀, kInv₀,
    hΩ₁o, hμ₀₁, hΩ₁sub, hr_rev0, hr_rev0_le, hr_src0_le, hr_inv0, hr_inv0_le, hr_tgt0_le,
    hMap0_ts, hMap0_rt, hMap0_ir, hSh0_k, hSh0_kInv, hInv0_L, hInv0_R, hAn0_k, hAn0_kInv⟩ :=
    hA2.1 (H1PassiveParameterV1 k) Ω_pre μ₀ r_s Phi_s PhiInv_s c_s
      hΩ_pre_o hμ₀_pre hr_s hPhi_s_an hPhiInv_s_an hc_s_an
      (by simpa [c_s, hTa0, a₀, s32a1_h2ToP9_p9ToH2] using hc₀) hContact_s hInvL_s hInvR_s
  let U_src0 := h2ConicTube (Phi_s μ₀ 0) r_src0
  let U_tgt0 := h2ConicTube 0 r_tgt0
  let U_rev0 := h2ConicTube (Phi_s μ₀ 0) r_rev0
  let U_inv0 := h2ConicTube 0 r_inv0
  let U_tgt : Set F1PhasePt := h2ContactTransPhase a₀Inv ⁻¹' U_tgt0
  let U_inv : Set F1PhasePt := h2ContactTransPhase a₀Inv ⁻¹' U_inv0
  let kQ : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun μ P => h2ContactTransOpLift a₀Inv (k₀ μ P)
  let kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym := fun μ P => kInv₀ μ (h2ContactTransOpLift a₀ P)
  let Φ_sym0 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi_s μ (p9ToH2Pt y))) (fun y => c_s μ (p9ToH2Pt y))
  let ΦInv_sym0 : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (PhiInv_s μ (p9ToH2Pt y)))
      (fun y => (c_s μ (PhiInv_s μ (p9ToH2Pt y)))⁻¹)
  let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun μ => f1ContactSymplect (Φ μ) (c μ)
  let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
  have hTaInv_0 : h2ContactTrans a₀Inv a₀ = 0 := by simpa [hTa0] using hT_invL 0
  have hEv_inv : ∀ᶠ x : H2ContactPt in 𝓝 a₀, h2ContactTrans a₀Inv x ∈ Metric.ball (0 : H2ContactPt) r_inv0 :=
    (hTaInv_cont.continuousAt (x := a₀)).eventually
      (Metric.isOpen_ball.mem_nhds (by simpa [hTaInv_0] using Metric.mem_ball_self (x := (0 : H2ContactPt)) hr_inv0))
  obtain ⟨r_i1, hr_i1, hBi1⟩ := Metric.eventually_nhds_iff.mp hEv_inv
  let r_in : ℝ := min r_i1 r₀
  have hUtgt_o : IsOpen U_tgt := (s32a1_h2ConicTube_open _ _).preimage (s32a1_h2ContactTransPhase_cont a₀Inv)
  have hUtgt_c : f1IsConic U_tgt := fun q hq cc hcc => by
    change h2ContactTransPhase a₀Inv (q.1, cc • q.2) ∈ U_tgt0
    rw [s32a1_h2ContactTransPhase_homog]; exact s32a1_h2ConicTube_conic _ _ _ hq cc hcc
  have hUinv_o : IsOpen U_inv := (s32a1_h2ConicTube_open _ _).preimage (s32a1_h2ContactTransPhase_cont a₀Inv)
  have hUinv_c : f1IsConic U_inv := fun q hq cc hcc => by
    change h2ContactTransPhase a₀Inv (q.1, cc • q.2) ∈ U_inv0
    rw [s32a1_h2ContactTransPhase_homog]; exact s32a1_h2ConicTube_conic _ _ _ hq cc hcc
  have hUtgt_ball : ∀ q ∈ U_tgt, q.2 0 ≠ 0 ∧
      h2ContactTrans a₀Inv (p9ToH2Pt (f1PhaseToContact q)) ∈ Metric.ball (0 : H2ContactPt) r_s := fun q hq => by
    have hq0 : q.2 0 ≠ 0 := by
      have h1 : (h2ContactTransPhase a₀Inv q).2 0 ≠ 0 := hq.1
      rwa [(hH2.1 a₀Inv).2.2.2.2.1 q |>.2.2] at h1
    refine ⟨hq0, ?_⟩
    have h2 := hq.2
    rw [s32a1_h2ContactTransPhase_symplect a₀Inv hq0] at h2
    simp only [f1ContactSymplect, inv_one, one_mul, s32a1_phaseToContact_contactToPhase _ hq0,
      s32a1_p9ToH2_h2ToP9, sub_zero] at h2
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le h2 hr_tgt0_le
  have hUtgt_sub : U_tgt ⊆ h2ConicTube (p9ToH2Pt y₀') r₀ := fun q hq => by
    obtain ⟨hq0, hx⟩ := hUtgt_ball q hq
    refine ⟨hq0, ?_⟩
    have hM := (hPreL μ₀ hμ₀_pre _ hx).1
    rw [hT_invR, s32a1_h2ToP9_p9ToH2, Metric.mem_ball, s32a1_dist_eq_h2Norm] at hM
    exact hM
  have hUinv_in : h2ConicTube (p9ToH2Pt y₀') r_in ⊆ U_inv := fun q ⟨hq0, hqR⟩ => by
    refine ⟨by change (h2ContactTransPhase a₀Inv q).2 0 ≠ 0; rw [(hH2.1 a₀Inv).2.2.2.2.1 q |>.2.2]; exact hq0, ?_⟩
    rw [s32a1_h2ContactTransPhase_symplect a₀Inv hq0]
    simp only [f1ContactSymplect, inv_one, one_mul, s32a1_phaseToContact_contactToPhase _ hq0,
      s32a1_p9ToH2_h2ToP9, sub_zero]
    have hdist : dist (p9ToH2Pt (f1PhaseToContact q)) a₀ < r_i1 := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hqR (min_le_left _ _)
    have hmem := hBi1 hdist
    rwa [Metric.mem_ball, dist_zero_right] at hmem
  have hPhi_eq : ∀ μ q, q.2 0 ≠ 0 → Φ_sym0 μ (h2ContactTransPhase a₀Inv q) = Φ_sym μ q := fun μ q hq0 => by
    dsimp only [Φ_sym0, Φ_sym]
    rw [s32a1_h2ContactTransPhase_symplect a₀Inv hq0, s32a1_f1ContactSymplect_comp _ _ _ _ hq0 one_ne_zero]
    simp only [mul_one, Phi_s, c_s, s32a1_p9ToH2_h2ToP9, hT_invR, s32a1_h2ToP9_p9ToH2]
  have hPhiInv_eq : ∀ μ ∈ Ω₁, ∀ z ∈ U_src0, h2ContactTransPhase a₀ (ΦInv_sym0 μ z) = ΦInv_sym μ z :=
    fun μ hμ z ⟨hz0, hzR⟩ => by
      have hzB : f1PhaseToContact z ∈ Metric.ball (Φ μ₀ y₀') r_s := by
        rw [Metric.mem_ball, s32a1_dist_eq_h2Norm, ← hPhi_s_0]
        exact lt_of_lt_of_le hzR hr_src0_le
      have hcz : c μ (ΦInv μ (f1PhaseToContact z)) ≠ 0 := (hPreR μ (hΩ₁sub hμ) _ hzB).2
      have hcs_ne : (c_s μ (PhiInv_s μ (p9ToH2Pt (f1PhaseToContact z))))⁻¹ ≠ 0 := by
        simp only [c_s, PhiInv_s, hT_invR, s32a1_h2ToP9_p9ToH2]; exact inv_ne_zero hcz
      have hne0 : (ΦInv_sym0 μ z).2 0 ≠ 0 := by
        simp only [ΦInv_sym0, f1ContactSymplect, f1ContactToPhase, Matrix.cons_val_zero, inv_inv]
        exact mul_ne_zero (by simpa [c_s, PhiInv_s, hT_invR, s32a1_h2ToP9_p9ToH2] using hcz) hz0
      dsimp only [ΦInv_sym0, ΦInv_sym]
      rw [s32a1_h2ContactTransPhase_symplect a₀ hne0, s32a1_f1ContactSymplect_comp _ _ _ _ hz0 hcs_ne]
      simp only [one_mul, PhiInv_s, c_s, s32a1_p9ToH2_h2ToP9, hT_invR, s32a1_h2ToP9_p9ToH2]
  have hUrev_sub : U_rev0 ⊆ U_src0 := fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 hr_rev0_le⟩
  have hMap_ts : ∀ μ ∈ Ω₁, Set.MapsTo (Φ_sym μ) U_tgt U_src0 := fun μ hμ q hq => by
    rw [← hPhi_eq μ q (hUtgt_ball q hq).1]; exact hMap0_ts μ hμ hq
  have hMap_rt : ∀ μ ∈ Ω₁, Set.MapsTo (ΦInv_sym μ) U_rev0 U_tgt := fun μ hμ z hz => by
    change h2ContactTransPhase a₀Inv (ΦInv_sym μ z) ∈ U_tgt0
    rw [← hPhiInv_eq μ hμ z (hUrev_sub hz), (hT.2.2.2.2.1 _).1]; exact hMap0_rt μ hμ hz
  have hMap_ir : ∀ μ ∈ Ω₁, Set.MapsTo (Φ_sym μ) U_inv U_rev0 := fun μ hμ q hq => by
    have hqt : q ∈ U_tgt := ⟨hq.1, lt_of_lt_of_le hq.2 hr_inv0_le⟩
    rw [← hPhi_eq μ q (hUtgt_ball q hqt).1]; exact hMap0_ir μ hμ hq
  have hInvSymL : ∀ μ ∈ Ω₁, ∀ q ∈ U_tgt, ΦInv_sym μ (Φ_sym μ q) = q := fun μ hμ q hq => by
    obtain ⟨hq0, hx⟩ := hUtgt_ball q hq
    have hP := hPreL μ (hΩ₁sub hμ) _ hx
    rw [hT_invR, s32a1_h2ToP9_p9ToH2] at hP
    dsimp only [ΦInv_sym, Φ_sym]
    rw [s32a1_f1ContactSymplect_comp _ _ _ _ hq0 hP.2.2]
    simp only [f1ContactSymplect, hP.2.1, inv_mul_cancel₀ hP.2.2, inv_one, one_mul,
      s32a1_contactToPhase_phaseToContact hq0]
  have hInvSymR : ∀ μ ∈ Ω₁, ∀ z ∈ U_src0, Φ_sym μ (ΦInv_sym μ z) = z := fun μ hμ z hz => by
    have hzB : f1PhaseToContact z ∈ Metric.ball (Φ μ₀ y₀') r_s := by
      rw [Metric.mem_ball, s32a1_dist_eq_h2Norm, ← hPhi_s_0]
      exact lt_of_lt_of_le hz.2 hr_src0_le
    have hP := hPreR μ (hΩ₁sub hμ) _ hzB
    dsimp only [Φ_sym, ΦInv_sym]
    rw [s32a1_f1ContactSymplect_comp _ _ _ _ hz.1 (inv_ne_zero hP.2)]
    simp only [f1ContactSymplect, hP.1, mul_inv_cancel₀ hP.2, inv_one, one_mul,
      s32a1_contactToPhase_phaseToContact hz.1]
  have hPull : ∀ {V : Set F1PhasePt}, IsOpen V → f1IsConic V → V ⊆ U_tgt →
      let V0 := h2ContactTransPhase a₀ ⁻¹' V
      IsOpen V0 ∧ f1IsConic V0 ∧ V0 ⊆ U_tgt0 ∧ Set.MapsTo (h2ContactTransPhase a₀Inv) V V0 ∧
      Set.MapsTo (h2ContactTransPhase a₀) V0 V := fun {V} hVo hVc hV =>
    ⟨hVo.preimage (s32a1_h2ContactTransPhase_cont a₀),
     fun q hq cc hcc => by
       change h2ContactTransPhase a₀ (q.1, cc • q.2) ∈ V
       rw [s32a1_h2ContactTransPhase_homog]; exact hVc _ hq cc hcc,
     fun q hq => by
       have h1 : h2ContactTransPhase a₀Inv (h2ContactTransPhase a₀ q) ∈ U_tgt0 := hV hq
       rwa [(hT.2.2.2.2.1 q).1] at h1,
     fun q hq => by change h2ContactTransPhase a₀ (h2ContactTransPhase a₀Inv q) ∈ V; rwa [(hT.2.2.2.2.1 q).2.1],
     fun _ hq => hq⟩
  refine ⟨Ω₁, r_in, r_rev0, U_src0, U_tgt, U_rev0, U_inv, kQ, kInv,
    hΩ₁o, hμ₀₁, hΩ₁sub.trans hΩ_pre_sub,
    lt_min hr_i1 hr₀, min_le_right _ _, hr_rev0, hr_rev0_le.trans (hr_src0_le.trans hr_s_le),
    s32a1_h2ConicTube_open _ _, s32a1_h2ConicTube_conic _ _,
    fun q hq => ⟨hq.1, lt_of_lt_of_le (by simpa [hPhi_s_0] using hq.2) (hr_src0_le.trans hr_s_le)⟩,
    hUtgt_o, hUtgt_c, hUtgt_sub,
    s32a1_h2ConicTube_open _ _, s32a1_h2ConicTube_conic _ _,
    fun q hq => ⟨hq.1, by simpa [hPhi_s_0] using hq.2⟩, hUrev_sub,
    hUinv_o, hUinv_c, hUinv_in, fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 hr_inv0_le⟩,
    hMap_ts, hMap_rt, hMap_ir, hInvSymL, hInvSymR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ Vs Vt hVso hVsc hVs hVto hVtc hVt hMv
    obtain ⟨hVt0o, hVt0c, hVt0sub, hMInv, _⟩ := hPull hVto hVtc hVt
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    have hM0 : Set.MapsTo (Φ_sym0 μ) Vt0 Vs := fun q hq => by
      have h := hPhi_eq μ (h2ContactTransPhase a₀ q) (hUtgt_ball _ (hVt hq)).1
      rw [(hT.2.2.2.2.1 q).1] at h; rw [h]; exact hMv hq
    exact s32a1_localOpMap_comp hMInv (fun q hq => hPhi_eq μ q (hUtgt_ball q (hVt hq)).1)
      (hSh0_k μ hμ Vs Vt0 hVso hVsc hVs hVt0o hVt0c hVt0sub hM0)
      (s32a1_h2ContactTrans_sheafLocal hH2 hB2a a₀Inv U_tgt0 U_tgt (fun _ h => h.1) (fun _ h => h)
        Vt0 Vt hVt0o hVt0c hVt0sub hVto hVtc hVt hMInv)
  · intro μ hμ Vt Vr hVto hVtc hVt hVro hVrc hVr hMv
    obtain ⟨hVt0o, hVt0c, hVt0sub, _, hMa⟩ := hPull hVto hVtc hVt
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    have hM0 : Set.MapsTo (ΦInv_sym0 μ) Vr Vt0 := fun z hz => by
      change h2ContactTransPhase a₀ (ΦInv_sym0 μ z) ∈ Vt
      rw [hPhiInv_eq μ hμ z (hUrev_sub (hVr hz))]; exact hMv hz
    exact s32a1_localOpMap_comp hM0 (fun z hz => hPhiInv_eq μ hμ z (hUrev_sub (hVr hz)))
      (s32a1_h2ContactTrans_sheafLocal hH2 hB2a a₀ U_tgt U_tgt0 (fun q h => (hUtgt_ball q h).1)
        (fun q hq => by change h2ContactTransPhase a₀Inv (h2ContactTransPhase a₀ q) ∈ U_tgt0; rwa [(hT.2.2.2.2.1 q).1])
        Vt Vt0 hVto hVtc hVt hVt0o hVt0c hVt0sub hMa)
      (hSh0_kInv μ hμ Vt0 Vr hVt0o hVt0c hVt0sub hVro hVrc hVr hM0)
  · intro μ hμ Vs Vt Vr hVso hVsc hVs hVto hVtc hVt hVro hVrc hVr hVrVs hM1 hM2 m P hP
    obtain ⟨hVt0o, hVt0c, hVt0sub, _, _⟩ := hPull hVto hVtc hVt
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    have hM1' : Set.MapsTo (Φ_sym0 μ) Vt0 Vs := fun q hq => by
      have h := hPhi_eq μ (h2ContactTransPhase a₀ q) (hUtgt_ball _ (hVt hq)).1
      rw [(hT.2.2.2.2.1 q).1] at h; rw [h]; exact hM1 hq
    have hM2' : Set.MapsTo (ΦInv_sym0 μ) Vr Vt0 := fun z hz => by
      change h2ContactTransPhase a₀ (ΦInv_sym0 μ z) ∈ Vt
      rw [hPhiInv_eq μ hμ z (hUrev_sub (hVr hz))]; exact hM2 hz
    have hP_invL : ∀ z : F1PhasePt, h2ContactTransPhase a₀Inv (h2ContactTransPhase a₀ z) = z :=
      fun z => (hT.2.2.2.2.1 z).1
    have hEq1 : f1ZEqOn Vt0 (h2ContactTransOpLift a₀ (h2ContactTransOpLift a₀Inv (k₀ μ P))) (k₀ μ P) :=
      fun _ q _ => by simp only [h2ContactTransOpLift, Prod.mk.eta, hP_invL q]
    have hEq2 := (hSh0_kInv μ hμ Vt0 Vr hVt0o hVt0c hVt0sub hVro hVrc hVr hM2').1 _ _ hEq1
    have hEq3 := hInv0_L μ hμ Vs Vt0 Vr hVso hVsc hVs hVt0o hVt0c hVt0sub hVro hVrc hVr hVrVs hM1' hM2' m P hP
    exact fun d z hz => (hEq2 d z hz).trans (hEq3 d z hz)
  · intro μ hμ Vt Vr Vi hVto hVtc hVt hVro hVrc hVr hVio hVic hVi hViVt hM1 hM2 m P hP
    obtain ⟨hVt0o, hVt0c, hVt0sub, _, hMa⟩ := hPull hVto hVtc hVt
    obtain ⟨hVi0o, hVi0c, _, _, _⟩ := hPull hVio hVic (hVi.trans fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 hr_inv0_le⟩)
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    let Vi0 := h2ContactTransPhase a₀ ⁻¹' Vi
    have hVi0sub : Vi0 ⊆ U_inv0 := fun q hq => by
      have h1 : h2ContactTransPhase a₀Inv (h2ContactTransPhase a₀ q) ∈ U_inv0 := hVi hq
      rwa [(hT.2.2.2.2.1 q).1] at h1
    have hM1' : Set.MapsTo (ΦInv_sym0 μ) Vr Vt0 := fun z hz => by
      change h2ContactTransPhase a₀ (ΦInv_sym0 μ z) ∈ Vt
      rw [hPhiInv_eq μ hμ z (hUrev_sub (hVr hz))]; exact hM1 hz
    have hM2' : Set.MapsTo (Φ_sym0 μ) Vi0 Vr := fun q hq => by
      have h := hPhi_eq μ (h2ContactTransPhase a₀ q) (hUtgt_ball _ (hVt (hViVt hq))).1
      rw [(hT.2.2.2.2.1 q).1] at h; rw [h]; exact hM2 hq
    have hPan : f1ZIsAnalytic m Vt0 (h2ContactTransOpLift a₀ P) :=
      ((s32a1_h2ContactTrans_sheafLocal hH2 hB2a a₀ U_tgt U_tgt0 (fun q h => (hUtgt_ball q h).1)
        (fun q hq => by change h2ContactTransPhase a₀Inv (h2ContactTransPhase a₀ q) ∈ U_tgt0; rwa [(hT.2.2.2.2.1 q).1])
        Vt Vt0 hVto hVtc hVt hVt0o hVt0c hVt0sub hMa).2.2.2.2.1 m P hP).1
    have hEq0 := hInv0_R μ hμ Vt0 Vr Vi0 hVt0o hVt0c hVt0sub hVro hVrc hVr hVi0o hVi0c hVi0sub
      (fun _ h => hViVt h) hM1' hM2' m _ hPan
    intro d q hq
    have hq0 : h2ContactTransPhase a₀Inv q ∈ Vi0 := by
      change h2ContactTransPhase a₀ (h2ContactTransPhase a₀Inv q) ∈ Vi; rwa [(hT.2.2.2.2.1 q).2.1]
    have hP_invR : ∀ z : F1PhasePt, h2ContactTransPhase a₀ (h2ContactTransPhase a₀Inv z) = z :=
      fun z => (hT.2.2.2.2.1 z).2.1
    simpa only [kQ, kInv, h2ContactTransOpLift, Prod.mk.eta, hP_invR q] using hEq0 d _ hq0
  · intro Vs Vt m P hVso hVsc hVs hVto hVtc hVt hMv hP
    obtain ⟨hVt0o, hVt0c, hVt0sub, hMInv, _⟩ := hPull hVto hVtc hVt
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    have hM0 : ∀ μ ∈ Ω₁, Set.MapsTo (Φ_sym0 μ) Vt0 Vs := fun μ hμ q hq => by
      have h := hPhi_eq μ (h2ContactTransPhase a₀ q) (hUtgt_ball _ (hVt hq)).1
      rw [(hT.2.2.2.2.1 q).1] at h; rw [h]; exact hMv μ hμ hq
    exact s32a1_h2ContactTransOpLift_f4 a₀Inv hVto hVtc hMInv
      (hAn0_k Vs Vt0 m P hVso hVsc hVs hVt0o hVt0c hVt0sub hM0 hP)
  · intro Vt Vr m P hVto hVtc hVt hVro hVrc hVr hMv hP
    obtain ⟨hVt0o, hVt0c, hVt0sub, _, hMa⟩ := hPull hVto hVtc hVt
    let Vt0 := h2ContactTransPhase a₀ ⁻¹' Vt
    have hM0 : ∀ μ ∈ Ω₁, Set.MapsTo (ΦInv_sym0 μ) Vr Vt0 := fun μ hμ z hz => by
      change h2ContactTransPhase a₀ (ΦInv_sym0 μ z) ∈ Vt
      rw [hPhiInv_eq μ hμ z (hUrev_sub (hVr hz))]; exact hMv μ hμ hz
    exact hAn0_kInv Vt0 Vr m (fun μ => h2ContactTransOpLift a₀ (P μ)) hVt0o hVt0c hVt0sub
      hVro hVrc hVr hM0 (s32a1_h2ContactTransOpLift_f4 a₀ hVt0o hVt0c hMa hP)

/-- Final solution theorem for S3 Helper S3.2a1. -/
theorem S_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1_v1
    (hH2 : T_h_2_contact_factor_v1)
    (hH3 : T_h_3_variable_edge_h2_derivative_v1)
    (hA1 : T_h_4a_closed_star_and_contracts_v1)
    (hA2 : T_h_4a_sheaf_contact_quant_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1 :=
  ⟨⟨fun d Ω_m U A hΩ hA => s32a1_schwarz_f4 d Ω_m U A hΩ hA,
    fun S f hf => s32a1_schwarz_paramP9_complex S f hf,
    fun S f hf => s32a1_schwarz_paramP9_vec S f hf⟩,
   fun d Ω U A hΩ hUo hUc hLoc => s32a1_f4_local_glue d Ω U A hΩ hUo hUc hLoc,
   fun Ω U P hΩ hUo hUc hUs hP hPadj hPu m Q hQ =>
     s32a1_h4AdUnit_f4 hH3 hA1 Ω U P hΩ hUo hUc hUs hP hPadj hPu m Q hQ,
   fun Ω_μ μ₀ y₀' r₀ Φ ΦInv c hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hC hIL hIR =>
     s32a1_shifted_quant_raw hA2 hH2 hB2a Ω_μ μ₀ y₀' r₀ Φ ΦInv c
       hΩ hμ₀ hr₀ hΦ hΦInv hc hc₀ hC hIL hIR⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
