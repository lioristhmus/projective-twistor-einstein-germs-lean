module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_reverse_family_uniform_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology

/-! ### 0. Shared Basic Analytic, Directional, and Topological Helpers -/

private def sg3DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)

private def sg3DirT : G1ModPt := (0, 1)

private def sg3DirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v

private lemma sg3ModDt_eq (f : G1ModPt → ℂ) : g1ModDt f = sg3DirD sg3DirT f := rfl

private lemma sg3ModDq_eq_fun (i : Fin 2) : g1ModDq i = sg3DirD (sg3DirQ i) := rfl

private lemma sg3DirD_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) {W : Set E} (hW : IsOpen W) {f g : E → ℂ} (hfg : Set.EqOn f g W) {x : E} (hx : x ∈ W) :
    sg3DirD v f x = sg3DirD v g x := by
  unfold sg3DirD
  rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hx) hfg).fderiv_eq]

private lemma sg3DirD_iter_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (k : ℕ) {W : Set E} (hW : IsOpen W) {f g : E → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn ((sg3DirD v)^[k] f) ((sg3DirD v)^[k] g) W := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sg3DirD_congr v hW ih hx

private lemma sg3ConeDom_isOpen {V : Set G1Q} (hV : IsOpen V) :
    IsOpen (g1ConeDom V) :=
  hV.prod isOpen_ne

private lemma sg3WeylZ_iter_congr {W : Set G1ModPt} (hW : IsOpen W) (h : ℕ)
    {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn (g1WeylZ^[h] f) (g1WeylZ^[h] g) W := by
  induction h with
  | zero => exact hfg
  | succ h ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change -g1ModDt (g1WeylZ^[h] f) x + (1 / (2 * x.2)) * (g1WeylZ^[h] f) x =
      -g1ModDt (g1WeylZ^[h] g) x + (1 / (2 * x.2)) * (g1WeylZ^[h] g) x
    rw [sg3ModDt_eq, sg3DirD_congr sg3DirT hW ih hx, ih hx, ← sg3ModDt_eq]

private lemma sg3HigherDropOp_congr {W : Set G1ModPt} (hW : IsOpen W)
    (B : F1ZSym) (Δ : ℕ) {f g : G1ModPt → ℂ} (hfg : Set.EqOn f g W) :
    Set.EqOn (g2HigherDropOp B Δ f) (g2HigherDropOp B Δ g) W := by
  intro qt hqt
  unfold g2HigherDropOp
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  dsimp only; congr 1
  refine sg3WeylZ_iter_congr hW h (fun x hx => ?_) hqt
  congr 1
  unfold g1ModIterQ; simp only [sg3ModDq_eq_fun]
  exact sg3DirD_iter_congr (sg3DirQ 1) (Δ + 1 - l - h - b0) hW
    (sg3DirD_iter_congr (sg3DirQ 0) b0 hW hfg) hx

private lemma sg3RevInter_eq_pull
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_n V_2 V_B : Set G1Q}
    (hDaConv : Convex ℝ D_a)
    (hVn : IsOpen V_n) (hV2 : IsOpen V_2) (hVB : IsOpen V_B)
    (hVn2 : V_n ⊆ V_2) (hV2B : V_2 ⊆ V_B)
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χInv aq.1 aq.2 i) (D_a ×ˢ V_B))
    (hV2_map : ∀ a ∈ D_a, ∀ q ∈ V_2, χ a q ∈ V_B ∧ χInv a q ∈ V_B ∧ χInv a (χ a q) = q ∧ χ a (χInv a q) = q)
    (hNonZero : ∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0 ∧ J a q ≠ 0)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) (n : G1ModForm) :
    let V_n' : Set G1Q := {q' ∈ V_n | χ a0 q' ∈ V_2}
    let ntilde : G1ModForm := fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n r) (q, t)
    ∀ (r : ℕ) (u : ℂ), a0 - u ∈ D_a → ∀ qt' ∈ g1ConeDom V_n',
      g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
        (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n r r u qt' =
      g2HalfFormPull (χ a0) (lam a0) (J a0)
        (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
          (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde r r u) qt' := by
  intro V_n' ntilde r
  have hχ_cont : ∀ v ∈ D_a, ContinuousOn (χ v) V_B := fun v hv =>
    continuousOn_pi.mpr fun k q hq =>
      ((hχA k (v, q) ⟨hv, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hχInv_cont : ContinuousOn (χInv a0) V_B :=
    continuousOn_pi.mpr fun k q hq =>
      ((hχInvA k (a0, q) ⟨ha0, hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hVn'_open : IsOpen V_n' :=
    ((hχ_cont a0 ha0).mono (hVn2.trans hV2B)).isOpen_inter_preimage hVn hV2
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro u hu qt' hqt'
    have hq'_V2 : qt'.1 ∈ V_2 := hVn2 hqt'.1.1
    have hχq'_V2 : χ a0 qt'.1 ∈ V_2 := hqt'.1.2
    have hinvq' : χInv a0 (χ a0 qt'.1) = qt'.1 := (hV2_map a0 ha0 qt'.1 hq'_V2).2.2.1
    have hJa0_ne : J a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).2
    have hlama0_ne : lam a0 qt'.1 ≠ 0 := (hNonZero a0 ha0 qt'.1 (hV2B hq'_V2)).1
    cases r with
    | zero =>
      simp only [g2InteractionPrefix, ↓reduceIte, g2HalfFormPull, g2HalfFormPullInv, ntilde, g1ModPiece]
      rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
    | succ r =>
      unfold g2HalfFormPull
      rw [hG2b.1.2.1, hG2b.1.2.1]
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      have hbase : n (r + 1) qt'.1 qt'.2 =
          J a0 qt'.1 * ntilde (r + 1) (χ a0 qt'.1) (lam a0 qt'.1 * qt'.2) := by
        unfold ntilde g2HalfFormPullInv g1ModPiece
        dsimp only
        rw [hinvq', ← mul_assoc, mul_inv_cancel₀ hJa0_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hlama0_ne, one_mul]
      rw [hbase]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hsu : a0 - (s : ℂ) * u ∈ D_a := by
        have hcomb : a0 - (s : ℂ) * u = (1 - s) • a0 + s • (a0 - u) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [hcomb]
        exact hDaConv ha0 hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hmul_comm : J a0 qt'.1 * (u * ∑ d ∈ Finset.range (r + 1),
          g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
              (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                  (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
            (χ a0 qt'.1, lam a0 qt'.1 * qt'.2)) =
          u * ∑ d ∈ Finset.range (r + 1),
            J a0 qt'.1 * g2HalfFormPullInv (χInv (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
              (g2HigherDropOp (g2RevOp B a0 ((s : ℂ) * u)) (d + 1)
                (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
                  (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
                    (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u))))
              (χ a0 qt'.1, lam a0 qt'.1 * qt'.2) := by
        rw [← Finset.mul_sum]; ring
      rw [hmul_comm]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      let q1 : G1Q := χInv (a0 - (s : ℂ) * u) (χ a0 qt'.1)
      have hq1_VB : q1 ∈ V_B := (hV2_map _ hsu _ hχq'_V2).2.1
      have hχq1 : χ (a0 - (s : ℂ) * u) q1 = χ a0 qt'.1 := (hV2_map _ hsu _ hχq'_V2).2.2.2
      have hrev_q1 : χInv a0 (χ (a0 - (s : ℂ) * u) q1) = qt'.1 := by rw [hχq1, hinvq']
      have hlam_q1_ne : lam (a0 - (s : ℂ) * u) q1 ≠ 0 := (hNonZero _ hsu q1 hq1_VB).1
      let O_u : Set G1Q := {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2 ∧ χInv a0 (χ (a0 - (s : ℂ) * u) w) ∈ V_n'}
      have hOu_open : IsOpen O_u := by
        have hO1 : IsOpen {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          (hχ_cont _ hsu).isOpen_inter_preimage hVB hV2
        have hcomp_cont : ContinuousOn (fun w => χInv a0 (χ (a0 - (s : ℂ) * u) w))
            {w ∈ V_B | χ (a0 - (s : ℂ) * u) w ∈ V_2} :=
          hχInv_cont.comp ((hχ_cont _ hsu).mono fun _ hw => hw.1) (fun _ hw => hV2B hw.2)
        have hO2 := hcomp_cont.isOpen_inter_preimage hO1 hVn'_open
        convert hO2 using 1
        ext w
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hq1_Ou : q1 ∈ O_u := ⟨hq1_VB, by rw [hχq1]; exact hχq'_V2, by rw [hrev_q1]; exact hqt'.1⟩
      have hEq_O : Set.EqOn
          (g2HalfFormPull (g2RevChi χ χInv a0 ((s : ℂ) * u))
            (g2RevLam χ χInv lam a0 ((s : ℂ) * u)) (g2RevJ χ χInv J a0 ((s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
              (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) n (r - d) (r - d) ((s : ℂ) * u)))
          (g2HalfFormPull (χ (a0 - (s : ℂ) * u)) (lam (a0 - (s : ℂ) * u)) (J (a0 - (s : ℂ) * u))
            (g2InteractionPrefix (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
              (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde (r - d) (r - d) ((s : ℂ) * u)))
          (g1ConeDom O_u) := by
        intro w hw
        let q'' : G1Q := χInv a0 (χ (a0 - (s : ℂ) * u) w.1)
        have hq''_Vn' : q'' ∈ V_n' := hw.1.2.2
        have hq''_VB : q'' ∈ V_B := hV2B (hVn2 hq''_Vn'.1)
        have hχa0_q'' : χ a0 q'' = χ (a0 - (s : ℂ) * u) w.1 := (hV2_map a0 ha0 _ hw.1.2.1).2.2.2
        have hlam_q''_ne : lam a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).1
        have hJ_q''_ne : J a0 q'' ≠ 0 := (hNonZero a0 ha0 q'' hq''_VB).2
        have hlam_w_ne : lam (a0 - (s : ℂ) * u) w.1 ≠ 0 := (hNonZero _ hsu w.1 hw.1.1).1
        have ht''_ne : (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (inv_ne_zero hlam_q''_ne) hlam_w_ne) hw.2
        have hih := ih (r - d) (by omega) ((s : ℂ) * u) hsu (q'', (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2)
          ⟨hq''_Vn', ht''_ne⟩
        have hχw : g2RevChi χ χInv a0 ((s : ℂ) * u) w.1 = q'' := rfl
        have hlamw : g2RevLam χ χInv lam a0 ((s : ℂ) * u) w.1 = (lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 := rfl
        have hJw : g2RevJ χ χInv J a0 ((s : ℂ) * u) w.1 = (J a0 q'')⁻¹ * J (a0 - (s : ℂ) * u) w.1 := rfl
        unfold g2HalfFormPull
        rw [hχw, hlamw, hJw, hih]
        unfold g2HalfFormPull
        rw [hχa0_q'']
        have ht_eq : lam a0 q'' * ((lam a0 q'')⁻¹ * lam (a0 - (s : ℂ) * u) w.1 * w.2) =
            lam (a0 - (s : ℂ) * u) w.1 * w.2 := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_q''_ne, one_mul]
        rw [ht_eq]
        have hJ_eq : (J a0 q'')⁻¹ * J (a0 - (s : ℂ) * u) w.1 * J a0 q'' = J (a0 - (s : ℂ) * u) w.1 := by
          rw [mul_comm ((J a0 q'')⁻¹), mul_assoc, inv_mul_cancel₀ hJ_q''_ne, mul_one]
        rw [← mul_assoc, hJ_eq]
      have ht1_eq : (g2RevLam χ χInv lam a0 ((s : ℂ) * u) q1)⁻¹ * qt'.2 =
          (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) := by
        unfold g2RevLam; rw [hrev_q1, mul_inv, inv_inv]; ring
      have hJ1_eq : (g2RevJ χ χInv J a0 ((s : ℂ) * u) q1)⁻¹ = J a0 qt'.1 * (J (a0 - (s : ℂ) * u) q1)⁻¹ := by
        unfold g2RevJ; rw [hrev_q1, mul_inv, inv_inv, mul_comm]
      have ht1_ne : (lam (a0 - (s : ℂ) * u) q1)⁻¹ * (lam a0 qt'.1 * qt'.2) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hlam_q1_ne) (mul_ne_zero hlama0_ne hqt'.2)
      have hχinv1 : g2RevChiInv χ χInv a0 ((s : ℂ) * u) qt'.1 = q1 := rfl
      unfold g2HalfFormPullInv
      rw [hχinv1, hJ1_eq, ht1_eq, mul_assoc]
      congr 2
      exact sg3HigherDropOp_congr (sg3ConeDom_isOpen hOu_open) _ (d + 1) hEq_O ⟨hq1_Ou, ht1_ne⟩

private lemma sg3SInv_eq_Wtilde
    (hG2b : T_g_2b_inter_engine_v1)
    {D_a : Set ℂ} {V_0 V_1 V_2 V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ χInv : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hDaConv : Convex ℝ D_a)
    (hFlow : g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B B χ χInv lam J)
    {a0 : ℂ} (ha0 : a0 ∈ D_a) {W_dom : Set G1Q}
    (hWdom2 : W_dom ⊆ V_2) (hWdom_inv : ∀ q ∈ W_dom, χInv a0 q ∈ V_2)
    (n : G1ModForm) :
    let ntilde : G1ModForm :=
      fun r q t => g2HalfFormPullInv (χInv a0) (lam a0) (J a0) (g1ModPiece n r) (q, t)
    g1ModEqOn (g1ConeDom W_dom)
      (g2TangentEvolInv B χ χInv lam J a0 n)
      (g2InteractionEvol (g2RevOp B a0) (fun v => χ (a0 - v)) (fun v => χInv (a0 - v))
        (fun v => lam (a0 - v)) (fun v => J (a0 - v)) ntilde a0) := by
  intro ntilde r qt hqt
  obtain ⟨_, hDa0, _, _, _, hV2, hVB, _, _, hV2B, hχA, hχInvA, _, _, _, _, hV2_map, hNZ, hInit0, _⟩ := hFlow
  have hqV2 : qt.1 ∈ V_2 := hWdom2 hqt.1
  have hq'V2 : χInv a0 qt.1 ∈ V_2 := hWdom_inv qt.1 hqt.1
  have hχq' : χ a0 (χInv a0 qt.1) = qt.1 := (hV2_map a0 ha0 qt.1 hqV2).2.2.2
  have hq'VB : χInv a0 qt.1 ∈ V_B := hV2B hq'V2
  have hJne : J a0 (χInv a0 qt.1) ≠ 0 := (hNZ a0 ha0 _ hq'VB).2.1
  have hlamne : lam a0 (χInv a0 qt.1) ≠ 0 := (hNZ a0 ha0 _ hq'VB).1
  have hpull := sg3RevInter_eq_pull (B := B) hG2b hDaConv hV2 hV2 hVB Set.Subset.rfl hV2B hχA hχInvA
    hV2_map (fun a ha q hq => ⟨(hNZ a ha q hq).1, (hNZ a ha q hq).2.1⟩) ha0 n r a0
    (by simpa using hDa0) (χInv a0 qt.1, (lam a0 (χInv a0 qt.1))⁻¹ * qt.2)
    ⟨⟨hq'V2, by rwa [hχq']⟩, mul_ne_zero (inv_ne_zero hlamne) hqt.2⟩
  have h0q := hInit0 qt.1 (hV2B hqV2)
  have hχa : g2RevChi χ χInv a0 a0 qt.1 = χInv a0 qt.1 := by
    unfold g2RevChi; rw [sub_self, h0q.1]
  have hlama : g2RevLam χ χInv lam a0 a0 qt.1 = (lam a0 (χInv a0 qt.1))⁻¹ := by
    unfold g2RevLam; rw [sub_self, h0q.1, h0q.2.1, mul_one]
  have hJa : g2RevJ χ χInv J a0 a0 qt.1 = (J a0 (χInv a0 qt.1))⁻¹ := by
    unfold g2RevJ; rw [sub_self, h0q.1, h0q.2.2, mul_one]
  unfold g2TangentEvolInv g2TangentEvol g2HalfFormPull g2InteractionEvol g1ModPiece
  dsimp only
  rw [hχa, hlama, hJa, hpull]
  unfold g2HalfFormPull; dsimp only
  rw [hχq', ← mul_assoc, inv_mul_cancel₀ hJne, one_mul, ← mul_assoc, mul_inv_cancel₀ hlamne, one_mul]

private lemma sg3Thickening_segment {D_a : Set ℂ} (hDa : IsOpen D_a) (hDaConv : Convex ℝ D_a)
    (hDa0 : (0 : ℂ) ∈ D_a) {a0 : ℂ} (ha0 : a0 ∈ D_a) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ Metric.ball a0 δ, ∀ u : ℂ,
        (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖u - (s : ℂ) * a0‖ < δ) → a - u ∈ D_a := by
  let L : Set ℂ := (fun s : ℝ => (s : ℂ) * a0) '' Set.Icc (0 : ℝ) 1
  have hL_comp : IsCompact L := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hL_sub : L ⊆ D_a := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have hcomb : (s : ℂ) * a0 = (1 - s) • (0 : ℂ) + s • a0 := by simp [Complex.real_smul]
    rw [hcomb]; exact hDaConv hDa0 ha0 (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hrad : ∀ z ∈ L, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ D_a :=
    fun z hz => Metric.isOpen_iff.mp hDa z (hL_sub hz)
  choose r hr_pos hr_sub using hrad
  have hcov : L ⊆ ⋃ z : L, Metric.ball z.1 (r z.1 z.2 / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos z hz))⟩
  obtain ⟨t, ht⟩ := hL_comp.elim_finite_subcover (fun z : L => Metric.ball z.1 (r z.1 z.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0L : (0 : ℂ) ∈ L := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hmem := ht h0L
    simp [hemp] at hmem
  let ε : ℝ := t.inf' ht_ne (fun z => r z.1 z.2 / 2)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro z _; exact half_pos (hr_pos z.1 z.2)
  refine ⟨ε / 2, half_pos hε_pos, fun a ha u ⟨s, hs, hu⟩ => ?_⟩
  have h1sL : ((1 - s : ℝ) : ℂ) * a0 ∈ L := ⟨1 - s, ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩, rfl⟩
  have hmem := ht h1sL
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨z, hzt, hzball⟩ := hmem
  apply hr_sub z.1 z.2
  rw [Metric.mem_ball] at ha hzball ⊢
  have hdist1 : dist (a - u) (((1 - s : ℝ) : ℂ) * a0) < ε := by
    rw [dist_eq_norm]
    have heq : (a - u) - ((1 - s : ℝ) : ℂ) * a0 = (a - a0) - (u - (s : ℂ) * a0) := by push_cast; ring
    rw [heq]
    calc ‖(a - a0) - (u - (s : ℂ) * a0)‖ ≤ ‖a - a0‖ + ‖u - (s : ℂ) * a0‖ := norm_sub_le _ _
      _ = dist a a0 + ‖u - (s : ℂ) * a0‖ := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add ha hu
      _ = ε := add_halves ε
  have hε_le : ε ≤ r z.1 z.2 / 2 := Finset.inf'_le (fun w : L => r w.1 w.2 / 2) hzt
  calc dist (a - u) z.1
      ≤ dist (a - u) (((1 - s : ℝ) : ℂ) * a0) + dist (((1 - s : ℝ) : ℂ) * a0) z.1 := dist_triangle _ _ _
    _ < ε + r z.1 z.2 / 2 := add_lt_add hdist1 hzball
    _ ≤ r z.1 z.2 / 2 + r z.1 z.2 / 2 := by linarith
    _ = r z.1 z.2 := add_halves _

private lemma sg3SInv_joint_and_gevrey
    (hG2b : T_g_2b_inter_engine_v1)
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_1 V_2 V_3 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (hS : IsOpen S_μ) (hDaConv : Convex ℝ D_a) (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (hFlow1 : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    {d : ℤ} {n : E_μ → G1ModForm}
    (_hn_ana : ∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (n μ))
    (hn_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2))
    (hn_gev : ∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 n M A) :
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
    (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
      IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
      ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1
        (fun p => g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1)) M' A') := by
  by_cases hSne : S_μ.Nonempty
  · obtain ⟨μ_wit, hμ_wit⟩ := hSne
    obtain ⟨hDa, hDa0, _, hV1, _, _, hVB, hV12, hV23, hV3B, _, _, _, _, _, _, _, _, _, _⟩ := hFlow1 μ_wit hμ_wit
    have hV1B : V_1 ⊆ V_B := hV12.trans (hV23.trans hV3B)
    -- Local reverse-flow helper on a thickened ball around any a0 ∈ D_a!
    have hLocal : ∀ a0 ∈ D_a, ∃ δ > 0,
        Metric.ball a0 δ ⊆ D_a ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ Metric.ball a0 δ) ×ˢ g1ConeDom V_1)) ∧
        (∀ (K_μ : Set E_μ) (K_W1 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ Metric.closedBall a0 (δ / 2)) K_W1
            (fun p => g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1)) M' A') := by
      intro a0 ha0
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := sg3Thickening_segment hDa hDaConv hDa0 ha0
      let B_a : Set ℂ := Metric.ball a0 δ
      let D_rev : Set ℂ := {u : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖u - (s : ℂ) * a0‖ < δ}
      have hBa_open : IsOpen B_a := Metric.isOpen_ball
      have hBa_sub : B_a ⊆ D_a := fun a ha => by
        have := hδ_sub a ha 0 ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hδ_pos⟩
        simpa using this
      have hDrev_open : IsOpen D_rev := by
        have heq : D_rev = ⋃ s : Set.Icc (0 : ℝ) 1, Metric.ball ((s.1 : ℂ) * a0) δ := by
          ext u; simp [D_rev, Metric.mem_ball, dist_eq_norm]
        rw [heq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
      have hDrev_star : ∀ u ∈ D_rev, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * u ∈ D_rev := by
        rintro u ⟨s, hs, hu⟩ t ht
        refine ⟨t * s, ⟨mul_nonneg ht.1 hs.1, (mul_le_mul ht.2 hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)⟩, ?_⟩
        have heq : (t : ℂ) * u - ((t * s : ℝ) : ℂ) * a0 = (t : ℂ) * (u - (s : ℂ) * a0) := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖u - (s : ℂ) * a0‖ ≤ 1 * ‖u - (s : ℂ) * a0‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖u - (s : ℂ) * a0‖ := one_mul _
          _ < δ := hu
      have hBa_Drev : B_a ⊆ D_rev := fun a ha => ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [B_a, Metric.mem_ball, dist_eq_norm] using ha⟩
      let B_rev : (E_μ × ℂ) → ℂ → F1ZSym := fun p u => g2RevOp (B p.1) p.2 u
      let χ_rev : (E_μ × ℂ) → ℂ → G1Q → G1Q := fun p u => χ p.1 (p.2 - u)
      let χInv_rev : (E_μ × ℂ) → ℂ → G1Q → G1Q := fun p u => χInv p.1 (p.2 - u)
      let lam_rev : (E_μ × ℂ) → ℂ → G1Q → ℂ := fun p u => lam p.1 (p.2 - u)
      let J_rev : (E_μ × ℂ) → ℂ → G1Q → ℂ := fun p u => J p.1 (p.2 - u)
      let ntilde : (E_μ × ℂ) → G1ModForm :=
        fun p r q t => g2HalfFormPullInv (χInv p.1 p.2) (lam p.1 p.2) (J p.1 p.2) (g1ModPiece (n p.1) r) (q, t)
      have hSub_map : ∀ p : (E_μ × ℂ) × ℂ, p ∈ (S_μ ×ˢ B_a) ×ˢ D_rev → (p.1.1, p.1.2 - p.2) ∈ S_μ ×ˢ D_a :=
        fun p hp => ⟨hp.1.1, hδ_sub p.1.2 hp.1.2 p.2 hp.2⟩
      have hSub_ana : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × ℂ => (p.1.1, p.1.2 - p.2)) ((S_μ ×ˢ B_a) ×ˢ D_rev) :=
        fun _ _ => (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).sub analyticAt_snd)
      have hBA_rev : ∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × F1PhasePt => B_rev p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ g1Tube V_B rZ rTheta) := fun l p hp =>
        analyticAt_const.mul (AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × F1PhasePt => B q.1.1 q.1.2 (1 - (l : ℤ)) q.2.1 q.2.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × F1PhasePt => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hBA l ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd))
      have hχA_rev : ∀ i : Fin 2, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => χ_rev p.1.1 p.1.2 p.2 i)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun i p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => χ q.1.1 q.1.2 q.2 i)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hχA i ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hχInvA_rev : ∀ i : Fin 2, AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => χInv_rev p.1.1 p.1.2 p.2 i)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_1) := fun i p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 i)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hχInvA i ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hV1B hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hlamA_rev : AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => lam_rev p.1.1 p.1.2 p.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => lam q.1.1 q.1.2 q.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hlamA ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hJA_rev : AnalyticOnNhd ℂ
          (fun p : ((E_μ × ℂ) × ℂ) × G1Q => J_rev p.1.1 p.1.2 p.2)
          (((S_μ ×ˢ B_a) ×ˢ D_rev) ×ˢ V_B) := fun p hp =>
        AnalyticAt.comp
          (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
          (f := fun x : ((E_μ × ℂ) × ℂ) × G1Q => ((x.1.1.1, x.1.1.2 - x.1.2), x.2))
          (hJA ((p.1.1.1, p.1.1.2 - p.1.2), p.2) ⟨hSub_map p.1 hp.1, hp.2⟩)
          (((hSub_ana p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd)
      have hχInv_pt : ∀ p : (E_μ × ℂ) × G1ModPt, p ∈ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 →
          χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := fun p hp =>
        ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) p.2.1 hp.2.1).2
      have hPsiInv_ana : ∀ p : (E_μ × ℂ) × G1ModPt, p ∈ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 →
          AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt =>
            (x.1.1, (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2))) p := by
        intro p hp
        have hq'V2 : χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := hχInv_pt p hp
        have hq'VB : χInv p.1.1 p.1.2 p.2.1 ∈ V_B := hV3B (hV23 hq'V2)
        have hχI_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => χInv x.1.1 x.1.2 x.2.1) p :=
          AnalyticAt.pi fun k =>
            AnalyticAt.comp
              (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
              (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
              (hχInvA k (p.1, p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hV1B hp.2.1⟩)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
        have hlam_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1)) p :=
          AnalyticAt.comp
            (g := fun q : (E_μ × ℂ) × G1Q => lam q.1.1 q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, χInv x.1.1 x.1.2 x.2.1))
            (hlamA (p.1, χInv p.1.1 p.1.2 p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hq'VB⟩)
            (analyticAt_fst.prod hχI_at)
        have hlam_ne : lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).1
        exact (analyticAt_fst.comp analyticAt_fst).prod
          (hχI_at.prod ((hlam_at.inv hlam_ne).mul (analyticAt_snd.comp analyticAt_snd)))
      have hnt_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => ntilde p.1 r p.2.1 p.2.2) ((S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1) := by
        intro r p hp
        have hq'V2 : χInv p.1.1 p.1.2 p.2.1 ∈ V_2 := hχInv_pt p hp
        have hq'VB : χInv p.1.1 p.1.2 p.2.1 ∈ V_B := hV3B (hV23 hq'V2)
        have hχI_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => χInv x.1.1 x.1.2 x.2.1) p :=
          AnalyticAt.pi fun k =>
            AnalyticAt.comp
              (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
              (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, x.2.1))
              (hχInvA k (p.1, p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hV1B hp.2.1⟩)
              (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
        have hJ_at : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1)) p :=
          AnalyticAt.comp
            (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => (x.1, χInv x.1.1 x.1.2 x.2.1))
            (hJA (p.1, χInv p.1.1 p.1.2 p.2.1) ⟨⟨hp.1.1, hBa_sub hp.1.2⟩, hq'VB⟩)
            (analyticAt_fst.prod hχI_at)
        have hJ_ne : J p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).2.1
        have hlam_ne : lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1) ≠ 0 :=
          ((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) _ hq'VB).1
        have hn_at : AnalyticAt ℂ
            (fun x : (E_μ × ℂ) × G1ModPt =>
              n x.1.1 r (χInv x.1.1 x.1.2 x.2.1) ((lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)) p :=
          AnalyticAt.comp
            (g := fun q : E_μ × G1ModPt => n q.1 r q.2.1 q.2.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt =>
              (x.1.1, (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)))
            (hn_joint r (p.1.1, (χInv p.1.1 p.1.2 p.2.1, (lam p.1.1 p.1.2 (χInv p.1.1 p.1.2 p.2.1))⁻¹ * p.2.2))
              ⟨hp.1.1, hq'V2, mul_ne_zero (inv_ne_zero hlam_ne) hp.2.2⟩)
            (hPsiInv_ana p hp)
        exact (hJ_at.inv hJ_ne).mul hn_at
      have hW_joint := hG2b.2.2.1 (E_μ × ℂ) (S_μ ×ˢ B_a) D_rev V_1 V_B rZ rTheta
        B_rev χ_rev χInv_rev lam_rev J_rev ntilde
        (hS.prod hBa_open) hDrev_open hDrev_star hV1 hVB hrZ hrTheta
        hBA_rev hχA_rev hχInvA_rev hlamA_rev hJA_rev
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.1)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.2.2)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).1)
        (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).2.1)
        hnt_joint
      have hEq_on_Ba : ∀ r : ℕ, Set.EqOn
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
          (fun p : (E_μ × ℂ) × G1ModPt =>
            g2InteractionPrefix (B_rev p.1) (χ_rev p.1) (χInv_rev p.1) (lam_rev p.1) (J_rev p.1) (ntilde p.1)
              r r p.1.2 p.2)
          ((S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1) := fun r p hp =>
        sg3SInv_eq_Wtilde hG2b hDaConv (hFlow1 p.1.1 hp.1.1) (hBa_sub hp.1.2) (hV12.trans hV23)
          (fun q hq => hV23 (((hFlow1 p.1.1 hp.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.1.2 (hBa_sub hp.1.2) q hq).2))
          (n p.1.1) r p.2 hp.2
      refine ⟨δ, hδ_pos, hBa_sub, fun r p hp => ?_, fun K_μ K_W1 hKμ hKμS hKW1 hKW1sub => ?_⟩
      · have hdiag : AnalyticAt ℂ (fun x : (E_μ × ℂ) × G1ModPt => ((x.1, x.1.2), x.2)) p :=
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
        have hW_at : AnalyticAt ℂ
            (fun x : (E_μ × ℂ) × G1ModPt =>
              g2InteractionPrefix (B_rev x.1) (χ_rev x.1) (χInv_rev x.1) (lam_rev x.1) (J_rev x.1) (ntilde x.1)
                r r x.1.2 x.2) p :=
          AnalyticAt.comp
            (g := fun q : ((E_μ × ℂ) × ℂ) × G1ModPt =>
              g2InteractionPrefix (B_rev q.1.1) (χ_rev q.1.1) (χInv_rev q.1.1) (lam_rev q.1.1) (J_rev q.1.1)
                (ntilde q.1.1) r r q.1.2 q.2)
            (f := fun x : (E_μ × ℂ) × G1ModPt => ((x.1, x.1.2), x.2))
            (hW_joint r ((p.1, p.1.2), p.2) ⟨⟨hp.1, hBa_Drev hp.1.2⟩, hp.2⟩) hdiag
        exact hW_at.congr (Filter.eventuallyEq_of_mem
          (((hS.prod hBa_open).prod (sg3ConeDom_isOpen hV1)).mem_nhds hp)
          fun x hx => (hEq_on_Ba r hx).symm)
      · let K_b : Set ℂ := Metric.closedBall a0 (δ / 2)
        have hKb_comp : IsCompact K_b := isCompact_closedBall a0 (δ / 2)
        have hKb_Ba : K_b ⊆ B_a := Metric.closedBall_subset_ball (half_lt_self hδ_pos)
        let K_u : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K_b)
        have hKu_comp : IsCompact K_u :=
          (isCompact_Icc.prod hKb_comp).image ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
        have hKu_Drev : K_u ⊆ D_rev := by
          rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩
          refine ⟨s, hs, ?_⟩
          have heq : (s : ℂ) * b - (s : ℂ) * a0 = (s : ℂ) * (b - a0) := by ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          have hble : ‖b - a0‖ ≤ δ / 2 := by simpa [K_b, Metric.mem_closedBall, dist_eq_norm] using hb
          calc s * ‖b - a0‖ ≤ 1 * (δ / 2) := mul_le_mul hs.2 hble (norm_nonneg _) zero_le_one
            _ < δ := by linarith
        have hKu_star : ∀ u ∈ K_u, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * u ∈ K_u := by
          rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩ t ht
          refine ⟨(t * s, b), ⟨⟨mul_nonneg ht.1 hs.1, (mul_le_mul ht.2 hs.2 hs.1 zero_le_one).trans_eq (one_mul 1)⟩, hb⟩, ?_⟩
          push_cast; ring
        have hKb_Ku : K_b ⊆ K_u := fun b hb => ⟨(1, b), ⟨⟨zero_le_one, le_rfl⟩, hb⟩, by simp⟩
        have hBrev_ana : ∀ p ∈ S_μ ×ˢ B_a, ∀ u ∈ D_rev, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (B_rev p u) := by
          intro p hp u hu
          have hb := (hB_skew p.1 hp.1 (p.2 - u) (hδ_sub p.2 hp.2 u hu)).1
          refine ⟨fun deg hd q hq => by unfold B_rev g2RevOp f1ZSmul; rw [hb.1 deg hd q hq, mul_zero],
            hb.2.1, hb.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
          · refine ⟨fun q hq => analyticAt_const.mul ((hb.2.2.2.1 r).1 q hq), fun q hq c hc => ?_⟩
            unfold f1Piece f1ToDrop B_rev g2RevOp f1ZSmul
            have hh := (hb.2.2.2.1 r).2 q hq c hc; unfold f1Piece f1ToDrop at hh; rw [hh]; ring
          · obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hb.2.2.2.2 K hK hKU
            exact ⟨M0, A0, hM0, hA0, fun r q hq => by
              unfold f1ToDrop B_rev g2RevOp f1ZSmul; rw [norm_mul, norm_neg, norm_one, one_mul]; exact hbd r q hq⟩
        have hBrev_gev : ∀ (K_p : Set (E_μ × ℂ)) (K_u' : Set ℂ) (K_U : Set F1PhasePt),
            IsCompact K_p → K_p ⊆ S_μ ×ˢ B_a → IsCompact K_u' → K_u' ⊆ D_rev →
            IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
            ∃ M A : ℝ, f1DropHasUniformGevrey (K_p ×ˢ K_u') K_U (fun x => f1ToDrop 1 (B_rev x.1 x.2)) M A := by
          intro K_p K_u' K_U hKp hKpS hKu' hKu'D hKU hKUU
          let K_μ1 := Prod.fst '' K_p
          let K_a1 := (fun x : (E_μ × ℂ) × ℂ => x.1.2 - x.2) '' (K_p ×ˢ K_u')
          have hKμ1 : IsCompact K_μ1 := hKp.image continuous_fst
          have hKμ1S : K_μ1 ⊆ S_μ := by rintro _ ⟨p, hp, rfl⟩; exact (hKpS hp).1
          have hKa1 : IsCompact K_a1 :=
            (hKp.prod hKu').image ((continuous_snd.comp continuous_fst).sub continuous_snd)
          have hKa1D : K_a1 ⊆ D_a := by rintro _ ⟨⟨p, u⟩, ⟨hp, hu⟩, rfl⟩; exact hδ_sub p.2 (hKpS hp).2 u (hKu'D hu)
          obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hB_gev K_μ1 K_a1 K_U hKμ1 hKμ1S hKa1 hKa1D hKU hKUU
          refine ⟨M0, A0, hM0, hA0, fun x hx => ⟨hM0, hA0, fun l q hq => ?_⟩⟩
          have h1 := (hbd (x.1.1, x.1.2 - x.2) ⟨⟨x.1, hx.1, rfl⟩, ⟨x, hx, rfl⟩⟩).2.2 l q hq
          unfold f1ToDrop B_rev g2RevOp f1ZSmul; rw [norm_mul, norm_neg, norm_one, one_mul]; exact h1
        have hnt_gev : ∀ (K_p : Set (E_μ × ℂ)) (K_W' : Set G1ModPt),
            IsCompact K_p → K_p ⊆ S_μ ×ˢ B_a → IsCompact K_W' → K_W' ⊆ g1ConeDom V_1 →
            ∃ M A : ℝ, g1ModHasUniformGevrey K_p K_W' ntilde M A := by
          intro K_p K_W' hKp hKpS hKW' hKW'sub
          let K_all := K_p ×ˢ K_W'
          have hKall : IsCompact K_all := hKp.prod hKW'
          have hKall_sub : K_all ⊆ (S_μ ×ˢ B_a) ×ˢ g1ConeDom V_1 := Set.prod_mono hKpS hKW'sub
          by_cases hKne : K_all.Nonempty
          · let K_μ1 := Prod.fst '' K_p
            let Φ2 : (E_μ × ℂ) × G1ModPt → G1ModPt :=
              fun x => (χInv x.1.1 x.1.2 x.2.1, (lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹ * x.2.2)
            have hΦ2_cont : ContinuousOn Φ2 K_all := fun x hx =>
              (analyticAt_snd.comp (hPsiInv_ana x (hKall_sub hx))).continuousAt.continuousWithinAt
            have hKW2 : IsCompact (Φ2 '' K_all) := hKall.image_of_continuousOn hΦ2_cont
            have hKW2_sub : Φ2 '' K_all ⊆ g1ConeDom V_2 := by
              rintro _ ⟨x, hx, rfl⟩
              have hxs := hKall_sub hx
              have hq'V2 := hχInv_pt x hxs
              have hlamne : lam x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1) ≠ 0 :=
                ((hFlow1 x.1.1 hxs.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1.2 (hBa_sub hxs.1.2) _ (hV3B (hV23 hq'V2))).1
              exact ⟨hq'V2, mul_ne_zero (inv_ne_zero hlamne) hxs.2.2⟩
            obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hn_gev K_μ1 (Φ2 '' K_all) (hKp.image continuous_fst)
              (by rintro _ ⟨p, hp, rfl⟩; exact (hKpS hp).1) hKW2 hKW2_sub
            have hJinv_raw : ContinuousOn
                (fun x : (E_μ × ℂ) × G1ModPt => (J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹) K_all := by
              intro x hx
              have hxs := hKall_sub hx
              have hq'VB : χInv x.1.1 x.1.2 x.2.1 ∈ V_B := hV3B (hV23 (hχInv_pt x hxs))
              have hχI_at : AnalyticAt ℂ (fun y : (E_μ × ℂ) × G1ModPt => χInv y.1.1 y.1.2 y.2.1) x :=
                AnalyticAt.pi fun k =>
                  AnalyticAt.comp
                    (g := fun q : (E_μ × ℂ) × G1Q => χInv q.1.1 q.1.2 q.2 k)
                    (f := fun y : (E_μ × ℂ) × G1ModPt => (y.1, y.2.1))
                    (hχInvA k (x.1, x.2.1) ⟨⟨hxs.1.1, hBa_sub hxs.1.2⟩, hV1B hxs.2.1⟩)
                    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
              have hJ_at : AnalyticAt ℂ (fun y : (E_μ × ℂ) × G1ModPt => J y.1.1 y.1.2 (χInv y.1.1 y.1.2 y.2.1)) x :=
                AnalyticAt.comp
                  (g := fun q : (E_μ × ℂ) × G1Q => J q.1.1 q.1.2 q.2)
                  (f := fun y : (E_μ × ℂ) × G1ModPt => (y.1, χInv y.1.1 y.1.2 y.2.1))
                  (hJA (x.1, χInv x.1.1 x.1.2 x.2.1) ⟨⟨hxs.1.1, hBa_sub hxs.1.2⟩, hq'VB⟩)
                  (analyticAt_fst.prod hχI_at)
              have hJ_ne : J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1) ≠ 0 :=
                ((hFlow1 x.1.1 hxs.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x.1.2 (hBa_sub hxs.1.2) _ hq'VB).2.1
              exact (hJ_at.inv hJ_ne).continuousAt.continuousWithinAt
            have hJinv_cont : ContinuousOn
                (fun x : (E_μ × ℂ) × G1ModPt => ‖(J x.1.1 x.1.2 (χInv x.1.1 x.1.2 x.2.1))⁻¹‖) K_all :=
              hJinv_raw.norm
            obtain ⟨xMax, _, hxMax⟩ := hKall.exists_isMaxOn hKne hJinv_cont
            let C_J : ℝ := ‖(J xMax.1.1 xMax.1.2 (χInv xMax.1.1 xMax.1.2 xMax.2.1))⁻¹‖
            have hCM : 0 ≤ C_J * M0 := by positivity
            refine ⟨C_J * M0, A0, hCM, hA0, fun p hp => ⟨hCM, hA0, fun r qt hqt => ?_⟩⟩
            unfold ntilde g2HalfFormPullInv g1ModPiece; dsimp only
            rw [norm_mul]
            have hJle : ‖(J p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹‖ ≤ C_J := hxMax (a := (p, qt)) ⟨hp, hqt⟩
            calc ‖(J p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹‖ * ‖n p.1 r (χInv p.1 p.2 qt.1) ((lam p.1 p.2 (χInv p.1 p.2 qt.1))⁻¹ * qt.2)‖
                ≤ C_J * (M0 * A0 ^ r * (r.factorial : ℝ)) :=
                  mul_le_mul hJle
                    ((hbd p.1 ⟨p, hp, rfl⟩).2.2 r (Φ2 (p, qt)) ⟨(p, qt), ⟨hp, hqt⟩, rfl⟩)
                    (norm_nonneg _) (norm_nonneg _)
              _ = C_J * M0 * A0 ^ r * (r.factorial : ℝ) := by ring
          · rw [Set.not_nonempty_iff_eq_empty] at hKne
            exact ⟨0, 1, le_rfl, zero_lt_one, fun p hp => ⟨le_rfl, zero_lt_one, fun _ qt hqt =>
              False.elim (by have hmem : (p, qt) ∈ K_all := ⟨hp, hqt⟩; rw [hKne] at hmem; exact hmem)⟩⟩
        obtain ⟨M', A', hM', hA', hbd⟩ := hG2b.2.2.2.2 (E_μ × ℂ) (S_μ ×ˢ B_a) D_rev V_1 V_B rZ rTheta
          B_rev χ_rev χInv_rev lam_rev J_rev ntilde (K_μ ×ˢ K_b) K_u K_W1
          (hS.prod hBa_open) hDrev_open hDrev_star hV1 hVB hrZ hrTheta
          hBrev_ana hBA_rev hBrev_gev hχA_rev hχInvA_rev hlamA_rev hJA_rev
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.1)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q (hV23 (hV12 hq))).2.2.2)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).1)
          (fun p hp u hu q hq => ((hFlow1 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hδ_sub p.2 hp.2 u hu) q hq).2.1)
          hnt_joint hnt_gev (hKμ.prod hKb_comp) (Set.prod_mono hKμS hKb_Ba) hKu_comp hKu_Drev hKu_star hKW1 hKW1sub
        refine ⟨M', A', hM', hA', fun p hp => ⟨hM', hA', fun r qt hqt => ?_⟩⟩
        have hEq := hEq_on_Ba r (x := (p, qt)) ⟨⟨hKμS hp.1, hKb_Ba hp.2⟩, hKW1sub hqt⟩
        dsimp only at hEq ⊢
        rw [hEq]
        exact (hbd (p, p.2) ⟨hp, hKb_Ku hp.2⟩).2.2 r qt hqt
    refine ⟨fun r p hp => ?_, fun K_μ K_a K_W1 hKμ hKμS hKa hKaD hKW1 hKW1sub => ?_⟩
    · obtain ⟨δ, hδ_pos, _, hA_loc, _⟩ := hLocal p.1.2 hp.1.2
      exact hA_loc r p ⟨⟨hp.1.1, Metric.mem_ball_self hδ_pos⟩, hp.2⟩
    · by_cases hKane : K_a.Nonempty
      · choose δ hδ_pos _ _ hGev_loc using fun a : K_a => hLocal a.1 (hKaD a.2)
        have hcov : K_a ⊆ ⋃ a : K_a, Metric.ball a.1 (δ a / 2) := fun a ha =>
          Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨a, ha⟩))⟩
        obtain ⟨t, ht⟩ := hKa.elim_finite_subcover (fun a : K_a => Metric.ball a.1 (δ a / 2))
          (fun _ => Metric.isOpen_ball) hcov
        have ht_ne : t.Nonempty := by
          obtain ⟨a0, ha0⟩ := hKane
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hmem := ht ha0; simp [hemp] at hmem
        choose M_t A_t hMA_t using fun a : K_a => hGev_loc a K_μ K_W1 hKμ hKμS hKW1 hKW1sub
        let Mmax : ℝ := t.sup' ht_ne M_t
        let Amax : ℝ := t.sup' ht_ne A_t
        obtain ⟨a_wit, ha_wit⟩ := ht_ne
        have hM0 : 0 ≤ Mmax := (hMA_t a_wit).1.trans (Finset.le_sup' M_t ha_wit)
        have hA0 : 0 < Amax := lt_of_lt_of_le (hMA_t a_wit).2.1 (Finset.le_sup' A_t ha_wit)
        refine ⟨Mmax, Amax, hM0, hA0, fun p hp => ⟨hM0, hA0, fun r qt hqt => ?_⟩⟩
        have hmem := ht hp.2
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨a, hat, haball⟩ := hmem
        have hbd := ((hMA_t a).2.2 p ⟨hp.1, Metric.ball_subset_closedBall haball⟩).2.2 r qt hqt
        have hMa : M_t a ≤ Mmax := Finset.le_sup' M_t hat
        have hAa : A_t a ≤ Amax := Finset.le_sup' A_t hat
        have hAa0 : 0 ≤ A_t a := le_of_lt (hMA_t a).2.1
        calc ‖g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1) r qt.1 qt.2‖
            ≤ M_t a * (A_t a) ^ r * (r.factorial : ℝ) := hbd
          _ ≤ Mmax * Amax ^ r * (r.factorial : ℝ) := by gcongr
      · rw [Set.not_nonempty_iff_eq_empty] at hKane; subst hKane
        exact ⟨0, 1, le_rfl, zero_lt_one, fun _ hp => False.elim hp.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨fun _ p hp => False.elim (by have h := hp.1.1; rw [hSne] at h; exact h),
      fun _ _ _ _ hKμS _ _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun p hp =>
        False.elim (by have h := hKμS hp.1; rw [hSne] at h; exact h)⟩⟩

theorem S_g_2_reverse_family_uniform_v1_v1
    (hG2b : T_g_2b_inter_engine_v1) :
    T_g_2_reverse_family_uniform_v1 := by
  intro E_μ _ _ _ S_μ D_a V_1 V_2 V_3 V_B rZ rTheta B χ χInv lam J hS hDaConv hrZ hrTheta
    hB_skew hBA hB_gev hFlow1 hχA hχInvA hlamA hJA d n hn_ana hn_joint hn_gev
  exact sg3SInv_joint_and_gevrey hG2b hS hDaConv hrZ hrTheta hB_skew hBA hB_gev
    hFlow1 hχA hχInvA hlamA hJA hn_ana hn_joint hn_gev

end ProjectiveTwistorEinsteinGerms.Cards

end
