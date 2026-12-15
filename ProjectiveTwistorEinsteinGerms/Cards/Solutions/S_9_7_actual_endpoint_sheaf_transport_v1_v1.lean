module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_endpoint_sheaf_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! The proof of the flow sublemma of H.4a is exposed here for a prescribed
flow. The auxiliary lemmas remain private. -/

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne :=
  ⟨fun d hd _ _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hOU, hCU,
   fun r => by
     by_cases hr : r = 0
     · subst hr
       have heq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) :=
         funext fun _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
       refine ⟨by rw [heq]; exact analyticOnNhd_const,
         fun q _ c _ => by simp [heq]⟩
     · have heq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) :=
         funext fun _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
       refine ⟨by rw [heq]; exact analyticOnNhd_const,
         fun q _ c _ => by simp [heq]⟩
   , fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => by
       by_cases hr : r = 0
       · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
       · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩

private lemma h4s_f1ZIsAnalytic_zero {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4s_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      simp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢; rw [h1, h2]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKU
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKU
  refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
  have h1 := (hG1 r q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (by positivity))
  have h2 := (hG2 r q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (by positivity))
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ (M1 + M2) * max A1 A2 ^ r * (r.factorial : ℝ) := by linarith

private lemma h4s_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq lam hlam => by
      have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
      simp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢; rw [h1]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨‖c‖ * M, A, by positivity, hA, fun r q hq => ?_⟩
  change ‖c * f1ToDrop m P r q.1 q.2‖ ≤ _
  rw [norm_mul]
  calc ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

private lemma h4s_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
       (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => hEq (m - r) w hw⟩),
     fun q hq c hc => by
       have h1 := (hP.2.2.2.1 r).2 q hq c hc
       simp only [f1Piece, f1ToDrop] at h1 ⊢
       rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]; exact h1⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
     exact ⟨M, A, hM, hA, fun r q hq => by
       simpa only [f1ToDrop, ← hEq (m - r) q (hKU hq)] using hG r q hq⟩⟩

private lemma h4s_f1ZIsAnalytic_shift_up {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set s : ℕ := (m' - m).toNat
  have hs : m' - (s : ℤ) = m := by omega
  refine ⟨fun d hd q hq => hP.1 d (lt_of_le_of_lt hle hd) q hq, hP.2.1, hP.2.2.1,
    fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hrs : r < s
    · have hgt : m < m' - (r : ℤ) := by omega
      have h0 : ∀ q ∈ U, P (m' - (r : ℤ)) q.1 q.2 = 0 := fun q hq => hP.1 _ hgt q hq
      exact ⟨fun q hq => (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := q)).congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => (h0 w hw).symm⟩),
        fun q hq c hc => by simp only [f1Piece, f1ToDrop, h0 _ (hP.2.2.1 q hq c hc), h0 q hq, mul_zero]⟩
    · have hsub : m' - (r : ℤ) = m - ((r - s : ℕ) : ℤ) := by omega
      have hpiece : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - s) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [hpiece, hsub]; exact hP.2.2.2.1 (r - s)
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max A 1, hM, lt_max_of_lt_right zero_lt_one, fun r q hq => ?_⟩
    by_cases hrs : r < s
    · have hgt : m < m' - (r : ℤ) := by omega
      simp only [f1ToDrop, hP.1 _ hgt q (hKU hq), norm_zero]; positivity
    · have hsub : m' - (r : ℤ) = m - ((r - s : ℕ) : ℤ) := by omega
      have hle_rs : r - s ≤ r := Nat.sub_le r s
      have h1 : ‖f1ToDrop m' P r q.1 q.2‖ ≤ M * A ^ (r - s) * ((r - s).factorial : ℝ) := by
        simpa only [f1ToDrop, hsub] using hG (r - s) q hq
      have h2 : A ^ (r - s) ≤ max A 1 ^ r :=
        (pow_le_pow_left₀ hA.le (le_max_left A 1) (r - s)).trans
          (pow_le_pow_right₀ (le_max_right A 1) hle_rs)
      have h3 : ((r - s).factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hle_rs
      calc ‖f1ToDrop m' P r q.1 q.2‖
          ≤ M * A ^ (r - s) * ((r - s).factorial : ℝ) := h1
        _ ≤ M * max A 1 ^ r * (r.factorial : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hM) h3 (by positivity) (by positivity)

private lemma h4s_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have h1a := h4s_f1ZIsAnalytic_one hP.2.1 hP.2.2.1
  have hdp := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩ ⟨hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2⟩
    ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩).2.2.2
  have htd : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    funext r y p; simp [f1ToDrop, f1ZProd, f1OfDrop]
  exact ⟨fun d hd _ _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], hP.2.1, hP.2.2.1,
    fun r => by rw [htd]; exact hdp.2.2.1 r,
    by rw [htd]; exact hdp.2.2.2⟩

private lemma h4s_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have h1a := h4s_f1ZIsAnalytic_one hP.2.1 hP.2.2.1
  have hda := (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne)
    ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
    ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩).1
  have htd : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    funext r y p; simp [f1ToDrop, f1ZAdjoint, f1OfDrop]
  exact ⟨fun d hd _ _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], hP.2.1, hP.2.2.1,
    fun r => by rw [htd]; exact hda.2.2.1 r,
    by rw [htd]; exact hda.2.2.2⟩

private lemma h4s_f1ZProd_congr {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q1 Q2 : F1ZSym}
    (hOU : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DY i)^[k] f =ᶠ[𝓝 q] (f1DY i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DP i)^[k] f =ᶠ[𝓝 q] (f1DP i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  intro d q hq
  simp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1; congr 1
    · exact hIterP _ _ _ (fun w hw => hP (m - k1) w hw) q hq
    · exact hIterY _ _ _ (fun w hw => hQ (n - k2) w hw) q hq
  · rfl

private lemma h4s_f1ZAdjoint_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m Q) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DY i)^[k] f =ᶠ[𝓝 q] (f1DY i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DP i)^[k] f =ᶠ[𝓝 q] (f1DP i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]; split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    exact hIterP _ _ _ (fun w hw => hIterY _ _ _ (fun z hz => by
      have hzn : (z.1, -z.2) ∈ U := by simpa using hCU z hz (-1) (by norm_num)
      exact hPQ (m - r') (z.1, -z.2) hzn) w hw) q hq
  · rfl

private lemma h4s_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : h2FamilyIsAnalytic m Ω U F) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (F μ) (G μ)) :
    h2FamilyIsAnalytic m Ω U G :=
  ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun μ hμ d hd q hq => (hEq μ hμ d q hq).symm.trans (hF.1.2.2.2.1 μ hμ d hd q hq),
    fun r => ⟨fun p hp => ((hF.1.2.2.2.2 r).1 p hp).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hF.1.1.prod hF.1.2.1).mem_nhds hp,
          fun z hz => hEq z.1 hz.1 (m - r) z.2 hz.2⟩),
      fun μ hμ q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq μ hμ (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hS hSsub hK hKsub => by
     obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSsub hK hKsub
     exact ⟨M, A, hM, hA, fun μ hμ => ⟨(hG μ hμ).1, (hG μ hμ).2.1, fun r q hq => by
       simpa only [f1ToDrop, ← hEq μ (hSsub hμ) (m - r) q (hKsub hq)] using (hG μ hμ).2.2 r q hq⟩⟩⟩

private lemma h4s_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
       ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
     exact ⟨M, A, hM, hA, (hG μ rfl).2.2⟩⟩

private lemma h4s_family_mono_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω1 : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hO1 : IsOpen Ω1) (hsub : Ω1 ⊆ Ω) (hP : h2FamilyIsAnalytic m Ω U P) :
    h2FamilyIsAnalytic m Ω1 U P :=
  ⟨⟨hO1, hP.1.2.1, hP.1.2.2.1, fun μ hμ => hP.1.2.2.2.1 μ (hsub hμ),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono fun _ hp => ⟨hsub hp.1, hp.2⟩,
      fun μ hμ => (hP.1.2.2.2.2 r).2 μ (hsub hμ)⟩⟩,
   fun S K hS hSsub hK hKsub => hP.2 S K hS (hSsub.trans hsub) hK hKsub⟩

private lemma h4s_stalk_linear_ext
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {Qt : ℤ → F1ZSym → F1ZSym}
    (hwd : ∀ q ∈ D_tgt, ∀ (m1 m2 : ℤ) (V1 V2 W : Set F1PhasePt) (P1 P2 : F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ D_src → Φ q ∈ V1 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ D_src → Φ q ∈ V2 →
      IsOpen W → Φ q ∈ W → W ⊆ V1 ∩ V2 →
      f1ZIsAnalytic m1 V1 P1 → f1ZIsAnalytic m2 V2 P2 → f1ZEqOn W P1 P2 →
      ∀ d : ℤ, Qt m1 P1 d q.1 q.2 = Qt m2 P2 d q.1 q.2)
    (hlin : ∀ q ∈ D_tgt, ∀ (m : ℤ) (V : Set F1PhasePt) (c : ℂ) (P1 P2 : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V →
      f1ZIsAnalytic m V P1 → f1ZIsAnalytic m V P2 →
      (∀ d : ℤ, Qt m (f1ZAdd P1 P2) d q.1 q.2 = Qt m P1 d q.1 q.2 + Qt m P2 d q.1 q.2) ∧
      (∀ d : ℤ, Qt m (f1ZSmul c P1) d q.1 q.2 = c * Qt m P1 d q.1 q.2)) :
    ∃ φ : F1ZSym → F1ZSym,
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        V_tgt ⊆ D_tgt → Set.MapsTo Φ V_tgt V_src →
        (∀ P Q, f1ZEqOn V_src P Q → f1ZEqOn V_tgt (φ P) (φ Q)) ∧
        (∀ P Q, f1ZEqOn V_tgt (φ (f1ZAdd P Q)) (f1ZAdd (φ P) (φ Q))) ∧
        (∀ c P, f1ZEqOn V_tgt (φ (f1ZSmul c P)) (f1ZSmul c (φ P))) ∧
        (∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (φ P) (Qt m P))) := by
  classical
  have hpt : ∀ (q : F1PhasePt), q ∈ D_tgt → ∃ T : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
      (∀ (W : Set F1PhasePt) (P Q : F1ZSym), IsOpen W → Φ q ∈ W → f1ZEqOn W P Q → T P = T Q) ∧
      (∀ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P →
        ∀ d : ℤ, T P d = Qt m P d q.1 q.2) := by
    intro q hq
    by_cases hexV : ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V
    · obtain ⟨V0, hOV0, hCV0, hV0D, hqV0⟩ := hexV
      let N : Submodule ℂ F1ZSym :=
        { carrier := {P : F1ZSym | ∃ W : Set F1PhasePt, IsOpen W ∧ Φ q ∈ W ∧ f1ZEqOn W P f1ZZero}
          zero_mem' := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
          add_mem' := by
            rintro P1 P2 ⟨W1, hO1, hq1, h1⟩ ⟨W2, hO2, hq2, h2⟩
            exact ⟨W1 ∩ W2, hO1.inter hO2, ⟨hq1, hq2⟩, fun d z hz => by
              change P1 d z.1 z.2 + P2 d z.1 z.2 = 0
              rw [h1 d z hz.1, h2 d z hz.2]; simp [f1ZZero]⟩
          smul_mem' := by
            rintro c P ⟨W, hOW, hqW, hP⟩
            exact ⟨W, hOW, hqW, fun d z hz => by
              change c * P d z.1 z.2 = 0; rw [hP d z hz]; simp [f1ZZero]⟩ }
      let π : F1ZSym →ₗ[ℂ] (F1ZSym ⧸ N) := N.mkQ
      let S : Submodule ℂ (F1ZSym ⧸ N) :=
        { carrier := {x | ∃ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
            IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V ∧ f1ZIsAnalytic m V P ∧ π P = x}
          zero_mem' := ⟨0, V0, f1ZZero, hOV0, hCV0, hV0D, hqV0, h4s_f1ZIsAnalytic_zero hOV0 hCV0 0,
            map_zero π⟩
          add_mem' := by
            rintro x1 x2 ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, rfl⟩
              ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, rfl⟩
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            let M := max m1 m2
            have hP1' := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            exact ⟨M, V, f1ZAdd P1 P2, hOV, hCV, Set.inter_subset_left.trans hS1, ⟨hq1, hq2⟩,
              h4s_f1ZIsAnalytic_add hP1' hP2', map_add π P1 P2⟩
          smul_mem' := by
            rintro c x ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
            exact ⟨m, V, f1ZSmul c P, hOV, hCV, hSV, hqV, h4s_f1ZIsAnalytic_smul c hP,
              map_smul π c P⟩ }
      have hwdS : ∀ (x : S) (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
          IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P → π P = x.1 →
          ∀ d : ℤ, Qt (Classical.choose x.2) (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2)))
            d q.1 q.2 = Qt m P d q.1 q.2 := by
        intro x m V P hOV hCV hSV hqV hP hπ d
        set m0 := Classical.choose x.2
        set V0' := Classical.choose (Classical.choose_spec x.2)
        set P0 := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        obtain ⟨hO0', hC0', hS0', hq0', hP0, hπ0⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
        have hsub0 : P0 - P ∈ N := (Submodule.Quotient.eq N).mp (hπ0.trans hπ.symm)
        obtain ⟨W0, hOW0, hqW0, hW0z⟩ := hsub0
        let W := W0 ∩ (V0' ∩ V)
        exact hwd q hq m0 m V0' V W P0 P hO0' hC0' hS0' hq0' hOV hCV hSV hqV
          (hOW0.inter (hO0'.inter hOV)) ⟨hqW0, hq0', hqV⟩ Set.inter_subset_right hP0 hP
          (fun k z hz => sub_eq_zero.mp (hW0z k z hz.1)) d
      let T0 : S →ₗ[ℂ] (ℤ → ℂ) :=
        { toFun := fun x d =>
            Qt (Classical.choose x.2)
              (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))) d q.1 q.2
          map_add' := fun x1 x2 => by
            obtain ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, hπ1⟩ := x1.2
            obtain ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, hπ2⟩ := x2.2
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            have hSV : V ⊆ D_src := Set.inter_subset_left.trans hS1
            have hqV : Φ q ∈ V := ⟨hq1, hq2⟩
            let M := max m1 m2
            have hP1' := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            funext d
            have hπsum : π (f1ZAdd P1 P2) = (x1 + x2).1 := by
              change π (P1 + P2) = x1.1 + x2.1; rw [map_add, hπ1, hπ2]
            rw [hwdS (x1 + x2) M V (f1ZAdd P1 P2) hOV hCV hSV hqV
              (h4s_f1ZIsAnalytic_add hP1' hP2') hπsum d,
              (hlin q hq M V 1 P1 P2 hOV hCV hSV hqV hP1' hP2').1 d]
            change Qt M P1 d q.1 q.2 + Qt M P2 d q.1 q.2 =
              Qt _ _ d q.1 q.2 + Qt _ _ d q.1 q.2
            rw [hwdS x1 M V P1 hOV hCV hSV hqV hP1' hπ1 d,
              hwdS x2 M V P2 hOV hCV hSV hqV hP2' hπ2 d]
          map_smul' := fun c x => by
            obtain ⟨m, V, P, hOV, hCV, hSV, hqV, hP, hπ⟩ := x.2
            funext d
            have hπsm : π (f1ZSmul c P) = (c • x).1 := by
              change π (c • P) = c • x.1; rw [map_smul, hπ]
            rw [hwdS (c • x) m V (f1ZSmul c P) hOV hCV hSV hqV (h4s_f1ZIsAnalytic_smul c hP) hπsm d,
              (hlin q hq m V c P P hOV hCV hSV hqV hP hP).2 d]
            change c * Qt m P d q.1 q.2 = c * Qt _ _ d q.1 q.2
            rw [hwdS x m V P hOV hCV hSV hqV hP hπ d] }
      obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
      let T : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := (T0.comp (Submodule.projectionOnto S Rcomp hRcomp)).comp π
      refine ⟨T, fun W P Q hOW hqW hPQ => ?_, fun m V P hOV hCV hSV hqV hP d => ?_⟩
      · have hπeq : π P = π Q := (Submodule.Quotient.eq N).mpr
          ⟨W, hOW, hqW, fun d z hz => by
            change P d z.1 z.2 - Q d z.1 z.2 = 0
            exact sub_eq_zero.mpr (hPQ d z hz)⟩
        simp only [T, LinearMap.comp_apply, hπeq]
      · have hmem : π P ∈ S := ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
        simp only [T, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_left hRcomp ⟨π P, hmem⟩]
        exact hwdS ⟨π P, hmem⟩ m V P hOV hCV hSV hqV hP rfl d
    · refine ⟨0, fun _ _ _ _ _ _ => rfl, fun m V P hOV hCV hSV hqV _ _ =>
        (hexV ⟨V, hOV, hCV, hSV, hqV⟩).elim⟩
  choose T hTloc hTeq using fun q : D_tgt => hpt q.1 q.2
  let φ : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ D_tgt then T ⟨(y, p), h⟩ P d else 0
  refine ⟨φ, fun V_src V_tgt hOs hCs hSs hSt hMaps => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro P Q hPQ d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact congrFun (hTloc ⟨q, hSt hq⟩ V_src P Q hOs (hMaps hq) hPQ) d
  · intro P Q d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZAdd]
    change T ⟨q, hSt hq⟩ (P + Q) d = T ⟨q, hSt hq⟩ P d + T ⟨q, hSt hq⟩ Q d
    rw [map_add]; rfl
  · intro c P d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZSmul]
    change T ⟨q, hSt hq⟩ (c • P) d = c * T ⟨q, hSt hq⟩ P d
    rw [map_smul]; rfl
  · intro m P hP d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact hTeq ⟨q, hSt hq⟩ m V_src P hOs hCs hSs (hMaps hq) hP d

private def s4DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s4DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s4DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s4DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s4DirD v f) (s4DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s4DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s4DirD v)^[n] f) ((s4DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    exact ih (s4DirD_congr v hU hfg) hq

private theorem s4IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s4DirD_iter_congr (s4DirY 2) (α 2) hU
    (s4DirD_iter_congr (s4DirY 1) (α 1) hU (s4DirD_iter_congr (s4DirY 0) (α 0) hU hfg))

private theorem s4IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s4DirD_iter_congr (s4DirP 2) (β 2) hU
    (s4DirD_iter_congr (s4DirP 1) (β 1) hU (s4DirD_iter_congr (s4DirP 0) (β 0) hU hfg))

private theorem s4IterYP_congr (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f4IterYP α β f) (f4IterYP α β g) U :=
  s4IterP_congr β hU (s4IterY_congr α hU hfg)

private theorem s4WeylInteractPrefix_stab (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (r k : ℕ) (hkr : k ≤ r) (t : ℂ) (y p : F1Coord) :
    f4WeylInteractPrefix B Φ Ψ P r t k y p = f4WeylInteractPrefix B Φ Ψ P k t k y p := by
  induction r with
  | zero => rcases Nat.le_zero.mp hkr with rfl; rfl
  | succ r ih =>
    by_cases hle : k ≤ r
    · conv_lhs => unfold f4WeylInteractPrefix
      dsimp only
      rw [ite_eq_left hle]
      exact ih hle
    · have hk : k = r + 1 := by omega
      subst hk; rfl

private theorem s4WeylConv_congr (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {P Q : F1DropSym}
    (hEq : ∀ r : ℕ, Set.EqOn (f1Piece P r) (f1Piece Q r) U) (k : ℕ) :
    Set.EqOn (f1Piece (f1DropWeylConv c P) k) (f1Piece (f1DropWeylConv c Q) k) U := by
  intro q hq
  unfold f1Piece f1DropWeylConv f1MultiSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only
  rw [s4IterP_congr _ hU (s4IterY_congr _ hU (hEq r)) hq]

/-- Sheaf locality of `f4WeylInteract`: depends only on the germ of `P` in any open `W ⊆ U_src`. -/
private theorem s4WeylInteract_local
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big W : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P P' : F1DropSym} {μ : E}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hμ : μ ∈ Ω_μ) (hW : IsOpen W) (hWU : W ⊆ U_src)
    (hEq : ∀ r : ℕ, Set.EqOn (f1Piece P r) (f1Piece P' r) W) :
    ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ W,
      f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P t r z.1 z.2 =
        f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P' t r z.1 z.2 := by
  have ⟨hDt, _, _, _, _, _, hUbig, _, _, _, _, hΦana, _, _, hΨbig, _, _, _, _, _⟩ := hFlow
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro t _ z hz
      simpa [f1Piece, f4WeylInteract, f4WeylInteractPrefix] using hEq 0 hz
    | succ r =>
      intro t ht z hz
      unfold f4WeylInteract
      conv_lhs => unfold f4WeylInteractPrefix
      conv_rhs => unfold f4WeylInteractPrefix
      dsimp only
      simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte]
      rw [show P (r + 1) z.1 z.2 = P' (r + 1) z.1 z.2 from hEq (r + 1) hz]
      apply congrArg (fun w => P' (r + 1) z.1 z.2 + w)
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
      apply congrArg (fun w => t * w)
      refine Finset.sum_congr rfl fun Δ hΔ => ?_
      have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
      unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      dsimp only; congr 1
      -- Both pullbacks agree on the open neighborhood `{q ∈ U_big | Φ (s*t) μ q ∈ W}` of `Ψ (s*t) μ z`!
      let V : Set F1PhasePt := {q ∈ U_big | Φ ((s : ℂ) * t) μ q ∈ W}
      have hΦcont : ContinuousOn (Φ ((s : ℂ) * t) μ) U_big := fun q hq =>
        ((hΦana (((s : ℂ) * t), μ, q) ⟨hst, hμ, hq⟩).comp (f := fun u : F1PhasePt => (((s : ℂ) * t), μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
      have hVopen : IsOpen V := hΦcont.isOpen_inter_preimage hUbig hW
      have hqV : Ψ ((s : ℂ) * t) μ z ∈ V :=
        ⟨(hΨbig ((s : ℂ) * t) hst μ hμ z (hWU hz)).1, by rw [(hΨbig ((s : ℂ) * t) hst μ hμ z (hWU hz)).2]; exact hz⟩
      refine s4IterYP_congr _ _ hVopen (fun q hq => ?_) hqV
      have hle : r + 1 - Δ ≤ r := by omega
      unfold f1Piece
      rw [s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) hle,
          s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) hle]
      exact ih (r + 1 - Δ) (by omega) ((s : ℂ) * t) hst (Φ ((s : ℂ) * t) μ q) hq.2

/-- At a fixed endpoint the coefficient depends on the input germ at its
image. The target point need not stay over the same source at other times. -/
private lemma transport_endpoint_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {U_src U_big W : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1ZSym} {t : ℂ} {μ : E} {m : ℤ} {P P' : F1ZSym} {q : F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω U_src ∅ U_big H Φ Ψ)
    (ht : t ∈ D_t) (hμ : μ ∈ Ω) (hW : IsOpen W) (hWU : W ⊆ U_src)
    (hq : q ∈ U_big) (hΦq : Φ t μ q ∈ W) (hEq : f1ZEqOn W P P') (d : ℤ) :
    f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
      m P t d q.1 q.2 =
    f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
      m P' t d q.1 q.2 := by
  let BW := fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ))
  have ⟨_, _, _, _, _, _, hUbig, _, _, _, _, hΦana, _⟩ := hFlow
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · rw [ite_eq_left hdm, ite_eq_left hdm]
    set k := (m - d).toNat
    have hPW_eq : ∀ r : ℕ, EqOn (f1Piece (f1NormalToWeyl (f1ToDrop m P)) r)
        (f1Piece (f1NormalToWeyl (f1ToDrop m P')) r) W := fun r =>
      s4WeylConv_congr _ hW (fun l w hw => hEq (m - (l : ℤ)) w hw) r
    have hV_eq : ∀ r : ℕ, EqOn (f1Piece (f4WeylInteract BW (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
        (f1NormalToWeyl (f1ToDrop m P)) t) r)
        (f1Piece (f4WeylInteract BW (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
        (f1NormalToWeyl (f1ToDrop m P')) t) r) W := fun r w hw =>
      s4WeylInteract_local (B := fun τ ν => f1NormalToWeyl (f1ToDrop 1 (B τ ν)))
        hFlow hμ hW hWU hPW_eq r t ht w hw
    have hΦcont : ContinuousOn (Φ t μ) U_big := fun w hw =>
      ((hΦana (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
    let V : Set F1PhasePt := {w ∈ U_big | Φ t μ w ∈ W}
    have hVopen : IsOpen V := hΦcont.isOpen_inter_preimage hUbig hW
    have hqV : q ∈ V := ⟨hq, hΦq⟩
    have hT_eq : ∀ r : ℕ, EqOn
        (f1Piece (f4WeylTransport BW (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
          (f1NormalToWeyl (f1ToDrop m P)) t) r)
        (f1Piece (f4WeylTransport BW (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
          (f1NormalToWeyl (f1ToDrop m P')) t) r) V := fun r w hw => hV_eq r hw.2
    exact s4WeylConv_congr _ hVopen hT_eq k hqV
  · rw [ite_eq_right hdm, ite_eq_right hdm]

private lemma h4s_flow_to_sheaf_op
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF6 : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt} {B : ℂ → E → F1ZSym}
    (h1Dt : (1 : ℂ) ∈ D_t)
    (hfl : f4IsClassicalTubeFlow D_t Ω' U_src ∅ U_big H Φ Ψ)
    (hInvBig : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, Φ t μ q ∈ U_src → Ψ t μ (Φ t μ q) = q)
    (hB_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_big (fun x => B x.1 x.2))
    (hB_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) :
    ∃ k : E → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_big (k μ) (Φ 1 μ)) ∧
      (∀ μ ∈ Ω', ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_big → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1)) ∧
      (∀ (Ω1 : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω1 → Ω1 ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_big →
        (∀ μ ∈ Ω1, Set.MapsTo (Φ 1 μ) V_tgt V_src) →
        h2FamilyIsAnalytic m Ω1 V_src P →
        h2FamilyIsAnalytic m Ω1 V_tgt (fun μ => k μ (P μ))) := by
  have hOΩ' : IsOpen Ω' := hfl.2.1
  have hsub_flow : ∀ (V : Set F1PhasePt), IsOpen V → f1IsConic V → V ⊆ U_src →
      f4IsClassicalTubeFlow D_t Ω' V ∅ U_big H Φ Ψ ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, Φ t μ q ∈ V → Ψ t μ (Φ t μ q) = q) := fun V hOV hCV hVs => by
    rcases hfl with ⟨h1, h2, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨⟨h1, h2, hOV, hCV, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10, h11, h12, h13.mono fun _ hp => ⟨hp.1, hp.2.1, hVs hp.2.2⟩,
      fun _ _ _ _ _ h => h.elim, fun t ht μ hμ z hz => h15 t ht μ hμ z (hVs hz),
      h16, fun μ hμ z hz => h17 μ hμ z (hVs hz), h18,
      fun t ht μ hμ z hz => h19 t ht μ hμ z (hVs hz), h20⟩,
      fun t ht μ hμ q hq hΦq => hInvBig t ht μ hμ q hq (hVs hΦq)⟩
  have hQ_f6 : ∀ (V : Set F1PhasePt), IsOpen V → f1IsConic V → V ⊆ U_src →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (m : ℤ) (Ω_e : Set E') (τ : E' → ℂ) (g : E' → E) (W_tgt : Set F1PhasePt) (P : E → F1ZSym),
        IsOpen Ω_e → AnalyticOnNhd ℂ τ Ω_e → AnalyticOnNhd ℂ g Ω_e →
        (∀ y ∈ Ω_e, τ y ∈ D_t ∧ g y ∈ Ω') →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ y ∈ Ω_e, ∀ q ∈ W_tgt, Φ (τ y) (g y) q ∈ V) →
        f4FamilyIsAnalytic m Ω' V P →
        f4FamilyIsAnalytic m Ω_e W_tgt (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
      (∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (W_tgt : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ0 ∈ Ω' →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ q ∈ W_tgt, Φ t0 μ0 q ∈ V) →
        f1ZIsAnalytic m V P →
        f1ZIsAnalytic m W_tgt (Q m μ0 P t0)) ∧
      (∀ (t0 : ℂ) (μ0 : E) (q0 : F1PhasePt),
        t0 ∈ D_t → μ0 ∈ Ω' → q0 ∈ U_big → Φ t0 μ0 q0 ∈ V →
        (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V P →
          ∀ d : ℤ, Q m' μ0 P t0 d q0.1 q0.2 = Q m μ0 P t0 d q0.1 q0.2) ∧
        (∀ d : ℤ, Q 0 μ0 f1ZOne t0 d q0.1 q0.2 = f1ZOne d q0.1 q0.2) ∧
        (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V P1 → f1ZIsAnalytic m V P2 →
          (∀ d : ℤ, Q m μ0 (f1ZAdd P1 P2) t0 d q0.1 q0.2 = f1ZAdd (Q m μ0 P1 t0) (Q m μ0 P2 t0) d q0.1 q0.2) ∧
          (∀ d : ℤ, Q m μ0 (f1ZSmul c P1) t0 d q0.1 q0.2 = f1ZSmul c (Q m μ0 P1 t0) d q0.1 q0.2)) ∧
        (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V P1 → f1ZIsAnalytic n V P2 →
          ∀ d : ℤ, Q (m + n) μ0 (f1ZProd m n P1 P2) t0 d q0.1 q0.2 =
            f1ZProd m n (Q m μ0 P1 t0) (Q n μ0 P2 t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ0)) (f1ZSmul (-1) (B τ μ0))) →
          ∀ d : ℤ, Q m μ0 (f1ZAdjoint m P) t0 d q0.1 q0.2 = f1ZAdjoint m (Q m μ0 P t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          f1Principal m (Q m μ0 P t0) q0 = f4ClassicalPullback (Φ t0 μ0) (f1Principal m P) q0) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          ∀ d : ℤ, d ≤ m →
            HasDerivAt (fun τ => Q m μ0 P τ d q0.1 q0.2)
              (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0)) := fun V hOV hCV hVs =>
    let hfV := hsub_flow V hOV hCV hVs
    hF6.2.2.2.1 E D_t Ω' V U_big H Φ Ψ B hfV.1 hfV.2 hB_fam hB_prin
  have hk_ex : ∀ μ ∈ Ω', ∃ kμ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap U_src U_big kμ (Φ 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_big → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (kμ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1) := by
    intro μ hμ
    let Qt : ℤ → F1ZSym → F1ZSym := fun m P =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1
    obtain ⟨kμ, hkμ⟩ := h4s_stalk_linear_ext (D_src := U_src) (D_tgt := U_big) (Φ := Φ 1 μ) (Qt := Qt)
      (fun q hq m1 m2 V1 V2 W P1 P2 hO1 hC1 hS1 hq1 hO2 hC2 hS2 hq2 hOW hqW hW12 hP1 hP2 hEq d => by
        set M := max m1 m2
        have hF1_q := (hQ_f6 V1 hO1 hC1 hS1).2.2 1 μ q h1Dt hμ hq hq1
        have hF2_q := (hQ_f6 V2 hO2 hC2 hS2).2.2 1 μ q h1Dt hμ hq hq2
        have h1 : Qt m1 P1 d q.1 q.2 = Qt M P1 d q.1 q.2 :=
          (hF1_q.1 m1 M P1 (le_max_left m1 m2) hP1 d).symm
        have h2 : Qt m2 P2 d q.1 q.2 = Qt M P2 d q.1 q.2 :=
          (hF2_q.1 m2 M P2 (le_max_right m1 m2) hP2 d).symm
        -- Conic thickening of W inside V1 ∩ V2
        let Wc : Set F1PhasePt := {z | ∃ c : ℂ, c ≠ 0 ∧ (z.1, c • z.2) ∈ W}
        have hOWc : IsOpen Wc := by
          rw [isOpen_iff_forall_mem_open]; rintro z ⟨c, hc, hzc⟩
          refine ⟨(fun w : F1PhasePt => (w.1, c • w.2)) ⁻¹' W, fun w hw => ⟨c, hc, hw⟩,
            hOW.preimage (continuous_fst.prodMk ((continuous_const (y := c)).smul continuous_snd)), hzc⟩
        have hCWc : f1IsConic Wc := fun z ⟨c, hc, hzc⟩ a ha =>
          ⟨c * a⁻¹, mul_ne_zero hc (inv_ne_zero ha), by
            have heq : (c * a⁻¹) • (a • z.2) = c • z.2 := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
            simpa only [heq] using hzc⟩
        have hWc12 : Wc ⊆ V1 ∩ V2 := fun z ⟨c, hc, hzc⟩ => by
          have h12 := hW12 hzc
          have heq : c⁻¹ • (c • z.2) = z.2 := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact ⟨by simpa only [heq] using hC1 _ h12.1 c⁻¹ (inv_ne_zero hc),
                 by simpa only [heq] using hC2 _ h12.2 c⁻¹ (inv_ne_zero hc)⟩
        have hqWc : Φ 1 μ q ∈ Wc := ⟨1, one_ne_zero, by simpa using hqW⟩
        have hP1M := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
          (h4s_f1ZIsAnalytic_mono hOWc hCWc (hWc12.trans Set.inter_subset_left) hP1)
        have hP2M := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
          (h4s_f1ZIsAnalytic_mono hOWc hCWc (hWc12.trans Set.inter_subset_right) hP2)
        have hEqWc : f1ZEqOn Wc P1 P2 := by
          intro k z ⟨c, hc, hzc⟩
          by_cases hk : M < k
          · rw [hP1M.1 k hk z ⟨c, hc, hzc⟩, hP2M.1 k hk z ⟨c, hc, hzc⟩]
          · push Not at hk
            set r' : ℕ := (M - k).toNat
            have hkr : k = M - (r' : ℤ) := by omega
            have h1c := (hP1M.2.2.2.1 r').2 z ⟨c, hc, hzc⟩ c hc
            have h2c := (hP2M.2.2.2.1 r').2 z ⟨c, hc, hzc⟩ c hc
            simp only [f1Piece, f1ToDrop] at h1c h2c
            rw [← hkr] at h1c h2c
            have hmul : c ^ k * P1 k z.1 z.2 = c ^ k * P2 k z.1 z.2 := by
              rw [← h1c, ← h2c]; exact hEq k (z.1, c • z.2) hzc
            exact mul_left_cancel₀ (zpow_ne_zero k hc) hmul
        have hloc := transport_endpoint_congr (B := B) (m := M) hfl h1Dt hμ hOWc
          (hWc12.trans (Set.inter_subset_left.trans hS1)) hq hqWc hEqWc d
        exact h1.trans (hloc.trans h2.symm))
      (fun q hq m V c P1 P2 hOV hCV hSV hqV hP1 hP2 =>
        ((hQ_f6 V hOV hCV hSV).2.2 1 μ q h1Dt hμ hq hqV).2.2.1 m c P1 P2 hP1 hP2)
    refine ⟨kμ, fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps => ?_,
      fun V_src V_tgt m P hOs hCs hSs hSt hMaps hP => (hkμ V_src V_tgt hOs hCs hSs hSt hMaps).2.2.2 m P hP⟩
    have hspec := hkμ V_src V_tgt hOs hCs hSs hSt hMaps
    have h6 := hQ_f6 V_src hOs hCs hSs
    refine ⟨hspec.1,
      fun d q hq => (hspec.2.2.2 0 f1ZOne (h4s_f1ZIsAnalytic_one hOs hCs) d q hq).trans
        ((h6.2.2 1 μ q h1Dt hμ (hSt hq) (hMaps hq)).2.1 d),
      hspec.2.1, hspec.2.2.1,
      fun m P hP => by
        have hQa := h6.2.1 m 1 μ V_tgt P h1Dt hμ hOt hCt hSt hMaps hP
        have hEq := hspec.2.2.2 m P hP
        refine ⟨h4s_f1ZIsAnalytic_congr hQa (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
        simp only [f1Principal]; rw [hEq m q hq]
        exact (h6.2.2 1 μ q h1Dt hμ (hSt hq) (hMaps hq)).2.2.2.2.2.1 m P hP,
      fun m n P Q hP hQ d q hq => by
        have h6p := (h6.2.2 1 μ q h1Dt hμ (hSt hq) (hMaps hq)).2.2.2.1 m n P Q hP hQ d
        dsimp only at h6p
        rw [hspec.2.2.2 (m + n) (f1ZProd m n P Q) (h4s_f1ZProd_analytic hF1 hP hQ) d q hq]
        dsimp only [Qt]
        rw [h6p]
        exact h4s_f1ZProd_congr hOt (fun d' w hw => (hspec.2.2.2 m P hP d' w hw).symm)
          (fun d' w hw => (hspec.2.2.2 n Q hQ d' w hw).symm) d q hq,
      fun m P hP d q hq => by
        have h6a := (h6.2.2 1 μ q h1Dt hμ (hSt hq) (hMaps hq)).2.2.2.2.1 m P hP (fun τ hτ => hB_skew τ hτ μ hμ) d
        dsimp only at h6a
        rw [hspec.2.2.2 m (f1ZAdjoint m P) (h4s_f1ZAdjoint_analytic hF1 hP) d q hq]
        dsimp only [Qt]
        rw [h6a]
        exact h4s_f1ZAdjoint_congr hOt hCt (fun d' w hw => (hspec.2.2.2 m P hP d' w hw).symm) d q hq⟩
  classical
  let k : E → F1ZSym → F1ZSym := fun μ => if h : μ ∈ Ω' then Classical.choose (hk_ex μ h) else fun _ => f1ZZero
  have hk_spec : ∀ μ (hμ : μ ∈ Ω'),
      f1IsSheafLocalOpMap U_src U_big (k μ) (Φ 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_big → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1) :=
    fun μ hμ => by simp only [k, hμ, ↓reduceDIte]; exact Classical.choose_spec (hk_ex μ hμ)
  refine ⟨k, fun μ hμ => (hk_spec μ hμ).1, fun μ hμ => (hk_spec μ hμ).2,
    fun Ω1 V_src V_tgt m P hO1 hΩ1 hOs hCs hSs hOt hCt hSt hMaps hP => ?_⟩
  have hfl1 : f4IsClassicalTubeFlow D_t Ω1 V_src ∅ U_big H Φ Ψ := by
    rcases hfl with ⟨h1, _, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, hO1, hOs, hCs, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hp.2.2⟩,
      fun t ht μ hμ => h11 t ht μ (hΩ1 hμ),
      h12.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hp.2.2⟩,
      h13.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hSs hp.2.2⟩,
      fun _ _ _ _ _ h => h.elim,
      fun t ht μ hμ z hz => h15 t ht μ (hΩ1 hμ) z (hSs hz),
      fun μ hμ => h16 μ (hΩ1 hμ),
      fun μ hμ z hz => h17 μ (hΩ1 hμ) z (hSs hz),
      fun t ht μ hμ => h18 t ht μ (hΩ1 hμ),
      fun t ht μ hμ z hz => h19 t ht μ (hΩ1 hμ) z (hSs hz),
      fun t ht μ hμ => h20 t ht μ (hΩ1 hμ)⟩
  have hB_fam1 : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω1) U_big (fun x => B x.1 x.2) :=
    h4s_family_mono_param (hfl.1.1.prod hO1) (Set.prod_mono Set.Subset.rfl hΩ1) hB_fam
  have hfam := (hF6.2.2.2.1 E D_t Ω1 V_src U_big H Φ Ψ B hfl1
    (fun t ht μ hμ q hq hΦq => hInvBig t ht μ (hΩ1 hμ) q hq (hSs hΦq))
    hB_fam1 (fun t ht μ hμ => hB_prin t ht μ (hΩ1 hμ))).1 E m Ω1 (fun _ => (1 : ℂ)) id V_tgt P
    hO1 analyticOnNhd_const analyticOnNhd_id (fun y hy => ⟨h1Dt, hy⟩) hOt hCt hSt hMaps hP
  exact h4s_family_congr hfam fun μ hμ d q hq =>
    ((hk_spec μ (hΩ1 hμ)).2 V_src V_tgt m (P μ) hOs hCs hSs hSt (hMaps μ hμ) (h4s_family_pointwise hP hμ) d q hq).symm

theorem S_9_7_actual_endpoint_sheaf_transport_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF6 : T_f_6_tube_transport_v1) :
    T_9_7_actual_endpoint_sheaf_transport_v1 := by
  intro E _ _ _ D_t Ω U_src U_big H Φ Ψ B h1 hFlow hInv hB hPrinc hSkew
  exact h4s_flow_to_sheaf_op hF1 hF6 h1 hFlow hInv hB hPrinc hSkew

end ProjectiveTwistorEinsteinGerms.Cards

end
