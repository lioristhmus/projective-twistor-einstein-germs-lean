module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_sheaf_comparison_by_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_analyticAt_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} (s : Finset ι)
    (f : ι → E → F) (a : E) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : F)) (x := a))
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma h4s_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a)
    (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) =
      fun x => (f0 x • Pi.single (0 : Fin 3) (1 : ℂ) + f1 x • Pi.single (1 : Fin 3) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 3) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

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

private lemma h4s_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have heq : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [heq]; exact h4s_f1ZIsAnalytic_add hP (h4s_f1ZIsAnalytic_smul (-1) hQ)

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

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

private lemma h4s_f1ZIsAnalytic_drop_down {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (h0 : ∀ q ∈ U, P m q.1 q.2 = 0) :
    f1ZIsAnalytic (m - 1) U P := by
  refine ⟨fun d hd q hq => by
      by_cases hdm : d = m
      · rw [hdm]; exact h0 q hq
      · exact hP.1 d (by omega) q hq,
    hP.2.1, hP.2.2.1,
    fun r => by
      have heq : (m - 1) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
      have hpiece : f1Piece (f1ToDrop (m - 1) P) r = f1Piece (f1ToDrop m P) (r + 1) := by
        funext q; simp only [f1Piece, f1ToDrop, heq]
      rw [hpiece, heq]; exact hP.2.2.2.1 (r + 1),
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
  have heq : (m - 1) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
  have h1 : ‖f1ToDrop (m - 1) P r q.1 q.2‖ ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := by
    simpa only [f1ToDrop, heq] using hG (r + 1) q hq
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hfac : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)
  calc ‖f1ToDrop (m - 1) P r q.1 q.2‖
      ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
    _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ, pow_succ]; ring

private lemma h4s_f1ZIsAnalytic_ofDropQ0 {m : ℤ} {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hf_ana : AnalyticOnNhd ℂ f U) (hf_hom : f1IsHomog m U f) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, not_le.mpr hd], hOU, hCU,
    fun r => by
      have hle : m - (r : ℤ) ≤ m := by omega
      have hn : (m - (m - (r : ℤ))).toNat = r := by omega
      by_cases hr : r = 0
      · subst hr
        have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) 0 = f :=
          funext fun q => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        refine ⟨by rw [heq]; exact hf_ana, fun q hq c hc => by
          simpa only [heq, Nat.cast_zero, sub_zero] using hf_hom q hq c hc⟩
      · have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) r = fun _ => 0 :=
          funext fun _ => by simp [f1Piece, f1ToDrop, f1OfDrop, hle, f1DropQ0, hr]
        exact ⟨by rw [heq]; exact analyticOnNhd_const,
          fun q _ c _ => by simp [heq]⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf_ana.continuousOn.mono hKU)
  refine ⟨max C 0, 1, le_max_right C 0, zero_lt_one, fun r q hq => ?_⟩
  have hle : m - (r : ℤ) ≤ m := by omega
  have hn : (m - (m - (r : ℤ))).toNat = r := by omega
  by_cases hr : r = 0
  · subst hr
    simpa only [f1ToDrop, Nat.cast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
      Int.toNat_zero, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using
      (hC q hq).trans (le_max_left C 0)
  · simp only [f1ToDrop, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]; positivity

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

private def h4sSegIntCLM (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    C(AnalyticRadialLift.Segment, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ t in (0 : ℝ)..1, h (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      map_add' := fun h1 h2 => by
        have hc1 : Continuous (fun t : ℝ => h1 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h1.continuous.comp continuous_projIcc
        have hc2 : Continuous (fun t : ℝ => h2 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h2.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
      map_smul' := fun c h =>
        intervalIntegral.integral_smul c (fun t : ℝ => h (Set.projIcc (0 : ℝ) 1 zero_le_one t)) }
    1
    (fun h => by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖ ≤ ‖h‖ :=
        fun t _ => ContinuousMap.norm_coe_le_norm h _
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd)

private lemma h4s_analytic_div_s_gen {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Srad : ℝ} {W : Set X} (hS : 0 < Srad) (hOW : IsOpen W)
    {f : ℂ × X → F} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) Srad ×ˢ W))
    (hf0 : ∀ x ∈ W, f (0, x) = 0) :
    let Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
    ∃ g : ℂ × X → F,
      AnalyticOnNhd ℂ g Om ∧
      (∀ p ∈ Om, f p = p.1 • g p) ∧
      (∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0)) := by
  dsimp only
  set Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
  set g : ℂ × X → F := fun p => ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)
  have hmem_seg : ∀ (p : ℂ × X), p ∈ Om → ∀ t ∈ Set.Icc (0 : ℝ) 1, (((t : ℝ) : ℂ) * p.1, p.2) ∈ Om := by
    intro p hp t ht
    refine ⟨?_, hp.2⟩
    simp only [Om, Set.mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p.1) ht.2).trans_lt hp.1
  have hD1_ana : AnalyticOnNhd ℂ (fun p : ℂ × X => fderiv ℂ f p (1, 0)) Om := by
    intro p hp; obtain ⟨ser, ρ, hser⟩ := hf p hp
    exact ((ContinuousLinearMap.apply ℂ F ((1 : ℂ), (0 : X))).comp_hasFPowerSeriesOnBall hser.fderiv).analyticAt
  have hmul : ∀ p ∈ Om, f p = p.1 • g p := by
    intro p hp
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) (Set.Icc (0 : ℝ) 1) :=
      hD1_ana.continuousOn.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
        fun t ht => hmem_seg p hp t ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => f (((u : ℝ) : ℂ) * p.1, p.2))
          (p.1 • fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      have hfd := (hf _ (hmem_seg p hp t ht')).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => (((u : ℝ) : ℂ) * p.1, p.2)) (p.1, 0) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const p.1).congr_deriv (one_mul p.1)).prodMk (hasDerivAt_const t p.2)
      refine ((hfd.restrictScalars ℝ).comp_hasDerivAt t hline).congr_deriv ?_
      change fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (p.1, 0) = _
      rw [show (p.1, (0 : X)) = p.1 • ((1 : ℂ), (0 : X)) from Prod.ext (by simp) (by simp), map_smul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont.intervalIntegrable_of_Icc zero_le_one).smul p.1)
    rw [intervalIntegral.integral_smul] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0 p.2 hp.2, sub_zero] at hftc
    exact hftc.symm
  have hg0 : ∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0) := fun x _ => by
    simp only [g, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨g, ?_, hmul, hg0⟩
  intro p hp
  by_cases hs : p.1 ≠ 0
  · have hEq : g =ᶠ[𝓝 p] fun q : ℂ × X => q.1⁻¹ • f q := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om ∩ {q | q.1 ≠ 0}, ((Metric.isOpen_ball.prod hOW).inter (isOpen_ne.preimage continuous_fst)).mem_nhds ⟨hp, hs⟩,
        fun q hq => by dsimp only; rw [hmul q hq.1, inv_smul_smul₀ hq.2]⟩
    exact ((analyticAt_fst.inv hs).smul (hf p hp)).congr hEq.symm
  · have hp_eq : p = (0, p.2) := Prod.ext (not_ne_iff.mp hs) rfl
    rw [hp_eq]
    let swapL : X × ℂ →L[ℂ] ℂ × X := (ContinuousLinearMap.snd ℂ X ℂ).prod (ContinuousLinearMap.fst ℂ X ℂ)
    let swapR : ℂ × X →L[ℂ] X × ℂ := (ContinuousLinearMap.snd ℂ ℂ X).prod (ContinuousLinearMap.fst ℂ ℂ X)
    let A : X × ℂ → F := fun y => fderiv ℂ f (y.2, y.1) (1, 0)
    have hA_ana : AnalyticAt ℂ A (p.2, 0) :=
      AnalyticAt.comp (g := fun q : ℂ × X => fderiv ℂ f q (1, 0)) (f := swapL)
        (hD1_ana (0, p.2) ⟨by simp [hS], hp.2⟩) (swapL.analyticAt (p.2, 0))
    obtain ⟨radial, hrad_ana, hrad_eq⟩ := AnalyticRadialLift.exists_radial_lift A p.2 hA_ana
    have hcomp_ana : AnalyticAt ℂ (fun q : ℂ × X => h4sSegIntCLM F (radial (swapR q))) (0, p.2) :=
      ((h4sSegIntCLM F).analyticAt _).comp (AnalyticAt.comp (g := radial) (f := swapR) hrad_ana (swapR.analyticAt (0, p.2)))
    have hEq : g =ᶠ[𝓝 ((0 : ℂ), p.2)] fun q : ℂ × X => h4sSegIntCLM F (radial (swapR q)) := by
      filter_upwards [(swapR.continuous.continuousAt (x := ((0 : ℂ), p.2))).eventually hrad_eq] with q hq
      change ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * q.1, q.2) (1, 0) =
        ∫ t in (0 : ℝ)..1, radial (swapR q) (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      rw [hq (Set.projIcc (0 : ℝ) 1 zero_le_one t)]; simp [A, swapR, Set.projIcc_of_mem zero_le_one ht']
    exact hcomp_ana.congr hEq.symm

private def h4sVanishAt (q0 : F1PhasePt) (M : ℕ) (m : ℤ) (A : F1ZSym) : Prop :=
  ∀ (k : ℕ) (w : List F1PhasePt),
    w.length + 2 * k < M →
    DirectionalDerivatives.iterDirectional w (f1Piece (f1ToDrop m A) k) q0 = 0

private lemma h4s_iterDirectional_add (w : List F1PhasePt) {f g : F1PhasePt → ℂ} {q0 : F1PhasePt}
    (hf : AnalyticAt ℂ f q0) (hg : AnalyticAt ℂ g q0) :
    DirectionalDerivatives.iterDirectional w (fun q => f q + g q) q0 =
      DirectionalDerivatives.iterDirectional w f q0 +
      DirectionalDerivatives.iterDirectional w g q0 := by
  induction w generalizing f g with
  | nil => rfl
  | cons v w ih =>
    have hfg : AnalyticAt ℂ (fun q => f q + g q) q0 := hf.add hg
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => f q + g q)) q0 =
      DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w f) q0 +
      DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w g) q0
    rw [DirectionalDerivatives.directional_iterDirectional w v hfg,
      DirectionalDerivatives.directional_iterDirectional w v hf,
      DirectionalDerivatives.directional_iterDirectional w v hg]
    have hev : DirectionalDerivatives.directional v (fun q => f q + g q) =ᶠ[𝓝 q0]
        fun q => DirectionalDerivatives.directional v f q + DirectionalDerivatives.directional v g q := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with q hfq hgq
      change fderiv ℂ (f + g) q v = fderiv ℂ f q v + fderiv ℂ g q v
      rw [fderiv_add hfq.differentiableAt hgq.differentiableAt, add_apply]
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    exact ih (DirectionalDerivatives.analyticAt_directional hf v)
      (DirectionalDerivatives.analyticAt_directional hg v)

private lemma h4s_iterDirectional_const_mul (w : List F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ}
    {q0 : F1PhasePt} (hf : AnalyticAt ℂ f q0) :
    DirectionalDerivatives.iterDirectional w (fun q => c * f q) q0 =
      c * DirectionalDerivatives.iterDirectional w f q0 := by
  induction w generalizing f with
  | nil => rfl
  | cons v w ih =>
    have hcf : AnalyticAt ℂ (fun q => c * f q) q0 := analyticAt_const.mul hf
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => c * f q)) q0 =
      c * DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w f) q0
    rw [DirectionalDerivatives.directional_iterDirectional w v hcf,
      DirectionalDerivatives.directional_iterDirectional w v hf]
    have hev : DirectionalDerivatives.directional v (fun q => c * f q) =ᶠ[𝓝 q0]
        fun q => c * DirectionalDerivatives.directional v f q := by
      filter_upwards [hf.eventually_analyticAt] with q hfq
      change fderiv ℂ (fun z => c * f z) q v = c * fderiv ℂ f q v
      rw [show (fun z => c * f z) = c • f from rfl, fderiv_const_smul hfq.differentiableAt,
        smul_apply, smul_eq_mul]
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    exact ih (DirectionalDerivatives.analyticAt_directional hf v)

private lemma h4s_iterDirectional_sum {ι : Type*} (s : Finset ι) (w : List F1PhasePt)
    (f : ι → F1PhasePt → ℂ) {q0 : F1PhasePt} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) q0) :
    DirectionalDerivatives.iterDirectional w (fun q => ∑ i ∈ s, f i q) q0 =
      ∑ i ∈ s, DirectionalDerivatives.iterDirectional w (f i) q0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : DirectionalDerivatives.iterDirectional w (fun _ => (0 : ℂ)) q0 = 0 := by
      clear hf
      induction w generalizing q0 with
      | nil => rfl
      | cons v w ih =>
        have hev : DirectionalDerivatives.iterDirectional w (fun _ => (0 : ℂ)) =ᶠ[𝓝 q0] fun _ => 0 :=
          Filter.Eventually.of_forall fun z => ih (q0 := z)
        change fderiv ℂ (DirectionalDerivatives.iterDirectional w (fun _ => 0)) q0 v = 0
        rw [hev.fderiv_eq]; simp
    simpa using h0
  | insert i s hi ih =>
    have heq : (fun q => ∑ j ∈ insert i s, f j q) = fun q => f i q + ∑ j ∈ s, f j q :=
      funext fun q => Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi,
      h4s_iterDirectional_add w (hf i (Finset.mem_insert_self i s))
        (h4s_analyticAt_sum s f q0 fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma h4s_iterDirectional_mul_zero (w : List F1PhasePt) {f g : F1PhasePt → ℂ} {q0 : F1PhasePt}
    (hf : AnalyticAt ℂ f q0) (hg : AnalyticAt ℂ g q0)
    (hvan : ∀ w1 w2 : List F1PhasePt, w1.length + w2.length ≤ w.length →
      DirectionalDerivatives.iterDirectional w1 f q0 = 0 ∨
      DirectionalDerivatives.iterDirectional w2 g q0 = 0) :
    DirectionalDerivatives.iterDirectional w (fun q => f q * g q) q0 = 0 := by
  induction w generalizing f g with
  | nil =>
    rcases hvan [] [] (le_refl 0) with h | h
    · change f q0 = 0 at h; change f q0 * g q0 = 0; rw [h, zero_mul]
    · change g q0 = 0 at h; change f q0 * g q0 = 0; rw [h, mul_zero]
  | cons v w ih =>
    have hfg : AnalyticAt ℂ (fun q => f q * g q) q0 := hf.mul hg
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => f q * g q)) q0 = 0
    rw [DirectionalDerivatives.directional_iterDirectional w v hfg]
    have hev : DirectionalDerivatives.directional v (fun q => f q * g q) =ᶠ[𝓝 q0]
        fun q => DirectionalDerivatives.directional v f q * g q +
          f q * DirectionalDerivatives.directional v g q := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with q hfq hgq
      change fderiv ℂ (f * g) q v =
        fderiv ℂ f q v * g q + f q * fderiv ℂ g q v
      rw [fderiv_mul hfq.differentiableAt hgq.differentiableAt, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    have hfv := DirectionalDerivatives.analyticAt_directional hf v
    have hgv := DirectionalDerivatives.analyticAt_directional hg v
    have h1a : AnalyticAt ℂ (fun q => DirectionalDerivatives.directional v f q * g q) q0 := hfv.mul hg
    have h2a : AnalyticAt ℂ (fun q => f q * DirectionalDerivatives.directional v g q) q0 := hf.mul hgv
    rw [h4s_iterDirectional_add w h1a h2a]
    have h1 : DirectionalDerivatives.iterDirectional w
        (fun q => DirectionalDerivatives.directional v f q * g q) q0 = 0 := by
      refine ih hfv hg fun w1 w2 hlen => ?_
      have hlen' : (v :: w1).length + w2.length ≤ (v :: w).length := by simp; omega
      rcases hvan (v :: w1) w2 hlen' with h | h
      · left; rw [← DirectionalDerivatives.directional_iterDirectional w1 v hf]; exact h
      · exact Or.inr h
    have h2 : DirectionalDerivatives.iterDirectional w
        (fun q => f q * DirectionalDerivatives.directional v g q) q0 = 0 := by
      refine ih hf hgv fun w1 w2 hlen => ?_
      have hlen' : w1.length + (v :: w2).length ≤ (v :: w).length := by simp; omega
      rcases hvan w1 (v :: w2) hlen' with h | h
      · exact Or.inl h
      · right; rw [← DirectionalDerivatives.directional_iterDirectional w2 v hg]; exact h
    rw [h1, h2, add_zero]

private lemma h4s_iterDirectional_append (w1 w2 : List F1PhasePt) (f : F1PhasePt → ℂ) :
    DirectionalDerivatives.iterDirectional (w1 ++ w2) f =
      DirectionalDerivatives.iterDirectional w1 (DirectionalDerivatives.iterDirectional w2 f) := by
  induction w1 with
  | nil => rfl
  | cons v w1 ih =>
    funext q; change DirectionalDerivatives.directional v
      (DirectionalDerivatives.iterDirectional (w1 ++ w2) f) q = _
    rw [ih]; rfl

private lemma h4s_f1IterY_as_list (α : Fin 3 → ℕ) :
    ∃ l : List F1PhasePt, l.length = α 0 + α 1 + α 2 ∧
      ∀ f : F1PhasePt → ℂ, f1IterY α f = DirectionalDerivatives.iterDirectional l f := by
  have hrep : ∀ (v : F1PhasePt) (n : ℕ) (f : F1PhasePt → ℂ),
      (DirectionalDerivatives.directional v)^[n] f =
        DirectionalDerivatives.iterDirectional (List.replicate n v) f := fun v n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f; rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨List.replicate (α 2) (Pi.single 2 1, 0) ++
      List.replicate (α 1) (Pi.single 1 1, 0) ++
      List.replicate (α 0) (Pi.single 0 1, 0), by simp; omega, fun f => ?_⟩
  rw [h4s_iterDirectional_append, h4s_iterDirectional_append]
  simp only [f1IterY, ← hrep]
  rfl

private lemma h4s_f1IterP_as_list (α : Fin 3 → ℕ) :
    ∃ l : List F1PhasePt, l.length = α 0 + α 1 + α 2 ∧
      ∀ f : F1PhasePt → ℂ, f1IterP α f = DirectionalDerivatives.iterDirectional l f := by
  have hrep : ∀ (v : F1PhasePt) (n : ℕ) (f : F1PhasePt → ℂ),
      (DirectionalDerivatives.directional v)^[n] f =
        DirectionalDerivatives.iterDirectional (List.replicate n v) f := fun v n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f; rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨List.replicate (α 2) (0, Pi.single 2 1) ++
      List.replicate (α 1) (0, Pi.single 1 1) ++
      List.replicate (α 0) (0, Pi.single 0 1), by simp; omega, fun f => ?_⟩
  rw [h4s_iterDirectional_append, h4s_iterDirectional_append]
  simp only [f1IterP, ← hrep]
  rfl

private lemma h4s_vanish_prod {q0 : F1PhasePt} {M1 M2 : ℕ} {m n : ℤ} {W : Set F1PhasePt}
    {A B : F1ZSym} (hq0 : q0 ∈ W)
    (hA : f1ZIsAnalytic m W A) (hB : f1ZIsAnalytic n W B)
    (hVA : h4sVanishAt q0 M1 m A) (hVB : h4sVanishAt q0 M2 n B) :
    h4sVanishAt q0 (M1 + M2) (m + n) (f1ZProd m n A B) := by
  intro k w hlen
  have hpiece : f1Piece (f1ToDrop (m + n) (f1ZProd m n A B)) k =
      fun q => ∑ k1 ∈ Finset.range (k + 1), ∑ k2 ∈ Finset.range (k + 1 - k1),
        ∑ a0 ∈ Finset.range ((k - k1 - k2) + 1), ∑ a1 ∈ Finset.range ((k - k1 - k2) + 1 - a0),
          ((f1MultiFact ![a0, a1, (k - k1 - k2) - a0 - a1] : ℂ))⁻¹ *
            (f1IterP ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop m A) k1) q *
             f1IterY ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop n B) k2) q) := by
    funext q
    have hle : m + n - (k : ℤ) ≤ m + n := by omega
    have hn : (m + n - (m + n - (k : ℤ))).toNat = k := by omega
    simp only [f1Piece, f1ToDrop, f1ZProd, f1OfDrop, hle, ↓reduceIte, hn, f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by ring
  rw [hpiece]
  have hterm_ana : ∀ k1 k2 a0 a1 : ℕ,
      AnalyticAt ℂ (fun q => ((f1MultiFact ![a0, a1, (k - k1 - k2) - a0 - a1] : ℂ))⁻¹ *
        (f1IterP ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop m A) k1) q *
         f1IterY ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop n B) k2) q)) q0 := by
    intro k1 k2 a0 a1
    obtain ⟨lP, _, hlP⟩ := h4s_f1IterP_as_list ![a0, a1, (k - k1 - k2) - a0 - a1]
    obtain ⟨lY, _, hlY⟩ := h4s_f1IterY_as_list ![a0, a1, (k - k1 - k2) - a0 - a1]
    rw [hlP, hlY]
    exact analyticAt_const.mul
      ((DirectionalDerivatives.analyticAt_iterDirectional lP ((hA.2.2.2.1 k1).1 q0 hq0)).mul
        (DirectionalDerivatives.analyticAt_iterDirectional lY ((hB.2.2.2.1 k2).1 q0 hq0)))
  rw [h4s_iterDirectional_sum _ w _ fun k1 _ =>
    h4s_analyticAt_sum _ _ q0 fun k2 _ =>
    h4s_analyticAt_sum _ _ q0 fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun k1 hk1 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun k2 _ =>
    h4s_analyticAt_sum _ _ q0 fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun k2 hk2 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun a0 ha0 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun a1 ha1 => ?_
  set γ : Fin 3 → ℕ := ![a0, a1, (k - k1 - k2) - a0 - a1]
  have hk1' : k1 ≤ k := by have := Finset.mem_range.mp hk1; omega
  have hk2' : k2 ≤ k - k1 := by have := Finset.mem_range.mp hk2; omega
  have ha0' : a0 ≤ k - k1 - k2 := by have := Finset.mem_range.mp ha0; omega
  have ha1' : a1 ≤ (k - k1 - k2) - a0 := by have := Finset.mem_range.mp ha1; omega
  have hγsum : γ 0 + γ 1 + γ 2 = k - k1 - k2 := by
    change a0 + a1 + ((k - k1 - k2) - a0 - a1) = k - k1 - k2; omega
  obtain ⟨lP, hlP_len, hlP⟩ := h4s_f1IterP_as_list γ
  obtain ⟨lY, hlY_len, hlY⟩ := h4s_f1IterY_as_list γ
  have hPA : AnalyticAt ℂ (f1IterP γ (f1Piece (f1ToDrop m A) k1)) q0 := by
    rw [hlP]; exact DirectionalDerivatives.analyticAt_iterDirectional lP ((hA.2.2.2.1 k1).1 q0 hq0)
  have hYB : AnalyticAt ℂ (f1IterY γ (f1Piece (f1ToDrop n B) k2)) q0 := by
    rw [hlY]; exact DirectionalDerivatives.analyticAt_iterDirectional lY ((hB.2.2.2.1 k2).1 q0 hq0)
  have hPAYB : AnalyticAt ℂ (fun q => f1IterP γ (f1Piece (f1ToDrop m A) k1) q *
      f1IterY γ (f1Piece (f1ToDrop n B) k2) q) q0 := hPA.mul hYB
  rw [h4s_iterDirectional_const_mul w _ hPAYB]
  suffices h0 : DirectionalDerivatives.iterDirectional w
      (fun q => f1IterP γ (f1Piece (f1ToDrop m A) k1) q *
        f1IterY γ (f1Piece (f1ToDrop n B) k2) q) q0 = 0 by
    rw [h0, mul_zero]
  refine h4s_iterDirectional_mul_zero w hPA hYB fun w1 w2 hw12 => ?_
  have hsum_lt : (w1.length + lP.length + 2 * k1) + (w2.length + lY.length + 2 * k2) < M1 + M2 := by
    omega
  by_cases hlt1 : w1.length + lP.length + 2 * k1 < M1
  · left
    rw [hlP, ← h4s_iterDirectional_append]
    exact hVA k1 (w1 ++ lP) (by simpa [List.length_append] using hlt1)
  · right
    rw [hlY, ← h4s_iterDirectional_append]
    exact hVB k2 (w2 ++ lY) (by simpa [List.length_append] using (by omega : w2.length + lY.length + 2 * k2 < M2))

private def h4sPhaseToFive (q : F1PhasePt) : Fin 5 → ℂ :=
  ![q.1 0, q.1 1, q.1 2, q.2 1 / q.2 0, q.2 2 / q.2 0]

private def h4sCoordVanSym (c0 : Fin 5 → ℂ) (j : Fin 5) : F1ZSym :=
  f1OfDrop 0 (f1DropQ0 fun q => h4sPhaseToFive q j - c0 j)

private def h4sXProd (c0 : Fin 5 → ℂ) (m : ℤ) : ∀ {M : ℕ}, (Fin M → Fin 5) → F1ZSym → F1ZSym
  | 0, _, G => G
  | _ + 1, I, G => f1ZProd 0 m (h4sCoordVanSym c0 (I 0)) (h4sXProd c0 m (fun a => I a.succ) G)

private lemma h4s_hadamard_1 {c0 : Fin 5 → ℂ} {δ : ℝ} (hδ : 0 < δ) {h : (Fin 5 → ℂ) → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball c0 δ)) :
    ∃ g : Fin 5 → (Fin 5 → ℂ) → ℂ,
      (∀ j : Fin 5, AnalyticOnNhd ℂ (g j) (Metric.ball c0 δ)) ∧
      ∀ x ∈ Metric.ball c0 δ, h x = h c0 + ∑ j : Fin 5, (x j - c0 j) * g j x := by
  let blend : ℕ → (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun k x i => if (i : ℕ) < k then x i else c0 i
  have hblend_ball : ∀ k (x : Fin 5 → ℂ), x ∈ Metric.ball c0 δ → blend k x ∈ Metric.ball c0 δ := by
    intro k x hx
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx ⊢
    intro i; change ‖(if (i : ℕ) < k then x i else c0 i) - c0 i‖ < δ; split_ifs
    · exact hx i
    · simpa [sub_self] using hδ
  have hblend_ana : ∀ k, AnalyticOnNhd ℂ (blend k) Set.univ := fun k => by
    let L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
      ({ toFun := fun x i => if (i : ℕ) < k then x i else 0
         map_add' := fun x y => by funext i; change (if (i : ℕ) < k then x i + y i else 0) = (if (i : ℕ) < k then x i else 0) + (if (i : ℕ) < k then y i else 0); split_ifs <;> simp
         map_smul' := fun c x => by funext i; change (if (i : ℕ) < k then c * x i else 0) = c * (if (i : ℕ) < k then x i else 0); split_ifs <;> simp } :
        (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)).toContinuousLinearMap
    let b : Fin 5 → ℂ := fun i => if (i : ℕ) < k then 0 else c0 i
    have heq : blend k = fun x => L x + b := by
      funext x i; change (if (i : ℕ) < k then x i else c0 i) = (if (i : ℕ) < k then x i else 0) + (if (i : ℕ) < k then 0 else c0 i); split_ifs <;> simp
    rw [heq]; exact fun x _ => (L.analyticAt x).add analyticAt_const
  have hstep : ∀ k : Fin 5, ∃ gk : (Fin 5 → ℂ) → ℂ,
      AnalyticOnNhd ℂ gk (Metric.ball c0 δ) ∧
      ∀ x ∈ Metric.ball c0 δ, h (blend ((k : ℕ) + 1) x) - h (blend k x) = (x k - c0 k) * gk x := by
    intro k
    let upd : ℂ × (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun p => Function.update (blend k p.2) k (c0 k + p.1)
    have hop : ∀ p ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ, upd p ∈ Metric.ball c0 δ := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx ⊢
      intro i; change ‖Function.update (blend k x) k (c0 k + s) i - c0 i‖ < δ
      by_cases hik : i = k
      · subst hik; simpa [Function.update_self] using hs
      · rw [Function.update_of_ne hik]; dsimp only [blend]; split_ifs
        · exact hx i
        · simpa [sub_self] using hδ
    have hupd_ana : AnalyticOnNhd ℂ upd (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ) := by
      let L : (ℂ × (Fin 5 → ℂ)) →L[ℂ] (Fin 5 → ℂ) :=
        ({ toFun := fun p i => if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0
           map_add' := fun p q => by funext i; change (if i = k then p.1 + q.1 else if (i : ℕ) < k then p.2 i + q.2 i else 0) = (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0) + (if i = k then q.1 else if (i : ℕ) < k then q.2 i else 0); split_ifs <;> simp
           map_smul' := fun c p => by funext i; change (if i = k then c * p.1 else if (i : ℕ) < k then c * p.2 i else 0) = c * (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0); split_ifs <;> simp } :
          (ℂ × (Fin 5 → ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)).toContinuousLinearMap
      let b : Fin 5 → ℂ := fun i => if i = k then c0 k else if (i : ℕ) < k then 0 else c0 i
      have heq : upd = fun p => L p + b := by
        funext p i; change Function.update (blend k p.2) k (c0 k + p.1) i =
          (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0) +
          (if i = k then c0 k else if (i : ℕ) < k then 0 else c0 i)
        by_cases hik : i = k
        · subst hik; simp [Function.update_self, add_comm]
        · rw [Function.update_of_ne hik]; dsimp only [blend]; simp only [hik, ↓reduceIte]; split_ifs <;> simp
      rw [heq]; exact fun p _ => (L.analyticAt p).add analyticAt_const
    let F : ℂ × (Fin 5 → ℂ) → ℂ := fun p => h (upd p) - h (blend k p.2)
    have hF_ana : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ) := fun p hp =>
      ((hh _ (hop p hp)).comp (hupd_ana p hp)).sub
        (AnalyticAt.comp (f := fun z : ℂ × (Fin 5 → ℂ) => blend k z.2)
          (hh _ (hblend_ball k p.2 hp.2))
          (AnalyticAt.comp (f := Prod.snd) (hblend_ana k p.2 trivial) analyticAt_snd))
    have hF0 : ∀ x ∈ Metric.ball c0 δ, F (0, x) = 0 := fun x _ => by
      have hu0 : upd (0, x) = blend k x := by
        funext i; dsimp only [upd, blend]
        by_cases hik : i = k
        · subst hik; simp [Function.update_self]
        · rw [Function.update_of_ne hik]
      simp [F, hu0]
    obtain ⟨G, hG_ana, hG_mul, _⟩ := h4s_analytic_div_s_gen hδ Metric.isOpen_ball hF_ana hF0
    refine ⟨fun x => G (x k - c0 k, x), fun x hx => ?_, fun x hx => ?_⟩
    · have hxk : x k - c0 k ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx
        simpa [Metric.mem_ball, dist_zero_right] using hx k
      exact AnalyticAt.comp (f := fun z : Fin 5 → ℂ => (z k - c0 k, z))
        (hG_ana (x k - c0 k, x) ⟨hxk, hx⟩)
        (h4s_analyticAt_prod (((ContinuousLinearMap.proj (R := ℂ) k).analyticAt x).sub analyticAt_const)
          analyticAt_id)
    · have hxk : x k - c0 k ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx
        simpa [Metric.mem_ball, dist_zero_right] using hx k
      have hupd_eq : upd (x k - c0 k, x) = blend ((k : ℕ) + 1) x := by
        funext i; dsimp only [upd, blend]
        by_cases hik : i = k
        · subst hik; simp [Function.update_self]
        · rw [Function.update_of_ne hik]
          have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
          have hiff : (i : ℕ) < (k : ℕ) + 1 ↔ (i : ℕ) < (k : ℕ) := by omega
          simp [hiff]
      simpa only [F, hupd_eq, smul_eq_mul] using hG_mul (x k - c0 k, x) ⟨hxk, hx⟩
  choose g hg_ana hg_eq using hstep
  refine ⟨g, hg_ana, fun x hx => ?_⟩
  have htele : ∑ k : Fin 5, (h (blend ((k : ℕ) + 1) x) - h (blend k x)) = h (blend 5 x) - h (blend 0 x) := by
    simp [Fin.sum_univ_five]; ring
  have hb5 : blend 5 x = x := by funext i; simp [blend, i.isLt]
  have hb0 : blend 0 x = c0 := by funext i; simp [blend]
  have hsum : ∑ j : Fin 5, (x j - c0 j) * g j x = h x - h c0 := by
    calc ∑ j : Fin 5, (x j - c0 j) * g j x
        = ∑ j : Fin 5, (h (blend ((j : ℕ) + 1) x) - h (blend j x)) :=
          Finset.sum_congr rfl fun j _ => (hg_eq j x hx).symm
      _ = h (blend 5 x) - h (blend 0 x) := htele
      _ = h x - h c0 := by rw [hb5, hb0]
  linear_combination -hsum

private lemma h4s_hadamard_M {c0 : Fin 5 → ℂ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (M : ℕ) (h : (Fin 5 → ℂ) → ℂ),
      AnalyticOnNhd ℂ h (Metric.ball c0 δ) →
      ∃ (p : (Fin 5 → ℂ) → ℂ) (g : (Fin M → Fin 5) → (Fin 5 → ℂ) → ℂ),
        AnalyticOnNhd ℂ p Set.univ ∧
        (∀ I, AnalyticOnNhd ℂ (g I) (Metric.ball c0 δ)) ∧
        ∀ x ∈ Metric.ball c0 δ,
          h x = p x + ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) * g I x := by
  intro M
  induction M with
  | zero =>
    intro h hh
    refine ⟨fun _ => 0, fun _ => h, analyticOnNhd_const, fun _ => hh, fun x _ => ?_⟩
    rw [Fintype.sum_unique]; simp
  | succ M ih =>
    intro h hh
    obtain ⟨p, g, hp_ana, hg_ana, hh_eq⟩ := ih h hh
    choose g1 hg1_ana hg1_eq using fun I : Fin M → Fin 5 => h4s_hadamard_1 hδ (hg_ana I)
    let p' : (Fin 5 → ℂ) → ℂ := fun x =>
      p x + ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) * g I c0
    let g' : (Fin (M + 1) → Fin 5) → (Fin 5 → ℂ) → ℂ := fun J x =>
      g1 (fun a => J a.succ) (J 0) x
    have hp'_ana : AnalyticOnNhd ℂ p' Set.univ := fun x _ => by
      refine (hp_ana x trivial).add (h4s_analyticAt_sum _ _ x fun I _ => ?_)
      have hprod_ana : AnalyticAt ℂ (fun z : Fin 5 → ℂ => ∏ a : Fin M, (z (I a) - c0 (I a))) x := by
        have : ∀ s : Finset (Fin M), AnalyticAt ℂ (fun z : Fin 5 → ℂ => ∏ a ∈ s, (z (I a) - c0 (I a))) x := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := x))
          | insert a s ha ihs =>
            have : (fun z : Fin 5 → ℂ => ∏ b ∈ insert a s, (z (I b) - c0 (I b))) =
                fun z => (z (I a) - c0 (I a)) * ∏ b ∈ s, (z (I b) - c0 (I b)) :=
              funext fun z => Finset.prod_insert ha
            rw [this]
            exact (((ContinuousLinearMap.proj (R := ℂ) (I a)).analyticAt x).sub analyticAt_const).mul ihs
        exact this Finset.univ
      exact hprod_ana.mul analyticAt_const
    refine ⟨p', g', hp'_ana, fun J => hg1_ana (fun a => J a.succ) (J 0), fun x hx => ?_⟩
    rw [hh_eq x hx]
    have hsplit : ∑ J : Fin (M + 1) → Fin 5, (∏ a : Fin (M + 1), (x (J a) - c0 (J a))) * g' J x =
        ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) *
          ∑ j : Fin 5, (x j - c0 j) * g1 I j x := by
      let e : (Fin 5 × (Fin M → Fin 5)) ≃ (Fin (M + 1) → Fin 5) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun J => (J 0, fun a => J a.succ)
          left_inv := fun ⟨j, I⟩ => by ext <;> simp [Fin.cons]
          right_inv := fun J => by funext a; refine Fin.cases ?_ ?_ a <;> simp [Fin.cons] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e, g', Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hsplit]
    dsimp only [p']
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← mul_add, ← hg1_eq I x hx]

private lemma h4s_sym_decomp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {q0 : F1PhasePt} (_hq0_sec : q0 ∈ f1ConicSector) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    let c0 : Fin 5 → ℂ := h4sPhaseToFive q0
    let W_src : Set F1PhasePt := {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ}
    ∀ (n : ℕ) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m W_src P →
      ∃ (P_glob : F1ZSym) (G : List (ℤ × (Fin M → Fin 5) × F1ZSym)) (R_low : F1ZSym),
        f1ZIsAnalytic m f1ConicSector P_glob ∧
        (∀ e ∈ G, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2) ∧
        f1ZIsAnalytic (m - (n : ℤ)) W_src R_low ∧
        f1ZEqOn W_src P
          (f1ZAdd P_glob (f1ZAdd (G.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) R_low)) := by
  intro c0 W_src
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCsec : f1IsConic f1ConicSector := fun q hq c hc => mul_ne_zero hc hq
  have hFive_ana : AnalyticOnNhd ℂ h4sPhaseToFive f1ConicSector := fun q hq => by
    have h0 : q.2 0 ≠ 0 := hq
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    exact h4s_analyticAt_fin5 (hy 0) (hy 1) (hy 2) ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)
  have hFive_scale : ∀ (q : F1PhasePt) {c : ℂ}, c ≠ 0 → h4sPhaseToFive (q.1, c • q.2) = h4sPhaseToFive q :=
    fun q {c} hc => by funext i; fin_cases i <;> simp [h4sPhaseToFive, mul_div_mul_left _ _ hc]
  have hOW : IsOpen W_src := hFive_ana.continuousOn.isOpen_inter_preimage hOsec Metric.isOpen_ball
  have hCW : f1IsConic W_src := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [hFive_scale q hc]; exact hq.2⟩
  have hCoord_ana : ∀ j : Fin 5, f1ZIsAnalytic 0 f1ConicSector (h4sCoordVanSym c0 j) := fun j =>
    h4s_f1ZIsAnalytic_ofDropQ0 hOsec hCsec
      (fun q hq => (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp (hFive_ana q hq)).sub analyticAt_const)
      (fun q _ c hc => by simp [hFive_scale q hc])
  have hXProd_ana : ∀ (M' : ℕ) (m' : ℤ) (I : Fin M' → Fin 5) (G : F1ZSym),
      f1ZIsAnalytic m' W_src G → f1ZIsAnalytic m' W_src (h4sXProd c0 m' I G) := by
    intro M'
    induction M' with
    | zero => intro _ _ _ hG; exact hG
    | succ M' ih =>
      intro m' I G hG
      have h1 := h4s_f1ZProd_analytic hF1
        (h4s_f1ZIsAnalytic_mono hOW hCW (fun _ h => h.1) (hCoord_ana (I 0)))
        (ih m' (fun a => I a.succ) G hG)
      simpa [zero_add, h4sXProd] using h1
  have hXProd_prin : ∀ (M' : ℕ) (m' : ℤ) (I : Fin M' → Fin 5) (G : F1ZSym) (q : F1PhasePt),
      h4sXProd c0 m' I G m' q.1 q.2 = (∏ a : Fin M', (h4sPhaseToFive q (I a) - c0 (I a))) * G m' q.1 q.2 := by
    intro M'
    induction M' with
    | zero => intro _ _ _ _; simp [h4sXProd]
    | succ M' ih =>
      intro m' I G q
      have hprod0 : ∀ (A B : F1ZSym),
          f1ZProd 0 m' A B m' q.1 q.2 = A 0 q.1 q.2 * B m' q.1 q.2 := fun A B => by
        simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1IterP, f1IterY, f1Piece, f1ToDrop, f1MultiFact]
      rw [h4sXProd, hprod0, ih m' (fun a => I a.succ) G q, Fin.prod_univ_succ]
      simp only [h4sCoordVanSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      ring
  intro n
  induction n with
  | zero =>
    intro m P hP
    refine ⟨f1ZZero, [], P, h4s_f1ZIsAnalytic_zero hOsec hCsec m, fun _ he => by simp at he,
      by simpa using hP, fun d q _ => by simp [f1ZAdd, f1ZZero]⟩
  | succ n ih =>
    intro m P hP
    obtain ⟨P_glob, G, R_low, hPg, hG, hR, hEq⟩ := ih m P hP
    set m' : ℤ := m - (n : ℤ)
    let hfun : (Fin 5 → ℂ) → ℂ := fun x => R_low m' ![x 0, x 1, x 2] ![1, x 3, x 4]
    have hh_ana : AnalyticOnNhd ℂ hfun (Metric.ball c0 δ) := by
      intro x hx
      let emb : (Fin 5 → ℂ) → F1PhasePt := fun z => (![z 0, z 1, z 2], ![1, z 3, z 4])
      have hemb_mem : emb x ∈ W_src := by
        refine ⟨one_ne_zero, ?_⟩
        have hfive : h4sPhaseToFive (emb x) = x := by
          funext i; fin_cases i <;> simp [h4sPhaseToFive, emb]
        rwa [hfive]
      have hemb_ana : AnalyticAt ℂ emb x :=
        h4s_analyticAt_prod
          (h4s_analyticAt_fin3 ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).analyticAt x))
          (h4s_analyticAt_fin3 analyticAt_const
            ((ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).analyticAt x))
      have hfun_eq : hfun = f1Piece (f1ToDrop m' R_low) 0 ∘ emb :=
        funext fun z => by simp [hfun, emb, f1Piece, f1ToDrop]
      rw [hfun_eq]
      exact AnalyticAt.comp (f := emb) ((hR.2.2.2.1 0).1 (emb x) hemb_mem) hemb_ana
    obtain ⟨p, g, hp_ana, hg_ana, hh_eq⟩ := h4s_hadamard_M hδ M hfun hh_ana
    let liftSym : ((Fin 5 → ℂ) → ℂ) → F1ZSym := fun f =>
      f1OfDrop m' (f1DropQ0 fun q => (q.2 0) ^ m' * f (h4sPhaseToFive q))
    have hlift_ana : ∀ (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U) (hUs : U ⊆ f1ConicSector)
        (f : (Fin 5 → ℂ) → ℂ), (∀ q ∈ U, AnalyticAt ℂ f (h4sPhaseToFive q)) →
        f1ZIsAnalytic m' U (liftSym f) := fun U hOU hCU hUs f hf =>
      h4s_f1ZIsAnalytic_ofDropQ0 hOU hCU
        (fun q hq => (AnalyticAt.zpow (n := m') ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)) (hUs hq)).mul
          ((hf q hq).comp (hFive_ana q (hUs hq))))
        (fun q hq c hc => by
          change (c * q.2 0) ^ m' * f (h4sPhaseToFive (q.1, c • q.2)) = _
          rw [mul_zpow, hFive_scale q hc]; ring)
    let P_glob1 : F1ZSym := liftSym p
    have hPg1_ana : f1ZIsAnalytic m' f1ConicSector P_glob1 :=
      hlift_ana f1ConicSector hOsec hCsec Set.Subset.rfl p fun q _ => hp_ana _ trivial
    let G_list1 : List (ℤ × (Fin M → Fin 5) × F1ZSym) :=
      (Finset.univ : Finset (Fin M → Fin 5)).toList.map fun I => (m', I, liftSym (g I))
    have hG1_ana : ∀ e ∈ G_list1, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2 := by
      intro e he
      simp only [G_list1, List.mem_map] at he
      obtain ⟨I, _, rfl⟩ := he
      exact ⟨by omega, hlift_ana W_src hOW hCW (fun _ h => h.1) (g I) fun q hq => hg_ana I _ hq.2⟩
    let sumG1 : F1ZSym := G_list1.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero
    have hsumG1_ana : f1ZIsAnalytic m' W_src sumG1 := by
      have hfold : ∀ l : List (Fin M → Fin 5),
          f1ZIsAnalytic m' W_src
            ((l.map fun I => (m', I, liftSym (g I))).foldr
              (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) := fun l => by
        induction l with
        | nil => exact h4s_f1ZIsAnalytic_zero hOW hCW m'
        | cons I l ihl =>
          exact h4s_f1ZIsAnalytic_add
            (hXProd_ana M m' I _ (hlift_ana W_src hOW hCW (fun _ h => h.1) (g I) fun q hq => hg_ana I _ hq.2))
            ihl
      exact hfold _
    have hsumG1_eval : ∀ q ∈ W_src,
        sumG1 m' q.1 q.2 = ∑ I : Fin M → Fin 5,
          (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) * ((q.2 0) ^ m' * g I (h4sPhaseToFive q)) := by
      intro q _
      have hfold_eval : ∀ (l : List (Fin M → Fin 5)),
          ((l.map fun I => (m', I, liftSym (g I))).foldr
            (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) m' q.1 q.2 =
          (l.map fun I => (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) *
            ((q.2 0) ^ m' * g I (h4sPhaseToFive q))).sum := fun l => by
        induction l with
        | nil => rfl
        | cons I l ihl =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons, f1ZAdd]
          rw [hXProd_prin M m' I _ q, ihl]
          simp only [liftSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      dsimp only [sumG1, G_list1]; rw [hfold_eval]
      have htoList : ∀ (f : (Fin M → Fin 5) → ℂ),
          ((Finset.univ : Finset (Fin M → Fin 5)).toList.map f).sum = ∑ I : Fin M → Fin 5, f I := by
        intro f; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      exact htoList _
    let R_low' : F1ZSym := f1ZSub R_low (f1ZAdd P_glob1 sumG1)
    have hR'_ana_m' : f1ZIsAnalytic m' W_src R_low' :=
      h4s_f1ZIsAnalytic_sub hR
        (h4s_f1ZIsAnalytic_add (h4s_f1ZIsAnalytic_mono hOW hCW (fun _ h => h.1) hPg1_ana) hsumG1_ana)
    have hR'_zero : ∀ q ∈ W_src, R_low' m' q.1 q.2 = 0 := by
      intro q hq
      have hhom := (hR.2.2.2.1 0).2 (q.1, ![1, q.2 1 / q.2 0, q.2 2 / q.2 0])
        (by
          have hs : (q.1, (q.2 0)⁻¹ • q.2) ∈ W_src := hCW q hq (q.2 0)⁻¹ (inv_ne_zero hq.1)
          have heq : (q.1, ![1, q.2 1 / q.2 0, q.2 2 / q.2 0]) = (q.1, (q.2 0)⁻¹ • q.2) := by
            refine Prod.ext rfl ?_; funext i; fin_cases i <;>
              simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, div_eq_inv_mul]
          rwa [heq]) (q.2 0) hq.1
      have hq_eq : (q.2 0) • (![1, q.2 1 / q.2 0, q.2 2 / q.2 0] : F1Coord) = q.2 := by
        funext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq.1]
      have hR_val : R_low m' q.1 q.2 = (q.2 0) ^ m' * hfun (h4sPhaseToFive q) := by
        simp only [f1Piece, f1ToDrop, Nat.cast_zero, sub_zero, hq_eq] at hhom
        rw [hhom]; congr 1
        dsimp only [hfun, h4sPhaseToFive]
        congr 1
        funext i; fin_cases i <;> rfl
      simp only [R_low', f1ZSub, f1ZAdd, hR_val, hsumG1_eval q hq]
      simp only [P_glob1, liftSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      rw [hh_eq (h4sPhaseToFive q) hq.2, mul_add, Finset.mul_sum]
      have hsum_eq : (∑ I : Fin M → Fin 5, (q.2 0) ^ m' *
          ((∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) * g I (h4sPhaseToFive q))) =
          ∑ I : Fin M → Fin 5, (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) *
            ((q.2 0) ^ m' * g I (h4sPhaseToFive q)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]; ring
    have hR'_ana : f1ZIsAnalytic (m - ((n + 1 : ℕ) : ℤ)) W_src R_low' := by
      have heq : m - ((n + 1 : ℕ) : ℤ) = m' - 1 := by omega
      rw [heq]; exact h4s_f1ZIsAnalytic_drop_down hR'_ana_m' hR'_zero
    refine ⟨f1ZAdd P_glob P_glob1, G ++ G_list1, R_low',
      h4s_f1ZIsAnalytic_add hPg (h4s_f1ZIsAnalytic_shift_up (by omega : m' ≤ m) hPg1_ana),
      fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hG e h1
        · exact hG1_ana e h2,
      hR'_ana, fun d q hq => ?_⟩
    have hfold_app : ∀ (l1 l2 : List (ℤ × (Fin M → Fin 5) × F1ZSym)),
        ((l1 ++ l2).foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 =
        (l1.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 +
        (l2.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 := by
      intro l1 l2; induction l1 with
      | nil => simp [f1ZZero]
      | cons a l1 ihl => simp only [List.cons_append, List.foldr_cons, f1ZAdd, ihl]; ring
    rw [hEq d q hq]
    simp only [f1ZAdd, R_low', f1ZSub, sumG1, hfold_app]
    ring

/-- A product with many centered coordinate factors has zero prescribed
coefficient after a local filtered map with the given classical phase. -/
private lemma mapped_product_vanishes (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W_src W_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {F : F1ZSym → F1ZSym}
    (hOt : IsOpen W_tgt) {q : F1PhasePt} (hq : q ∈ W_tgt)
    (hMap : f1IsLocalOpMap W_src W_tgt F (fun f z => f (Φ z)))
    (hCoord : ∀ j : Fin 5, f1ZIsAnalytic 0 W_src (h4sCoordVanSym (h4sPhaseToFive (Φ q)) j))
    (c0 : Fin 5 → ℂ) (hc0 : c0 = h4sPhaseToFive (Φ q))
    (m : ℤ) (N : ℕ) (I : Fin N → Fin 5) (P : F1ZSym) (hP : f1ZIsAnalytic m W_src P) :
    f1ZIsAnalytic m W_src (h4sXProd c0 m I P) ∧
    f1ZIsAnalytic m W_tgt (F (h4sXProd c0 m I P)) ∧
    h4sVanishAt q N m (F (h4sXProd c0 m I P)) := by
  have hCoord' : ∀ j : Fin 5, f1ZIsAnalytic 0 W_src (h4sCoordVanSym c0 j) := by
    rw [hc0]
    exact hCoord
  have hAt : ∀ j : Fin 5, h4sVanishAt q 1 0 (F (h4sCoordVanSym c0 j)) := by
    intro j k w hlen
    have hk : k = 0 := by omega
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hk; subst hw
    change f1Principal 0 (F (h4sCoordVanSym c0 j)) q = 0
    rw [(hMap.2.2.2.2.1 0 _ (hCoord' j)).2 q hq]
    simp [f1Principal, h4sCoordVanSym, f1OfDrop, f1DropQ0, hc0]
  induction N with
  | zero => exact ⟨hP, (hMap.2.2.2.2.1 m P hP).1, fun _ _ hlen => by omega⟩
  | succ N ih =>
    obtain ⟨hTail, hFTail, hVanishTail⟩ := ih (fun a => I a.succ)
    have hHead := hCoord' (I 0)
    have hProd : f1ZIsAnalytic m W_src (h4sXProd c0 m I P) := by
      simpa [h4sXProd, zero_add] using h4s_f1ZProd_analytic hF1 hHead hTail
    have hFHead := (hMap.2.2.2.2.1 0 _ hHead).1
    have hProduct := h4s_vanish_prod hq hFHead hFTail (hAt (I 0)) hVanishTail
    have hEq := hMap.2.2.2.2.2.1 0 m _ _ hHead hTail
    refine ⟨hProd, (hMap.2.2.2.2.1 m _ hProd).1, ?_⟩
    intro k w hlen
    have hev : f1Piece (f1ToDrop m (F (h4sXProd c0 m I P))) k =ᶠ[𝓝 q]
        f1Piece (f1ToDrop (0 + m) (f1ZProd 0 m (F (h4sCoordVanSym c0 (I 0)))
          (F (h4sXProd c0 m (fun a => I a.succ) P)))) k :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨W_tgt, hOt.mem_nhds hq, fun z hz => by
        simpa [f1Piece, f1ToDrop, zero_add, h4sXProd] using hEq (m - k) z hz⟩
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    exact hProduct k w (by omega)

/-- For a finite Taylor decomposition of an input, the local map at the
marked point evaluates just the parent polynomial at the tested degree. -/
private lemma map_evaluates_parent_part (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W_src W_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {F : F1ZSym → F1ZSym}
    (hOt : IsOpen W_tgt) {q : F1PhasePt} (hq : q ∈ W_tgt)
    (hMap : f1IsLocalOpMap W_src W_tgt F (fun f z => f (Φ z)))
    (hCoord : ∀ j : Fin 5, f1ZIsAnalytic 0 W_src (h4sCoordVanSym (h4sPhaseToFive (Φ q)) j))
    (m d : ℤ) (r : ℕ) (hr : d = m - (r : ℤ))
    (P P_glob R_low : F1ZSym) (G : List (ℤ × (Fin (2 * r + 1) → Fin 5) × F1ZSym))
    (hG : ∀ e ∈ G, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2)
    (hR : f1ZIsAnalytic (m - ((r + 1 : ℕ) : ℤ)) W_src R_low)
    (hEq : f1ZEqOn W_src P (f1ZAdd P_glob (f1ZAdd
      (G.foldr (fun e acc => f1ZAdd (h4sXProd (h4sPhaseToFive (Φ q)) e.1 e.2.1 e.2.2) acc) f1ZZero)
      R_low))) :
    F P d q.1 q.2 = F P_glob d q.1 q.2 := by
  let c0 := h4sPhaseToFive (Φ q)
  let M := 2 * r + 1
  have hWord : ∀ (e : ℤ × (Fin M → Fin 5) × F1ZSym),
      e.1 ≤ m → f1ZIsAnalytic e.1 W_src e.2.2 →
      F (h4sXProd c0 e.1 e.2.1 e.2.2) d q.1 q.2 = 0 := by
    rintro ⟨me, Ie, Ge⟩ hm hGe
    obtain ⟨_, hAna, hVanish⟩ := mapped_product_vanishes hF1 hOt hq hMap hCoord c0 rfl me M Ie Ge hGe
    by_cases hd : me < d
    · exact hAna.1 d hd q hq
    · push Not at hd
      let k := (me - d).toNat
      have hdk : d = me - (k : ℤ) := by dsimp [k]; omega
      have hkr : k ≤ r := by dsimp [k]; omega
      have hlt : ([] : List F1PhasePt).length + 2 * k < M := by simp [M]; omega
      rw [hdk]
      exact hVanish k [] hlt
  have hZero : F f1ZZero d q.1 q.2 = 0 := by
    have h0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext _ _ _; simp [f1ZSmul, f1ZZero]
    rw [h0, hMap.2.2.2.1 0 f1ZZero d q hq]
    simp [f1ZSmul]
  let sumTerms := fun l : List (ℤ × (Fin M → Fin 5) × F1ZSym) =>
    l.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero
  have hSum : ∀ l, (∀ e ∈ l, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2) →
      F (sumTerms l) d q.1 q.2 = 0 := by
    intro l
    induction l with
    | nil => intro _; exact hZero
    | cons e l ih =>
      intro hl
      have he := hl e (List.mem_cons_self ..)
      have hev := hWord e he.1 he.2
      have htail := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      simp only [sumTerms, List.foldr_cons]
      rw [hMap.2.2.1 _ _ d q hq]
      change F (h4sXProd c0 e.1 e.2.1 e.2.2) d q.1 q.2 + F (sumTerms l) d q.1 q.2 = 0
      rw [hev, htail, add_zero]
  have hLow : F R_low d q.1 q.2 = 0 :=
    (hMap.2.2.2.2.1 _ _ hR).1.1 d (by omega) q hq
  rw [hMap.1 _ _ hEq d q hq, hMap.2.2.1 _ _ d q hq]
  change _ + F (f1ZAdd (sumTerms G) R_low) d q.1 q.2 = _
  rw [hMap.2.2.1 _ _ d q hq]
  simp [f1ZAdd, hSum G hG, hLow]

theorem S_9_7_sheaf_comparison_by_parent_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_9_7_sheaf_comparison_by_parent_v1 := by
  intro U_src U_tgt Φ F G hOsrc hCsrc hSsrc hΦ_cont hΦ_scale hF hG hGlob
    V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps m P hP
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCsec : f1IsConic f1ConicSector := fun q hq c hc => mul_ne_zero hc hq
  have hFive_ana : AnalyticOnNhd ℂ h4sPhaseToFive f1ConicSector := fun q hq => by
    have h0 : q.2 0 ≠ 0 := hq
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    exact h4s_analyticAt_fin5 (hy 0) (hy 1) (hy 2) ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)
  have hFive_scale : ∀ (q : F1PhasePt) {c : ℂ}, c ≠ 0 → h4sPhaseToFive (q.1, c • q.2) = h4sPhaseToFive q :=
    fun q {c} hc => by funext i; fin_cases i <;> simp [h4sPhaseToFive, mul_div_mul_left _ _ hc]
  have hFV := hF V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps
  have hGV := hG V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps
  intro d q0 hq0
  by_cases hdm : m < d
  · rw [(hFV.2.2.2.2.1 m P hP).1.1 d hdm q0 hq0,
      (hGV.2.2.2.2.1 m P hP).1.1 d hdm q0 hq0]
  · let r := (m - d).toNat
    have hdr : d = m - (r : ℤ) := by dsimp [r]; omega
    let x := Φ q0
    have hx : x ∈ V_src := hMaps hq0
    have hx_sec : x ∈ f1ConicSector := hSsrc (hVs hx)
    let c0 : Fin 5 → ℂ := h4sPhaseToFive x
    have hnb_src : ∃ δ : ℝ, 0 < δ ∧
        {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ} ⊆ V_src := by
      let emb : (Fin 5 → ℂ) → F1PhasePt := fun z => (![z 0, z 1, z 2], ![1, z 3, z 4])
      have hemb_cont : Continuous emb :=
        (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
          (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_apply 3
            · exact continuous_apply 4)
      have hemb_x : emb c0 ∈ V_src := by
        have hs : (x.1, (x.2 0)⁻¹ • x.2) ∈ V_src := hCVs x hx (x.2 0)⁻¹ (inv_ne_zero hx_sec)
        have heq : emb c0 = (x.1, (x.2 0)⁻¹ • x.2) := by
          apply Prod.ext
          · funext i; fin_cases i <;> rfl
          · funext i; fin_cases i <;>
              simp [emb, c0, h4sPhaseToFive, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx_sec, div_eq_inv_mul]
        rwa [heq]
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hOVs.preimage hemb_cont) c0 hemb_x
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have h1 : emb (h4sPhaseToFive q) ∈ V_src := hδ_sub hq.2
      have h2 : (q.1, q.2 0 • (emb (h4sPhaseToFive q)).2) = q := by
        refine Prod.ext rfl ?_; funext i; fin_cases i <;>
          simp [emb, h4sPhaseToFive, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq.1]
      have h3 : (emb (h4sPhaseToFive q)).1 = q.1 := by funext i; fin_cases i <;> rfl
      have h4 := hCVs (emb (h4sPhaseToFive q)) h1 (q.2 0) hq.1
      rwa [h3, h2] at h4
    obtain ⟨δ, hδ, hWsrc_sub⟩ := hnb_src
    let W_src : Set F1PhasePt := {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ}
    have hOWs : IsOpen W_src := hFive_ana.continuousOn.isOpen_inter_preimage hOsec Metric.isOpen_ball
    have hCWs : f1IsConic W_src := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [hFive_scale q hc]; exact hq.2⟩
    have hx_Ws : x ∈ W_src := ⟨hx_sec, Metric.mem_ball_self hδ⟩
    let W_tgt : Set F1PhasePt := V_tgt ∩ Φ ⁻¹' W_src
    have hOWt : IsOpen W_tgt := (hΦ_cont.mono hVt).isOpen_inter_preimage hOVt hOWs
    have hCWt : f1IsConic W_tgt := fun q hq c hc =>
      ⟨hCVt q hq.1 c hc, by
        show Φ (q.1, c • q.2) ∈ W_src
        rw [hΦ_scale q (hVt hq.1) c hc]; exact hCWs (Φ q) hq.2 c hc⟩
    have hqW : q0 ∈ W_tgt := ⟨hq0, hx_Ws⟩
    have hFW := hF W_src W_tgt hOWs hCWs (hWsrc_sub.trans hVs) hOWt hCWt
      (Set.inter_subset_left.trans hVt) (fun _ h => h.2)
    have hGW := hG W_src W_tgt hOWs hCWs (hWsrc_sub.trans hVs) hOWt hCWt
      (Set.inter_subset_left.trans hVt) (fun _ h => h.2)
    obtain ⟨P_glob, terms, R_low, hPg, hTerms, hR, hDecomp⟩ :=
      h4s_sym_decomp hF1 hx_sec hδ (2 * r + 1) (r + 1) m P
        (h4s_f1ZIsAnalytic_mono hOWs hCWs hWsrc_sub hP)
    have hCoord : ∀ j : Fin 5, f1ZIsAnalytic 0 W_src (h4sCoordVanSym c0 j) := fun j =>
      h4s_f1ZIsAnalytic_ofDropQ0 hOWs hCWs
        (fun q hq => (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp
          (hFive_ana q hq.1)).sub analyticAt_const)
        (fun q _ c hc => by simp [hFive_scale q hc])
    have hFp := map_evaluates_parent_part hF1 hOWt hqW hFW hCoord m d r hdr
      P P_glob R_low terms hTerms hR hDecomp
    have hGp := map_evaluates_parent_part hF1 hOWt hqW hGW hCoord m d r hdr
      P P_glob R_low terms hTerms hR hDecomp
    exact hFp.trans ((hGlob m P_glob (h4s_f1ZIsAnalytic_mono hOsrc hCsrc hSsrc hPg)
      d q0 (hVt hq0)).trans hGp.symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
