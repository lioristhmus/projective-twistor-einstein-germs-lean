module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_stage_log_skew_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

private theorem h5PhaseToContact_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h5PhaseToContact_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h5PhaseOver_open {V : Set P9Pt} (hV : IsOpen V) : IsOpen (h5PhaseOver V) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((h5PhaseToContact_analytic q hq.1).continuousAt.eventually (hV.mem_nhds hq.2))

private theorem h5PhaseOver_conic (V : Set P9Pt) : f1IsConic (h5PhaseOver V) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (h5PhaseToContact_scale q c hc).symm ▸ hq.2⟩

private theorem h5HomLift_analytic {V : Set P9Pt} {h : P9Pt → ℂ} (hh : AnalyticOnNhd ℂ h V) :
    AnalyticOnNhd ℂ (f1HomLift h) (h5PhaseOver V) := by
  intro q hq
  have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact hp0.mul (AnalyticAt.comp (g := h) (f := f1PhaseToContact)
    (hh (f1PhaseToContact q) hq.2) (h5PhaseToContact_analytic q hq.1))

private theorem h5HomLift_homog (V : Set P9Pt) (h : P9Pt → ℂ) :
    f1IsHomog 1 (h5PhaseOver V) (f1HomLift h) := by
  intro q _ c hc
  unfold f1HomLift
  rw [h5PhaseToContact_scale q c hc]
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem h5JetCoeff_sum {ι : Type} (M : ℕ) (s : Finset ι) (f : ι → JetAlgebra M)
    (r : ℕ) : jetCoeff M (∑ a ∈ s, f a) r = ∑ a ∈ s, jetCoeff M (f a) r := by
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial M)
  exact map_sum c f s

private theorem h5JetCoeff_smul_pow (hBasic : T_5_jet_coeff_basic) (M n r : ℕ) (c : ℂ)
    (hr : r ≤ M) :
    jetCoeff M (c • parameter M ^ n) r = if r = n then c else 0 := by
  rw [(hBasic M).2.1]
  by_cases hn : n ≤ M
  · rw [(hBasic M).2.2.2.2.1 n r hn]
    split_ifs <;> simp
  · have he : M + 1 ≤ n := by omega
    have hm : (M + 1) + (n - (M + 1)) = n := by omega
    have hpow : parameter M ^ n = 0 := by
      rw [← hm, pow_add, parameter_pow_succ, zero_mul]
    rw [hpow]
    have hz := (hBasic M).2.2.2.1 0 r
    rw [map_zero] at hz
    have hrn : r ≠ n := by omega
    simp [hz, hrn]

private theorem h5JetCoeff_poly (hBasic : T_5_jet_coeff_basic) (M r : ℕ) (hr : r ≤ M)
    (c : ℕ → ℂ) :
    jetCoeff M (∑ n ∈ Finset.range (M + 1), c n • parameter M ^ n) r = c r := by
  rw [h5JetCoeff_sum, Finset.sum_eq_single r]
  · simp only [h5JetCoeff_smul_pow hBasic M r r (c r) hr, ite_true]
  · intro b _ hb
    simp [h5JetCoeff_smul_pow hBasic M b r (c b) hr, Ne.symm hb]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim

private theorem h5JetCoeff_ofCoeffs (hBasic : T_5_jet_coeff_basic) (M r : ℕ) (hr : r ≤ M)
    (c : ℕ → F1ZSym) : f1JetCoeff M r (f1JetOfCoeffs M c) = c r := by
  funext d y p
  exact h5JetCoeff_poly hBasic M r hr (fun n => c n d y p)

private theorem h5SkewOfDrop_analytic {m : ℤ} {U : Set F1PhasePt} {A : F1DropSym}
    (h : f1DropIsAnalytic m U A) : f1ZIsAnalytic m U (f1OfDrop m A) := by
  have heq : f1ToDrop m (f1OfDrop m A) = A := by
    funext r y p
    unfold f1ToDrop f1OfDrop
    have hle : m - (r : ℤ) ≤ m := by omega
    have hr : (m - (m - (r : ℤ))).toNat = r := by omega
    rw [ite_eq_left hle, hr]
  refine ⟨fun d hd q _ => ?_, ?_⟩
  · simp [f1OfDrop, not_le.mpr hd]
  · rw [heq]; exact h

private theorem correctedZeroAdjoint : f1ZAdjoint 1 f1ZZero = f1ZZero := by
  have hY (i : Fin 3) : f1DY i (fun _ => (0 : ℂ)) = fun _ => 0 := by
    funext q
    simp [f1DY]
  have hP (i : Fin 3) : f1DP i (fun _ => (0 : ℂ)) = fun _ => 0 := by
    funext q
    simp [f1DP]
  have hIterY (r : Fin 3 → ℕ) : f1IterY r (fun _ => (0 : ℂ)) = fun _ => 0 := by
    simp only [f1IterY, Function.iterate_fixed (hY _)]
  have hIterP (r : Fin 3 → ℕ) : f1IterP r (fun _ => (0 : ℂ)) = fun _ => 0 := by
    simp only [f1IterP, Function.iterate_fixed (hP _)]
  funext d y p
  unfold f1ZAdjoint f1OfDrop f1ToDrop f1DropAdjoint f1ZZero
  split_ifs
  · apply Finset.sum_eq_zero
    intro r _
    unfold f1MultiSum
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    change _ * f1IterP _ (f1IterY _ (fun _ => (0 : ℂ))) (y, p) = 0
    rw [hIterY, hIterP, mul_zero]
  · rfl

theorem S_9_7_corrected_stage_log_skew_v1_v1
    (hIdeal : T_5_ideal_calculus) (hBasic : T_5_jet_coeff_basic)
    (hF1 : T_f_1_local_model_v1) : T_9_7_corrected_stage_log_skew_v1 := by
  intro k P a E hExec p hp N i j
  dsimp only
  let C := E.stage N p
  let V := C.overlap j i
  let U := h5PhaseOver V
  let log := C.logCoeff i j
  let A : ℕ → F1ZSym := fun r =>
    if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (f1HomLift (log r)))
  let B := f1JetOfCoeffs N A
  have hStage := hExec.1.2.2.2 p hp
  have hV : IsOpen V := ((hStage.1 N).2.1 j i).1
  have hU := h5PhaseOver_open hV
  have hConic := h5PhaseOver_conic V
  obtain ⟨h0, hdown, _⟩ := hIdeal 5 k5NormalIdx V hV
  have hLog (r : ℕ) : AnalyticOnNhd ℂ (log r) V := by
    apply (h0 _).mp
    exact hdown 0 _ (hdown 1 _ (hdown 2 _ (hStage.2.2.2.2.2.2.1 N i j r)))
  have hLift (r : ℕ) := hF1.2.2.2.1 U (f1HomLift (log r)) hU hConic
    (h5HomLift_analytic (hLog r)) (h5HomLift_homog V (log r))
  have hCoeff (r : ℕ) (hr : r ≤ N) : f1JetCoeff N r B = A r :=
    h5JetCoeff_ofCoeffs hBasic N r hr A
  refine ⟨hU, hConic, ?_, ?_, ?_, ?_, hStage.2.2.2.2.2.1 N i j⟩
  · intro r hr
    change f1ZIsAnalytic 1 U (f1JetCoeff N r B)
    rw [hCoeff r hr]
    by_cases hr0 : r = 0
    · simpa only [A, hr0, ite_true] using hF1.2.2.2.2.2.2.2.2.2.2.1.1 U hU hConic 1
    · simpa only [A, hr0, ite_false] using h5SkewOfDrop_analytic (hLift r).1
  · intro d q _
    change f1JetCoeff N 0 B d q.1 q.2 = 0
    rw [hCoeff 0 (Nat.zero_le N)]
    rfl
  · intro d q hq
    change (∑ r ∈ Finset.range (N + 1),
      (f1ZAdjoint 1 (f1JetCoeff N r B) d q.1 q.2) • parameter N ^ r) =
      -(∑ r ∈ Finset.range (N + 1), (A r d q.1 q.2) • parameter N ^ r)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hCoeff r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), ← neg_smul]
    congr 1
    by_cases hr0 : r = 0
    · simp [A, hr0, correctedZeroAdjoint, f1ZZero]
    · simp only [A, hr0, ite_false, f1ZAdjoint]
      have hDrop : f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (f1HomLift (log r)))) =
          f1SkewLift (f1HomLift (log r)) := by
        funext l y v
        unfold f1ToDrop f1OfDrop
        have hle : (1 : ℤ) - (l : ℤ) ≤ 1 := by omega
        have hsub : (1 - (1 - (l : ℤ))).toNat = l := by omega
        rw [ite_eq_left hle, hsub]
      rw [hDrop]
      unfold f1OfDrop
      split_ifs
      · exact (hLift r).2.2 _ q hq
      · simp
  · intro r hr q hq
    change f1Principal 1 (f1JetCoeff N r B) q =
      if r = 0 then 0 else f1HomLift (log r) q
    rw [hCoeff r hr]
    by_cases hr0 : r = 0
    · simp [A, hr0, f1Principal, f1ZZero]
    · simpa [A, hr0, f1Principal, f1OfDrop] using (hLift r).2.1 q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
