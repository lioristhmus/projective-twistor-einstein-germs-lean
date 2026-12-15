module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6c_lorentz_ruling_swap_witness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

/-!
# Solution Card for Helper Theorem J.6c (`S_j_6c_lorentz_ruling_swap_witness_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6c_lorentz_ruling_swap_witness_v1_v1`), zero
`S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*` imports, complete proof with zero warnings, and
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Private Helpers for Part 5c: Strongly Pinned Ruling-Swapping Coupled Lorentz Witness -/

private theorem j6_conicSector_open_conic :
    IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd),
    fun _ hq _ hc => mul_ne_zero hc hq⟩

private theorem j6_g1Tube_open_conic {V : Set G1Q} {rZ rTheta : ℝ}
    (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTheta) ∧ f1IsConic (g1Tube V rZ rTheta) := by
  refine ⟨?_, ?_⟩
  · have hP0 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hBaseCont : Continuous g1BaseQ := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have hQ : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := hOV.preimage hBaseCont
    have hZ : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
      isOpen_lt (((continuous_apply 0).comp continuous_fst).norm) continuous_const
    have hCont1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 1).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hCont2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      ((((continuous_apply 2).comp continuous_snd).continuousOn).div
        (((continuous_apply 0).comp continuous_snd).continuousOn) fun _ h => h).norm
    have hT1 := hCont1.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hT2 := hCont2.isOpen_inter_preimage hP0 (isOpen_Iio (a := rTheta))
    have hEq : g1Tube V rZ rTheta =
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 1 / pt.2 0‖ < rTheta}) ∩
        ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | ‖pt.2 2 / pt.2 0‖ < rTheta}) ∩
        {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} := by
      ext pt; constructor
      · intro h; exact ⟨⟨⟨⟨h.1, h.2.2.2.1⟩, ⟨h.1, h.2.2.2.2⟩⟩, h.2.1⟩, h.2.2.1⟩
      · intro h; exact ⟨h.1.1.1.1, h.1.2, h.2, h.1.1.1.2, h.1.1.2.2⟩
    rw [hEq]; exact ((hT1.inter hT2).inter hQ).inter hZ
  · intro pt hpt c hc
    refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
    · change ‖(c * pt.2 1) / (c * pt.2 0)‖ < rTheta
      rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.1
    · change ‖(c * pt.2 2) / (c * pt.2 0)‖ < rTheta
      rw [mul_div_mul_left _ _ hc]; exact hpt.2.2.2.2

private theorem j6_expInvP0_analytic (c : ℂ) :
    f1ZIsAnalytic 0 f1ConicSector (g5ExpInvP0 c) := by
  have ⟨hO, hC⟩ := j6_conicSector_open_conic
  refine ⟨fun d hd q _ => by have hnd : ¬ d ≤ 0 := (by omega); simp [g5ExpInvP0, hnd],
    hO, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r =
        fun q : F1PhasePt => ((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [hEq]
    refine ⟨fun q hq => analyticAt_const.mul
        ((analyticAt_const.div (((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q) hq).pow r),
      fun q _ s _ => ?_⟩
    change ((r.factorial : ℂ))⁻¹ * (c / (s * q.2 0)) ^ r =
      s ^ ((0 : ℤ) - (r : ℤ)) * (((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r)
    rw [div_mul_eq_div_div, div_pow, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · by_cases hKe : K.Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hKe
        ((((continuous_apply 0).comp continuous_snd).norm).continuousOn)
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKs hq0)
      refine ⟨1, max 1 (‖c‖ / ‖q0.2 0‖), zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      change ‖g5ExpInvP0 c ((0 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _
      simp only [g5ExpInvP0, hle, ↓reduceIte, htn, norm_mul, norm_inv, Complex.norm_natCast,
        norm_pow, norm_div]
      have hinv_le : ((r.factorial : ℝ))⁻¹ ≤ (r.factorial : ℝ) := by
        have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        exact (inv_le_one_of_one_le₀ hf).trans hf
      have hdiv_le : ‖c‖ / ‖q.2 0‖ ≤ max 1 (‖c‖ / ‖q0.2 0‖) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) hpos (hmin hq)).trans (le_max_right _ _)
      calc ((r.factorial : ℝ))⁻¹ * (‖c‖ / ‖q.2 0‖) ^ r
          ≤ (r.factorial : ℝ) * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r :=
            mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hdiv_le r) (by positivity) (by positivity)
        _ = 1 * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKe; subst hKe
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private theorem j6_expInvP0_dir_zero (c : ℂ) (r : ℕ) {v : F1PhasePt} (hv : v.2 0 = 0) :
    Set.EqOn (fun q => fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q v)
      (fun _ => 0) f1ConicSector := by
  intro q hq
  let emb : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
  have hdiff : DifferentiableAt ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q :=
    ((j6_expInvP0_analytic c).2.2.2.1 r).1 q hq |>.differentiableAt
  have h1 : HasFDerivAt (fun t : ℂ => q + t • v) emb 0 := by
    have heq : (fun t : ℂ => q + t • v) = fun t => emb t + q := by
      funext t; simp [emb, add_comm]
    rw [heq]
    have h := (emb.hasFDerivAt (x := (0 : ℂ))).fun_add (hasFDerivAt_const (𝕜 := ℂ) q (0 : ℂ))
    rwa [add_zero] at h
  have hcomp : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      ((fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q).comp emb) 0 := by
    have hdiff' : HasFDerivAt (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)
        (fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q) (q + (0 : ℂ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hdiff'.comp (0 : ℂ) h1
  have hzero : HasFDerivAt (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v))
      (0 : ℂ →L[ℂ] ℂ) 0 := by
    have heq : (fun t : ℂ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (q + t • v)) =
        fun _ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r q := by
      funext t; simp [f1Piece, f1ToDrop, g5ExpInvP0, hv]
    rw [heq]; exact hasFDerivAt_const (𝕜 := ℂ) _ 0
  have hEq := hcomp.unique hzero
  have happ := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hEq
  simpa [emb] using happ

private theorem j6_expInvP0_algebra (hF1 : T_f_1_local_model_v1) (c c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) ∧
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 c1) (g5ExpInvP0 c2)) (g5ExpInvP0 (c1 + c2)) ∧
    g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 c) := by
  have hO := j6_conicSector_open_conic.1
  have hProdCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g f1ConicSector → Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f)
        ((fun h z => fderiv ℂ h z v)^[k] g) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro f g h z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih h)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev)
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (j6_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (j6_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (j6_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have h0 : f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne := by
    intro d q _
    unfold g5ExpInvP0 f1ZOne f1OfDrop f1DropOne
    split_ifs with h1 h2
    · rw [h2]; simp
    · have hne : (-d).toNat ≠ 0 := by omega
      simp [zero_div, zero_pow hne]
    · rfl
  have hadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      set k := (0 - d).toNat
      have hneg_eq : ∀ r : ℕ, Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))
          (f1Piece (f1ToDrop 0 (g5ExpInvP0 (-c))) r) f1ConicSector := by
        intro r z _
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
        simp only [f1NegMom, f1Piece, f1ToDrop, g5ExpInvP0, hle, ↓reduceIte, htn, Pi.neg_apply]
        rw [div_neg, ← neg_div]
      rw [Finset.sum_eq_single k]
      · have hEq := hneg_eq k hq
        have hdk : (0 : ℤ) - (k : ℤ) = d := by omega
        change f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) k))) q) =
          g5ExpInvP0 (-c) d q.1 q.2
        rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]; rw [hEq]
        change g5ExpInvP0 (-c) ((0 : ℤ) - (k : ℤ)) q.1 q.2 = g5ExpInvP0 (-c) d q.1 q.2; rw [hdk]
      · intro r hr hne
        have hrlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r := by have := Finset.mem_range.mp ha0; omega
        have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
        have hlen : (![a0, a1, k - r - a0 - a1] 0) + (![a0, a1, k - r - a0 - a1] 1) +
            (![a0, a1, k - r - a0 - a1] 2) ≠ 0 := by simp; omega
        have hYeq : Set.EqOn (f1IterY ![a0, a1, k - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)))
            (fun _ => 0) f1ConicSector := fun z hz =>
          (hDirCongr _ _ (hDirCongr _ _ (hDirCongr _ _ (hneg_eq r))) hz).trans (hIterY0 (-c) r _ hlen hz)
        have hPz := hDirZero (0, Pi.single 2 1) (k - r - a0 - a1)
          (hDirZero (0, Pi.single 1 1) a1 (hDirZero (0, Pi.single 0 1) a0 hYeq)) hq
        change ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))) q = 0
        rw [show f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0 from hPz, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    · simp [g5ExpInvP0, hd]
  have hprod : ∀ a b : ℂ, f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b))
      (g5ExpInvP0 (a + b)) := by
    intro a b d q hq
    unfold f1ZProd f1OfDrop; rw [zero_add]
    split_ifs with hd
    · set k := (0 - d).toNat
      unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (∑ s ∈ Finset.range (k + 1 - r),
            f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 b)) s) (q.1, q.2)) =
          ((r.factorial : ℂ))⁻¹ * (a / q.2 0) ^ r *
            (((k - r).factorial : ℂ))⁻¹ * (b / q.2 0) ^ (k - r) := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.sum_eq_single (k - r)]
        · rw [Nat.sub_self]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, g5ExpInvP0]; ring
        · intro s hs hne
          have hsk : s < k - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k - r - s := by have := Finset.mem_range.mp ha0; omega
          have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
          have hlen : (![a0, a1, k - r - s - a0 - a1] 0) + (![a0, a1, k - r - s - a0 - a1] 1) +
              (![a0, a1, k - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
          dsimp only; rw [hIterY0 b s _ hlen hq, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      rw [Finset.sum_congr rfl hterm]
      simp only [g5ExpInvP0, hd, ↓reduceIte]
      change _ = ((k.factorial : ℂ))⁻¹ * ((a + b) / q.2 0) ^ k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf
      rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, add_div, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k.factorial : ℂ) = (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrk).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      rw [hch]; field_simp [hrf, hkrf]
    · simp [g5ExpInvP0, hd]
  refine ⟨h0, hadj, hprod c1 c2, j6_expInvP0_analytic c,
    ⟨(j6_expInvP0_analytic c).1, fun q _ => by simp [g5ExpInvP0]⟩, ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 c) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 (-c)) (g5ExpInvP0 c) d q.1 q.2 :=
          hProdCongr f1ConicSector hO 0 0 _ _ _ _ hadj (fun _ _ _ => rfl) d q hq
      _ = g5ExpInvP0 (-c + c) d q.1 q.2 := hprod (-c) c d q hq
      _ = f1ZOne d q.1 q.2 := by rw [neg_add_cancel]; exact h0 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (g5ExpInvP0 c) (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 c) (g5ExpInvP0 (-c)) d q.1 q.2 :=
          hProdCongr f1ConicSector hO 0 0 _ _ _ _ (fun _ _ _ => rfl) hadj d q hq
      _ = g5ExpInvP0 (c + -c) d q.1 q.2 := hprod c (-c) d q hq
      _ = f1ZOne d q.1 q.2 := by rw [add_neg_cancel]; exact h0 d q hq

private theorem j6_expInvP0_g1Act (c : ℂ) (f : G1ModForm) (r : ℕ) (q : G1Q) (t : ℂ) :
    g1Act 0 (g5ExpInvP0 c) f r q t =
      ∑ r0 ∈ Finset.range (r + 1),
        (((r - r0).factorial : ℂ))⁻¹ * c ^ (r - r0) *
          t ^ (-((r - r0 : ℕ) : ℤ)) * f r0 q t := by
  have hO := j6_conicSector_open_conic.1
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      Set.EqOn g (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro g hg z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hg)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hTay : ∀ (l h b0 b1 : ℕ),
      g1SymTaylorCoeff 0 (g5ExpInvP0 c) l h ![b0, b1] q =
        if h = 0 ∧ b0 = 0 ∧ b1 = 0 then ((l.factorial : ℂ))⁻¹ * c ^ l else 0 := by
    intro l h b0 b1
    have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ f1ConicSector := by simp [f1ConicSector]
    have hpiece : f1ZPiece (g5ExpInvP0 c) (0 - (l : ℤ)) = f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l := rfl
    unfold g1SymTaylorCoeff
    rw [hpiece]
    by_cases hcond : h = 0 ∧ b0 = 0 ∧ b1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hcond
      simp [f1Piece, f1ToDrop, g5ExpInvP0]
    · simp only [hcond, ↓reduceIte]
      have hval0 : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) l))))
          (![0, q 0, q 1], ![1, 0, 0]) = 0 := by
        by_cases hb1 : b1 ≠ 0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb1
          rw [Function.iterate_succ_apply]
          exact hDirZero _ h (hDirZero _ b0 (hDirZero _ k
            (j6_expInvP0_dir_zero c l (v := (0, Pi.single 2 1)) (by simp)))) hpt
        · push Not at hb1; subst hb1; rw [Function.iterate_zero_apply]
          by_cases hb0 : b0 ≠ 0
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
            rw [Function.iterate_succ_apply]
            exact hDirZero _ h (hDirZero _ k
              (j6_expInvP0_dir_zero c l (v := (0, Pi.single 1 1)) (by simp))) hpt
          · push Not at hb0; subst hb0; rw [Function.iterate_zero_apply]
            have hh : h ≠ 0 := by intro h0; exact hcond ⟨h0, rfl, rfl⟩
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
            rw [Function.iterate_succ_apply]
            exact hDirZero _ k (j6_expInvP0_dir_zero c l (v := (Pi.single 0 1, 0)) rfl) hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hval0, mul_zero]
  unfold g1Act
  refine Finset.sum_congr rfl fun r0 hr0 => ?_
  have hr0r : r0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
  rw [Finset.sum_eq_single (r - r0)]
  · have hsub : r + 1 - r0 - (r - r0) = 1 := by omega
    rw [hsub, Finset.sum_range_one]
    simp only [Nat.sub_zero, Finset.sum_range_one, Nat.sub_self]
    rw [hTay (r - r0) 0 0 0]
    simp [g1ModIterQ, g1ModPiece]
    ring
  · intro l hl hne
    have hlt : l < r - r0 := lt_of_le_of_ne (by have := Finset.mem_range.mp hl; omega) hne
    refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hh' : h ≤ r - r0 - l := by have := Finset.mem_range.mp hh; omega
    have hb0' : b0 ≤ r - r0 - l - h := by have := Finset.mem_range.mp hb0; omega
    have hnot : ¬ (h = 0 ∧ b0 = 0 ∧ r - r0 - l - h - b0 = 0) := by omega
    dsimp only
    rw [hTay l h b0 (r - r0 - l - h - b0)]
    simp [hnot]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

private theorem j6_expInvP0_ad_y0_neg2 (hF1 : T_f_1_local_model_v1) (c : ℂ) :
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    q0 ∈ f1ConicSector ∧ g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
  intro q0
  have hO := j6_conicSector_open_conic.1
  have hProdCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hq0 : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  refine ⟨hq0, ?_⟩
  have hadj := (j6_expInvP0_algebra hF1 c c c).2.1
  have hDY_y0 : ∀ (i : Fin 3) (q : F1PhasePt),
      f1DY i (fun z : F1PhasePt => z.1 0) q = if i = 0 then 1 else 0 := by
    intro i q
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have hL : (fun z : F1PhasePt => z.1 0) = L := rfl
    rw [f1DY, hL, L.fderiv]; fin_cases i <;> simp [L]
  have hconst0 : ∀ (i : Fin 3) (k : ℕ) (val : ℂ) (z : F1PhasePt),
      (f1DY i)^[k] (fun _ : F1PhasePt => val) z = if k = 0 then val else 0 := by
    intro i k val; induction k with
    | zero => intro _; simp
    | succ k _ =>
      intro z; rw [Function.iterate_succ_apply]
      have h0 : f1DY i (fun _ : F1PhasePt => val) = fun _ => 0 := by
        funext w; unfold f1DY; rw [fderiv_const_apply]; rfl
      rw [h0]
      have hiter0 : ∀ (m : ℕ) (w : F1PhasePt), (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) w = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro w; rw [Function.iterate_succ_apply']
          have hfun : (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext ihm
          rw [hfun]; unfold f1DY; rw [fderiv_const_apply]; rfl
      simp [hiter0]
  have hIterY_y0 : ∀ (α : Fin 3 → ℕ) (q : F1PhasePt),
      f1IterY α (fun z : F1PhasePt => z.1 0) q =
        if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 0
        else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := by
    intro α q; unfold f1IterY
    cases h0 : α 0 with
    | zero =>
      rw [Function.iterate_zero_apply]
      cases h1 : α 1 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h2 : α 2 with
        | zero => simp
        | succ k2 =>
          rw [Function.iterate_succ_apply]
          have h2z : f1DY 2 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
          rw [h2z, hconst0]; simp
      | succ k1 =>
        rw [Function.iterate_succ_apply]
        have h1z : f1DY 1 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
        rw [h1z]
        have h10 : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10, hconst0]; simp
    | succ k0 =>
      rw [Function.iterate_succ_apply]
      have h01 : f1DY 0 (fun z : F1PhasePt => z.1 0) = fun _ => 1 := funext fun z => by simp [hDY_y0]
      rw [h01]
      cases k0 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h1 : α 1 with
        | zero =>
          rw [Function.iterate_zero_apply]
          cases h2 : α 2 with
          | zero => simp
          | succ k2 =>
            rw [Function.iterate_succ_apply]
            have h20 : f1DY 2 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
              funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
            rw [h20, hconst0]; simp
        | succ k1 =>
          rw [Function.iterate_succ_apply]
          have h10 : f1DY 1 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
            funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
          rw [h10]
          have h10' : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => by rw [hconst0]; split_ifs <;> rfl
          rw [h10', hconst0]; simp
      | succ k0' =>
        rw [Function.iterate_succ_apply]
        have h00 : f1DY 0 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
          funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
        rw [h00]
        have h00' : (f1DY 0)^[k0'] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h00']
        have h10' : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10', hconst0]; simp
  have hDP0_inv : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 = -c := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1 = fun q : F1PhasePt => c * (q.2 0)⁻¹ := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0, div_eq_mul_inv]
    rw [heq, f1DP]
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have h1 : HasFDerivAt (fun q : F1PhasePt => (L q)⁻¹) ((-(L q0 ^ 2)⁻¹) • L) q0 :=
      (hasDerivAt_inv (by simp [L, q0])).comp_hasFDerivAt q0 L.hasFDerivAt
    have h2 := h1.const_mul c
    change (fderiv ℂ (fun q => c * (L q)⁻¹) q0) (0, Pi.single 0 1) = -c
    rw [h2.fderiv]; simp [L, q0]
  have hDP0_one : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 = 0 := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0 = fun _ : F1PhasePt => (1 : ℂ) := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [heq, f1DP, fderiv_const_apply]; rfl
  have hAd_eq : g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 =
      f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 :=
    hProdCongr f1ConicSector hO 0 0 _ _ _ _ (fun _ _ _ => rfl) hadj (-2) q0 hq0
  rw [hAd_eq]
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k; induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply']
      have hev := Filter.eventually_of_mem (hO.mem_nhds hz) (ih hf)
      rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (Filter.EventuallyEq.fderiv_eq hev),
        fderiv_const_apply]; rfl
  have hIterY0 : ∀ (a : ℂ) (r : ℕ) (α : Fin 3 → ℕ), α 0 + α 1 + α 2 ≠ 0 →
      Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r)) (fun _ => 0) f1ConicSector := by
    intro a r α hα
    by_cases h0 : α 0 ≠ 0
    · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
      unfold f1IterY; rw [hk0, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (j6_expInvP0_dir_zero a r (v := (Pi.single 0 1, 0)) rfl)))
    · by_cases h1 : α 1 ≠ 0
      · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have h0' : α 0 = 0 := not_not.mp h0
        unfold f1IterY; rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
        exact hDirZero _ (α 2) (hDirZero _ k1 (j6_expInvP0_dir_zero a r (v := (Pi.single 1 1, 0)) rfl))
      · have h0' : α 0 = 0 := not_not.mp h0
        have h1' : α 1 = 0 := not_not.mp h1
        have h2 : α 2 ≠ 0 := by omega
        obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
        unfold f1IterY; rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2, Function.iterate_succ_apply]
        exact hDirZero _ k2 (j6_expInvP0_dir_zero a r (v := (Pi.single 2 1, 0)) rfl)
  have houter : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 =
      ∑ r ∈ Finset.range 3,
        f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(r : ℤ)) q0.1 q0.2 *
          g5ExpInvP0 (-c) (-((2 - r : ℕ) : ℤ)) q0.1 q0.2 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_eq_single (2 - r)]
    · rw [Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    · intro s hs hne
      have hslt : s < 2 - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have ha0' : a0 ≤ 2 - r - s := by have := Finset.mem_range.mp ha0; omega
      have ha1' : a1 ≤ 2 - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
      have hlen : (![a0, a1, 2 - r - s - a0 - a1] 0) + (![a0, a1, 2 - r - s - a0 - a1] 1) +
          (![a0, a1, 2 - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
      dsimp only; rw [hIterY0 (-c) s _ hlen hq0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [houter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hY0 : ∀ α : Fin 3 → ℕ, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) q0 = 0 := by
    intro α; unfold f1IterY
    have h0 : (f1DY 0)^[α 0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    have h1 : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
      funext fun z => by rw [hconst0]; split_ifs <;> rfl
    rw [h0, h1, hconst0]; split_ifs <;> rfl
  have hy0_piece : ∀ s : ℕ,
      f1Piece (f1ToDrop 0 (f1ZCoordY 0)) s =
        if s = 0 then (fun z : F1PhasePt => z.1 0) else (fun _ : F1PhasePt => (0 : ℂ)) := by
    intro s; funext z
    simp only [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, zero_sub,
      Int.neg_nonpos_of_nonneg (Int.natCast_nonneg s), ↓reduceIte, neg_neg, Int.toNat_natCast]
    split_ifs <;> rfl
  have hIterY_y0_q0 : ∀ α : Fin 3 → ℕ,
      f1IterY α (fun z : F1PhasePt => z.1 0) q0 =
        if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := by
    intro α; rw [hIterY_y0]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
    · rfl
  have hMS_ne1 : ∀ (m : ℕ) (r : ℕ), m ≠ 1 →
      f1MultiSum m (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 *
        f1IterY α (fun z : F1PhasePt => z.1 0) q0) = 0 := by
    intro m r hm; unfold f1MultiSum
    refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
    have ha0' : a0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have ha1' : a1 < m + 1 - a0 := Finset.mem_range.mp ha1
    dsimp only
    rw [hIterY_y0_q0]
    have hnot : ¬ ((![a0, a1, m - a0 - a1] : Fin 3 → ℕ) 0 = 1 ∧
        (![a0, a1, m - a0 - a1] : Fin 3 → ℕ) 1 = 0 ∧
        (![a0, a1, m - a0 - a1] : Fin 3 → ℕ) 2 = 0) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    simp only [hnot, ↓reduceIte, mul_zero]
  have hMS_one : ∀ r : ℕ,
      f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 *
        f1IterY α (fun z : F1PhasePt => z.1 0) q0) =
      f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 := by
    intro r; unfold f1MultiSum
    rw [Finset.sum_eq_single 1]
    · rw [Nat.sub_self, Finset.sum_range_one]
      dsimp only; rw [hIterY_y0_q0]
      simp only [f1MultiFact, f1IterP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
        Function.iterate_zero_apply, Function.iterate_one, and_self, ↓reduceIte]
    · intro a0 ha0 hne
      have ha0z : a0 = 0 := by have := Finset.mem_range.mp ha0; omega
      subst ha0z
      refine Finset.sum_eq_zero fun a1 _ => ?_
      dsimp only; rw [hIterY_y0_q0]
      simp only [Matrix.cons_val_zero, zero_ne_one, false_and, ↓reduceIte, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hProd_y0 : ∀ k : ℕ,
      f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(k : ℤ)) q0.1 q0.2 =
        if k = 0 then 0 else f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) (k - 1)) q0 := by
    intro k
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k), ↓reduceIte,
      zero_sub, neg_neg, Int.toNat_natCast]
    have hInner : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r), f1MultiSum (k - r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 *
          f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) s) q0)) =
        f1MultiSum (k - r) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q0 *
          f1IterY α (fun z : F1PhasePt => z.1 0) q0) := by
      intro r hr
      have hrk : r < k + 1 := Finset.mem_range.mp hr
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, hy0_piece, ↓reduceIte]
      · intro s _ hs
        simp only [hy0_piece, hs, ↓reduceIte, hY0, mul_zero, f1MultiSum, Finset.sum_const_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    refine (Finset.sum_congr rfl hInner).trans ?_
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add, Finset.sum_range_one, Nat.sub_self]
      exact hMS_ne1 0 0 (by omega)
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single k']
      · rw [Nat.add_sub_cancel_left]; exact hMS_one k'
      · intro r hr hne
        have hrk : r ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact hMS_ne1 (k' + 1 - r) r (by omega)
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hP0 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) 0 q0.1 q0.2 = 0 := by
    simpa only [Nat.cast_zero, neg_zero, ↓reduceIte] using hProd_y0 0
  have hP1 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-1) q0.1 q0.2 = 0 := by
    simpa only [Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.sub_self, hDP0_one] using hProd_y0 1
  have hP2 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
    simpa only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, hDP0_inv] using hProd_y0 2
  have hE0 : g5ExpInvP0 (-c) 0 q0.1 q0.2 = 1 := by
    simp only [g5ExpInvP0, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, pow_zero, mul_one]
  simp only [Nat.cast_zero, neg_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
    hP0, hP1, hP2, hE0, zero_mul, zero_add, mul_one]

private theorem j6_conjModPt_props :
    let conjModPt : G1ModPt → G1ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
    (∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b) ∧
    (∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a) ∧
    (∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖) ∧
    Continuous conjModPt ∧
    (∀ q : G1Q, (![star ((![star (q 1), star (q 0)] : G1Q) 1),
      star ((![star (q 1), star (q 0)] : G1Q) 0)] : G1Q) = q) ∧
    conjModPt (Pi.single 0 1, 0) = (Pi.single 1 1, 0) ∧
    conjModPt (Pi.single 1 1, 0) = (Pi.single 0 1, 0) ∧
    conjModPt (0, 1) = (0, 1) := by
  intro conjModPt
  have hInvol : ∀ q : G1Q, (![star ((![star (q 1), star (q 0)] : G1Q) 1),
      star ((![star (q 1), star (q 0)] : G1Q) 0)] : G1Q) = q := fun q => by
    funext i; fin_cases i <;> simp
  have hAdd : ∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b := fun a b => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hSmul : ∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a := fun c a => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [conjModPt]
    · simp [conjModPt]
  have hNorm : ∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖ := fun qt => by
    have hle : ∀ u : G1Q, ‖(![star (u 1), star (u 0)] : G1Q)‖ ≤ ‖u‖ := fun u => by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
      intro i; fin_cases i
      · simpa [norm_star] using norm_le_pi_norm u 1
      · simpa [norm_star] using norm_le_pi_norm u 0
    have hq : ‖(![star (qt.1 1), star (qt.1 0)] : G1Q)‖ = ‖qt.1‖ :=
      le_antisymm (hle qt.1) (by have h2 := hle ![star (qt.1 1), star (qt.1 0)]; rwa [hInvol qt.1] at h2)
    simp only [conjModPt, Prod.norm_def, hq, norm_star]
  have hCont : Continuous conjModPt := by
    have h1 : Continuous (fun qt : G1ModPt => (![star (qt.1 1), star (qt.1 0)] : G1Q)) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
        · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)
    exact h1.prodMk (continuous_star.comp continuous_snd)
  refine ⟨hAdd, hSmul, hNorm, hCont, hInvol, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun i => by fin_cases i <;> simp [conjModPt]) (by simp [conjModPt])
  · refine Prod.ext (funext fun i => by fin_cases i <;> simp [conjModPt]) (by simp [conjModPt])
  · refine Prod.ext (funext fun i => by fin_cases i <;> simp [conjModPt]) (by simp [conjModPt])

private theorem j6_swapM_props :
    let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, g5RulingSwapMatrix 0 0, g5RulingSwapMatrix 0 1],
        ![0, g5RulingSwapMatrix 1 0, g5RulingSwapMatrix 1 1]]
    M_swap * M_swap = 1 ∧ M_swap⁻¹ = M_swap ∧ M_swap.transpose = M_swap ∧
    (∀ v : F1Coord, M_swap.mulVec v = ![v 0, v 2, v 1]) ∧
    (∀ Q : F1ZSym, h4LinearBaseOp M_swap Q = fun e y p => Q e ![y 0, y 2, y 1] ![p 0, p 2, p 1]) := by
  intro M_swap
  have hM_sq : M_swap * M_swap = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_swap, g5RulingSwapMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_inv : M_swap⁻¹ = M_swap := Matrix.inv_eq_left_inv hM_sq
  have hM_tr : M_swap.transpose = M_swap := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_swap, g5RulingSwapMatrix]
  have hM_mulVec : ∀ v : F1Coord, M_swap.mulVec v = ![v 0, v 2, v 1] := fun v => by
    funext i; fin_cases i <;>
      simp [M_swap, g5RulingSwapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨hM_sq, hM_inv, hM_tr, hM_mulVec, fun Q => ?_⟩
  funext e y p; unfold h4LinearBaseOp
  rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec]

private theorem j6_dir_congr_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (v : E) (k : ℕ) :
    (∀ {g1 g2 : E → ℂ}, Set.EqOn g1 g2 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] g1) ((fun h z => fderiv ℂ h z v)^[k] g2) U) ∧
    (∀ {g : E → ℂ}, AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[k] g) U) := by
  induction k with
  | zero => exact ⟨fun h => h, fun hg => hg⟩
  | succ k ih =>
    refine ⟨fun {g1 g2} h q hq => ?_, fun {g} hg => ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun L : E →L[ℂ] ℂ => L v)
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) (ih.1 h)))
    · rw [Function.iterate_succ']
      exact fun q hq => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih.2 hg q hq).fderiv

private theorem j6_antilinear_fderiv_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {σ : E → E} (hU : IsOpen U) (hMem : ∀ x ∈ U, σ x ∈ U)
    (hAdd : ∀ a b : E, σ (a + b) = σ a + σ b)
    (hSmul : ∀ (c : ℂ) (a : E), σ (c • a) = (star c) • σ a)
    (hNorm : ∀ a : E, ‖σ a‖ = ‖a‖) (hCont : Continuous σ) :
    (∀ {g : E → ℂ} {p : E}, DifferentiableAt ℂ g (σ p) → ∀ v : E,
      fderiv ℂ (fun x => star (g (σ x))) p v = star (fderiv ℂ g (σ p) (σ v))) ∧
    (∀ (v : E) (k : ℕ) {g : E → ℂ}, AnalyticOnNhd ℂ g U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => star (g (σ z))))
        (fun z => star (((fun h x => fderiv ℂ h x (σ v))^[k] g) (σ z))) U) := by
  have h1 : ∀ {g : E → ℂ} {p : E}, DifferentiableAt ℂ g (σ p) → ∀ v : E,
      fderiv ℂ (fun x => star (g (σ x))) p v = star (fderiv ℂ g (σ p) (σ v)) := by
    intro g p hg v
    let L := fderiv ℂ g (σ p)
    have hL : HasFDerivAt g L (σ p) := hg.hasFDerivAt
    let Lc : E →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun w => star (L (σ w))
          map_add' := fun w1 w2 => by rw [hAdd, map_add, star_add]
          map_smul' := fun c w => by rw [hSmul, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
        ‖L‖ (fun w => by
          change ‖star (L (σ w))‖ ≤ ‖L‖ * ‖w‖
          rw [norm_star, ← hNorm w]; exact L.le_opNorm _)
    have hLc : HasFDerivAt (fun x => star (g (σ x))) Lc p := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
      rw [Asymptotics.isLittleO_iff] at hL ⊢
      intro c hc
      have hev := hL hc
      have htend : Filter.Tendsto σ (𝓝 0) (𝓝 0) := by
        have h0 : σ 0 = 0 := by
          have := hSmul 0 0; simpa only [zero_smul, star_zero] using this
        have hc0 := hCont.continuousAt (x := (0 : E))
        rwa [ContinuousAt, h0] at hc0
      filter_upwards [htend.eventually hev] with h hh
      have hEq : star (g (σ (p + h))) - star (g (σ p)) - Lc h =
          star (g (σ p + σ h) - g (σ p) - L (σ h)) := by
        rw [hAdd]; simp only [Lc, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, star_sub]
      rw [hEq, norm_star, ← hNorm h]
      exact hh
    exact congrArg (fun M : E →L[ℂ] ℂ => M v) hLc.fderiv
  refine ⟨h1, fun v k => ?_⟩
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro g hg p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha := congrArg (fun L : E →L[ℂ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hp) (ih hg)))
    have hgk := (j6_dir_congr_ana hU (σ v) k).2 hg (σ p) (hMem p hp)
    exact ha.trans (h1 hgk.differentiableAt v)

private theorem j6_modFormConj_analytic {d : ℤ} {f : G1ModForm}
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := by
  let conjModPt : G1ModPt → G1ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
  have hAdd : ∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b := j6_conjModPt_props.1
  have hSmul : ∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a := j6_conjModPt_props.2.1
  have hNorm : ∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖ := j6_conjModPt_props.2.2.1
  have hCont : Continuous conjModPt := j6_conjModPt_props.2.2.2.1
  have hMem : ∀ qt ∈ g1ConeDom Set.univ, conjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    obtain ⟨p, rad, hp⟩ := (hf.2.2.2.1 r).1 (conjModPt qt) (hMem qt hqt)
    let pConj : FormalMultilinearSeries ℂ G1ModPt ℂ := fun n =>
      MultilinearMap.mkContinuous
        { toFun := fun v => star (p n (fun i => conjModPt (v i)))
          map_update_add' := fun v i x y => by
            classical
            have hupd : (fun j => conjModPt (Function.update v i (x + y) j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x + conjModPt y) := by
              funext j; by_cases hj : j = i
              · subst hj; simp only [Function.update_self, hAdd]
              · simp only [Function.update_of_ne hj]
            have hu1 : (fun j => conjModPt (Function.update v i x j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x) := by
              funext j; by_cases hj : j = i
              · subst hj; simp only [Function.update_self]
              · simp only [Function.update_of_ne hj]
            have hu2 : (fun j => conjModPt (Function.update v i y j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt y) := by
              funext j; by_cases hj : j = i
              · subst hj; simp only [Function.update_self]
              · simp only [Function.update_of_ne hj]
            rw [hupd, hu1, hu2, (p n).map_update_add, star_add]
          map_update_smul' := fun v i c x => by
            classical
            have hupd : (fun j => conjModPt (Function.update v i (c • x) j)) =
                Function.update (fun j => conjModPt (v j)) i (star c • conjModPt x) := by
              funext j; by_cases hj : j = i
              · subst hj; simp only [Function.update_self, hSmul]
              · simp only [Function.update_of_ne hj]
            have hu1 : (fun j => conjModPt (Function.update v i x j)) =
                Function.update (fun j => conjModPt (v j)) i (conjModPt x) := by
              funext j; by_cases hj : j = i
              · subst hj; simp only [Function.update_self]
              · simp only [Function.update_of_ne hj]
            rw [hupd, hu1, (p n).map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
        ‖p n‖
        (fun v => by
          change ‖star (p n (fun i => conjModPt (v i)))‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
          rw [norm_star]
          calc ‖p n (fun i => conjModPt (v i))‖
              ≤ ‖p n‖ * ∏ i, ‖conjModPt (v i)‖ := (p n).le_opNorm _
            _ = ‖p n‖ * ∏ i, ‖v i‖ := by simp_rw [hNorm])
    have hnorm_le : ∀ n, ‖pConj n‖ ≤ ‖p n‖ := fun n =>
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _
    have hrad : p.radius ≤ pConj.radius := by
      rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
      refine iSup_le fun r' => iSup_le fun C => iSup_le fun hC => ?_
      refine le_iSup_of_le r' (le_iSup_of_le C (le_iSup_of_le ?_ le_rfl))
      intro n; exact (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r'.coe_nonneg n)).trans (hC n)
    refine ⟨pConj, rad, hp.r_le.trans hrad, hp.r_pos, fun {y} hy => ?_⟩
    have hy' : conjModPt y ∈ Metric.eball (0 : G1ModPt) rad := by
      rw [Metric.mem_eball, edist_zero_right] at hy ⊢
      have hnn : ‖conjModPt y‖₊ = ‖y‖₊ := NNReal.coe_inj.mp (hNorm y)
      simpa only [enorm_eq_nnnorm, hnn] using hy
    have hsum := HasSum.map (hp.hasSum hy') (starAddEquiv : ℂ ≃+ ℂ) continuous_star
    have hEq : ((starAddEquiv : ℂ ≃+ ℂ) ∘ fun n => p n (fun _ => conjModPt y)) =
        fun n => pConj n (fun _ => y) := funext fun _ => rfl
    rw [hEq, ← hAdd] at hsum
    exact hsum
  · intro qt hqt c hc
    have hsm : conjModPt (qt.1, c * qt.2) = ((conjModPt qt).1, star c * (conjModPt qt).2) := by
      simp only [conjModPt, star_mul']
    change star (g1ModPiece f r (conjModPt (qt.1, c * qt.2))) = _
    rw [hsm, (hf.2.2.2.1 r).2 (conjModPt qt) (hMem qt hqt) (star c) (star_ne_zero.mpr hc),
      star_mul', star_zpow₀, star_star]
    rfl
  · intro K hK hKW
    have hKc : IsCompact (conjModPt '' K) := hK.image hCont
    have hKs : conjModPt '' K ⊆ g1ConeDom Set.univ := by
      rintro _ ⟨qt, hqt, rfl⟩; exact hMem qt (hKW hqt)
    obtain ⟨M, A, hM, hA, hG⟩ := hf.2.2.2.2 _ hKc hKs
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    change ‖star (f r (conjModPt qt).1 (conjModPt qt).2)‖ ≤ _
    rw [norm_star]; exact hG r (conjModPt qt) ⟨qt, hqt, rfl⟩

private theorem j6_modFormConj_taylor (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P) :
    let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, g5RulingSwapMatrix 0 0, g5RulingSwapMatrix 0 1],
        ![0, g5RulingSwapMatrix 1 0, g5RulingSwapMatrix 1 1]]
    ∀ (l h b0 b1 : ℕ) (q : G1Q),
      g1SymTaylorCoeff m (h4LinearBaseOp M_swap (f1ZConj P)) l h ![b0, b1] q =
        star (g1SymTaylorCoeff m P l h ![b1, b0] ![star (q 1), star (q 0)]) := by
  intro M_swap
  let swapPhase : F1PhasePt → F1PhasePt := fun q => (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1])
  have hSwapOpEq : ∀ Q : F1ZSym, h4LinearBaseOp M_swap Q =
      fun e y p => Q e ![y 0, y 2, y 1] ![p 0, p 2, p 1] := j6_swapM_props.2.2.2.2
  have hOTube : IsOpen (g1Tube Set.univ 1 1) := hP.2.1
  have hTubeConj : ∀ z ∈ g1Tube Set.univ 1 1, g5ConjPhasePt z ∈ g1Tube Set.univ 1 1 := fun z hz => by
    refine ⟨star_ne_zero.mpr hz.1, Set.mem_univ _, ?_, ?_, ?_⟩
    · simpa only [g5ConjPhasePt, conjVec, norm_star] using hz.2.2.1
    · simpa only [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.1
    · simpa only [g5ConjPhasePt, conjVec, ← star_div₀, norm_star] using hz.2.2.2.2
  have hTubeSwap : ∀ z ∈ g1Tube Set.univ 1 1, swapPhase z ∈ g1Tube Set.univ 1 1 := fun _ hz =>
    ⟨hz.1, Set.mem_univ _, hz.2.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
  have hTubeConjEq : f1ConjPhaseSet (g1Tube Set.univ 1 1) = g1Tube Set.univ 1 1 := by
    ext z; constructor
    · intro hz
      have hinv : g5ConjPhasePt (g5ConjPhasePt z) = z := by
        apply Prod.ext <;> (funext i; simp only [g5ConjPhasePt, conjVec, star_star])
      simpa only [hinv] using hTubeConj (g5ConjPhasePt z) hz
    · intro hz; exact hTubeConj z hz
  have hPhDirComm : ∀ (v w : F1PhasePt) (k l : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] ((fun h z => fderiv ℂ h z w)^[l] g))
        ((fun h z => fderiv ℂ h z w)^[l] ((fun h z => fderiv ℂ h z v)^[k] g)) (g1Tube Set.univ 1 1) := by
    have hcomm1 : ∀ (v w : F1PhasePt) {g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
        ∀ {q}, q ∈ g1Tube Set.univ 1 1 →
          fderiv ℂ (fun z => fderiv ℂ g z w) q v = fderiv ℂ (fun z => fderiv ℂ g z v) q w := by
      intro v w g hg q hq
      have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) g q := (hg q hq).contDiffAt
      have h1 : fderiv ℂ (fun z => fderiv ℂ g z w) q v = (fderiv ℂ (fderiv ℂ g) q v) w := by
        have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ w) (fderiv ℂ g z))
            ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ g) q)) q :=
          (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp q ((hg q hq).fderiv.differentiableAt.hasFDerivAt)
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hd.fderiv
      have h2 : fderiv ℂ (fun z => fderiv ℂ g z v) q w = (fderiv ℂ (fderiv ℂ g) q w) v := by
        have hd : HasFDerivAt (fun z => (ContinuousLinearMap.apply ℂ ℂ v) (fderiv ℂ g z))
            ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ g) q)) q :=
          (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp q ((hg q hq).fderiv.differentiableAt.hasFDerivAt)
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L w) hd.fderiv
      rw [h1, h2]; exact (hcd.isSymmSndFDerivAt le_top).eq v w
    intro v w k l; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      have hstep1 : ∀ (n : ℕ) {g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
          Set.EqOn (fun z => fderiv ℂ ((fun h x => fderiv ℂ h x w)^[n] g) z v)
            ((fun h x => fderiv ℂ h x w)^[n] (fun z => fderiv ℂ g z v)) (g1Tube Set.univ 1 1) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg q hq
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (hcomm1 v w ((j6_dir_congr_ana hOTube w n).2 hg) hq).trans
            ((j6_dir_congr_ana hOTube w 1).1 (ihn hg) hq)
      intro g hg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((j6_dir_congr_ana hOTube v 1).1 (ihk hg) hq).trans
        (hstep1 l ((j6_dir_congr_ana hOTube v k).2 hg) hq)
  let swapCLM : F1PhasePt →L[ℂ] F1PhasePt :=
    LinearMap.mkContinuous
      { toFun := swapPhase
        map_add' := fun a b => by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
        map_smul' := fun c a => by
          apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase]) }
      1 (fun q => by
        rw [one_mul]
        have hvec : ∀ v : F1Coord, ‖(![v 0, v 2, v 1] : F1Coord)‖ ≤ ‖v‖ := fun v => by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
          intro i; fin_cases i
          · exact norm_le_pi_norm v 0
          · exact norm_le_pi_norm v 2
          · exact norm_le_pi_norm v 1
        simp only [swapPhase, Prod.norm_def]
        exact max_le_max (hvec q.1) (hvec q.2))
  have hSwapDirIter : ∀ (v : F1PhasePt) (k : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g (g1Tube Set.univ 1 1) →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] (fun z => g (swapPhase z)))
        (fun z => ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase z)) (g1Tube Set.univ 1 1) := by
    intro v k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro g hg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := (j6_dir_congr_ana hOTube v 1).1 (ih hg) hq
      have hfk := (j6_dir_congr_ana hOTube (swapPhase v) k).2 hg (swapPhase q) (hTubeSwap q hq)
      have hcomp : HasFDerivAt (fun z => ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapCLM z))
          ((fderiv ℂ ((fun h x => fderiv ℂ h x (swapPhase v))^[k] g) (swapPhase q)).comp swapCLM) q :=
        hfk.differentiableAt.hasFDerivAt.comp q swapCLM.hasFDerivAt
      exact h1.trans (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv)
  have hConjPhIter := (j6_antilinear_fderiv_iter hOTube hTubeConj
    (fun q1 q2 => by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec]))
    (fun c q => by apply Prod.ext <;> (funext i; simp [g5ConjPhasePt, conjVec]))
    (fun q => by
      have hvec : ∀ v : F1Coord, ‖conjVec v‖ = ‖v‖ := fun v => by simp only [Pi.norm_def, conjVec, nnnorm_star]
      simp only [Prod.norm_def, g5ConjPhasePt, hvec])
    (Continuous.prodMk (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst))
      (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd)))).2
  have hConjFix_single : ∀ j : Fin 3, g5ConjPhasePt (0, Pi.single j 1) = (0, Pi.single j 1) ∧
      g5ConjPhasePt (Pi.single j 1, 0) = (Pi.single j 1, 0) := fun j => by
    have hcoord : conjVec (Pi.single j (1 : ℂ) : F1Coord) = Pi.single j 1 := by
      funext i; by_cases hij : i = j
      · subst hij; simp only [conjVec, Pi.single_eq_same, star_one]
      · simp only [conjVec, Pi.single_eq_of_ne hij, star_zero]
    have hzero : conjVec (0 : F1Coord) = 0 := by funext i; simp only [conjVec, Pi.zero_apply, star_zero]
    exact ⟨Prod.ext hzero hcoord, Prod.ext hcoord hzero⟩
  have hConjAna := hh4b2a.2.2.2.2.2.2.2.1
  intro l h b0 b1 q
  have hPconj_ana : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZConj P) := by
    rw [← hTubeConjEq]; exact hConjAna m (g1Tube Set.univ 1 1) P hP
  have hpt : (![0, q 0, q 1], ![1, 0, 0]) ∈ g1Tube Set.univ 1 1 :=
    ⟨by norm_num, Set.mem_univ _, by simp, by simp, by simp⟩
  have hv0 : swapPhase (Pi.single 0 1, 0) = (Pi.single 0 1, 0) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
  have hv1 : swapPhase (0, Pi.single 1 1) = (0, Pi.single 2 1) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
  have hv2 : swapPhase (0, Pi.single 2 1) = (0, Pi.single 1 1) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [swapPhase])
  have hPc_f : AnalyticOnNhd ℂ (f1ZPiece (f1ZConj P) (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
    (hPconj_ana.2.2.2.1 l).1
  have hP_f : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (g1Tube Set.univ 1 1) :=
    (hP.2.2.2.1 l).1
  have hDPeq : ∀ j : Fin 3, f1DP j = fun h z => fderiv ℂ h z (0, Pi.single j 1) := fun _ => rfl
  have hpiece_sw : f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ)) =
      fun z => f1ZPiece (f1ZConj P) (m - (l : ℤ)) (swapPhase z) := by
    funext ⟨y, p⟩; rw [f1ZPiece, hSwapOpEq]; rfl
  have hs1 : Set.EqOn ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ))))
      (fun z => ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))) (swapPhase z)) (g1Tube Set.univ 1 1) := by
    rw [hpiece_sw, hDPeq 2, hDPeq 1]
    simpa only [hv2] using hSwapDirIter (0, Pi.single 2 1) b1 hPc_f
  have hs1_ana := (j6_dir_congr_ana hOTube (0, Pi.single 1 1) b1).2 hPc_f
  have hs2 : Set.EqOn ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ)))))
      (fun z => ((f1DP 2)^[b0] ((f1DP 1)^[b1] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))) (swapPhase z))
      (g1Tube Set.univ 1 1) := fun z hz => by
    have ha := (j6_dir_congr_ana hOTube (0, Pi.single 1 1) b0).1 hs1 hz
    have hb := hSwapDirIter (0, Pi.single 1 1) b0 hs1_ana hz
    rw [hv1] at hb; exact ha.trans hb
  have hs2_ana := (j6_dir_congr_ana hOTube (0, Pi.single 2 1) b0).2 hs1_ana
  have hs3a := (j6_dir_congr_ana hOTube (Pi.single 0 1, 0) h).1 hs2 hpt
  have hs3b := hSwapDirIter (Pi.single 0 1, 0) h hs2_ana hpt
  rw [hv0] at hs3b
  have hsw_comm := hPhDirComm (0, Pi.single 2 1) (0, Pi.single 1 1) b0 b1 hPc_f
  have hs3c := (j6_dir_congr_ana hOTube (Pi.single 0 1, 0) h).1 hsw_comm (hTubeSwap _ hpt)
  have hc1 : Set.EqOn ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ))))
      (fun z => star (((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ)))) (g5ConjPhasePt z))) (g1Tube Set.univ 1 1) := by
    have h0 := hConjPhIter (0, Pi.single 2 1) b0 hP_f
    rw [(hConjFix_single 2).1] at h0
    exact h0
  have hc1_ana := (j6_dir_congr_ana hOTube (0, Pi.single 2 1) b0).2 hP_f
  have hc2 : Set.EqOn ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece (f1ZConj P) (m - (l : ℤ)))))
      (fun z => star (((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))) (g5ConjPhasePt z)))
      (g1Tube Set.univ 1 1) := fun z hz => by
    have ha := (j6_dir_congr_ana hOTube (0, Pi.single 1 1) b1).1 hc1 hz
    have hb := hConjPhIter (0, Pi.single 1 1) b1 hc1_ana hz
    rw [(hConjFix_single 1).1] at hb; exact ha.trans hb
  have hc2_ana := (j6_dir_congr_ana hOTube (0, Pi.single 1 1) b1).2 hc1_ana
  have hc3a := (j6_dir_congr_ana hOTube (Pi.single 0 1, 0) h).1 hc2 (hTubeSwap _ hpt)
  have hc3b := hConjPhIter (Pi.single 0 1, 0) h hc2_ana (hTubeSwap _ hpt)
  dsimp only at hc3b
  rw [(hConjFix_single 0).2] at hc3b
  have hpt_eq : g5ConjPhasePt (swapPhase (![0, q 0, q 1], ![1, 0, 0])) =
      (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0]) := by
    apply Prod.ext <;> (funext i; fin_cases i <;> simp [g5ConjPhasePt, swapPhase, conjVec])
  rw [hpt_eq] at hc3b
  unfold g1SymTaylorCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_inv₀, star_natCast]
  have hmain : ((f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece (h4LinearBaseOp M_swap (f1ZConj P)) (m - (l : ℤ))))))
        (![0, q 0, q 1], ![1, 0, 0]) =
      star (((f1DY 0)^[h] ((f1DP 1)^[b1] ((f1DP 2)^[b0] (f1ZPiece P (m - (l : ℤ))))))
        (![0, (![star (q 1), star (q 0)] : G1Q) 0, (![star (q 1), star (q 0)] : G1Q) 1], ![1, 0, 0])) :=
    hs3a.trans (hs3b.trans (hs3c.trans (hc3a.trans hc3b)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  rw [hmain]; ring

private theorem j6_modFormConj_g1Act (hG1 : T_g_1_local_model_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m d : ℤ} {P : F1ZSym} {f : G1ModForm}
    (hP : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P)
    (hf : g1ModIsAnalytic d (g1ConeDom Set.univ) f) :
    let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, g5RulingSwapMatrix 0 0, g5RulingSwapMatrix 0 1],
        ![0, g5RulingSwapMatrix 1 0, g5RulingSwapMatrix 1 1]]
    g1ModEqOn (g1ConeDom Set.univ) (g5ModFormConj (g1Act m P f))
      (g1Act m (h4LinearBaseOp M_swap (f1ZConj P)) (g5ModFormConj f)) := by
  intro M_swap
  let conjModPt : G1ModPt → G1ModPt := fun qt => (![star (qt.1 1), star (qt.1 0)], star qt.2)
  have hOW : IsOpen (g1ConeDom Set.univ) := hf.1
  have hMemW : ∀ qt ∈ g1ConeDom Set.univ, conjModPt qt ∈ g1ConeDom Set.univ := fun qt hqt =>
    ⟨Set.mem_univ _, star_ne_zero.mpr hqt.2⟩
  have hAdd : ∀ a b : G1ModPt, conjModPt (a + b) = conjModPt a + conjModPt b := j6_conjModPt_props.1
  have hSmul : ∀ (c : ℂ) (a : G1ModPt), conjModPt (c • a) = (star c) • conjModPt a := j6_conjModPt_props.2.1
  have hNorm : ∀ qt : G1ModPt, ‖conjModPt qt‖ = ‖qt‖ := j6_conjModPt_props.2.2.1
  have hCont : Continuous conjModPt := j6_conjModPt_props.2.2.2.1
  have hv0 : conjModPt (Pi.single 0 1, 0) = (Pi.single 1 1, 0) := j6_conjModPt_props.2.2.2.2.2.1
  have hv1 : conjModPt (Pi.single 1 1, 0) = (Pi.single 0 1, 0) := j6_conjModPt_props.2.2.2.2.2.2.1
  have hvt : conjModPt (0, 1) = (0, 1) := j6_conjModPt_props.2.2.2.2.2.2.2
  rcases j6_antilinear_fderiv_iter hOW hMemW hAdd hSmul hNorm hCont with ⟨hConjModFderiv, hModConjIter⟩
  have hDqCommIter : ∀ (k l : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn ((g1ModDq 0)^[k] ((g1ModDq 1)^[l] g)) ((g1ModDq 1)^[l] ((g1ModDq 0)^[k] g)) (g1ConeDom Set.univ) := by
    intro k l; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      have hstep : ∀ (n : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
          Set.EqOn (g1ModDq 0 ((g1ModDq 1)^[n] g)) ((g1ModDq 1)^[n] (g1ModDq 0 g)) (g1ConeDom Set.univ) := by
        intro n; induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ihn =>
          intro g hg qt hqt
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hgn := (j6_dir_congr_ana hOW (Pi.single 1 1, 0) n).2 hg
          have hc : g1ModDq 0 (g1ModDq 1 ((g1ModDq 1)^[n] g)) qt = g1ModDq 1 (g1ModDq 0 ((g1ModDq 1)^[n] g)) qt :=
            (hG1.1.1 (g1ConeDom Set.univ) _ hOW hf.2.2.1 hgn qt hqt).2.2.2.1
          exact hc.trans ((j6_dir_congr_ana hOW (Pi.single 1 1, 0) 1).1 (ihn hg) hqt)
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((j6_dir_congr_ana hOW (Pi.single 0 1, 0) 1).1 (ihk hg) hqt).trans
        (hstep l ((j6_dir_congr_ana hOW (Pi.single 0 1, 0) k).2 hg) hqt)
  have hIterQConj : ∀ (b0 b1 : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1ModIterQ ![b0, b1] (fun z => star (g (conjModPt z))))
        (fun z => star (g1ModIterQ ![b1, b0] g (conjModPt z))) (g1ConeDom Set.univ) := by
    intro b0 b1 g hg qt hqt
    have hDqEq : ∀ j : Fin 2, g1ModDq j = fun h z => fderiv ℂ h z (Pi.single j 1, 0) := fun _ => rfl
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : Set.EqOn ((g1ModDq 0)^[b0] (fun z => star (g (conjModPt z))))
        (fun z => star (((g1ModDq 1)^[b0] g) (conjModPt z))) (g1ConeDom Set.univ) := by
      rw [hDqEq 0, hDqEq 1]; simpa only [hv0] using hModConjIter (Pi.single 0 1, 0) b0 hg
    have hg0 : AnalyticOnNhd ℂ ((g1ModDq 1)^[b0] g) (g1ConeDom Set.univ) :=
      (j6_dir_congr_ana hOW (Pi.single 1 1, 0) b0).2 hg
    have h1a := (j6_dir_congr_ana hOW (Pi.single 1 1, 0) b1).1 h0 hqt
    have h1b : (g1ModDq 1)^[b1] (fun z => star (((g1ModDq 1)^[b0] g) (conjModPt z))) qt =
        star (((g1ModDq 0)^[b1] ((g1ModDq 1)^[b0] g)) (conjModPt qt)) := by
      have htmp := hModConjIter (Pi.single 1 1, 0) b1 hg0 hqt
      dsimp only at htmp
      rw [hv1] at htmp
      exact htmp
    exact h1a.trans (h1b.trans (congrArg star (hDqCommIter b1 b0 hg (hMemW qt hqt))))
  have hWeylZAna : ∀ {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      AnalyticOnNhd ℂ (g1WeylZ g) (g1ConeDom Set.univ) := by
    intro g hg qt hqt
    have hdt : AnalyticAt ℂ (g1ModDt g) qt :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : G1ModPt)).analyticAt _).comp (hg qt hqt).fderiv
    have hinv : AnalyticAt ℂ (fun x : G1ModPt => (1 : ℂ) / (2 * x.2)) qt :=
      analyticAt_const.div (analyticAt_const.mul analyticAt_snd) (mul_ne_zero (by norm_num) hqt.2)
    exact hdt.neg.add (hinv.mul (hg qt hqt))
  have hWeylZConj : ∀ (h : ℕ) {g : G1ModPt → ℂ}, AnalyticOnNhd ℂ g (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[h] (fun z => star (g (conjModPt z))))
        (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) (g1ConeDom Set.univ) := by
    intro h; induction h with
    | zero => intro _ _ _ _; rfl
    | succ h ih =>
      intro g hg qt hqt
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hgh : AnalyticOnNhd ℂ (g1WeylZ^[h] g) (g1ConeDom Set.univ) := by
        clear ih hqt qt; induction h with
        | zero => exact hg
        | succ k ihk => rw [Function.iterate_succ']; exact hWeylZAna ihk
      have hcongr : g1WeylZ (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt =
          g1WeylZ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt := by
        have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
          (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hqt) (ih hg)))
        change -(fderiv ℂ (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt (0, 1)) +
            1 / (2 * qt.2) * (g1WeylZ^[h] (fun z => star (g (conjModPt z)))) qt =
          -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt (0, 1)) +
            1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (conjModPt qt))
        rw [hfd, ih hg hqt]
      rw [hcongr]
      have hdt := hConjModFderiv (hgh (conjModPt qt) (hMemW qt hqt)).differentiableAt (0, 1)
      rw [hvt] at hdt
      change -(fderiv ℂ (fun z => star ((g1WeylZ^[h] g) (conjModPt z))) qt (0, 1)) +
          1 / (2 * qt.2) * star ((g1WeylZ^[h] g) (conjModPt qt)) =
        star (-(fderiv ℂ (g1WeylZ^[h] g) (conjModPt qt) (0, 1)) +
          1 / (2 * (conjModPt qt).2) * (g1WeylZ^[h] g) (conjModPt qt))
      rw [hdt]; simp only [conjModPt, star_add, star_neg, star_mul', star_div₀, star_one, star_ofNat, star_star]
  have hTayConj := j6_modFormConj_taylor hh4b2a hP
  intro r qt hqt
  change star (g1Act m P f r (conjModPt qt).1 (conjModPt qt).2) =
    g1Act m (h4LinearBaseOp M_swap (f1ZConj P)) (g5ModFormConj f) r qt.1 qt.2
  unfold g1Act
  simp only [star_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l hl =>
    Finset.sum_congr rfl fun h hh => ?_
  have hle : r0 + l + h ≤ r := by
    have := Finset.mem_range.mp hr0; have := Finset.mem_range.mp hl; have := Finset.mem_range.mp hh; omega
  set N : ℕ := r - r0 - l - h
  have hN : r + 1 - r0 - l - h = N + 1 := by omega
  rw [hN, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun b0 hb0 => ?_
  have hb0N : b0 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
  have hs1 : N + 1 - 1 - b0 = N - b0 := by omega
  have hs2 : r - r0 - l - h - (N - b0) = b0 := by omega
  have hs3 : r - r0 - l - h - b0 = N - b0 := by omega
  have hsum_b : N - b0 + b0 = b0 + (N - b0) := Nat.add_comm _ _
  have hq1 : (conjModPt qt).1 = ![star (qt.1 1), star (qt.1 0)] := rfl
  rw [hs1, hs2, hs3, hsum_b, star_mul', hq1, ← hTayConj l h b0 (N - b0) qt.1]
  congr 1
  set s : ℤ := m - (l : ℤ) - ((b0 + (N - b0) : ℕ) : ℤ)
  have hf_r0 : AnalyticOnNhd ℂ (g1ModPiece f r0) (g1ConeDom Set.univ) := (hf.2.2.2.1 r0).1
  have hInner_ana : AnalyticOnNhd ℂ (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) x)
      (g1ConeDom Set.univ) := fun x hx =>
    (analyticAt_snd.zpow hx.2).mul ((j6_dir_congr_ana hOW _ b0).2 ((j6_dir_congr_ana hOW _ (N - b0)).2 hf_r0) x hx)
  have hInner_eq : Set.EqOn
      (fun x : G1ModPt => x.2 ^ s * g1ModIterQ ![b0, N - b0] (g1ModPiece (g5ModFormConj f) r0) x)
      (fun x : G1ModPt => star ((conjModPt x).2 ^ s * g1ModIterQ ![N - b0, b0] (g1ModPiece f r0) (conjModPt x)))
      (g1ConeDom Set.univ) := fun x hx => by
    dsimp only
    have hqeq : g1ModPiece (g5ModFormConj f) r0 = fun z => star (g1ModPiece f r0 (conjModPt z)) := rfl
    rw [hqeq, hIterQConj b0 (N - b0) hf_r0 hx]
    simp only [conjModPt, star_mul', star_zpow₀, star_star]
  have hWeylCongr : ∀ (k : ℕ) {g1 g2 : G1ModPt → ℂ}, Set.EqOn g1 g2 (g1ConeDom Set.univ) →
      Set.EqOn (g1WeylZ^[k] g1) (g1WeylZ^[k] g2) (g1ConeDom Set.univ) := by
    intro k; induction k with
    | zero => intro _ _ he; exact he
    | succ k ihk =>
      intro g1 g2 he x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfd := congrArg (fun L : G1ModPt →L[ℂ] ℂ => L (0, 1))
        (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOW.mem_nhds hx) (ihk he)))
      change -(fderiv ℂ (g1WeylZ^[k] g1) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g1 x) =
        -(fderiv ℂ (g1WeylZ^[k] g2) x (0, 1)) + 1 / (2 * x.2) * (g1WeylZ^[k] g2 x)
      rw [hfd, ihk he hx]
  exact ((hWeylCongr h hInner_eq hqt).trans (hWeylZConj h hInner_ana hqt)).symm

private theorem j6_part5c_lorentz_witness
    (hh4real : T_h_4c2d_real_structure_transport_v1)
    (hf1 : T_f_1_local_model_v1)
    (hg1 : T_g_1_local_model_v1)
    (hh4a : T_h_4a_closed_star_and_contracts_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    ∃ (J_U J_cU : F1ZSym → F1ZSym)
      (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
      let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
      f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      (∀ q ∈ f1ConicSector,
        EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧
        EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
       (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
       (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U (g5ModFormConj f))) ∧
       (∀ d c f, g1ModIsAnalytic d W f →
         g1ModEqOn W (j_U (g5ModFormConj (g1ModSmul c f)))
           (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
       (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
       (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU (g5ModFormConj f))) ∧
       (∀ d c f, g1ModIsAnalytic d W f →
         g1ModEqOn W (j_cU (g5ModFormConj (g1ModSmul c f)))
           (g1ModSmul (star c) (j_cU (g5ModFormConj f)))) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      ∃ q ∈ f1ConicSector,
        Z_U (-1) q.1 q.2 ≠ 0 ∧
        g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
          f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0 := by
  have hSect := j6_conicSector_open_conic
  have hOs := hSect.1
  have hCs := hSect.2
  have hTube := j6_g1Tube_open_conic (V := Set.univ) (rZ := 1) (rTheta := 1) isOpen_univ
  have hOTube := hTube.1
  have hCTube := hTube.2
  have hSubTube : g1Tube Set.univ 1 1 ⊆ f1ConicSector := fun _ h => h.1
  have hf1_6 := hf1.2.2.2.2.2.2.2.2.2.2.1
  have hOneAna := hf1_6.2.1
  have hSmulAna := hf1_6.2.2.2.2.1
  have hProdAna := hf1_6.2.2.2.2.2.2.2.1
  have hAdjAna := hf1_6.2.2.2.2.2.2.2.2.1
  have hEqOnAna := hf1_6.2.2.2.2.2.2.2.2.2.1
  have hf1_7 := hf1.2.2.2.2.2.2.2.2.2.2.2
  have hProdCongr := hf1_7.1
  have hAdjCongr := hf1_7.2.1
  have hProdAssoc := hf1_7.2.2.1
  have hProdOneR := hf1_7.2.2.2.2.1
  have hAdjProd := hf1_7.2.2.2.2.2.2.2.2.2.2.2.1
  have hh4_5 := hh4b2a.2.2.2.2
  have hConjAna := hh4_5.2.2.2.1
  have hAnaMono := hh4_5.2.2.2.2.2.2.1
  have hConjAd := hh4real.1.2.1
  have hActUniv := hg1.2.2.2.1 Set.univ 1 1 isOpen_univ zero_lt_one zero_lt_one
  have hActAna := hActUniv.1
  have hActCongr := hActUniv.2.1
  have hActAssoc := hActUniv.2.2.2.2.2.2.2.1
  have hSectConj : f1ConjPhaseSet f1ConicSector = f1ConicSector := by
    ext q; simp [f1ConjPhaseSet, f1ConicSector, conjVec]
  have hE1_alg := j6_expInvP0_algebra hf1 1 1 1
  have hE1_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 1) := hE1_alg.2.2.2
  have hE1_sq : f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) (g5ExpInvP0 2) := by
    simpa [show (1 : ℂ) + 1 = 2 by norm_num] using hE1_alg.2.2.1
  have hE2_unit : g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 2) :=
    (j6_expInvP0_algebra hf1 2 1 1).2.2.2
  have hE1_s_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 1)) :=
    hAdjAna f1ConicSector 0 (g5ExpInvP0 1) hE1_unit.1
  have hE1_conj : f1ZConj (g5ExpInvP0 1) = g5ExpInvP0 1 := by
    funext d y p; unfold f1ZConj g5ExpInvP0; split_ifs <;> simp [conjVec]
  have hE2_conj : f1ZConj (g5ExpInvP0 2) = g5ExpInvP0 2 := by
    funext d y p; unfold f1ZConj g5ExpInvP0; split_ifs <;> simp [conjVec]
  let A_swap : Matrix (Fin 2) (Fin 2) ℂ := g5RulingSwapMatrix
  let M_swap : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, A_swap 0 0, A_swap 0 1], ![0, A_swap 1 0, A_swap 1 1]]
  have hAdet : A_swap.det ≠ 0 := by
    have h : A_swap.det = -1 := by simp only [A_swap, g5RulingSwapMatrix, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [h]; norm_num
  have hM_inv : M_swap⁻¹ = M_swap := j6_swapM_props.2.1
  have hM_tr : M_swap.transpose = M_swap := j6_swapM_props.2.2.1
  have hM_mulVec : ∀ v : F1Coord, M_swap.mulVec v = ![v 0, v 2, v 1] := j6_swapM_props.2.2.2.1
  have hSwapPhase_eq : ∀ q : F1PhasePt,
      h4LinearBasePhase M_swap q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := fun q => by
    unfold h4LinearBasePhase
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec]
  have hSwapPhase_maps : Set.MapsTo (h4LinearBasePhase M_swap) f1ConicSector f1ConicSector := by
    intro q hq; rw [hSwapPhase_eq]; exact hq
  have hS_sheaf : f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (h4LinearBaseOp M_swap) (h4LinearBasePhase M_swap) :=
    (hh4b2a.1.1 A_swap 1 1 hAdet one_ne_zero one_ne_zero).1
  have hS_loc := hS_sheaf f1ConicSector f1ConicSector hOs hCs (Set.Subset.refl _) hOs hCs (Set.Subset.refl _) hSwapPhase_maps
  have hS_congr := hS_loc.1
  have hS_one := hS_loc.2.1
  have hS_add := hS_loc.2.2.1
  have hS_smul := hS_loc.2.2.2.1
  have hS_ana := hS_loc.2.2.2.2.1
  have hS_prod := hS_loc.2.2.2.2.2.1
  have hS_adj := hS_loc.2.2.2.2.2.2
  have hAd_pair := hh4a.2.2.1 f1ConicSector (g5ExpInvP0 1) hOs hCs (Set.Subset.refl _)
    hE1_unit.1 hE1_unit.2.1 hE1_unit.2.2.1 hE1_unit.2.2.2
  have hAd_loc := hAd_pair.1 f1ConicSector f1ConicSector hOs hCs (Set.Subset.refl _) hOs hCs (Set.Subset.refl _) (fun _ h => h)
  have hAd_congr := hAd_loc.1
  have hAd_one := hAd_loc.2.1
  have hAd_add := hAd_loc.2.2.1
  have hAd_smul := hAd_loc.2.2.2.1
  have hAd_ana := hAd_loc.2.2.2.2.1
  have hAd_prod := hAd_loc.2.2.2.2.2.1
  have hAd_adj := hAd_loc.2.2.2.2.2.2
  have hAd_spec : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (h4AdUnit f1ConicSector (g5ExpInvP0 1) P) (g5Ad (g5ExpInvP0 1) m P) :=
    fun m P hP => (hAd_pair.2 f1ConicSector m P hOs hCs (Set.Subset.refl _) hP).1
  let S : F1ZSym → F1ZSym := h4LinearBaseOp M_swap
  let A_U : F1ZSym → F1ZSym := h4AdUnit f1ConicSector (g5ExpInvP0 1)
  let J_U : F1ZSym → F1ZSym := fun P => A_U (S P)
  let EJ_U : (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun g q => g (h4LinearBasePhase M_swap q)
  let Z_U : F1ZSym := g5ExpInvP0 2
  let j_U : G1ModForm → G1ModForm := g3ActDeg0 (g5ExpInvP0 1)
  have hS_exp : ∀ c : ℂ, S (g5ExpInvP0 c) = g5ExpInvP0 c := fun c => by
    funext d y p; unfold S h4LinearBaseOp g5ExpInvP0
    rw [hM_inv, hM_tr, hM_mulVec]; split_ifs <;> rfl
  have hS_invol : ∀ P : F1ZSym, S (S P) = P := fun P => by
    funext d y p; unfold S h4LinearBaseOp
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec, hM_mulVec, hM_mulVec]
    have hy : (![(![y 0, y 2, y 1] : F1Coord) 0, (![y 0, y 2, y 1] : F1Coord) 2,
        (![y 0, y 2, y 1] : F1Coord) 1] : F1Coord) = y := by funext i; fin_cases i <;> rfl
    have hp : (![(![p 0, p 2, p 1] : F1Coord) 0, (![p 0, p 2, p 1] : F1Coord) 2,
        (![p 0, p 2, p 1] : F1Coord) 1] : F1Coord) = p := by funext i; fin_cases i <;> rfl
    rw [hy, hp]
  have hS_conj : ∀ P : F1ZSym, f1ZConj (S (f1ZConj P)) = S P := fun P => by
    funext d y p; unfold S h4LinearBaseOp f1ZConj
    dsimp only
    rw [hM_inv, hM_tr, hM_mulVec, hM_mulVec, hM_mulVec, hM_mulVec]
    have hy : conjVec (![conjVec y 0, conjVec y 2, conjVec y 1] : F1Coord) = ![y 0, y 2, y 1] := by
      funext i; fin_cases i <;> exact star_star _
    have hp : conjVec (![conjVec p 0, conjVec p 2, conjVec p 1] : F1Coord) = ![p 0, p 2, p 1] := by
      funext i; fin_cases i <;> exact star_star _
    rw [hy, hp, star_star]
  have hJ_loc : f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U := by
    refine ⟨fun _ _ hPQ => hAd_congr _ _ (hS_congr _ _ hPQ),
      fun d q hq => (hAd_congr _ _ hS_one d q hq).trans (hAd_one d q hq),
      fun P Q d q hq => (hAd_congr _ _ (hS_add P Q) d q hq).trans (hAd_add _ _ d q hq),
      fun c P d q hq => (hAd_congr _ _ (hS_smul c P) d q hq).trans (hAd_smul c _ d q hq),
      fun m P hP => ⟨(hAd_ana m _ (hS_ana m P hP).1).1, fun q hq =>
        ((hAd_ana m _ (hS_ana m P hP).1).2 q hq).trans ((hS_ana m P hP).2 q hq)⟩,
      fun m n P Q hP hQ d q hq =>
        (hAd_congr _ _ (hS_prod m n P Q hP hQ) d q hq).trans
          (hAd_prod m n _ _ (hS_ana m P hP).1 (hS_ana n Q hQ).1 d q hq),
      fun m P hP d q hq =>
        (hAd_congr _ _ (hS_adj m P hP) d q hq).trans
          (hAd_adj m _ (hS_ana m P hP).1 d q hq)⟩
  have hRealSq : g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_U Z_U Z_U := by
    refine ⟨hE2_unit, hE2_unit, fun m P hP => ?_, ?_⟩
    · have hPc : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by
        rw [← hSectConj]; exact hConjAna m f1ConicSector P hP
      have hSPc : f1ZIsAnalytic m f1ConicSector (S (f1ZConj P)) := (hS_ana m _ hPc).1
      have hJP_eq : f1ZEqOn f1ConicSector (J_U (f1ZConj P)) (g5Ad (g5ExpInvP0 1) m (S (f1ZConj P))) :=
        hAd_spec m _ hSPc
      have hConj_JP : f1ZEqOn f1ConicSector (f1ZConj (J_U (f1ZConj P))) (g5Ad (g5ExpInvP0 1) m (S P)) := by
        intro d q hq
        have hq' : g5ConjPhasePt q ∈ f1ConicSector := by
          change q ∈ f1ConjPhaseSet f1ConicSector; rwa [hSectConj]
        have h1 : f1ZConj (J_U (f1ZConj P)) d q.1 q.2 =
            f1ZConj (g5Ad (g5ExpInvP0 1) m (S (f1ZConj P))) d q.1 q.2 := by
          change star (J_U (f1ZConj P) d (conjVec q.1) (conjVec q.2)) = _
          rw [hJP_eq d (conjVec q.1, conjVec q.2) hq']; rfl
        have h2 := hConjAd f1ConicSector m (g5ExpInvP0 1) (S (f1ZConj P)) hE1_unit.1 hSPc d q (by rwa [hSectConj])
        rw [hE1_conj, hS_conj] at h2
        exact h1.trans h2
      have hSP_ana : f1ZIsAnalytic m f1ConicSector (S P) := (hS_ana m P hP).1
      have hE1_SP_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) (S P)) := by
        simpa only [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) (S P) hE1_unit.1 hSP_ana
      have hS_Conj_JP : f1ZEqOn f1ConicSector (S (f1ZConj (J_U (f1ZConj P)))) (g5Ad (g5ExpInvP0 1) m P) := by
        intro d q hq
        have h1 : S (f1ZConj (J_U (f1ZConj P))) d q.1 q.2 =
            S (g5Ad (g5ExpInvP0 1) m (S P)) d q.1 q.2 :=
          hS_congr _ _ hConj_JP d q hq
        have h2 : S (g5Ad (g5ExpInvP0 1) m (S P)) d q.1 q.2 =
            f1ZProd m 0 (S (f1ZProd 0 m (g5ExpInvP0 1) (S P))) (S (f1ZAdjoint 0 (g5ExpInvP0 1))) d q.1 q.2 :=
          hS_prod m 0 _ _ hE1_SP_ana hE1_s_ana d q hq
        have hL : f1ZEqOn f1ConicSector (S (f1ZProd 0 m (g5ExpInvP0 1) (S P)))
            (f1ZProd 0 m (g5ExpInvP0 1) P) := by
          intro e z hz
          have h : S (f1ZProd 0 m (g5ExpInvP0 1) (S P)) e z.1 z.2 =
              f1ZProd 0 m (S (g5ExpInvP0 1)) (S (S P)) e z.1 z.2 :=
            hS_prod 0 m _ _ hE1_unit.1 hSP_ana e z hz
          rwa [hS_exp, hS_invol] at h
        have hR : f1ZEqOn f1ConicSector (S (f1ZAdjoint 0 (g5ExpInvP0 1)))
            (f1ZAdjoint 0 (g5ExpInvP0 1)) := by
          intro e z hz
          have h : S (f1ZAdjoint 0 (g5ExpInvP0 1)) e z.1 z.2 =
              f1ZAdjoint 0 (S (g5ExpInvP0 1)) e z.1 z.2 :=
            hS_adj 0 _ hE1_unit.1 e z hz
          rwa [hS_exp] at h
        exact h1.trans (h2.trans (hProdCongr f1ConicSector hOs m 0 _ _ _ _ hL hR d q hq))
      have hE1P_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) P) := by
        simpa only [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) P hE1_unit.1 hP
      have hAd1P_ana : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 1) m P) := by
        simpa only [g5Ad, add_zero] using hProdAna f1ConicSector m 0 _ _ hE1P_ana hE1_s_ana
      have hE1E1P_ana : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P)) := by
        simpa only [zero_add] using hProdAna f1ConicSector 0 m (g5ExpInvP0 1) _ hE1_unit.1 hE1P_ana
      intro d q hq
      calc J_U (f1ZConj (J_U (f1ZConj P))) d q.1 q.2
          = A_U (g5Ad (g5ExpInvP0 1) m P) d q.1 q.2 := hAd_congr _ _ hS_Conj_JP d q hq
        _ = g5Ad (g5ExpInvP0 1) m (g5Ad (g5ExpInvP0 1) m P) d q.1 q.2 := hAd_spec m _ hAd1P_ana d q hq
        _ = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P))
              (f1ZAdjoint 0 (g5ExpInvP0 1))) (f1ZAdjoint 0 (g5ExpInvP0 1)) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (fun e z hz => by
                simpa only [g5Ad, zero_add, add_zero] using
                  (hProdAssoc f1ConicSector 0 m 0 (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P)
                    (f1ZAdjoint 0 (g5ExpInvP0 1)) hE1_unit.1 hE1P_ana hE1_s_ana e z hz).symm)
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) (f1ZProd 0 m (g5ExpInvP0 1) P))
              (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 1)) (f1ZAdjoint 0 (g5ExpInvP0 1))) d q.1 q.2 := by
            simpa only [add_zero] using
              hProdAssoc f1ConicSector m 0 0 _ (f1ZAdjoint 0 (g5ExpInvP0 1)) (f1ZAdjoint 0 (g5ExpInvP0 1))
                hE1E1P_ana hE1_s_ana hE1_s_ana d q hq
        _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) P)
              (f1ZAdjoint 0 (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1))) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (fun e z hz => by
                simpa only [zero_add] using
                  (hProdAssoc f1ConicSector 0 0 m (g5ExpInvP0 1) (g5ExpInvP0 1) P
                    hE1_unit.1 hE1_unit.1 hP e z hz).symm)
              (fun e z hz => by
                simpa only [zero_add] using
                  (hAdjProd f1ConicSector 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1) hE1_unit.1 hE1_unit.1 e z hz).symm)
              d q hq
        _ = g5Ad (g5ExpInvP0 2) m P d q.1 q.2 :=
            hProdCongr f1ConicSector hOs m 0 _ _ _ _
              (hProdCongr f1ConicSector hOs 0 m _ _ _ _ hE1_sq (fun _ _ _ => rfl))
              (hAdjCongr f1ConicSector hOs hCs 0 _ _ hE1_sq) d q hq
    · change f1ZEqOn f1ConicSector (A_U (S (f1ZConj (g5ExpInvP0 2)))) (g5ExpInvP0 2)
      rw [hE2_conj, hS_exp]
      have h12 := (j6_expInvP0_algebra hf1 1 1 2).2.2.1
      have h3m1 := (j6_expInvP0_algebra hf1 1 (1 + 2) (-1)).2.2.1
      have h1adj := hE1_alg.2.1
      intro d q hq
      calc A_U (g5ExpInvP0 2) d q.1 q.2
          = g5Ad (g5ExpInvP0 1) 0 (g5ExpInvP0 2) d q.1 q.2 := hAd_spec 0 _ hE2_unit.1 d q hq
        _ = f1ZProd 0 0 (g5ExpInvP0 (1 + 2)) (g5ExpInvP0 (-1)) d q.1 q.2 :=
            hProdCongr f1ConicSector hOs 0 0 _ _ _ _ h12 h1adj d q hq
        _ = g5ExpInvP0 (1 + 2 + -1) d q.1 q.2 := h3m1 d q hq
        _ = g5ExpInvP0 2 d q.1 q.2 := by rw [show (1 : ℂ) + 2 + -1 = 2 by norm_num]
  have hE1_tube : f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) (g5ExpInvP0 1) :=
    hAnaMono 0 f1ConicSector (g1Tube Set.univ 1 1) (g5ExpInvP0 1) hOTube hCTube hSubTube hE1_unit.1
  have hE1_s_tube : f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) (f1ZAdjoint 0 (g5ExpInvP0 1)) :=
    hAnaMono 0 f1ConicSector (g1Tube Set.univ 1 1) _ hOTube hCTube hSubTube hE1_s_ana
  have hConj_comm : ∀ f : G1ModForm, g5ModFormConj (j_U (g5ModFormConj f)) = j_U f := by
    intro f; funext r q t
    unfold g5ModFormConj j_U g3ActDeg0
    rw [j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1, star_sum]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    have hqeq := j6_conjModPt_props.2.2.2.2.1 q
    simp only [star_mul', star_inv₀, star_natCast, star_pow, star_one, star_zpow₀, star_star, hqeq]
  have hRealModSq : g5SatisfiesRealModSquare (g1ConeDom Set.univ) (g1ConeDom Set.univ) j_U j_U Z_U := by
    intro d m hm r qt hqt
    rw [hConj_comm m]
    calc j_U (j_U m) r qt.1 qt.2
        = g1Act 0 (f1ZProd 0 0 (g5ExpInvP0 1) (g5ExpInvP0 1)) m r qt.1 qt.2 := by
          simpa [j_U, g3ActDeg0, zero_add] using
            (hActAssoc 0 0 d (g5ExpInvP0 1) (g5ExpInvP0 1) m hE1_tube hE1_tube hm r qt hqt).symm
      _ = g3ActDeg0 Z_U m r qt.1 qt.2 :=
          hActCongr 0 _ _ m m (fun e z hz => hE1_sq e z (hSubTube hz)) (fun _ _ _ => rfl) r qt hqt
  have hModProps :
      (∀ f g, g1ModEqOn (g1ConeDom Set.univ) f g → g1ModEqOn (g1ConeDom Set.univ) (j_U f) (j_U g)) ∧
      (∀ f g, g1ModEqOn (g1ConeDom Set.univ) (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
      (∀ c f, g1ModEqOn (g1ConeDom Set.univ) (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom Set.univ) f → g1ModIsAnalytic d (g1ConeDom Set.univ) (j_U f)) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom Set.univ) f → g1ModIsAnalytic d (g1ConeDom Set.univ) (j_U (g5ModFormConj f))) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom Set.univ) f →
        g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1ModSmul c f)))
          (g1ModSmul (star c) (j_U (g5ModFormConj f)))) ∧
      (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d (g1ConeDom Set.univ) f →
        g1ModEqOn (g1ConeDom Set.univ) (j_U (g5ModFormConj (g1Act m P f)))
          (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f)))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g hfg r qt hqt
      change g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2 = g1Act 0 (g5ExpInvP0 1) g r qt.1 qt.2
      rw [j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1]
      exact Finset.sum_congr rfl fun r0 _ => by rw [hfg r0 qt hqt]
    · intro f g r qt _
      change g1Act 0 (g5ExpInvP0 1) (g1ModAdd f g) r qt.1 qt.2 =
        g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2 + g1Act 0 (g5ExpInvP0 1) g r qt.1 qt.2
      rw [j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r0 _ => by simp only [g1ModAdd]; ring
    · intro c f r qt _
      change g1Act 0 (g5ExpInvP0 1) (g1ModSmul c f) r qt.1 qt.2 =
        c * g1Act 0 (g5ExpInvP0 1) f r qt.1 qt.2
      rw [j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r0 _ => by simp only [g1ModSmul]; ring
    · intro d f hf
      simpa [j_U, g3ActDeg0, zero_add] using hActAna 0 d (g5ExpInvP0 1) f hE1_tube hf
    · intro d f hf
      simpa [j_U, g3ActDeg0, zero_add] using
        hActAna 0 d (g5ExpInvP0 1) (g5ModFormConj f) hE1_tube (j6_modFormConj_analytic hf)
    · intro _ c f _ r qt _
      change g1Act 0 (g5ExpInvP0 1) (g5ModFormConj (g1ModSmul c f)) r qt.1 qt.2 =
        star c * g1Act 0 (g5ExpInvP0 1) (g5ModFormConj f) r qt.1 qt.2
      rw [j6_expInvP0_g1Act 1, j6_expInvP0_g1Act 1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r0 _ => by simp only [g5ModFormConj, g1ModSmul, star_mul']; ring
    · intro m d P f hP hf
      have hP_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) P :=
        hAnaMono m f1ConicSector (g1Tube Set.univ 1 1) P hOTube hCTube hSubTube hP
      have hPc_sect : f1ZIsAnalytic m f1ConicSector (f1ZConj P) := by
        rw [← hSectConj]; exact hConjAna m f1ConicSector P hP
      set Q := S (f1ZConj P)
      have hQ_sect : f1ZIsAnalytic m f1ConicSector Q := (hS_ana m _ hPc_sect).1
      have hQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) Q :=
        hAnaMono m f1ConicSector (g1Tube Set.univ 1 1) Q hOTube hCTube hSubTube hQ_sect
      have hfc : g1ModIsAnalytic d (g1ConeDom Set.univ) (g5ModFormConj f) := j6_modFormConj_analytic hf
      have hJQ_sect : f1ZEqOn f1ConicSector (J_U (f1ZConj P)) (g5Ad (g5ExpInvP0 1) m Q) :=
        hAd_spec m Q hQ_sect
      have hEQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 1) Q) := by
        simpa only [zero_add] using hProdAna (g1Tube Set.univ 1 1) 0 m (g5ExpInvP0 1) Q hE1_tube hQ_tube
      have hAdQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (g5Ad (g5ExpInvP0 1) m Q) := by
        simpa only [g5Ad, add_zero] using hProdAna (g1Tube Set.univ 1 1) m 0 _ _ hEQ_tube hE1_s_tube
      have hJQ_tube : f1ZIsAnalytic m (g1Tube Set.univ 1 1) (J_U (f1ZConj P)) :=
        hEqOnAna (g1Tube Set.univ 1 1) m _ _ hAdQ_tube (fun e z hz => (hJQ_sect e z (hSubTube hz)).symm)
      have hProdEq : f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 m (g5ExpInvP0 1) Q)
          (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) := by
        intro e z hz
        calc f1ZProd 0 m (g5ExpInvP0 1) Q e z.1 z.2
            = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) Q) f1ZOne e z.1 z.2 :=
              (hProdOneR (g1Tube Set.univ 1 1) m _ hEQ_tube e z hz).symm
          _ = f1ZProd m 0 (f1ZProd 0 m (g5ExpInvP0 1) Q)
                (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 1)) (g5ExpInvP0 1)) e z.1 z.2 :=
              hProdCongr (g1Tube Set.univ 1 1) hOTube m 0 _ _ _ _ (fun _ _ _ => rfl)
                (fun e' w hw => (hE1_unit.2.2.1 e' w (hSubTube hw)).symm) e z hz
          _ = f1ZProd m 0 (g5Ad (g5ExpInvP0 1) m Q) (g5ExpInvP0 1) e z.1 z.2 := by
              simpa only [g5Ad, add_zero] using
                (hProdAssoc (g1Tube Set.univ 1 1) m 0 0 _ (f1ZAdjoint 0 (g5ExpInvP0 1)) (g5ExpInvP0 1)
                  hEQ_tube hE1_s_tube hE1_tube e z hz).symm
          _ = f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1) e z.1 z.2 :=
              hProdCongr (g1Tube Set.univ 1 1) hOTube m 0 _ _ _ _
                (fun e' w hw => (hJQ_sect e' w (hSubTube hw)).symm) (fun _ _ _ => rfl) e z hz
      intro r qt hqt
      have hL1 : j_U (g5ModFormConj (g1Act m P f)) r qt.1 qt.2 =
          g1Act 0 (g5ExpInvP0 1) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 :=
        hActCongr 0 _ _ _ _ (fun _ _ _ => rfl) (j6_modFormConj_g1Act hg1 hh4b2a hP_tube hf) r qt hqt
      have hL2 : g1Act 0 (g5ExpInvP0 1) (g1Act m Q (g5ModFormConj f)) r qt.1 qt.2 =
          g1Act m (f1ZProd 0 m (g5ExpInvP0 1) Q) (g5ModFormConj f) r qt.1 qt.2 := by
        simpa only [zero_add] using
          (hActAssoc 0 m d (g5ExpInvP0 1) Q (g5ModFormConj f) hE1_tube hQ_tube hfc r qt hqt).symm
      have hL3 : g1Act m (f1ZProd 0 m (g5ExpInvP0 1) Q) (g5ModFormConj f) r qt.1 qt.2 =
          g1Act m (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) (g5ModFormConj f) r qt.1 qt.2 :=
        hActCongr m _ _ _ _ hProdEq (fun _ _ _ => rfl) r qt hqt
      have hL4 : g1Act m (f1ZProd m 0 (J_U (f1ZConj P)) (g5ExpInvP0 1)) (g5ModFormConj f) r qt.1 qt.2 =
          g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f)) r qt.1 qt.2 := by
        simpa only [add_zero, j_U, g3ActDeg0] using
          hActAssoc m 0 d (J_U (f1ZConj P)) (g5ExpInvP0 1) (g5ModFormConj f) hJQ_tube hE1_tube hfc r qt hqt
      exact hL1.trans (hL2.trans (hL3.trans hL4))
  obtain ⟨hq0, hAd_neg2⟩ := j6_expInvP0_ad_y0_neg2 hf1 2
  refine ⟨J_U, J_U, EJ_U, EJ_U, Z_U, Z_U, j_U, j_U,
    hJ_loc, hJ_loc, fun q _ => by simp [EJ_U, hSwapPhase_eq],
    hRealSq, hRealModSq, hModProps, hModProps,
    (0, ![1, 0, 0]), hq0, ?_, ?_, ?_, ?_⟩
  · simp [Z_U, g5ExpInvP0]
  · rw [hAd_neg2]; norm_num
  · have hI_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZConj (f1ZSmul Complex.I f1ZOne)) := by
      rw [← hSectConj]
      exact hConjAna 0 f1ConicSector _ (hSmulAna f1ConicSector 0 Complex.I f1ZOne (hOneAna f1ConicSector hOs hCs))
    have hSI : S (f1ZConj (f1ZSmul Complex.I f1ZOne)) = f1ZConj (f1ZSmul Complex.I f1ZOne) := by
      funext d y p; unfold S h4LinearBaseOp f1ZConj f1ZSmul f1ZOne f1OfDrop f1DropOne
      split_ifs <;> simp
    have hJ_val : J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] = -Complex.I := by
      change A_U (S (f1ZConj (f1ZSmul Complex.I f1ZOne))) 0 0 ![1, 0, 0] = -Complex.I
      rw [hSI]
      have hAd0 : A_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] =
          g5Ad (g5ExpInvP0 1) 0 (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 0 ![1, 0, 0] :=
        hAd_spec 0 _ hI_ana 0 (0, ![1, 0, 0]) hq0
      rw [hAd0]
      have he1 : g5ExpInvP0 1 0 0 ![1, 0, 0] = 1 := by simp [g5ExpInvP0]
      have hes1 : f1ZAdjoint 0 (g5ExpInvP0 1) 0 0 ![1, 0, 0] = 1 := by
        rw [hE1_alg.2.1 0 (0, ![1, 0, 0]) hq0]; simp [g5ExpInvP0]
      simp [g5Ad, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, f1ZConj, f1ZSmul, f1ZOne, f1DropOne, he1, hes1]
    have hAdj_val : f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 0 ![1, 0, 0] = Complex.I := by
      simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1NegMom, f1Piece, f1ToDrop, f1ZSmul, f1ZOne, f1DropOne]
    rw [hJ_val, hAdj_val]
    intro hEq
    have hIm := congrArg Complex.im hEq
    norm_num at hIm
  · change g1Act 0 (g5ExpInvP0 1) g1ModGen 1 ![0, 0] 1 ≠ 0
    rw [j6_expInvP0_g1Act 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [g1ModGen]


/-! ### Main Theorem Assembly: Strictly 1 Public Declaration Matching Exact `--uses` Binder Order -/

/-- Solution proof of **Helper Theorem J.6c** (`T_j_6c_lorentz_ruling_swap_witness_v1`). -/
theorem S_j_6c_lorentz_ruling_swap_witness_v1_v1
    (hh4real : T_h_4c2d_real_structure_transport_v1)
    (hf1 : T_f_1_local_model_v1)
    (hg1 : T_g_1_local_model_v1)
    (hh4a : T_h_4a_closed_star_and_contracts_v1)
    (hh4b2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_j_6c_lorentz_ruling_swap_witness_v1 :=
  j6_part5c_lorentz_witness hh4real hf1 hg1 hh4a hh4b2a

end ProjectiveTwistorEinsteinGerms.Cards

end
