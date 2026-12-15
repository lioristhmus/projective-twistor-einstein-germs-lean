module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_cocycle_implicit_v4
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Asymptotics.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Asymptotics FormalMultilinearSeries ContinuousMultilinearMap
open scoped Topology

variable {P E F G : Type}
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Along an approximate solution the nonlinear cocycle error vanishes
one order faster than the defect itself. -/
private theorem h3v4_low {f : E → F} (L : F →L[ℂ] G)
    (hL : (fun x => L (f x)) =O[𝓝 0] fun x => ‖x‖ * ‖f x‖)
    {g : P → E} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    {r : FormalMultilinearSeries ℂ P F} (hr : HasFPowerSeriesAt (f ∘ g) r 0)
    {n : ℕ} (h : ∀ k < n, ∀ t, r k (fun _ => t) = 0) (t : P) :
    L (r n fun _ => t) = 0 := by
  have hz : r.partialSum n = 0 := by
    funext y
    exact Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.mp hk) y
  have hs : r.partialSum (n+1) = fun y => r n fun _ => y := by
    funext y
    change ∑ k ∈ Finset.range (n+1), r k (fun _ => y) = _
    rw [Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun k hk => h k (Finset.mem_range.mp hk) y), zero_add]
  have hf : (f ∘ g) =O[𝓝 0] fun y => ‖y‖ ^ n := by
    simpa only [zero_add, hz, Pi.zero_apply, sub_zero] using hr.isBigO_sub_partialSum_pow n
  have hgo : g =O[𝓝 0] (fun t => t) := by
    simpa only [hg0, sub_zero] using hg.differentiableAt.isBigO_sub
  have hlt : Tendsto g (𝓝 0) (𝓝 0) := hg0 ▸ hg.continuousAt.tendsto
  have ha : (fun y => L (f (g y))) =O[𝓝 0] fun y => ‖y‖ ^ (n+1) := by
    refine (hL.comp_tendsto hlt).trans ?_
    simpa only [pow_succ', Function.comp_def] using! hgo.norm_norm.mul hf.norm_left
  have hb : (fun y => L (f (g y) - r n (fun _ => y))) =O[𝓝 0] fun y => ‖y‖ ^ (n+1) := by
    have hop : (fun y => L (f (g y) - r n (fun _ => y))) =O[𝓝 0]
        fun y => f (g y) - r n (fun _ => y) :=
      IsBigO.of_bound ‖L‖ (Eventually.of_forall fun _ => L.le_opNorm _)
    refine hop.trans ?_
    simpa only [zero_add, hs, Function.comp_apply] using hr.isBigO_sub_partialSum_pow (n+1)
  have hc : (fun y => (L.compContinuousMultilinearMap (r n)) (fun _ => y))
      =O[𝓝 0] fun y => ‖y‖ ^ (n+1) := by
    simpa only [map_sub, sub_sub_cancel] using! ha.sub hb
  exact hc.continuousMultilinearMap_apply_eq_zero t

/-- Symmetrisation keeps the operator-norm bound, and upgrades a
diagonal cocycle identity to an identity on all vectors. -/
private theorem h3v4_symmLift [CompleteSpace G] (L : F →L[ℂ] G)
    {n : ℕ} (w : P [×n]→L[ℂ] F) (h : ∀ y, L (w fun _ => y) = 0) :
    ∃ v : P [×n]→L[ℂ] (LinearMap.ker L.toLinearMap),
      ‖v‖ ≤ ‖w‖ ∧ ∀ y, (v fun _ => y).val = w fun _ => y := by
  classical
  let R : FormalMultilinearSeries ℂ P G :=
    Pi.single n (L.compContinuousMultilinearMap w)
  have hr : HasFPowerSeriesOnBall 0 R 0 ⊤ := by
    refine ⟨?_, by simp, ?_⟩
    · apply le_of_eq
      symm
      apply R.radius_eq_top_of_eventually_eq_zero
      filter_upwards [eventually_gt_atTop n] with k hk
      exact Pi.single_eq_of_ne hk.ne' _
    · intro y _
      have he : (fun k => R k (fun _ => y)) = 0 := by
        funext k
        by_cases hk : k = n
        · subst k
          simpa only [R, Pi.single_eq_same, Pi.zero_apply] using! h y
        · simp only [R, Pi.single_eq_of_ne hk, _root_.zero_apply, Pi.zero_apply]
      rw [he]
      exact hasSum_zero
  let m := Fintype.card (Equiv.Perm (Fin n))
  have hm : 0 < m := Fintype.card_pos
  let z : P [×n]→L[ℂ] F :=
    (m : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), domDomCongr σ w
  have hz (x : Fin n → P) : z x =
      (m : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), w (fun i => x (σ i)) := by
    simp only [z, _root_.smul_apply, _root_.sum_apply,
      domDomCongr_apply]
  have hker (x : Fin n → P) : z x ∈ LinearMap.ker L.toLinearMap := by
    change L (z x) = 0
    have hid := hr.iteratedFDeriv_eq_sum_of_completeSpace x
    rw [hz, map_smul, _root_.map_sum]
    have hsum : ∑ σ : Equiv.Perm (Fin n), L (w (fun i => x (σ i))) = 0 := by
      simpa only [R, Pi.single_eq_same, iteratedFDeriv_zero, Pi.zero_apply,
        _root_.zero_apply] using! hid.symm
    rw [hsum, smul_zero]
  refine ⟨z.codRestrict _ hker, ?_, ?_⟩
  · have hn : ‖z‖ ≤ ‖w‖ := by
      calc
        ‖z‖ ≤ ‖(m : ℂ)⁻¹‖ * ∑ σ : Equiv.Perm (Fin n), ‖domDomCongr σ w‖ := by
          unfold z
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ = ‖w‖ := by
          have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          simp only [norm_inv, Complex.norm_natCast, norm_domDomCongr, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ hm' _
    exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x =>
      ContinuousMultilinearMap.le_of_opNorm_le hn x
  · intro y
    change z (fun _ => y) = _
    rw [hz, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0) _


open Finset
open scoped NNReal ENNReal

/-- The correction operation is bounded only on actual cocycles. Once
that estimate is known for each degree, the composition bound in
Mathlib.Analysis.Analytic.Inverse gives a single positive radius. -/
private theorem h3v4_radius (p : FormalMultilinearSeries ℂ E F)
    (q : FormalMultilinearSeries ℂ P E) (hp : 0 < p.radius)
    {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ n, 2 ≤ n →
      ‖q n‖ ≤ M * ‖∑ c ∈ {c : Composition n | 1 < c.length}.toFinset,
          p.compAlongComposition q c‖) : 0 < q.radius := by
  obtain ⟨C, r, hC, hr, hpr⟩ := p.le_mul_pow_of_radius_pos hp
  let D := M * C
  have hD : 0 ≤ D := mul_nonneg hM hC.le
  have hcoef (n : ℕ) (hn : 2 ≤ n) :
      ‖q n‖ ≤ D * ∑ c ∈ {c : Composition n | 1 < c.length}.toFinset,
        r ^ c.length * ∏ j, ‖q (c.blocksFun j)‖ := by
    refine (hq n hn).trans ?_
    unfold D
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [← mul_assoc]
    exact (p.compAlongComposition_norm q c).trans
      (mul_le_mul_of_nonneg_right (hpr _) (prod_nonneg fun _ _ => norm_nonneg _))
  obtain ⟨K, hK, hk⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/2)
    (max r (2 * D * r^2))
  have hk1 : r * K ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le).trans hk.le
  have hk2 : 2 * D * r^2 * K ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le).trans hk.le
  obtain ⟨a, ha, ha1⟩ := exists_pos_mul_lt (half_pos hK) ‖q 1‖
  let s (n : ℕ) := ∑ j ∈ Ico 1 n, a ^ j * ‖q j‖
  have s0 (n : ℕ) : 0 ≤ s n := sum_nonneg fun _ _ => by positivity
  have sb (n : ℕ) (hn : 1 ≤ n) : s n ≤ K := by
    induction n, hn using Nat.le_induction with
    | base => simpa [s] using hK.le
    | succ n hn ih =>
      have hn2 : 2 ≤ n+1 := by omega
      have hs : r * s n ≤ 1/2 := (mul_le_mul_of_nonneg_left ih hr.le).trans hk1
      have ht : ∑ j ∈ Ico 2 (n+1), (r * s n)^j ≤ 2 * (r * K)^2 := by
        rw [geom_sum_Ico' (ne_of_lt (hs.trans_lt (by norm_num))) hn2]
        have hsn := s0 n
        calc
          _ ≤ (r * K)^2 / (1/2) := by
            apply div_le_div₀ (sq_nonneg _) _ (by norm_num) (by linarith only [hs])
            refine (sub_le_self _ (by positivity)).trans ?_
            gcongr
          _ = _ := by ring
      have hpart : s (n+1) = ‖q 1‖ * a + ∑ j ∈ Ico 2 (n+1), a ^ j * ‖q j‖ := by
        unfold s
        rw [← sum_Ico_consecutive _ one_le_two hn2,
          show Ico (1 : ℕ) 2 = {1} from Nat.Ico_succ_singleton 1,
          sum_singleton, pow_one, mul_comm a]
      rw [hpart]
      calc
        _ ≤ K / 2 + D * ∑ j ∈ Ico 2 (n+1), (r * s n) ^ j := by
          apply add_le_add ha1.le
          refine le_trans (b := D * (∑ j ∈ Ico 2 (n+1), a ^ j *
              ∑ c ∈ {c : Composition j | 1 < c.length}.toFinset,
                r ^ c.length * ∏ k, ‖q (c.blocksFun k)‖)) ?_ ?_
          · rw [mul_sum]
            apply sum_le_sum
            intro j hj
            rw [mul_left_comm D]
            exact mul_le_mul_of_nonneg_left (hcoef j (mem_Ico.mp hj).1) (by positivity)
          · apply mul_le_mul_of_nonneg_left _ hD
            simp_rw [mul_pow]
            exact radius_right_inv_pos_of_radius_pos_aux1 n (fun k => ‖q k‖)
              (fun _ => norm_nonneg _) hr.le ha.le
        _ ≤ K/2 + D * (2 * (r * K)^2) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left ht hD)
        _ ≤ K := by nlinarith only [mul_le_mul_of_nonneg_right hk2 hK.le]
  let a' : ℝ≥0 := ⟨a, ha.le⟩
  have ha' : 0 < (a' : ℝ≥0∞) := ENNReal.coe_pos.mpr ha
  refine ha'.trans_le (q.le_radius_of_eventually_le K ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  change ‖q n‖ * a ^ n ≤ K
  rw [mul_comm]
  refine le_trans ?_ (sb (n+1) (by omega))
  exact single_le_sum (f := fun k => a ^ k * ‖q k‖) (fun _ _ => by positivity)
    (mem_Ico.mpr ⟨hn, Nat.lt_succ_self _⟩)


private def h3v4_cut (q : FormalMultilinearSeries ℂ P E) (n : ℕ) :
    FormalMultilinearSeries ℂ P E := fun k => if k < n then q k else 0

private theorem h3v4_cut_comp (p : FormalMultilinearSeries ℂ E F)
    (q : FormalMultilinearSeries ℂ P E) {k n : ℕ} (hk : k < n) :
    p.comp (h3v4_cut q n) k = p.comp q k := by
  apply Finset.sum_congr rfl
  intro c _
  ext v
  rw [FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  apply congrArg (p c.length)
  funext i
  unfold FormalMultilinearSeries.applyComposition h3v4_cut
  rw [ite_eq_left ((c.blocksFun_le i).trans_lt hk)]

private theorem h3v4_comp_last (p : FormalMultilinearSeries ℂ E F)
    (q : FormalMultilinearSeries ℂ P E) {n : ℕ} (hn : 0 < n) (v : Fin n → P) :
    p.comp q n v =
      (∑ c ∈ {c : Composition n | 1 < c.length}.toFinset, p.compAlongComposition q c) v +
      p 1 (fun _ => q n v) := by
  classical
  have he : (univ : Finset (Composition n)).erase (Composition.single n hn) =
      {c : Composition n | 1 < c.length}.toFinset := by
    ext c
    have hc := c.length_pos_of_pos hn
    simp only [mem_erase, mem_univ, and_true, Set.mem_toFinset, Set.mem_ofPred_eq,
      Ne, Composition.eq_single_iff_length hn]
    omega
  unfold FormalMultilinearSeries.comp
  rw [← sum_erase_add _ _ (mem_univ (Composition.single n hn)), he, _root_.add_apply]
  congr 1
  rw [FormalMultilinearSeries.compAlongComposition_apply]
  apply p.congr (Composition.single_length hn)
  intro j _ _
  simp [applyComposition_single]

private theorem h3v4_cut_last (p : FormalMultilinearSeries ℂ E F)
    (q : FormalMultilinearSeries ℂ P E) {n : ℕ} (hn : 0 < n) :
    p.comp (h3v4_cut q n) n =
       ∑ c ∈ {c : Composition n | 1 < c.length}.toFinset, p.compAlongComposition q c := by
  ext v
  rw [h3v4_comp_last p _ hn]
  have hv : h3v4_cut q n n v = 0 := by simp [h3v4_cut]
  have hz : p 1 (fun _ => 0) = 0 := ContinuousMultilinearMap.map_zero _
  rw [hv, hz, add_zero]
  suffices ∑ c ∈ {c : Composition n | 1 < c.length}.toFinset,
      p.compAlongComposition (h3v4_cut q n) c =
      ∑ c ∈ {c : Composition n | 1 < c.length}.toFinset, p.compAlongComposition q c by
    rw [this]
  refine sum_congr rfl fun c hc => ?_
  have hcl : 1 < c.length := by simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using hc
  have hl := (Composition.ne_single_iff hn (c := c)).mp
    (fun he => hcl.ne' ((Composition.eq_single_iff_length hn).mp he))
  ext y
  rw [FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  apply congrArg (p c.length)
  funext i
  unfold FormalMultilinearSeries.applyComposition h3v4_cut
  rw [ite_eq_left (hl i)]

/-- Triangular recursion. The supplied step acts on the obstruction at
a single degree and will only use the inverse on the linear kernel. -/
private def h3v4_series (p : FormalMultilinearSeries ℂ E F)
    (A : P →L[ℂ] E) (step : ∀ n, (P [×n]→L[ℂ] F) → (P [×n]→L[ℂ] E)) :
    FormalMultilinearSeries ℂ P E
  | 0 => 0
  | 1 => (continuousMultilinearCurryFin1 ℂ P E).symm A
  | n+2 =>
    let cut : FormalMultilinearSeries ℂ P E :=
      fun k => if k < n+2 then h3v4_series p A step k else 0
    step (n+2) (p.comp cut (n+2))

private theorem h3v4_step [CompleteSpace G] (L : F →L[ℂ] G)
    (S : LinearMap.ker L.toLinearMap →L[ℂ] E)
    (b : E →L[ℂ] P) (D : E →L[ℂ] F)
    (hS : ∀ y, D (S y) = y.val) (hb : ∀ y, b (S y) = 0) :
    ∃ step : ∀ n, (P [×n]→L[ℂ] F) → (P [×n]→L[ℂ] E),
      ∀ n (w : P [×n]→L[ℂ] F), (∀ y, L (w fun _ => y) = 0) →
        ‖step n w‖ ≤ ‖S‖ * ‖w‖ ∧
        ∀ t, D (step n w fun _ => t) = -(w fun _ => t) ∧ b (step n w fun _ => t) = 0 := by
  classical
  have hex (n : ℕ) (w : P [×n]→L[ℂ] F) : ∃ v : P [×n]→L[ℂ] E,
      (∀ y, L (w fun _ => y) = 0) → ‖v‖ ≤ ‖S‖ * ‖w‖ ∧
        ∀ t, D (v fun _ => t) = -(w fun _ => t) ∧ b (v fun _ => t) = 0 := by
    by_cases h : ∀ y, L (w fun _ => y) = 0
    · obtain ⟨z, hz, hzv⟩ := h3v4_symmLift L w h
      refine ⟨-S.compContinuousMultilinearMap z, fun _ => ⟨?_, ?_⟩⟩
      · rw [norm_neg]
        exact (S.norm_compContinuousMultilinearMap_le z).trans
          (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      · intro t
        change D (-S (z fun _ => t)) = _ ∧ b (-S (z fun _ => t)) = _
        rw [map_neg, hS, hzv, map_neg, hb, neg_zero]
        exact ⟨rfl, rfl⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  exact ⟨fun n w => (hex n w).choose, fun n w => (hex n w).choose_spec⟩


/-- Sum the formal identities on one neighbourhood of the origin. -/
private theorem h3v4_sum [CompleteSpace E] {f : E → F} (A : P →L[ℂ] E)
    (b : E →L[ℂ] P) (hb : ∀ t, b (A t) = t)
    {p : FormalMultilinearSeries ℂ E F} (hp : HasFPowerSeriesAt f p 0)
    (q : FormalMultilinearSeries ℂ P E) (hq : 0 < q.radius)
    (h0 : q 0 = 0) (h1 : q 1 = (continuousMultilinearCurryFin1 ℂ P E).symm A)
    (hc : ∀ n t, p.comp q n (fun _ => t) = 0)
    (hbq : ∀ n, 2 ≤ n → ∀ t, b (q n (fun _ => t)) = 0) :
    ∃ u : P → E, AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ HasFDerivAt u A 0 ∧
      ∀ᶠ t in 𝓝 0, f (u t) = 0 ∧ b (u t) = t := by
  have hs := (q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt
  have hs0 : q.sum 0 = 0 := by rw [← hs.coeff_zero 0, h0, _root_.zero_apply]
  have hf : HasFPowerSeriesAt f p (q.sum 0) := by rwa [hs0]
  refine ⟨q.sum, hs.analyticAt, hs0, ?_, ?_⟩
  · simpa only [h1, LinearIsometryEquiv.apply_symm_apply] using hs.hasFDerivAt
  · filter_upwards [(hf.comp hs).eventually_hasSum, hs.eventually_hasSum] with t ht hu
    rw [zero_add, Function.comp_apply] at ht
    rw [zero_add] at hu
    constructor
    · have hzero : (fun n => p.comp q n (fun _ => t)) = 0 := funext fun n => hc n t
      rw [hzero] at ht
      exact ht.unique hasSum_zero
    · have hsingle (n : ℕ) (hn : n ≠ 1) : b (q n (fun _ => t)) = 0 := by
        by_cases h : n = 0
        · subst n
          rw [h0, _root_.zero_apply, _root_.map_zero]
        · exact hbq n (by omega) t
      have ht' : b (q.sum t) = b (q 1 (fun _ => t)) :=
        (b.hasSum hu).unique (hasSum_single 1 hsingle)
      rwa [h1, continuousMultilinearCurryFin1_symm_apply, hb] at ht'

/-- Integrate the prescribed tangent directions. At each degree the
truncated family is analytic, so the defect estimate applies before
there is any convergence assertion about the whole sequence. -/
theorem S_h_3_cocycle_implicit_v4_v1 : T_h_3_cocycle_implicit_v4 := by
  intro P E F G _ _ _ _ _ _ _ _ _ _ f L S A b hf hf0 hL hS hA hb hbA
  obtain ⟨p, hp⟩ := hf
  have hd (y : E) : p 1 (fun _ => y) = fderiv ℂ f 0 y := by
    rw [hp.fderiv_eq, continuousMultilinearCurryFin1_apply]
    congr 1
  obtain ⟨step, hstep⟩ := h3v4_step L S b (fderiv ℂ f 0) hS hb
  let q := h3v4_series p A step
  have h0 : q 0 = 0 := by unfold q; rw [h3v4_series]
  have h1 : q 1 = (continuousMultilinearCurryFin1 ℂ P E).symm A := by
    unfold q
    rw [h3v4_series]
  have hrec (n : ℕ) (hn : 2 ≤ n) : q n = step n (p.comp (h3v4_cut q n) n) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    unfold q
    rw [h3v4_series]
    rfl
  have hc (n : ℕ) :
      (∀ t, p.comp q n (fun _ => t) = 0) ∧
      (2 ≤ n → ‖q n‖ ≤ ‖S‖ * ‖p.comp (h3v4_cut q n) n‖ ∧
        ∀ t, b (q n (fun _ => t)) = 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 2 ≤ n
      · let u := h3v4_cut q n
        have hu : 0 < u.radius := by
          rw [u.radius_eq_top_of_eventually_eq_zero]
          · exact WithTop.top_pos
          · filter_upwards [eventually_ge_atTop n] with k hk
            simp only [u, h3v4_cut, ite_eq_right (not_lt.mpr hk)]
        have hu' := (u.hasFPowerSeriesOnBall hu).hasFPowerSeriesAt
        have hu0 : u.sum 0 = 0 := by
          rw [← hu'.coeff_zero 0]
          simp only [u, h3v4_cut, ite_eq_left (show 0 < n by omega), h0, _root_.zero_apply]
        have hfu : HasFPowerSeriesAt f p (u.sum 0) := by rwa [hu0]
        have hl : ∀ t, L (p.comp u n fun _ => t) = 0 := by
          apply h3v4_low L hL hu'.analyticAt hu0 (hfu.comp hu')
          intro k hk t
          rw [show p.comp u k = p.comp q k from h3v4_cut_comp p q hk]
          exact (ih k hk).1 t
        have hs := hstep n (p.comp u n) hl
        have hn0 : 0 < n := by omega
        constructor
        · intro t
          rw [h3v4_comp_last p _ hn0, ← h3v4_cut_last p q hn0, hd, hrec n hn]
          exact (congrArg (fun z => p.comp u n (fun _ => t) + z) (hs.2 t).1).trans
            (add_neg_cancel _)
        · intro _
          rw [hrec n hn]
          exact ⟨hs.1, fun t => (hs.2 t).2⟩
      · refine ⟨?_, fun h => (hn h).elim⟩
        intro t
        have hn' : n = 0 ∨ n = 1 := by omega
        rcases hn' with rfl | rfl
        · rw [p.comp_coeff_zero' q, hp.coeff_zero, hf0]
        · rw [p.comp_coeff_one q, h1, continuousMultilinearCurryFin1_symm_apply, hd, hA]
  have hq : 0 < q.radius := by
    apply h3v4_radius p q hp.radius_pos (norm_nonneg S)
    intro n hn
    rw [← h3v4_cut_last p q (show 0 < n by omega)]
    exact ((hc n).2 hn).1
  exact h3v4_sum A b hbA hp q hq h0 h1 (fun n => (hc n).1)
    (fun n hn => ((hc n).2 hn).2)

end ProjectiveTwistorEinsteinGerms.Cards

end
