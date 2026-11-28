module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_optics_inputs_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an48_optics_bundle_base
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.FinCases

/-!
# Proof solution for `T_6_2_an49_optics_inputs` (Supplier #7, Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

private theorem oi_an11_hhitP {δ Rd r rg a δ₁ R₁ η m : ℝ} (i j : K5Chart) (s : Fin 5) :
    (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.hit i j s) ⊆
      (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.contact i j s) :=
  subset_rfl

private theorem oi_an11_hproj {δ Rd r rg a δ₁ R₁ η m : ℝ} (i j : K5Chart) (q : Fin 6)
    (x : P9Pt × ℂ) (hx : x ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.affine i j q)) :
    (∀ r' : Fin 5, x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.contact i j r')) ∧
    x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.cauchy i 0) ∧
    x.1 ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).parent (.optical i j false 0 1) := by
  have hx' : x ∈ thickening m (launchOverlapCore δ Rd η i j ×ˢ ball (0 : ℂ) a) := hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx'
  have hd : dist x.1 y.1 < m := by
    rw [Prod.dist_eq] at hxy
    exact lt_of_le_of_lt (le_max_left _ _) hxy
  have h1 : x.1 ∈ thickening m (launchOverlapCore δ Rd η i j) :=
    mem_thickening_iff.mpr ⟨y.1, hy.1, hd⟩
  have h2 : x.1 ∈ thickening m (k5Tube δ Rd) :=
    mem_thickening_iff.mpr ⟨y.1, hy.1.1, hd⟩
  exact ⟨fun _ => h1, h2, h1⟩

private theorem oi_slice_differentiableOn {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {Ω : Set (A × B × C)} {f : A × B × C → ℂ} (hf : AnalyticOnNhd ℂ f Ω) (p : A) (ε : B)
    {O : Set C} (hO : ∀ z ∈ O, (p, ε, z) ∈ Ω) :
    DifferentiableOn ℂ (fun z => f (p, ε, z)) O := by
  intro z hz
  have hin : AnalyticAt ℂ (fun z : C => (p, ε, z)) z :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (AnalyticAt.comp (g := f) (f := fun z : C => (p, ε, z)) (hf _ (hO z hz))
    hin).differentiableAt.differentiableWithinAt

private theorem oi_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem oi_apply_analyticAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → (ι → ℂ)} {x : E} (hf : AnalyticAt ℂ f x) (k : ι) :
    AnalyticAt ℂ (fun u => f u k) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt (f x)).comp hf

private theorem oi_sum_analyticAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun u => ∑ i ∈ s, f i u) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) x)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h12 : AnalyticAt ℂ (fun u => f a u + ∑ i ∈ t, f i u) x := h1.add h2
    simpa [Finset.sum_insert ha] using h12

private theorem oi_max_modulus {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hUo : IsOpen U) (hUc : IsPreconnected U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hf0 : f z₀ ≠ 0) (hmax : ∀ w ∈ U, ‖f w‖ ≤ ‖f z₀‖) :
    ∀ w ∈ U, f w = f z₀ := by
  obtain ⟨p, r, hp⟩ := hf z₀ hz₀
  obtain ⟨R₁, hR₁, hballU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hR₂ : ∃ R₂ : ℝ, 0 < R₂ ∧ ENNReal.ofReal R₂ < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hp.r_pos.ne' htop
      refine ⟨r.toReal / 2, half_pos hpos, ?_⟩
      simpa [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
  obtain ⟨R₂, hR₂0, hR₂r⟩ := hR₂
  let R : ℝ := min R₁ R₂
  have hR0 : 0 < R := lt_min hR₁ hR₂0
  have hR_le₁ : R ≤ R₁ := min_le_left _ _
  have hR_le₂ : ENNReal.ofReal R < r :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt hR₂r
  have hlocal : ∀ v : E, ‖v‖ < R → f (z₀ + v) = f z₀ := by
    intro v hv
    let c : ℕ → ℂ := fun k => p k (fun _ => v)
    have hsum : ∀ t : ℂ, ‖t‖ ≤ 1 → HasSum (fun k => c k * t ^ k) (f (z₀ + t • v)) := by
      intro t ht
      have htv : ‖t • v‖ < R := by
        rw [norm_smul]
        calc ‖t‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < R := hv
      have hmem : edist (t • v) (0 : E) < r := by
        rw [edist_dist, dist_zero_right]
        exact ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr htv).trans hR_le₂
      have hs := hp.hasSum hmem
      refine hs.congr_fun fun k => ?_
      have hsm := (p k).map_smul_univ (fun _ : Fin k => t) (fun _ : Fin k => v)
      have h1 : p k (fun _ => t • v) = c k * t ^ k := by
        simpa [c, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm] using hsm
      exact h1.symm
    have hc0 : c 0 = f z₀ := by
      have h0 := hsum 0 (by simp)
      have heq : (fun k : ℕ => c k * (0 : ℂ) ^ k) = fun k => if k = 0 then c 0 else 0 := by
        funext k; cases k <;> simp
      rw [heq, zero_smul, add_zero] at h0
      exact (hasSum_ite_eq 0 (c 0)).unique h0
    have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖c k‖ ≤ B := by
      have htend : Tendsto c atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => c k * (1 : ℂ) ^ k) atTop (𝓝 0) :=
          (hsum 1 (by simp)).summable.tendsto_atTop_zero
        simpa using h1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
      refine ⟨1 + ∑ j ∈ Finset.range N, ‖c j‖, by positivity, fun k => ?_⟩
      by_cases hk : k < N
      · have hle := Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_range.mpr hk)
        linarith
      · have hlt := hN k (not_lt.mp hk)
        rw [dist_zero_right] at hlt
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖c j‖ :=
          Finset.sum_nonneg fun j _ => norm_nonneg _
        linarith
    obtain ⟨B, hB0, hB_le⟩ := hB
    have hzero : ∀ k, 1 ≤ k → c k = 0 := by
      by_contra hnot
      push Not at hnot
      classical
      let n : ℕ := Nat.find hnot
      have hn : 1 ≤ n ∧ c n ≠ 0 := Nat.find_spec hnot
      have hn_lt : ∀ k, 1 ≤ k → k < n → c k = 0 := by
        intro k hk1 hkn
        by_contra hne
        exact Nat.find_min hnot hkn ⟨hk1, hne⟩
      have hc0ne : c 0 ≠ 0 := by rw [hc0]; exact hf0
      have hnc0 : 0 < ‖c 0‖ := norm_pos_iff.mpr hc0ne
      have hncn : 0 < ‖c n‖ := norm_pos_iff.mpr hn.2
      let w : ℂ := (c 0 / (‖c 0‖ : ℂ)) / (c n / (‖c n‖ : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_div, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hnc0.le, Real.norm_of_nonneg hncn.le,
          div_self hnc0.ne', div_self hncn.ne', div_one]
      let u : ℂ := Complex.exp (((Complex.arg w / (n : ℝ) : ℝ) : ℂ) * Complex.I)
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hun : u ^ n = w := by
        dsimp [u]
        rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * ((((Complex.arg w / (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
            (Complex.arg w : ℂ) * Complex.I := by
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hnC]
        rw [harg]
        have hexp := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul] at hexp
        exact hexp
      have hcn_u : c n * u ^ n = ((‖c n‖ / ‖c 0‖ : ℝ) : ℂ) * c 0 := by
        rw [hun]
        dsimp [w]
        have h1 : (‖c 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnc0.ne'
        have h2 : (‖c n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hncn.ne'
        push_cast
        field_simp [hn.2, h1, h2]
      let s : ℝ := min (1 / 2) (‖c n‖ / (4 * (B + 1)))
      have hs0 : 0 < s := lt_min (by norm_num) (div_pos hncn (by linarith))
      have hs12 : s ≤ 1 / 2 := min_le_left _ _
      have hs_bd : s ≤ ‖c n‖ / (4 * (B + 1)) := min_le_right _ _
      let t : ℂ := (s : ℂ) * u
      have ht_norm : ‖t‖ = s := by
        dsimp [t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, hu_norm, mul_one]
      have ht1 : ‖t‖ ≤ 1 := by linarith
      have hst := hsum t ht1
      have hsumm : Summable (fun k => c k * t ^ k) := hst.summable
      have hsplit : ∑ k ∈ Finset.range (n + 1), c k * t ^ k +
          ∑' k, c (k + (n + 1)) * t ^ (k + (n + 1)) = f (z₀ + t • v) := by
        rw [hsumm.sum_add_tsum_nat_add (n + 1), hst.tsum_eq]
      have hhead : ∑ k ∈ Finset.range (n + 1), c k * t ^ k = c 0 + c n * t ^ n := by
        rw [Finset.sum_range_succ]
        have hmid : ∑ x ∈ Finset.range (n - 1), c (x + 1) * t ^ (x + 1) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [hn_lt (x + 1) (by omega) (by have := Finset.mem_range.mp hx; omega), zero_mul]
        have heq_range : ∑ x ∈ Finset.range n, c x * t ^ x =
            c 0 * t ^ 0 + ∑ x ∈ Finset.range (n - 1), c (x + 1) * t ^ (x + 1) := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
          rw [hm, Finset.sum_range_succ']
          simp [add_comm]
        rw [heq_range, hmid, pow_zero, mul_one, add_zero]
      have hhead_norm : ‖c 0 + c n * t ^ n‖ = ‖c 0‖ + s ^ n * ‖c n‖ := by
        have h1 : c 0 + c n * t ^ n = ((1 + s ^ n * ‖c n‖ / ‖c 0‖ : ℝ) : ℂ) * c 0 := by
          dsimp [t]
          rw [mul_pow, ← mul_assoc, mul_comm (c n), mul_assoc, hcn_u]
          push_cast
          ring
        rw [h1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + s ^ n * ‖c n‖ / ‖c 0‖)]
        have hpos0 : ‖c 0‖ ≠ 0 := hnc0.ne'
        field_simp [hpos0]
      have htail_norm : ‖∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))‖ ≤ 2 * B * s ^ (n + 1) := by
        have hgeom : Summable (fun k : ℕ => (B * s ^ (n + 1)) * s ^ k) :=
          (summable_geometric_of_lt_one hs0.le (by linarith)).mul_left _
        have hterm : ∀ k : ℕ, ‖c (k + (n + 1)) * t ^ (k + (n + 1))‖ ≤
            (B * s ^ (n + 1)) * s ^ k := by
          intro k
          rw [norm_mul, norm_pow, ht_norm, pow_add, mul_comm (s ^ k)]
          have h1 := mul_le_mul_of_nonneg_right (hB_le (k + (n + 1))) (by positivity : 0 ≤ s ^ (n + 1) * s ^ k)
          linarith
        have hnsumm : Summable (fun k : ℕ => ‖c (k + (n + 1)) * t ^ (k + (n + 1))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
        calc ‖∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))‖
            ≤ ∑' k, ‖c (k + (n + 1)) * t ^ (k + (n + 1))‖ := norm_tsum_le_tsum_norm hnsumm
          _ ≤ ∑' k, (B * s ^ (n + 1)) * s ^ k := hnsumm.tsum_le_tsum hterm hgeom
          _ = (B * s ^ (n + 1)) * ∑' k, s ^ k := tsum_mul_left
          _ = (B * s ^ (n + 1)) * (1 - s)⁻¹ := by
                rw [tsum_geometric_of_lt_one hs0.le (by linarith)]
          _ ≤ (B * s ^ (n + 1)) * 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [inv_le_iff_one_le_mul₀ (by linarith)]
                linarith
          _ = 2 * B * s ^ (n + 1) := by ring
      have hsmall : 2 * B * s ^ (n + 1) < s ^ n * ‖c n‖ := by
        have hsn : 0 < s ^ n := pow_pos hs0 n
        have h1 : 2 * B * s < ‖c n‖ := by
          have h4 : 4 * (B + 1) * s ≤ ‖c n‖ := by
            rwa [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1)), mul_comm] at hs_bd
          nlinarith
        rw [pow_succ]
        nlinarith
      have hgt : ‖c 0‖ < ‖f (z₀ + t • v)‖ := by
        have htri := norm_sub_norm_le (c 0 + c n * t ^ n) (-(∑' k, c (k + (n + 1)) * t ^ (k + (n + 1))))
        rw [sub_neg_eq_add, norm_neg, hhead_norm, ← hhead, hsplit] at htri
        linarith
      have hmemU : z₀ + t • v ∈ U := by
        refine hballU (mem_ball.mpr ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ht_norm]
        calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < R := hv
          _ ≤ R₁ := hR_le₁
      have hle := hmax (z₀ + t • v) hmemU
      rw [← hc0] at hle
      linarith
    have h1 := hsum 1 (by simp)
    have heq : (fun k : ℕ => c k * (1 : ℂ) ^ k) = fun k => if k = 0 then c 0 else 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [hzero (m + 1) (by omega)]
    rw [heq, one_smul] at h1
    exact ((hasSum_ite_eq 0 (c 0)).unique h1).symm.trans hc0
  have hev : f =ᶠ[𝓝 z₀] (fun _ => f z₀) := by
    filter_upwards [ball_mem_nhds z₀ hR0] with w hw
    have hsub : ‖w - z₀‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
    simpa [add_sub_cancel] using hlocal (w - z₀) hsub
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hUc hz₀ hev

private theorem oi_annulus_joined {η R : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hR1 : 1 < R)
    {w : ℂ} (hw1 : η < ‖w‖) (hw2 : ‖w‖ < R) :
    JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} w (1 : ℂ) := by
  have hw0 : 0 < ‖w‖ := hη0.trans hw1
  let u : ℂ := (‖w‖⁻¹ : ℝ) • w
  have hu_norm : ‖u‖ = 1 := by
    show ‖(‖w‖⁻¹ : ℝ) • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw0.le), inv_mul_cancel₀ hw0.ne']
  have h1 : JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} w u := by
    refine ⟨⟨⟨fun t : unitInterval => ((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact (((continuous_const.sub continuous_subtype_val).add
        (continuous_subtype_val.mul continuous_const)).smul continuous_const)
    · simp
    · simp [u]
    · intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hc0 : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹ := by positivity
      have hn : ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ = (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, add_mul, mul_assoc,
          inv_mul_cancel₀ hw0.ne', mul_one]
      show η < ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ ∧
        ‖((1 - (t : ℝ)) + (t : ℝ) * ‖w‖⁻¹) • w‖ < R
      rw [hn]
      by_cases ht_eq : (t : ℝ) = 0
      · rw [ht_eq]; simp [hw1, hw2]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have hlo1 : (1 - (t : ℝ)) * η ≤ (1 - (t : ℝ)) * ‖w‖ :=
          mul_le_mul_of_nonneg_left hw1.le (by linarith)
        have hlo2 : (t : ℝ) * η < (t : ℝ) * 1 := mul_lt_mul_of_pos_left hη1 htpos
        have hhi1 : (1 - (t : ℝ)) * ‖w‖ ≤ (1 - (t : ℝ)) * R :=
          mul_le_mul_of_nonneg_left hw2.le (by linarith)
        have hhi2 : (t : ℝ) * 1 < (t : ℝ) * R := mul_lt_mul_of_pos_left hR1 htpos
        exact ⟨by linarith, by linarith⟩
  have h2 : JoinedIn {z : ℂ | η < ‖z‖ ∧ ‖z‖ < R} u (1 : ℂ) := by
    refine ⟨⟨⟨fun t : unitInterval =>
        Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I), ?_⟩, ?_, ?_⟩, ?_⟩
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul continuous_const)
    · have hexp := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at hexp
      simpa using hexp
    · simp
    · intro t
      show η < ‖Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I)‖ ∧
        ‖Complex.exp ((((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ) * Complex.I)‖ < R
      rw [Complex.norm_exp_ofReal_mul_I]
      exact ⟨hη1, hR1⟩
  exact h1.trans h2

private def oiZStar : P9Pt := ![0, 0, 1, 0, 1]
private def oiZStarNeg : P9Pt := ![0, 0, -1, 0, -1]

private theorem oi_zStar_mem_core {δ Rd η : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη1 : η < 1)
    (i j : K5Chart) : oiZStar ∈ launchOverlapCore δ Rd η i j := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [oiZStar, hδ, hRd, hη1]

private theorem oi_zStarNeg_mem_core {δ Rd η : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη1 : η < 1)
    (i j : K5Chart) : oiZStarNeg ∈ launchOverlapCore δ Rd η i j := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [oiZStarNeg, hδ, hRd, hη1]

private theorem oi_k5Transition_zStar (i j : K5Chart) :
    k5Transition i j oiZStar = oiZStar := by
  have hK : k5FlipKappa oiZStar = oiZStar := by
    funext q; fin_cases q <;> simp [k5FlipKappa, oiZStar]
  have hP : k5FlipPi oiZStar = oiZStar := by
    funext q; fin_cases q <;> simp [k5FlipPi, oiZStar]
  unfold k5Transition
  split_ifs <;> simp [hK, hP]

private theorem oi_k5Transition_zStarNeg (i j : K5Chart) :
    k5Transition i j oiZStarNeg = oiZStarNeg := by
  have hK : k5FlipKappa oiZStarNeg = oiZStarNeg := by
    funext q; fin_cases q <;> simp [k5FlipKappa, oiZStarNeg]
  have hP : k5FlipPi oiZStarNeg = oiZStarNeg := by
    funext q; fin_cases q <;> simp [k5FlipPi, oiZStarNeg]
  unfold k5Transition
  split_ifs <;> simp [hK, hP]

private theorem oi_thickOverlap_preconnected {δ Rd η m' : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd)
    (hη0 : 0 < η) (hη1 : η < 1) (hm' : 0 < m') (i j : K5Chart) :
    IsPreconnected (thickening m' (launchOverlapCore δ Rd η i j)) := by
  have hcore_join : ∀ y ∈ launchOverlapCore δ Rd η i j,
      JoinedIn (launchOverlapCore δ Rd η i j) y oiZStar := by
    intro y hy
    obtain ⟨⟨hy0, hy1, hy3, hy2, hy4⟩, h2η, h4η⟩ := hy
    have hbδ : IsPathConnected (ball (0 : ℂ) δ) :=
      (convex_ball (0 : ℂ) δ).isPathConnected ⟨0, mem_ball_self hδ⟩
    have hbR : IsPathConnected (ball (0 : ℂ) Rd) :=
      (convex_ball (0 : ℂ) Rd).isPathConnected ⟨0, mem_ball_self (by linarith)⟩
    obtain ⟨γ0, hγ0⟩ := hbδ.joinedIn (y 0) (mem_ball_zero_iff.mpr hy0) 0 (mem_ball_self hδ)
    obtain ⟨γ1, hγ1⟩ := hbδ.joinedIn (y 1) (mem_ball_zero_iff.mpr hy1) 0 (mem_ball_self hδ)
    obtain ⟨γ3, hγ3⟩ := hbδ.joinedIn (y 3) (mem_ball_zero_iff.mpr hy3) 0 (mem_ball_self hδ)
    have h2 : ∃ γ : Path (y 2) (1 : ℂ), ∀ t, ‖γ t‖ < Rd ∧ (i.2 ≠ j.2 → η < ‖γ t‖) := by
      by_cases hij : i.2 ≠ j.2
      · obtain ⟨γ, hγ⟩ := oi_annulus_joined hη0 hη1 hRd (h2η hij) hy2
        exact ⟨γ, fun t => ⟨(hγ t).2, fun _ => (hγ t).1⟩⟩
      · obtain ⟨γ, hγ⟩ := hbR.joinedIn (y 2) (mem_ball_zero_iff.mpr hy2) 1
          (mem_ball_zero_iff.mpr (by simpa using hRd))
        exact ⟨γ, fun t => ⟨mem_ball_zero_iff.mp (hγ t), fun h => absurd h hij⟩⟩
    have h4 : ∃ γ : Path (y 4) (1 : ℂ), ∀ t, ‖γ t‖ < Rd ∧ (i.1 ≠ j.1 → η < ‖γ t‖) := by
      by_cases hij : i.1 ≠ j.1
      · obtain ⟨γ, hγ⟩ := oi_annulus_joined hη0 hη1 hRd (h4η hij) hy4
        exact ⟨γ, fun t => ⟨(hγ t).2, fun _ => (hγ t).1⟩⟩
      · obtain ⟨γ, hγ⟩ := hbR.joinedIn (y 4) (mem_ball_zero_iff.mpr hy4) 1
          (mem_ball_zero_iff.mpr (by simpa using hRd))
        exact ⟨γ, fun t => ⟨mem_ball_zero_iff.mp (hγ t), fun h => absurd h hij⟩⟩
    obtain ⟨γ2, hγ2⟩ := h2
    obtain ⟨γ4, hγ4⟩ := h4
    refine ⟨⟨⟨fun t => ![γ0 t, γ1 t, γ2 t, γ3 t, γ4 t], ?_⟩, ?_, ?_⟩, ?_⟩
    · refine continuous_pi fun q => ?_
      fin_cases q
      · exact γ0.continuous
      · exact γ1.continuous
      · exact γ2.continuous
      · exact γ3.continuous
      · exact γ4.continuous
    · funext q; fin_cases q <;> simp
    · funext q; fin_cases q <;> simp [oiZStar]
    · intro t
      refine ⟨⟨mem_ball_zero_iff.mp (hγ0 t), mem_ball_zero_iff.mp (hγ1 t),
        mem_ball_zero_iff.mp (hγ3 t), (hγ2 t).1, (hγ4 t).1⟩, (hγ2 t).2, (hγ4 t).2⟩
  have hpc : IsPathConnected (thickening m' (launchOverlapCore δ Rd η i j)) := by
    refine ⟨oiZStar, self_subset_thickening hm' _ (oi_zStar_mem_core hδ hRd hη1 i j), ?_⟩
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
    have hball : JoinedIn (ball y m') z y :=
      ((convex_ball y m').isPathConnected ⟨y, mem_ball_self hm'⟩).joinedIn z
        (mem_ball.mpr hzy) y (mem_ball_self hm')
    have h1 : JoinedIn (thickening m' (launchOverlapCore δ Rd η i j)) z y :=
      hball.mono (ball_subset_thickening hy m')
    have h2 : JoinedIn (thickening m' (launchOverlapCore δ Rd η i j)) y oiZStar :=
      (hcore_join y hy).mono (self_subset_thickening hm' _)
    exact (h1.trans h2).symm
  exact hpc.isConnected.isPreconnected

private theorem oi_target_canonChart (estH : T_4_2_hit_estimates)
    {P : GenerationPresentation} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (hchoice : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    {δ Rd r' rg aff δ₁ R₁ η m' : ℝ} (hδ : 0 < δ) (hRd : 1 < Rd) (hη0 : 0 < η) (hη1 : η < 1)
    (hm' : 0 < m') (hδ₁ : 0 < δ₁) (hδ₁R : δ₁ ≤ R)
    (Y : StoredRayTuple ℂ) (i j : K5Chart)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hphys : ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁)
    (hEq : ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y j false (storedPoint Y i j z) =
        hitTransition F γ T R P.physicalChart i j (storedMoser Y i false z))
    (hAn : AnalyticOnNhd ℂ (fun z => storedMoser Y j false (storedPoint Y i j z))
      (thickening m' (launchOverlapCore δ Rd η i j)))
    (hflat : ∀ z ∈ k5Tube δ Rd, ModelSkyIn (an11Domains δ Rd r' rg aff δ₁ R₁ η m') z →
      storedMoser Y i false z = generationFlatToPhysical z)
    (hphysMod : ∀ z, ModelSkyOverlap (an11Domains δ Rd r' rg aff δ₁ R₁ η m') i j z →
      generationFlatToPhysical z ∈ hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j) ∧
      hitTransition F γ T R P.physicalChart i j (generationFlatToPhysical z) =
        generationFlatToPhysical (k5Transition i j z)) :
    ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      storedMoser Y j false (storedPoint Y i j z) ∈ canonChart (40 * δ₁) (P.physicalChart j) := by
  let U : Set P9Pt := thickening m' (launchOverlapCore δ Rd η i j)
  let f : P9Pt → P9Pt := fun z => storedMoser Y j false (storedPoint Y i j z)
  have hUo : IsOpen U := isOpen_thickening
  have hUc : IsPreconnected U := oi_thickOverlap_preconnected hδ hRd hη0 hη1 hm' i j
  have hz1_core : oiZStar ∈ launchOverlapCore δ Rd η i j := oi_zStar_mem_core hδ hRd hη1 i j
  have hz2_core : oiZStarNeg ∈ launchOverlapCore δ Rd η i j :=
    oi_zStarNeg_mem_core hδ hRd hη1 i j
  have hz1_U : oiZStar ∈ U := self_subset_thickening hm' _ hz1_core
  have hz2_U : oiZStarNeg ∈ U := self_subset_thickening hm' _ hz2_core
  have hz1_ov : ModelSkyOverlap (an11Domains δ Rd r' rg aff δ₁ R₁ η m') i j oiZStar := by
    have hms : ModelSkyIn (an11Domains δ Rd r' rg aff δ₁ R₁ η m') oiZStar :=
      ⟨⟨rfl, rfl, rfl⟩, by simp [oiZStar, an11Domains, hRd], by simp [oiZStar, an11Domains, hRd]⟩
    refine ⟨hms, ⟨fun _ => by simp [oiZStar], fun _ => by simp [oiZStar]⟩, ?_⟩
    rw [oi_k5Transition_zStar]; exact hms
  have hz2_ov : ModelSkyOverlap (an11Domains δ Rd r' rg aff δ₁ R₁ η m') i j oiZStarNeg := by
    have hms : ModelSkyIn (an11Domains δ Rd r' rg aff δ₁ R₁ η m') oiZStarNeg :=
      ⟨⟨rfl, rfl, rfl⟩, by simp [oiZStarNeg, an11Domains, hRd],
        by simp [oiZStarNeg, an11Domains, hRd]⟩
    refine ⟨hms, ⟨fun _ => by simp [oiZStarNeg], fun _ => by simp [oiZStarNeg]⟩, ?_⟩
    rw [oi_k5Transition_zStarNeg]; exact hms
  have hf1 : f oiZStar = generationFlatToPhysical oiZStar := by
    show storedMoser Y j false (storedPoint Y i j oiZStar) = generationFlatToPhysical oiZStar
    rw [hEq oiZStar hz1_U, hflat oiZStar hz1_core.1 hz1_ov.1, (hphysMod oiZStar hz1_ov).2,
      oi_k5Transition_zStar]
  have hf2 : f oiZStarNeg = generationFlatToPhysical oiZStarNeg := by
    show storedMoser Y j false (storedPoint Y i j oiZStarNeg) =
      generationFlatToPhysical oiZStarNeg
    rw [hEq oiZStarNeg hz2_U, hflat oiZStarNeg hz2_core.1 hz2_ov.1,
      (hphysMod oiZStarNeg hz2_ov).2, oi_k5Transition_zStarNeg]
  have hne3 : f oiZStar 3 ≠ f oiZStarNeg 3 := by
    rw [hf1, hf2]; simp [generationFlatToPhysical, oiZStar, oiZStarNeg]; norm_num
  have hne4 : f oiZStar 4 ≠ f oiZStarNeg 4 := by
    rw [hf1, hf2]; simp [generationFlatToPhysical, oiZStar, oiZStarNeg]; norm_num
  let G : Set P9Pt := {z ∈ U | storedMoser Y i false z ∈
    hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j)}
  have hdense : U ⊆ closure G := by
    intro z₀ hz₀
    by_contra hnot
    let V : Set P9Pt := U ∩ (closure G)ᶜ
    have hVo : IsOpen V := hUo.inter isClosed_closure.isOpen_compl
    have hz₀V : z₀ ∈ V := ⟨hz₀, hnot⟩
    have hconst : ∀ z ∈ V, f z = Classical.epsilon (fun _ : P9Pt => False) := by
      intro z hz
      have hnotin : storedMoser Y i false z ∉
          hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j) :=
        fun hmem => hz.2 (subset_closure ⟨hz.1, hmem⟩)
      have hwc : storedMoser Y i false z ∈ canonChart R (P.physicalChart i) := by
        have h1 := hcanon (P.physicalChart i) (hphys z hz.1)
        exact ⟨h1.1.trans_le hδ₁R, h1.2.1, h1.2.2⟩
      have hno : ∀ w' : P9Pt, ¬ (w' ∈ canonChart R (P.physicalChart j) ∧ ∃ s τ : ℂ,
          canonHitAt F γ T (hitBase (P.physicalChart i) (storedMoser Y i false z))
            (canonDir F (P.physicalChart i) (storedMoser Y i false z))
            (P.physicalChart j) w' s τ) :=
        fun w' hw' => hnotin ⟨hwc, w', hw'⟩
      have hpred : (fun w' : P9Pt => w' ∈ canonChart R (P.physicalChart j) ∧ ∃ s τ : ℂ,
          canonHitAt F γ T (hitBase (P.physicalChart i) (storedMoser Y i false z))
            (canonDir F (P.physicalChart i) (storedMoser Y i false z))
            (P.physicalChart j) w' s τ) = (fun _ : P9Pt => False) := by
        funext w'; exact propext ⟨hno w', False.elim⟩
      show storedMoser Y j false (storedPoint Y i j z) = _
      rw [hEq z hz.1]
      unfold hitTransition
      rw [hpred]
    have hev : f =ᶠ[𝓝 z₀] (fun _ : P9Pt => Classical.epsilon (fun _ : P9Pt => False)) := by
      filter_upwards [hVo.mem_nhds hz₀V] with z hz
      exact hconst z hz
    have heqAll := hAn.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hUc hz₀ hev
    have h12 : f oiZStar = f oiZStarNeg := (heqAll hz1_U).trans (heqAll hz2_U).symm
    exact hne3 (congrFun h12 3)
  have hG_bd : ∀ z ∈ G, ‖hitBase (P.physicalChart j) (f z)‖ ≤ 38 * δ₁ ∧
      ‖f z 3‖ ≤ 2 ∧ ‖f z 4‖ ≤ 2 := by
    intro z ⟨hzU, hhov⟩
    have hw₀ : storedMoser Y i false z ∈ canonChart δ₁ (P.physicalChart i) :=
      hcanon (P.physicalChart i) (hphys z hzU)
    have hw₀R : storedMoser Y i false z ∈ canonChart R (P.physicalChart i) :=
      ⟨hw₀.1.trans_le hδ₁R, hw₀.2.1, hw₀.2.2⟩
    obtain ⟨hw₁c, s, τ, hhit, -⟩ := hchoice i j (storedMoser Y i false z) hhov
    have hfeq : f z = hitTransition F γ T R P.physicalChart i j (storedMoser Y i false z) :=
      hEq z hzU
    rw [← hfeq] at hw₁c hhit
    have hest := estH g F γ ρ₀ R K T hflow
    have hk3 := hest.1 (P.physicalChart i) (storedMoser Y i false z) hw₀R.1 hw₀R.2.1 hw₀R.2.2
    have h3 := hest.2.2 R T le_rfl le_rfl (P.physicalChart i) (P.physicalChart j) _ _ s τ
      hw₀R hw₁c hhit
    have hpos := hest.2.1 _ _ τ hw₀R.1 hk3.2.2 hhit.1
    have hcomp := norm_le_pi_norm
      (γ (hitBase (P.physicalChart i) (storedMoser Y i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y i false z)) τ -
        hitBase (P.physicalChart i) (storedMoser Y i false z) -
        τ • canonDir F (P.physicalChart i) (storedMoser Y i false z))
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    have hz0 : hitBase (P.physicalChart j) (f z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0 := by
      simp [hitBase]
    have hval : (γ (hitBase (P.physicalChart i) (storedMoser Y i false z))
        (canonDir F (P.physicalChart i) (storedMoser Y i false z)) τ -
        hitBase (P.physicalChart i) (storedMoser Y i false z) -
        τ • canonDir F (P.physicalChart i) (storedMoser Y i false z))
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) =
        -(hitBase (P.physicalChart i) (storedMoser Y i false z)
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) +
          τ * canonDir F (P.physicalChart i) (storedMoser Y i false z)
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) := by
      rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hhit.2.1, hz0]; ring
    rw [hval, norm_neg] at hcomp
    have hsub := norm_sub_le
      (hitBase (P.physicalChart i) (storedMoser Y i false z)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) +
        τ * canonDir F (P.physicalChart i) (storedMoser Y i false z)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
      (hitBase (P.physicalChart i) (storedMoser Y i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
    rw [add_sub_cancel_left, norm_mul] at hsub
    have hxq := norm_le_pi_norm (hitBase (P.physicalChart i) (storedMoser Y i false z))
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    have hkq : ‖τ‖ * (1 / 8) ≤ ‖τ‖ * ‖canonDir F (P.physicalChart i) (storedMoser Y i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ :=
      mul_le_mul_of_nonneg_left h3.2.2.2.le (norm_nonneg _)
    have hτ : ‖τ‖ ≤ 200 / 23 * δ₁ := by linarith [hw₀.1]
    have htri : ‖hitBase (P.physicalChart j) (f z)‖ ≤
        ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ +
          ‖τ‖ * (‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + 1 / 100) := by
      rw [← hhit.2.1]
      set x₀ := hitBase (P.physicalChart i) (storedMoser Y i false z)
      set k₀ := canonDir F (P.physicalChart i) (storedMoser Y i false z)
      have e : γ x₀ k₀ τ = (γ x₀ k₀ τ - x₀ - τ • k₀) + x₀ + τ • k₀ := by abel
      have hA := norm_add_le ((γ x₀ k₀ τ - x₀ - τ • k₀) + x₀) (τ • k₀)
      have hB := norm_add_le (γ x₀ k₀ τ - x₀ - τ • k₀) x₀
      rw [norm_smul] at hA
      rw [e]
      linarith
    have hmul : ‖τ‖ * (‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ + 1 / 100) ≤
        (200 / 23 * δ₁) * (104 / 25 + 1 / 100) :=
      mul_le_mul hτ (by linarith [hk3.1]) (by positivity) (by positivity)
    exact ⟨by linarith [hw₀.1], hw₁c.2.1.le, hw₁c.2.2.le⟩
  have hcont_base : ContinuousOn (fun z => ‖hitBase (P.physicalChart j) (f z)‖) U := by
    have hb : Continuous (hitBase (P.physicalChart j)) := by
      refine continuous_pi fun q => ?_
      unfold hitBase
      split_ifs <;> [exact continuous_const; exact continuous_apply 0;
        exact continuous_apply 1; exact continuous_apply 2]
    exact (hb.comp_continuousOn hAn.continuousOn).norm
  have hU_le : ∀ z ∈ U, ‖hitBase (P.physicalChart j) (f z)‖ ≤ 38 * δ₁ ∧
      ‖f z 3‖ ≤ 2 ∧ ‖f z 4‖ ≤ 2 := by
    have hcl : ∀ (g : P9Pt → ℝ) (C : ℝ), ContinuousOn g U → (∀ w ∈ G, g w ≤ C) →
        ∀ z ∈ U, g z ≤ C := by
      intro g C hg hGC z hz
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hnhds : {w | g z - ε < g w} ∈ 𝓝 z :=
        (hg.continuousAt (hUo.mem_nhds hz)).preimage_mem_nhds (Ioi_mem_nhds (by linarith))
      obtain ⟨w, hwg, hwG⟩ := mem_closure_iff_nhds.mp (hdense hz) _ hnhds
      have hwg' : g z - ε < g w := hwg
      have hwC : g w ≤ C := hGC w hwG
      linarith
    intro z hz
    exact ⟨hcl _ _ hcont_base (fun w hw => (hG_bd w hw).1) z hz,
      hcl _ _ (((continuous_apply (3 : Fin 5)).comp_continuousOn hAn.continuousOn).norm)
        (fun w hw => (hG_bd w hw).2.1) z hz,
      hcl _ _ (((continuous_apply (4 : Fin 5)).comp_continuousOn hAn.continuousOn).norm)
        (fun w hw => (hG_bd w hw).2.2) z hz⟩
  intro z hz
  obtain ⟨hbz, h3le, h4le⟩ := hU_le z hz
  refine ⟨by linarith, lt_of_le_of_ne h3le fun heq3 => ?_, lt_of_le_of_ne h4le fun heq4 => ?_⟩
  · change ‖f z 3‖ = 2 at heq3
    have ha3 : AnalyticOnNhd ℂ (fun w => f w 3) U :=
      fun w hw => oi_apply_analyticAt (hAn w hw) (3 : Fin 5)
    have hnz3 : f z 3 ≠ 0 := by intro h0; rw [h0, norm_zero] at heq3; norm_num at heq3
    have hcon3 := oi_max_modulus hUo hUc ha3 hz hnz3 (fun w hw => by rw [heq3]; exact (hU_le w hw).2.1)
    exact hne3 ((hcon3 oiZStar hz1_U).trans (hcon3 oiZStarNeg hz2_U).symm)
  · change ‖f z 4‖ = 2 at heq4
    have ha4 : AnalyticOnNhd ℂ (fun w => f w 4) U :=
      fun w hw => oi_apply_analyticAt (hAn w hw) (4 : Fin 5)
    have hnz4 : f z 4 ≠ 0 := by intro h0; rw [h0, norm_zero] at heq4; norm_num at heq4
    have hcon4 := oi_max_modulus hUo hUc ha4 hz hnz4 (fun w hw => by rw [heq4]; exact (hU_le w hw).2.2)
    exact hne4 ((hcon4 oiZStar hz1_U).trans (hcon4 oiZStarNeg hz2_U).symm)

private theorem oi_dir_lower {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (i j : K5Chart) {w : P9Pt} (hx : ‖hitBase (P.physicalChart i) w‖ < R)
    (h3u : ‖w 3‖ < 65 / 64) (h4u : ‖w 4‖ < 65 / 64)
    (h3l : i.2 ≠ j.2 → 1 / 2 < ‖w 3‖) (h4l : i.1 ≠ j.1 → 1 / 2 < ‖w 4‖) :
    1 / 50 < ‖canonDir F (P.physicalChart i) w
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ := by
  let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  let d : Point := nullDir (P.physicalChart i) (hitDir w)
  have he := hP.2.2.2.1
  have hf1 : 1 / 2 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1)‖ := by
    by_cases hij : i.2 = j.2
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).1 ≠ p1Hat (P.physicalChart i).1 := by
        rw [he i, he j]; cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all [p1Hat]
      have h := h3l hij
      simp [p1Spinor, hne]
      linarith
  have hf2 : 1 / 2 < ‖p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖ := by
    by_cases hij : i.1 = j.1
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).2 ≠ p1Hat (P.physicalChart i).2 := by
        rw [he i, he j]; cases h1 : i.1 <;> cases h2 : j.1 <;> simp_all [p1Hat]
      have h := h4l hij
      simp [p1Spinor, hne]
      linarith
  have hdν : 1 / 4 < ‖d ν‖ := by
    show 1 / 4 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1) *
      p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖
    rw [norm_mul]
    nlinarith
  have hd_le : ∀ b : Index, ‖d b‖ ≤ 2 := by
    intro b
    have hs1 : ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h3u.le
    have hs2 : ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 65 / 64 := by
      unfold p1Spinor
      split_ifs
      · rw [norm_one]; norm_num
      · exact h4u.le
    show ‖p1Spinor (P.physicalChart i).1 (w 3) b.1 *
      p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 2
    rw [norm_mul]
    calc ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ *
          ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖
        ≤ (65 / 64) * (65 / 64) := mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by norm_num
  have hF := hflow.2.2.2.2.2.2.2.2.2.2.1 (hitBase (P.physicalChart i) w) hx
  have hdiff : ‖canonDir F (P.physicalChart i) w ν - d ν‖ ≤ 2 / 25 := by
    have hmul : canonDir F (P.physicalChart i) w ν - d ν =
        ∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
          (1 : Matrix Index Index ℂ) ν b) * d b := by
      have h1 : d ν = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * d b :=
        (congrFun (Matrix.one_mulVec d) ν).symm
      show ∑ b : Index, F (hitBase (P.physicalChart i) w) ν b * d b - d ν = _
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hmul]
    calc ‖∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖
        ≤ ∑ b : Index, ‖(F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hF ν b).1 (hd_le b) (norm_nonneg _) (by norm_num)
      _ = (Fintype.card Index : ℝ) * ((1 / 100 : ℝ) * 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 / 25 := by
          have hcard : Fintype.card Index = 4 := by decide
          rw [hcard]; norm_num
  have hsub := norm_sub_norm_le (d ν) (canonDir F (P.physicalChart i) w ν)
  rw [norm_sub_rev] at hsub
  linarith

private theorem oi_hitBase_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Bool × Bool) {f : E → P9Pt} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => hitBase c (f u)) x := by
  refine AnalyticAt.pi fun p => ?_
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact oi_apply_analyticAt hf (0 : Fin 5)
  · exact oi_apply_analyticAt hf (1 : Fin 5)
  · exact oi_apply_analyticAt hf (2 : Fin 5)

private theorem oi_nullDir_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Bool × Bool) {f : E → P9Pt} {x : E} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun u => nullDir c (hitDir (f u))) x := by
  have h3 : AnalyticAt ℂ (fun u => f u 3) x := oi_apply_analyticAt hf (3 : Fin 5)
  have h4 : AnalyticAt ℂ (fun u => f u 4) x := oi_apply_analyticAt hf (4 : Fin 5)
  refine AnalyticAt.pi fun p => ?_
  show AnalyticAt ℂ (fun u => p1Spinor c.1 (f u 3) p.1 * p1Spinor c.2 (f u 4) p.2) x
  refine AnalyticAt.mul ?_ ?_
  · unfold p1Spinor; split_ifs; exact analyticAt_const; exact h3
  · unfold p1Spinor; split_ifs; exact analyticAt_const; exact h4

private theorem oi_physRay_analyticAt {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} {Tb Tin : ℝ}
    (hTbTin : Tb < Tin) (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = Tb)
    (hgeo : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius))
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ) (i : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt} (hq1 : q.1 ∈ a.base) (hq2 : q.2.1 ∈ ball (0 : ℂ) Tb)
    (hM : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) q)
    (hc : storedMoser (Yd q.1 q.2.1) i false q.2.2 ∈ canonChart W.chartRadius (P.physicalChart i)) :
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      canonDir (W.frame u.1 u.2.1) (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) q ∧
    ∀ t : ℂ, ‖t‖ < W.timeRadius →
      AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
          (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2) (q, t) := by
  have hεTb : q.2.1 ∈ closedBall (0 : ℂ) W.Tb := by
    rw [hTb]; exact ball_subset_closedBall hq2
  have hflow := (hW.2.2.2.2.2 q.1 hq1 q.2.1 hεTb).2.2.2.1
  have hbaseA := oi_hitBase_analyticAt (P.physicalChart i) hM
  have hdirA := oi_nullDir_analyticAt (P.physicalChart i) hM
  have h21 : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt => u.2.1) q :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have hTin : q.2.1 ∈ ball (0 : ℂ) W.Tin :=
    ball_subset_ball (by linarith [hW.2.1, hTb]) hq2
  have hxrad : hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2) ∈
      ball (0 : Point) W.radius :=
    mem_ball_zero_iff.mpr (hc.1.trans hflow.2.2.1)
  have hFA : ∀ r s : Index, AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      W.frame u.1 u.2.1 (hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) r s) q := by
    intro r s
    exact (hW.2.2.2.2.1 r s (q.1, q.2.1,
        hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
        ⟨hq1, hTin, hxrad⟩).comp
      (f := fun u : GenerationParam k × ℂ × P9Pt =>
        (u.1, u.2.1, hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)))
      (analyticAt_fst.prod (h21.prod hbaseA))
  have hkA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      canonDir (W.frame u.1 u.2.1) (P.physicalChart i)
        (storedMoser (Yd u.1 u.2.1) i false u.2.2)) q := by
    refine AnalyticAt.pi fun r => ?_
    show AnalyticAt ℂ (fun u => ∑ s : Index,
      W.frame u.1 u.2.1 (hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)) r s *
        nullDir (P.physicalChart i) (hitDir (storedMoser (Yd u.1 u.2.1) i false u.2.2)) s) q
    refine oi_sum_analyticAt Finset.univ _ fun s _ => (hFA r s).mul ?_
    exact oi_apply_analyticAt hdirA s
  refine ⟨hkA, fun t ht => ?_⟩
  have hkK : ‖canonDir (W.frame q.1 q.2.1) (P.physicalChart i)
      (storedMoser (Yd q.1 q.2.1) i false q.2.2)‖ < W.velocityBound :=
    hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) _ _ hc.1 hc.2.1 hc.2.2
  have hmem : ((q.1, q.2.1),
      (hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2),
       canonDir (W.frame q.1 q.2.1) (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2),
       t)) ∈
      (a.base ×ˢ ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius :=
    ⟨⟨hq1, ball_subset_ball hTbTin.le hq2⟩, hc.1, hkK, ht⟩
  have hq21 : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1.2.1) (q, t) :=
    (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).comp (f := Prod.fst) analyticAt_fst
  have hq1' : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1.1) (q, t) :=
    analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
  have hbase' : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      hitBase (P.physicalChart i) (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2)) (q, t) :=
    AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2))
      (f := fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1) hbaseA analyticAt_fst
  have hk' : AnalyticAt ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      canonDir (W.frame v.1.1 v.1.2.1) (P.physicalChart i)
        (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2)) (q, t) :=
    AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        canonDir (W.frame u.1 u.2.1) (P.physicalChart i)
          (storedMoser (Yd u.1 u.2.1) i false u.2.2))
      (f := fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => v.1) hkA analyticAt_fst
  exact (hgeo _ hmem).comp
    (f := fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      ((v.1.1, v.1.2.1),
       (hitBase (P.physicalChart i) (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2),
        canonDir (W.frame v.1.1 v.1.2.1) (P.physicalChart i)
          (storedMoser (Yd v.1.1 v.1.2.1) i false v.1.2.2), v.2)))
    ((hq1'.prod hq21).prod (hbase'.prod (hk'.prod analyticAt_snd)))


private def oi_scaleMap {k : ℕ} {X : Type} (s : ℂ) :
    GenerationParam k × ℂ × X → GenerationParam k × ℂ × X :=
  fun q => (q.1, s * q.2.1, q.2.2)

private theorem oi_scaleMap_analyticAt {k : ℕ} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (s : ℂ) (q : GenerationParam k × ℂ × X) :
    AnalyticAt ℂ (oi_scaleMap s) q :=
  analyticAt_fst.prod
    ((analyticAt_const.mul (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd)).prod
      (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd))

private theorem oi_scaleMap_continuous {k : ℕ} {X : Type} [TopologicalSpace X] (s : ℂ) :
    Continuous (oi_scaleMap (k := k) (X := X) s) :=
  continuous_fst.prodMk
    ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

private theorem oi_scale_mem_Tc {Tc : ℝ} (hTc : 0 < Tc) {ε' : ℂ}
    (hε' : ε' ∈ closedBall (0 : ℂ) (3 / 2)) :
    (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ) * ε') ∈ closedBall (0 : ℂ) Tc := by
  rw [mem_closedBall_zero_iff] at hε' ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (Tc / (3 / 2 : ℝ)) * ‖ε'‖ ≤ (Tc / (3 / 2 : ℝ)) * (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hε' (by positivity)
  have h2 : (Tc / (3 / 2 : ℝ)) * (3 / 2 : ℝ) = Tc := by ring
  linarith

private theorem oi_unscale_mem_32 {Tc : ℝ} (hTc : 0 < Tc) {ε : ℂ}
    (hε : ε ∈ closedBall (0 : ℂ) Tc) :
    ((((Tc / (3 / 2 : ℝ) : ℝ) : ℂ))⁻¹ * ε) ∈ closedBall (0 : ℂ) (3 / 2) := by
  rw [mem_closedBall_zero_iff] at hε ⊢
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < Tc / (3 / 2 : ℝ) := by positivity
  have h1 : (Tc / (3 / 2 : ℝ))⁻¹ * ‖ε‖ ≤ (Tc / (3 / 2 : ℝ))⁻¹ * Tc :=
    mul_le_mul_of_nonneg_left hε (inv_nonneg.mpr hpos.le)
  have h2 : (Tc / (3 / 2 : ℝ))⁻¹ * Tc = (3 / 2 : ℝ) := by
    field_simp
  linarith

private theorem oi_scale_ne_zero {Tc : ℝ} (hTc : 0 < Tc) :
    (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (show Tc / (3 / 2 : ℝ) ≠ 0 by positivity)

private theorem oi_storedAnalytic_scale {k : ℕ} {N : Set (GenerationParam k)} {Tc : ℝ}
    (hTc : 0 < Tc) {D : GenerationDomains} {Yd : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {comp : StoredRayComponent}
    (h : StoredRayAnalyticOn N Tc D Yd comp) :
    StoredRayAnalyticOn N (3 / 2) D
      (fun p ε' => Yd p ((((Tc / (3 / 2 : ℝ) : ℝ) : ℂ)) * ε')) comp := by
  let s : ℂ := (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ))
  cases comp with
  | moser i inv q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | moserMultiplier i inv =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | contact i j q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | multiplier i j inv =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | graph i =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | graphBeforeEvaluation i =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | graphDirectionInverse i q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | evaluation inv q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | density inv =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | cauchy i q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | hit i j q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | hitTime i j =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | optical i j inv a b =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)
  | affine i j q =>
      intro v hv
      exact (h (oi_scaleMap s v) ⟨hv.1, oi_scale_mem_Tc hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s v)

private theorem oi_storedAnalytic_unscale {k : ℕ} {N : Set (GenerationParam k)} {Tc : ℝ}
    (hTc : 0 < Tc) {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {comp : StoredRayComponent}
    (h : StoredRayAnalyticOn N (3 / 2) D
      (fun p ε' => Y p ((((Tc / (3 / 2 : ℝ) : ℝ) : ℂ)) * ε')) comp) :
    StoredRayAnalyticOn N Tc D Y comp := by
  let s : ℂ := (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ))
  have hs : s ≠ 0 := oi_scale_ne_zero hTc
  have hmul : ∀ ε : ℂ, (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ)) * (s⁻¹ * ε) = ε := fun ε => by
    change s * (s⁻¹ * ε) = ε; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  cases comp with
  | moser i inv q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | moserMultiplier i inv =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | contact i j q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | multiplier i j inv =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | graph i =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | graphBeforeEvaluation i =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | graphDirectionInverse i q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | evaluation inv q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | density inv =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | cauchy i q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | hit i j q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | hitTime i j =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | optical i j inv a b =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]
  | affine i j q =>
      intro v hv
      refine ((h (oi_scaleMap s⁻¹ v) ⟨hv.1, oi_unscale_mem_32 hTc hv.2.1, hv.2.2⟩).comp
        (oi_scaleMap_analyticAt s⁻¹ v)).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply, oi_scaleMap, hmul]

private theorem oi_bundle_base_gen (hBundleBase : T_6_2_an48_optics_bundle_base)
    {k : ℕ} {N : Set (GenerationParam k)} {Tc : ℝ} (hTc : 0 < Tc) {D : GenerationDomains}
    (e : K5Chart ≃ Bool × Bool) (Fr : GenerationParam k → ℂ → Point → Matrix Index Index ℂ)
    (γ : GenerationParam k → ℂ → Point → Point → ℂ → Point) {ρ ρX : ℝ}
    (hρ : 0 < ρ) (hρX : 3 * ρ ≤ ρX)
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ)
    (hmo : ∀ i inv s, StoredRayAnalyticOn N Tc D Yd (.moser i inv s))
    (hmm : ∀ i inv, StoredRayAnalyticOn N Tc D Yd (.moserMultiplier i inv))
    (hcon : ∀ i j s, StoredRayAnalyticOn N Tc D Yd (.contact i j s))
    (hmul : ∀ i j inv, StoredRayAnalyticOn N Tc D Yd (.multiplier i j inv))
    (hgr : ∀ i, StoredRayAnalyticOn N Tc D Yd (.graph i))
    (hgb : ∀ i, StoredRayAnalyticOn N Tc D Yd (.graphBeforeEvaluation i))
    (hgd : ∀ i s, StoredRayAnalyticOn N Tc D Yd (.graphDirectionInverse i s))
    (hevA : ∀ inv s, StoredRayAnalyticOn N Tc D Yd (.evaluation inv s))
    (hde : ∀ inv, StoredRayAnalyticOn N Tc D Yd (.density inv))
    (hhitP : ∀ i j s, D.parent (.hit i j s) ⊆ D.parent (.contact i j s))
    (Ωc : K5Chart → Set (GenerationParam k × ℂ × P9Pt))
    (Ω : K5Chart → K5Chart → Set (GenerationParam k × ℂ × P9Pt))
    (hΩco : ∀ i, IsOpen (Ωc i)) (hΩo : ∀ i j, IsOpen (Ω i j)) (hΩsub : ∀ i j, Ω i j ⊆ Ωc i)
    (hsubC : ∀ i b, N ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.cauchy i b)) ⊆ Ωc i)
    (hsubH : ∀ i j, N ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.hitTime i j)) ⊆ Ω i j)
    (hsubO : ∀ i j inv a b,
      N ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.optical i j inv a b)) ⊆ Ω i j)
    (hΦ : ∀ i, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)))
        (Ωc i ×ˢ ball (0 : ℂ) ρX))
    (hh : ∀ i, DifferentiableOn ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20Rate (Yd v.1.1 v.1.2.1)
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
        (Ωc i ×ˢ ball (0 : ℂ) ρX))
    (hhb : ∀ i, ∀ q ∈ Ωc i, ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate (Yd q.1 q.2.1)
          (an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2) t - 1‖ ≤ 1 / 2)
    (hu : ∀ i, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        an20ChartUnit (Yd q.1 q.2.1) i q.2.2) (Ωc i))
    (hune : ∀ i, ∀ q ∈ Ωc i, an20ChartUnit (Yd q.1 q.2.1) i q.2.2 ≠ 0)
    (hγ : ∀ i j, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2
          (p1Hat (e j).1, p1Hat (e j).2)) (Ω i j ×ˢ ball (0 : ℂ) ρ))
    (hk : ∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)) (Ω i j))
    (hkb : ∀ i j, ∀ q ∈ Ω i j, 1 / 50 <
        ‖canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖)
    (hder : ∀ i j, ∀ q ∈ Ω i j, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2 s
          (p1Hat (e j).1, p1Hat (e j).2)) t -
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖ ≤ 1 / 100)
    (hx0 : ∀ i j, ∀ q ∈ Ω i j, ‖an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i
        q.2.2 0 (p1Hat (e j).1, p1Hat (e j).2)‖ < ρ / 100)
    (hcu : ∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)) (Ω i j))
    (hproj : ∀ i j q, ∀ x : P9Pt × ℂ, x ∈ D.parent (.affine i j q) →
      (∀ r, x.1 ∈ D.parent (.contact i j r)) ∧ x.1 ∈ D.parent (.cauchy i 0) ∧
        x.1 ∈ D.parent (.optical i j false 0 1))
    (hmA : ∀ i j q, ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Yd p ε) i j x.1) ∈ Ωc j) :
    ∀ comp, StoredRayAnalyticOn N Tc D
      (fun p ε => an17Optics (Yd p ε) (fun i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
        (fun i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
        (fun i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) (cu p ε)) comp := by
  let s : ℂ := (((Tc / (3 / 2 : ℝ) : ℝ) : ℂ))
  let sc : GenerationParam k × ℂ × P9Pt → GenerationParam k × ℂ × P9Pt := oi_scaleMap s
  let scProd : (GenerationParam k × ℂ × P9Pt) × ℂ → (GenerationParam k × ℂ × P9Pt) × ℂ :=
    fun v => (sc v.1, v.2)
  have hscProd : ∀ v, AnalyticAt ℂ scProd v := fun v =>
    ((oi_scaleMap_analyticAt s v.1).comp analyticAt_fst).prod analyticAt_snd
  have hO' := hBundleBase e (fun p ε' => Fr p (s * ε')) (fun p ε' => γ p (s * ε'))
    hρ hρX (fun p ε' => Yd p (s * ε')) (fun p ε' => cu p (s * ε'))
    (fun i inv r => oi_storedAnalytic_scale hTc (hmo i inv r))
    (fun i inv => oi_storedAnalytic_scale hTc (hmm i inv))
    (fun i j r => oi_storedAnalytic_scale hTc (hcon i j r))
    (fun i j inv => oi_storedAnalytic_scale hTc (hmul i j inv))
    (fun i => oi_storedAnalytic_scale hTc (hgr i))
    (fun i => oi_storedAnalytic_scale hTc (hgb i))
    (fun i r => oi_storedAnalytic_scale hTc (hgd i r))
    (fun inv r => oi_storedAnalytic_scale hTc (hevA inv r))
    (fun inv => oi_storedAnalytic_scale hTc (hde inv))
    hhitP
    (fun i => sc ⁻¹' Ωc i) (fun i j => sc ⁻¹' Ω i j)
    (fun i => (hΩco i).preimage (oi_scaleMap_continuous s))
    (fun i j => (hΩo i j).preimage (oi_scaleMap_continuous s))
    (fun i j _ h => hΩsub i j h)
    (fun i b _ h => hsubC i b ⟨h.1, oi_scale_mem_Tc hTc h.2.1, h.2.2⟩)
    (fun i j _ h => hsubH i j ⟨h.1, oi_scale_mem_Tc hTc h.2.1, h.2.2⟩)
    (fun i j inv a b _ h => hsubO i j inv a b ⟨h.1, oi_scale_mem_Tc hTc h.2.1, h.2.2⟩)
    (fun i v hv => (hΦ i (scProd v) ⟨hv.1, hv.2⟩).comp (hscProd v))
    (fun i v hv =>
      ((hh i (scProd v) ⟨hv.1, hv.2⟩).differentiableAt
        (((hΩco i).prod isOpen_ball).mem_nhds ⟨hv.1, hv.2⟩)).comp v
        (hscProd v).differentiableAt |>.differentiableWithinAt)
    (fun i q hq t ht => hhb i (sc q) hq t ht)
    (fun i q hq => (hu i (sc q) hq).comp (oi_scaleMap_analyticAt s q))
    (fun i q hq => hune i (sc q) hq)
    (fun i j v hv => (hγ i j (scProd v) ⟨hv.1, hv.2⟩).comp (hscProd v))
    (fun i j q hq => (hk i j (sc q) hq).comp (oi_scaleMap_analyticAt s q))
    (fun i j q hq => hkb i j (sc q) hq)
    (fun i j q hq t ht => hder i j (sc q) hq t ht)
    (fun i j q hq => hx0 i j (sc q) hq)
    (fun i j q hq => (hcu i j (sc q) hq).comp (oi_scaleMap_analyticAt s q))
    hproj
    (fun i j q p hp ε' hε' x hx => hmA i j q p hp (s * ε') (oi_scale_mem_Tc hTc hε') x hx)
  exact fun comp => oi_storedAnalytic_unscale hTc (hO' comp)

private def oi_GoodC {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (Tb ρX : ℝ) (E4 : (GenerationParam k × ℂ) × MPt → MPt)
    (S : Set ((GenerationParam k × ℂ) × MPt)) (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (i : K5Chart) : Set (GenerationParam k × ℂ × P9Pt) :=
  {q | q.1 ∈ a.base ∧ q.2.1 ∈ ball (0 : ℂ) Tb ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) q ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2) q ∧
    Yd q.1 q.2.1 (.moserMultiplier i false) q.2.2 ≠ 0 ∧
    storedMoser (Yd q.1 q.2.1) i false q.2.2 ∈ canonChart W.chartRadius (P.physicalChart i) ∧
    ∀ t ∈ closedBall (0 : ℂ) ρX,
      AnalyticAt ℂ E4 ((q.1, q.2.1),
        an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2 t) ∧
      ((q.1, q.2.1), E4 ((q.1, q.2.1),
        an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2 t)) ∈ S}

private theorem oi_goodC_mem_interior {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} {Tb Tin ρX : ℝ}
    (ha : IsGenerationInput a) (hTbTin : Tb < Tin) (hW : IsCartanGenerationWitness P a W)
    (hTb : W.Tb = Tb) (hρXT : ρX < W.timeRadius)
    (hgeo : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius))
    {E4 : (GenerationParam k × ℂ) × MPt → MPt} {S : Set ((GenerationParam k × ℂ) × MPt)}
    (hS : IsOpen S) (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ) (i : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt} (hq : q ∈ oi_GoodC P a W Tb ρX E4 S Yd i) :
    q ∈ interior (oi_GoodC P a W Tb ρX E4 S Yd i) := by
  rw [mem_interior_iff_mem_nhds]
  let U₀ : Set (GenerationParam k × ℂ × P9Pt) :=
    {u | u.1 ∈ a.base ∧ u.2.1 ∈ ball (0 : ℂ) Tb ∧
      AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Yd v.1 v.2.1) i false v.2.2) u ∧
      AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        Yd v.1 v.2.1 (.moserMultiplier i false) v.2.2) u ∧
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2 ≠ 0 ∧
      storedMoser (Yd u.1 u.2.1) i false u.2.2 ∈ canonChart W.chartRadius (P.physicalChart i)}
  have hU₀o : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu1, hu2, huM, huμ, huμne, huc⟩
    have h1 : {v : GenerationParam k × ℂ × P9Pt | v.1 ∈ a.base} ∈ 𝓝 u :=
      (ha.1.preimage continuous_fst).mem_nhds hu1
    have h2 : {v : GenerationParam k × ℂ × P9Pt | v.2.1 ∈ ball (0 : ℂ) Tb} ∈ 𝓝 u :=
      (isOpen_ball.preimage (continuous_fst.comp continuous_snd)).mem_nhds hu2
    have h3 : {v : GenerationParam k × ℂ × P9Pt |
        AnalyticAt ℂ (fun w : GenerationParam k × ℂ × P9Pt =>
          storedMoser (Yd w.1 w.2.1) i false w.2.2) v} ∈ 𝓝 u :=
      (isOpen_analyticAt ℂ _).mem_nhds huM
    have h4 : {v : GenerationParam k × ℂ × P9Pt |
        AnalyticAt ℂ (fun w : GenerationParam k × ℂ × P9Pt =>
          Yd w.1 w.2.1 (.moserMultiplier i false) w.2.2) v} ∈ 𝓝 u :=
      (isOpen_analyticAt ℂ _).mem_nhds huμ
    have h5 : {v : GenerationParam k × ℂ × P9Pt |
        Yd v.1 v.2.1 (.moserMultiplier i false) v.2.2 ≠ 0} ∈ 𝓝 u :=
      huμ.continuousAt.eventually_ne huμne
    have hcc_open : IsOpen (canonChart W.chartRadius (P.physicalChart i)) := by
      have hb : Continuous (hitBase (P.physicalChart i)) := by
        refine continuous_pi fun p => ?_
        unfold hitBase
        split_ifs <;> [exact continuous_const; exact continuous_apply 0;
          exact continuous_apply 1; exact continuous_apply 2]
      exact (isOpen_lt hb.norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))
    have h6 : {v : GenerationParam k × ℂ × P9Pt |
        storedMoser (Yd v.1 v.2.1) i false v.2.2 ∈
          canonChart W.chartRadius (P.physicalChart i)} ∈ 𝓝 u :=
      huM.continuousAt.preimage_mem_nhds (hcc_open.mem_nhds huc)
    filter_upwards [h1, h2, h3, h4, h5, h6] with v hv1 hv2 hv3 hv4 hv5 hv6
    exact ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩
  let Wopen : Set ((GenerationParam k × ℂ × P9Pt) × ℂ) :=
    {v | v.1 ∈ U₀ ∧ v.2 ∈ ball (0 : ℂ) W.timeRadius ∧
      AnalyticAt ℂ E4 ((v.1.1, v.1.2.1),
        an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
          (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2) ∧
      ((v.1.1, v.1.2.1), E4 ((v.1.1, v.1.2.1),
        an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
          (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)) ∈ S}
  have hWopen : IsOpen Wopen := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hvU, hvt, hvE, hvS⟩
    have hrayA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hvU.1 hvU.2.1 hvU.2.2.1
      hvU.2.2.2.2.2).2 v.2 (mem_ball_zero_iff.mp hvt)
    have hargC : ContinuousAt (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      (((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousAt).prodMk
        hrayA.continuousAt
    have h1 : {w : (GenerationParam k × ℂ × P9Pt) × ℂ | w.1 ∈ U₀} ∈ 𝓝 v :=
      (hU₀o.preimage continuous_fst).mem_nhds hvU
    have h2 : {w : (GenerationParam k × ℂ × P9Pt) × ℂ | w.2 ∈ ball (0 : ℂ) W.timeRadius} ∈ 𝓝 v :=
      (isOpen_ball.preimage continuous_snd).mem_nhds hvt
    have h3 : {w : (GenerationParam k × ℂ × P9Pt) × ℂ |
        AnalyticAt ℂ E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)} ∈ 𝓝 v :=
      hargC.preimage_mem_nhds ((isOpen_analyticAt ℂ E4).mem_nhds hvE)
    have hE4C : ContinuousAt (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      ContinuousAt.comp (g := E4) hvE.continuousAt hargC
    have hcompC : ContinuousAt (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2))) v :=
      (((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousAt).prodMk hE4C
    have h4 : {w : (GenerationParam k × ℂ × P9Pt) × ℂ |
        ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) ∈ S} ∈ 𝓝 v :=
      hcompC.preimage_mem_nhds (hS.mem_nhds hvS)
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  have htube_sub : ({q} : Set _) ×ˢ closedBall (0 : ℂ) ρX ⊆ Wopen := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have huq : u = q := hu
    subst huq
    have htT : t ∈ ball (0 : ℂ) W.timeRadius :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans_lt hρXT)
    exact ⟨⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩,
      htT, (hq.2.2.2.2.2.2 t ht).1, (hq.2.2.2.2.2.2 t ht).2⟩
  obtain ⟨U₁, V₁, hU₁o, -, hqU₁, hρV₁, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) ρX) hWopen htube_sub
  have hqU₁' : q ∈ U₁ := hqU₁ (mem_singleton q)
  have hqU₀ : q ∈ U₀ := ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩
  filter_upwards [(hU₁o.inter hU₀o).mem_nhds ⟨hqU₁', hqU₀⟩] with u ⟨hu1, hu0⟩
  refine ⟨hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2.1, hu0.2.2.2.2.1, hu0.2.2.2.2.2, fun t ht => ?_⟩
  have hmemW := hUV (show (u, t) ∈ U₁ ×ˢ V₁ from ⟨hu1, hρV₁ ht⟩)
  exact ⟨hmemW.2.2.1, hmemW.2.2.2⟩

private theorem oi_mem_Omegac_of_40 (estH : T_4_2_hit_estimates)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {Tc Tb Tin δ₁ ρE : ℝ} {N : Set (GenerationParam k)}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt} {S : Set ((GenerationParam k × ℂ) × MPt)}
    (ha : IsGenerationInput a) (hTcTb : Tc < Tb) (hTbTin : Tb < Tin)
    (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = Tb) (hNsub : N ⊆ a.base)
    (hδ₁ : 0 < δ₁) (h40R : 40 * δ₁ < W.chartRadius) (h600T : 600 * δ₁ < W.timeRadius)
    (h5084E : 5084 * δ₁ < ρE) (hS : IsOpen S)
    (hgeo : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius))
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (hE4an : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ E4 ((p, ε), y))
    (hE4bd : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)
    (hSN : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S)
    (i : K5Chart) {p : GenerationParam k} (hp : p ∈ N) {ε : ℂ} (hε : ε ∈ closedBall (0 : ℂ) Tc)
    {z : P9Pt}
    (hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      storedMoser (Yd u.1 u.2.1) i false u.2.2) (p, ε, z))
    (hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2) (p, ε, z))
    (hμ0 : Yd p ε (.moserMultiplier i false) z ≠ 0)
    (h40 : storedMoser (Yd p ε) i false z ∈ canonChart (40 * δ₁) (P.physicalChart i)) :
    (p, ε, z) ∈ interior (oi_GoodC P a W Tb (600 * δ₁) E4 S Yd i) := by
  have hpbase : p ∈ a.base := hNsub hp
  have hε2 : ε ∈ ball (0 : ℂ) Tb :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hε).trans_lt hTcTb)
  have hεTb : ε ∈ closedBall (0 : ℂ) W.Tb := by rw [hTb]; exact ball_subset_closedBall hε2
  have hflow := (hW.2.2.2.2.2 p hpbase ε hεTb).2.2.2.1
  have hest := estH (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
    W.radius W.chartRadius W.velocityBound W.timeRadius hflow
  have hccR : storedMoser (Yd p ε) i false z ∈ canonChart W.chartRadius (P.physicalChart i) :=
    ⟨h40.1.trans h40R, h40.2.1, h40.2.2⟩
  have hk3 := hest.1 (P.physicalChart i) (storedMoser (Yd p ε) i false z)
    hccR.1 hccR.2.1 hccR.2.2
  refine oi_goodC_mem_interior ha hTbTin hW hTb h600T hgeo hS Yd i
    ⟨hpbase, hε2, hMA, hμA, hμ0, hccR, fun t ht => ?_⟩
  have ht_le : ‖t‖ ≤ 600 * δ₁ := mem_closedBall_zero_iff.mp ht
  have htT : ‖t‖ < W.timeRadius := ht_le.trans_lt h600T
  have hpos := hest.2.1 _ _ t hccR.1 hk3.2.2 htT
  have hγ_norm : ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) i z t‖ <
      2542 * δ₁ := by
    set x₀ := hitBase (P.physicalChart i) (storedMoser (Yd p ε) i false z)
    set k₀ := canonDir (W.frame p ε) (P.physicalChart i) (storedMoser (Yd p ε) i false z)
    have e : an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) i z t =
        (W.geodesic p ε x₀ k₀ t - x₀ - t • k₀) + x₀ + t • k₀ := by
      show W.geodesic p ε x₀ k₀ t = _; abel
    have hA := norm_add_le ((W.geodesic p ε x₀ k₀ t - x₀ - t • k₀) + x₀) (t • k₀)
    have hB := norm_add_le (W.geodesic p ε x₀ k₀ t - x₀ - t • k₀) x₀
    rw [norm_smul] at hA
    have h1 : ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) i z t‖ ≤
        ‖t‖ / 100 + ‖x₀‖ + ‖t‖ * ‖k₀‖ := by
      rw [e]; linarith
    have h2 : ‖t‖ * ‖k₀‖ ≤ (600 * δ₁) * (104 / 25) :=
      mul_le_mul ht_le hk3.1 (norm_nonneg _) (by positivity)
    linarith [h40.1]
  have hγ_ρE : ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) i z t‖ < ρE := by
    linarith
  have hE_ρE : E4 ((p, ε),
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd p ε) i z t) ∈
      ball (0 : MPt) ρE := by
    rw [mem_ball_zero_iff]
    have hb := hE4bd p hp ε hε _ hγ_ρE
    linarith
  exact ⟨hE4an p hp ε hε _ (mem_ball_zero_iff.mpr hγ_ρE), hSN p hp ε hε _ hE_ρE⟩

private def oi_GoodP {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (Tb ρ ρX : ℝ) (E4 : (GenerationParam k × ℂ) × MPt → MPt)
    (S : Set ((GenerationParam k × ℂ) × MPt)) (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) :
    Set (GenerationParam k × ℂ × P9Pt) :=
  {q | q ∈ interior (oi_GoodC P a W Tb ρX E4 S Yd i) ∧
    1 / 50 < ‖canonDir (W.frame q.1 q.2.1) (P.physicalChart i)
      (storedMoser (Yd q.1 q.2.1) i false q.2.2)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ ∧
    ‖hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 ∧
    AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      ((cu u.1 u.2.1 i j u.2.2 : ℂˣ) : ℂ)) q}

private theorem oi_goodP_mem_interior {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} {Tb Tin ρ ρX : ℝ}
    (hTbTin : Tb < Tin) (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = Tb)
    (hgeo : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius))
    {E4 : (GenerationParam k × ℂ) × MPt → MPt} {S : Set ((GenerationParam k × ℂ) × MPt)}
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart)
    {q : GenerationParam k × ℂ × P9Pt} (hq : q ∈ oi_GoodP P a W Tb ρ ρX E4 S Yd cu i j) :
    q ∈ interior (oi_GoodP P a W Tb ρ ρX E4 S Yd cu i j) := by
  obtain ⟨hqΩ, hkb, hx0, hcuA⟩ := hq
  rw [mem_interior_iff_mem_nhds]
  have hqC := interior_subset hqΩ
  have hkA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hqC.1 hqC.2.1 hqC.2.2.1
    hqC.2.2.2.2.2.1).1
  have hbaseA := oi_hitBase_analyticAt (P.physicalChart i) hqC.2.2.1
  have h1 : interior (oi_GoodC P a W Tb ρX E4 S Yd i) ∈ 𝓝 q := isOpen_interior.mem_nhds hqΩ
  have h2 : {u : GenerationParam k × ℂ × P9Pt | 1 / 50 < ‖canonDir (W.frame u.1 u.2.1)
      (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖} ∈ 𝓝 q :=
    ((oi_apply_analyticAt hkA
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).continuousAt.norm).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hkb)
  have h3 : {u : GenerationParam k × ℂ × P9Pt |
      ‖hitBase (P.physicalChart i) (storedMoser (Yd u.1 u.2.1) i false u.2.2)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100} ∈ 𝓝 q :=
    ((oi_apply_analyticAt hbaseA
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).continuousAt.norm).preimage_mem_nhds
      (isOpen_Iio.mem_nhds hx0)
  have h4 : {u : GenerationParam k × ℂ × P9Pt |
      AnalyticAt ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        ((cu v.1 v.2.1 i j v.2.2 : ℂˣ) : ℂ)) u} ∈ 𝓝 q :=
    (isOpen_analyticAt ℂ _).mem_nhds hcuA
  filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
  exact ⟨hu1, hu2, hu3, hu4⟩

/-- Proof of `T_6_2_an49_optics_inputs_gen_v1` via linear `ε`-rescaling into registered
`T_6_2_an48_optics_bundle_base`. -/
theorem S_6_2_an49_optics_inputs_gen_v1_v1
    (hBundleBase : T_6_2_an48_optics_bundle_base)
    (estH : T_4_2_hit_estimates) :
    T_6_2_an49_optics_inputs_gen_v1 := by
  intro Tc Tb Tin h1Tc hTcTb hTbTin k P hP a ha W hW hTb _hTinEq hgeo E4 ρE S hS dens tr
    hda hσS htb N hNsub δ Rd r' rg aff δ₁ R₁ η m' m nJ dJ hδ hRd hη0 hη1 hm' hm'm hδ₁ hR₁
    h40R h600T h5084E Yd hev hYdens hE4an hE4bd hSN hcanon hphys hdir hμne hmar hMbig hμbig
    hμbigNe hflat hphysMod hmo hmm hcon hmul hgr hgb hgd hevA hde cu hcu_val hmne
  let D := an11Domains δ Rd r' rg aff δ₁ R₁ η m'
  let ρ : ℝ := 200 * δ₁
  let ρX : ℝ := 600 * δ₁
  have hTc_pos : 0 < Tc := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρX : 3 * ρ ≤ ρX := by dsimp [ρ, ρX]; linarith
  have hδ₁R : δ₁ ≤ W.chartRadius := by linarith
  let Ωc : K5Chart → Set (GenerationParam k × ℂ × P9Pt) :=
    fun i => interior (oi_GoodC P a W Tb ρX E4 S Yd i)
  let Ω : K5Chart → K5Chart → Set (GenerationParam k × ℂ × P9Pt) :=
    fun i j => interior (oi_GoodP P a W Tb ρ ρX E4 S Yd cu i j)
  have hΦ : ∀ i, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
        (an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
          (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)))
      (Ωc i ×ˢ ball (0 : ℂ) ρX) := by
    intro i v ⟨hv1, hv2⟩
    have hqC := interior_subset hv1
    have ht_cl : v.2 ∈ closedBall (0 : ℂ) ρX := ball_subset_closedBall hv2
    have htT : ‖v.2‖ < W.timeRadius := (mem_ball_zero_iff.mp hv2).trans h600T
    have hrayA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hqC.1 hqC.2.1 hqC.2.2.1
      hqC.2.2.2.2.2.1).2 v.2 htT
    have hq1 : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ => w.1.1) v :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have hq21 : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ => w.1.2.1) v :=
      (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).comp (f := Prod.fst) analyticAt_fst
    have hE4A : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)) v :=
      (hqC.2.2.2.2.2.2 v.2 ht_cl).1.comp
        (f := fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
          ((w.1.1, w.1.2.1),
            an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
              (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2))
        ((hq1.prod hq21).prod hrayA)
    have hdensA : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        dens ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
          an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
            (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2))) v :=
      (hda _ (hqC.2.2.2.2.2.2 v.2 ht_cl).2).comp
        (f := fun w : (GenerationParam k × ℂ × P9Pt) × ℂ =>
          ((w.1.1, w.1.2.1), E4 ((w.1.1, w.1.2.1),
            an20PhysRay P.physicalChart (W.frame w.1.1 w.1.2.1) (W.geodesic w.1.1 w.1.2.1)
              (Yd w.1.1 w.1.2.1) i w.1.2.2 w.2)))
        ((hq1.prod hq21).prod hE4A)
    refine hdensA.congr (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hev]
    exact (hYdens w.1.1 w.1.2.1 _).symm
  have hh : ∀ i, DifferentiableOn ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      an20Rate (Yd v.1.1 v.1.2.1)
        (an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
          (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
      (Ωc i ×ˢ ball (0 : ℂ) ρX) := fun i v hv =>
    ((hΦ i v hv).pow 2).differentiableAt.differentiableWithinAt
  have hhb : ∀ i, ∀ q ∈ Ωc i, ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate (Yd q.1 q.2.1)
          (an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
            (Yd q.1 q.2.1) i q.2.2) t - 1‖ ≤ 1 / 2 := by
    intro i q hq t ht
    have hqC := interior_subset hq
    have hSmem := (hqC.2.2.2.2.2.2 t (ball_subset_closedBall ht)).2
    have hsq := hσS _ hSmem
    have hbd := htb _ hSmem
    have heq : an20Rate (Yd q.1 q.2.1)
        (an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2) t =
        tr ((q.1, q.2.1), E4 ((q.1, q.2.1),
          an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
            (Yd q.1 q.2.1) i q.2.2 t)) / 4 := by
      unfold an20Rate
      rw [hYdens, hev, ← hsq]
      ring
    rw [heq]
    exact hbd.le
  have hγ : ∀ i j, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
      an20PhysRay P.physicalChart (W.frame v.1.1 v.1.2.1) (W.geodesic v.1.1 v.1.2.1)
        (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
      (Ω i j ×ˢ ball (0 : ℂ) ρ) := by
    intro i j v ⟨hv1, hv2⟩
    have hqC := interior_subset (interior_subset hv1).1
    have htT : ‖v.2‖ < W.timeRadius := by
      have h1 : ‖v.2‖ < 200 * δ₁ := mem_ball_zero_iff.mp hv2
      linarith
    have hrayA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hqC.1 hqC.2.1 hqC.2.2.1
      hqC.2.2.2.2.2.1).2 v.2 htT
    exact oi_apply_analyticAt hrayA
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  have hk : ∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      canonDir (W.frame q.1 q.2.1) (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) (Ω i j) := by
    intro i j q hq
    have hqC := interior_subset (interior_subset hq).1
    have hkA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hqC.1 hqC.2.1 hqC.2.2.1
      hqC.2.2.2.2.2.1).1
    exact oi_apply_analyticAt hkA
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  have hder : ∀ i j, ∀ q ∈ Ω i j, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2 s
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)) t -
        canonDir (W.frame q.1 q.2.1) (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ ≤ 1 / 100 := by
    intro i j q hq t ht
    have hqC := interior_subset (interior_subset hq).1
    have hεTb : q.2.1 ∈ closedBall (0 : ℂ) W.Tb := by rw [hTb]; exact ball_subset_closedBall hqC.2.1
    have hflow := (hW.2.2.2.2.2 q.1 hqC.1 q.2.1 hεTb).2.2.2.1
    have hc := hqC.2.2.2.2.2.1
    have hkK : ‖canonDir (W.frame q.1 q.2.1) (P.physicalChart i)
        (storedMoser (Yd q.1 q.2.1) i false q.2.2)‖ < W.velocityBound :=
      hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) _ _ hc.1 hc.2.1 hc.2.2
    have htT : ‖t‖ < W.timeRadius := by
      have h1 : ‖t‖ < 200 * δ₁ := mem_ball_zero_iff.mp ht
      linarith
    have hrayA := (oi_physRay_analyticAt hTbTin hW hTb hgeo Yd i hqC.1 hqC.2.1 hqC.2.2.1 hc).2 t htT
    have hΓd : DifferentiableAt ℂ
        (an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2) t :=
      (hrayA.comp (f := fun s : ℂ => (q, s)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
    have hproj : HasDerivAt
        (fun s => an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2 s ν)
        (deriv (an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
          (Yd q.1 q.2.1) i q.2.2) t ν) t :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) ν).hasFDerivAt.comp_hasDerivAt
        t hΓd.hasDerivAt
    rw [hproj.deriv]
    exact (norm_le_pi_norm _ ν).trans
      (hflow.2.2.2.2.2.2.2.2.2.2.2.1 _ _ t hc.1 hkK htT).1
  have hx0 : ∀ i j, ∀ q ∈ Ω i j,
      ‖an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1) (Yd q.1 q.2.1) i
        q.2.2 0 (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 := by
    intro i j q hq
    have hqP := interior_subset hq
    have hqC := interior_subset hqP.1
    have hεTb : q.2.1 ∈ closedBall (0 : ℂ) W.Tb := by rw [hTb]; exact ball_subset_closedBall hqC.2.1
    have hflow := (hW.2.2.2.2.2 q.1 hqC.1 q.2.1 hεTb).2.2.2.1
    have hc := hqC.2.2.2.2.2.1
    have hkK : ‖canonDir (W.frame q.1 q.2.1) (P.physicalChart i)
        (storedMoser (Yd q.1 q.2.1) i false q.2.2)‖ < W.velocityBound :=
      hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) _ _ hc.1 hc.2.1 hc.2.2
    have hinit : an20PhysRay P.physicalChart (W.frame q.1 q.2.1) (W.geodesic q.1 q.2.1)
        (Yd q.1 q.2.1) i q.2.2 0 =
        hitBase (P.physicalChart i) (storedMoser (Yd q.1 q.2.1) i false q.2.2) :=
      (hflow.2.2.2.2.2.2.1.2 _ _ hc.1 hkK).1
    rw [hinit]
    exact hqP.2.2.1
  have hsubC : ∀ i b, N ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.cauchy i b)) ⊆ Ωc i := by
    rintro i b ⟨p, ε, z⟩ ⟨hp, hε, hz⟩
    have hzm : z ∈ thickening m (k5Tube δ Rd) := thickening_mono hm'm _ hz
    have hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Yd u.1 u.2.1) i false u.2.2) (p, ε, z) :=
      AnalyticAt.pi fun s => hmo i false s (p, ε, z) ⟨hp, hε, hz⟩
    have hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        Yd u.1 u.2.1 (.moserMultiplier i false) u.2.2) (p, ε, z) :=
      hmm i false (p, ε, z) ⟨hp, hε, hz⟩
    have hcc := hcanon (P.physicalChart i) (hphys p hp ε hε i z hzm)
    have h40 : storedMoser (Yd p ε) i false z ∈ canonChart (40 * δ₁) (P.physicalChart i) :=
      ⟨by linarith [hcc.1], hcc.2.1, hcc.2.2⟩
    exact oi_mem_Omegac_of_40 estH ha hTcTb hTbTin hW hTb hNsub hδ₁ h40R h600T h5084E hS hgeo
      Yd hE4an hE4bd hSN i hp hε hMA hμA (hμne p hp ε hε i z hzm) h40
  have hsubOv : ∀ i j,
      N ×ˢ (closedBall (0 : ℂ) Tc ×ˢ thickening m' (launchOverlapCore δ Rd η i j)) ⊆ Ω i j := by
    rintro i j ⟨p, ε, z⟩ ⟨hp, hε, hz⟩
    have hzt : z ∈ thickening m' (k5Tube δ Rd) :=
      thickening_subset_of_subset m' (fun _ hx => hx.1) hz
    have hzm : z ∈ thickening m (k5Tube δ Rd) := thickening_mono hm'm _ hzt
    have hzom : z ∈ thickening m (launchOverlapCore δ Rd η i j) := thickening_mono hm'm _ hz
    have hΩc_mem : (p, ε, z) ∈ Ωc i := hsubC i 0 ⟨hp, hε, hzt⟩
    have hpbase : p ∈ a.base := hNsub hp
    have hεTb : ε ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε
    have hflow := (hW.2.2.2.2.2 p hpbase ε hεTb).2.2.2.1
    have hptube := hphys p hp ε hε i z hzm
    have hcc := hcanon (P.physicalChart i) hptube
    have hkb_pt : 1 / 50 < ‖canonDir (W.frame p ε) (P.physicalChart i)
        (storedMoser (Yd p ε) i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ :=
      oi_dir_lower hP hflow i j (hcc.1.trans_le hδ₁R) (hptube.2.2.2.1.trans_le hR₁)
        (hptube.2.2.2.2.trans_le hR₁) (hdir p hp ε hε i j z hzom).1
        (hdir p hp ε hε i j z hzom).2
    have hx0_pt : ‖hitBase (P.physicalChart i) (storedMoser (Yd p ε) i false z)
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ < ρ / 100 := by
      have h1 := (norm_le_pi_norm (hitBase (P.physicalChart i) (storedMoser (Yd p ε) i false z))
        (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)).trans_lt hcc.1
      dsimp [ρ]; linarith
    have hcuA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        ((cu u.1 u.2.1 i j u.2.2 : ℂˣ) : ℂ)) (p, ε, z) := by
      have hmA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
          Yd u.1 u.2.1 (.multiplier i j false) u.2.2) (p, ε, z) :=
        hmul i j false (p, ε, z) ⟨hp, hε, hz⟩
      have hm0 : Yd p ε (.multiplier i j false) z ≠ 0 := hmne p hp ε hε i j z hz
      refine hmA.congr ?_
      filter_upwards [hmA.continuousAt.eventually_ne hm0] with u hu
      exact (hcu_val u.1 u.2.1 i j u.2.2 hu).symm
    exact oi_goodP_mem_interior hTbTin hW hTb hgeo Yd cu i j ⟨hΩc_mem, hkb_pt, hx0_pt, hcuA⟩
  have hmA : ∀ i j q, ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Yd p ε) i j x.1) ∈ Ωc j := by
    intro i j q p hp ε hε x hx
    have hx1 : x.1 ∈ thickening m' (launchOverlapCore δ Rd η i j) :=
      (oi_an11_hproj i j q x hx).1 0
    have hxm : x.1 ∈ thickening m (launchOverlapCore δ Rd η i j) := thickening_mono hm'm _ hx1
    have hsp_tube : storedPoint (Yd p ε) i j x.1 ∈ k5Tube nJ dJ := (hmar p hp ε hε i j x.1 hxm).1
    have hMA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        storedMoser (Yd u.1 u.2.1) j false u.2.2) (p, ε, storedPoint (Yd p ε) i j x.1) :=
      AnalyticAt.pi fun s => hMbig j s _ ⟨hp, hε, hsp_tube⟩
    have hμA : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        Yd u.1 u.2.1 (.moserMultiplier j false) u.2.2) (p, ε, storedPoint (Yd p ε) i j x.1) :=
      hμbig j _ ⟨hp, hε, hsp_tube⟩
    have hμ0 : Yd p ε (.moserMultiplier j false) (storedPoint (Yd p ε) i j x.1) ≠ 0 :=
      hμbigNe p hp ε hε j _ hsp_tube
    have hpbase : p ∈ a.base := hNsub hp
    have hεTb : ε ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε
    have hflow := (hW.2.2.2.2.2 p hpbase ε hεTb).2.2.2.1
    have hchoice := (hW.2.2.2.2.2 p hpbase ε hεTb).2.2.2.2.2.1
    have hAn_slice : AnalyticOnNhd ℂ
        (fun z => storedMoser (Yd p ε) j false (storedPoint (Yd p ε) i j z))
        (thickening m' (launchOverlapCore δ Rd η i j)) := by
      intro z hz
      have hzm : z ∈ thickening m (launchOverlapCore δ Rd η i j) := thickening_mono hm'm _ hz
      have hspA : AnalyticAt ℂ (storedPoint (Yd p ε) i j) z :=
        AnalyticAt.pi fun s =>
          (hcon i j s (p, ε, z) ⟨hp, hε, hz⟩).comp (f := fun w : P9Pt => (p, ε, w))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hMjA : AnalyticAt ℂ (storedMoser (Yd p ε) j false) (storedPoint (Yd p ε) i j z) :=
        AnalyticAt.pi fun s =>
          (hMbig j s (p, ε, storedPoint (Yd p ε) i j z)
            ⟨hp, hε, (hmar p hp ε hε i j z hzm).1⟩).comp (f := fun w : P9Pt => (p, ε, w))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      exact hMjA.comp hspA
    have h40 : storedMoser (Yd p ε) j false (storedPoint (Yd p ε) i j x.1) ∈
        canonChart (40 * δ₁) (P.physicalChart j) :=
      oi_target_canonChart estH hflow hchoice hδ hRd hη0 hη1 hm' hδ₁ hδ₁R (Yd p ε) i j
        hcanon
        (fun z hz => hphys p hp ε hε i z (thickening_mono hm'm _
          (thickening_subset_of_subset m' (fun _ h => h.1) hz)))
        (fun z hz => (hmar p hp ε hε i j z (thickening_mono hm'm _ hz)).2)
        hAn_slice (hflat p hp ε hε i) (hphysMod p hp ε hε i j) x.1 hx1
    exact oi_mem_Omegac_of_40 estH ha hTcTb hTbTin hW hTb hNsub hδ₁ h40R h600T h5084E hS hgeo
      Yd hE4an hE4bd hSN j hp hε hMA hμA hμ0 h40
  have hO := oi_bundle_base_gen hBundleBase hTc_pos P.physicalChart W.frame W.geodesic
    hρ hρX Yd cu hmo hmm hcon hmul hgr hgb hgd hevA hde
    (fun i j s => oi_an11_hhitP i j s)
    Ωc Ω (fun _ => isOpen_interior) (fun _ _ => isOpen_interior)
    (fun _ _ _ h => (interior_subset h).1)
    hsubC hsubOv (fun i j _ _ _ => hsubOv i j)
    hΦ hh hhb
    (fun i q hq => analyticAt_const.mul (interior_subset hq).2.2.2.1)
    (fun i q hq => mul_ne_zero (oi_sign_ne i) (interior_subset hq).2.2.2.2.1)
    hγ hk (fun _ _ _ h => (interior_subset h).2.1) hder hx0
    (fun _ _ _ h => (interior_subset h).2.2.2)
    (fun i j q => oi_an11_hproj i j q) hmA
  refine ⟨hO, ?_, ?_⟩
  · intro p hp ε hε i
    refine differentiableOn_pi.mpr fun b => ?_
    exact oi_slice_differentiableOn (hO (.cauchy i b)) p ε
      (fun z hz => ⟨hp, hε, self_subset_thickening hm' _ hz⟩)
  · intro p hp ε hε i j a' b'
    have hdiff := oi_slice_differentiableOn (hO (.optical i j false a' b')) p ε
      (fun z hz => ⟨hp, hε, hz⟩)
    refine hdiff.congr fun z hz => ?_
    have hc := hcu_val p ε i j z (hmne p hp ε hε i j z hz)
    show (!![(1 : ℂ), 0; 0, Yd p ε (.multiplier i j false) z] *
      an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd p ε) i z
        (an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd p ε) i j z))
        a' b' =
      (!![(1 : ℂ), 0; 0, ((cu p ε i j z : ℂˣ) : ℂ)] *
      an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd p ε) i z
        (an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd p ε) i j z))
        a' b'
    rw [hc]

end ProjectiveTwistorEinsteinGerms.Cards

end
