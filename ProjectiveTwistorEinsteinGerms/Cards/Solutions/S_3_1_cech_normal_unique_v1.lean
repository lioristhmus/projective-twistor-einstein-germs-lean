module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_normal_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_kills_coboundary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_realize

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional only sees the torus of radii `(r, r, 1)`. -/
theorem S_3_1_cech_normal_unique_v1.congr (r : ℝ) (hr : 0 < r) (n a : ℕ) (h : ℤ)
    (F G : CechPt → ℂ)
    (hFG : ∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = 1 → F (![w0, w1], z) = G (![w0, w1], z)) :
    cechCoeff r 1 n a h F = cechCoeff r 1 n a h G := by
  unfold cechCoeff
  congr 1
  refine circleIntegral.integral_congr zero_le_one (fun z hz => ?_)
  refine circleIntegral.integral_congr hr.le (fun w1 hw1 => ?_)
  refine circleIntegral.integral_congr hr.le (fun w0 hw0 => ?_)
  rw [hFG w0 w1 z (mem_sphere_zero_iff_norm.1 hw0) (mem_sphere_zero_iff_norm.1 hw1)
    (mem_sphere_zero_iff_norm.1 hz)]

/-- Points of the torus of radii `(r, r, 1)` lie in every overlap with `r < δ'`, `1 < ρ'`. -/
theorem S_3_1_cech_normal_unique_v1.mem (δ' ρ' r : ℝ) (hr : 0 < r) (hrδ : r < δ') (hρ : 1 < ρ')
    (w0 w1 z : ℂ) (h0 : ‖w0‖ = r) (h1 : ‖w1‖ = r) (hz : ‖z‖ = 1) :
    ((![w0, w1] : CechFiber), z) ∈ cechOverlapDomain δ' ρ' := by
  have hδ : 0 < δ' := hr.trans hrδ
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have a0 : ‖w0‖ < δ' := by rw [h0]; exact hrδ
  have a1 : ‖w1‖ < δ' := by rw [h1]; exact hrδ
  have b0 : ‖w0 / z‖ < δ' := by rw [norm_div, hz, div_one]; exact a0
  have b1 : ‖w1 / z‖ < δ' := by rw [norm_div, hz, div_one]; exact a1
  have bz : ‖z⁻¹‖ < ρ' := by rw [norm_inv, hz, inv_one]; exact hρ
  show ((![w0, w1] : CechFiber), z) ∈ cechChartDomain δ' ρ' ∧ z ≠ 0 ∧
    cechSouthCoord ((![w0, w1] : CechFiber), z) ∈ cechChartDomain δ' ρ'
  refine ⟨?_, hz0, ?_⟩
  · show ‖(![w0, w1] : CechFiber)‖ < δ' ∧ ‖z‖ < ρ'
    exact ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨a0, a1⟩), by rw [hz]; exact hρ⟩
  · show ‖(fun i => (![w0, w1] : CechFiber) i / z)‖ < δ' ∧ ‖z⁻¹‖ < ρ'
    exact ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨b0, b1⟩), bz⟩

theorem S_3_1_cech_normal_unique_v1 (hser : T_3_1_cech_coeff_normal_series)
    (hkill : T_3_1_cech_coeff_kills_coboundary) (hreal : T_3_1_cech_normal_realize) :
    T_3_1_cech_normal_unique := by
  have hs := hser
  unfold T_3_1_cech_coeff_normal_series at hs
  have hk := hkill
  unfold T_3_1_cech_coeff_kills_coboundary at hk
  have hre := hreal
  unfold T_3_1_cech_normal_realize at hre
  unfold T_3_1_cech_normal_unique
  intro m c c' hc hc' δ₁ ρ₁ δ₂ ρ₂ hcoh
  obtain ⟨δ, ρ, hδ, hρ, -, -, -, -, aN, aS, haN, haS, hEq⟩ := hcoh
  obtain ⟨δc, ρc, ⟨hδc, hρc, -⟩, hsc⟩ := hre m c hc
  obtain ⟨δc', ρc', ⟨hδc', hρc', -⟩, hsc'⟩ := hre m c' hc'
  obtain ⟨A, B, hA, hB, hcb⟩ := hc.2
  obtain ⟨A', B', hA', hB', hcb'⟩ := hc'.2
  have hB'' : 0 < max B B' := lt_max_of_lt_left hB
  have hpos : 0 < min (min δ δc) (min δc' (max B B')⁻¹) :=
    lt_min (lt_min hδ hδc) (lt_min hδc' (inv_pos.2 hB''))
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = min (min δ δc) (min δc' (max B B')⁻¹) / 2 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr_def]; exact half_pos hpos
  have hrm : r < min (min δ δc) (min δc' (max B B')⁻¹) := by rw [hr_def]; exact half_lt_self hpos
  have hrδ : r < δ := hrm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrδc : r < δc := hrm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrδc' : r < δc' := hrm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrB : r < (max B B')⁻¹ := hrm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hBr : max B B' * r < 1 := by
    have h1 := mul_lt_mul_of_pos_left hrB hB''
    rwa [mul_inv_cancel₀ hB''.ne'] at h1
  have hd_supp : CechSupported m (fun n a j => c n a j - c' n a j) := by
    intro n a j hns
    show c n a j - c' n a j = 0
    rw [hc.1 n a j hns, hc'.1 n a j hns, sub_zero]
  have hd_bound : ∀ n a j : ℕ, ‖c n a j - c' n a j‖ ≤ (A + A') * max B B' ^ n := by
    intro n a j
    calc ‖c n a j - c' n a j‖ ≤ ‖c n a j‖ + ‖c' n a j‖ := norm_sub_le _ _
      _ ≤ A * B ^ n + A' * B' ^ n := add_le_add (hcb n a j) (hcb' n a j)
      _ ≤ A * max B B' ^ n + A' * max B B' ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (le_max_left _ _) n) hA)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB'.le (le_max_right _ _) n) hA')
      _ = (A + A') * max B B' ^ n := by ring
  have key : ∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = 1 →
      cechNormalSeries m (fun n a j => c n a j - c' n a j) (![w0, w1], z) =
        cechDiff m aN aS (![w0, w1], z) := by
    intro w0 w1 z h0 h1 hz
    have p1 := hsc _ (S_3_1_cech_normal_unique_v1.mem δc ρc r hr hrδc hρc w0 w1 z h0 h1 hz)
    have p2 := hsc' _ (S_3_1_cech_normal_unique_v1.mem δc' ρc' r hr hrδc' hρc' w0 w1 z h0 h1 hz)
    have p3 : HasSum (fun k => cechNormalTerm m (fun n a j => c n a j - c' n a j) k (![w0, w1], z))
        (cechNormalSeries m c (![w0, w1], z) - cechNormalSeries m c' (![w0, w1], z)) := by
      have p := p1.sub p2
      convert p using 1
      funext k
      simp only [cechNormalTerm, sub_mul, Finset.sum_sub_distrib]
    show ∑' k, cechNormalTerm m (fun n a j => c n a j - c' n a j) k (![w0, w1], z) = _
    rw [p3.tsum_eq]
    exact hEq _ (S_3_1_cech_normal_unique_v1.mem δ ρ r hr hrδ hρ w0 w1 z h0 h1 hz)
  funext n a j
  by_cases hsv : CechSurvivingIndex m n a j
  · have h1 := hs m (fun n a j => c n a j - c' n a j) (A + A') (max B B') r hd_supp hB''
      hd_bound hr hBr n a j hsv.1
    rw [S_3_1_cech_normal_unique_v1.congr r hr n a _ _ _ key,
      hk m δ ρ r aN aS hρ hr hrδ haN haS n a j hsv] at h1
    exact sub_eq_zero.1 h1.symm
  · rw [hc.1 n a j hsv, hc'.1 n a j hsv]

end ProjectiveTwistorEinsteinGerms.Cards
