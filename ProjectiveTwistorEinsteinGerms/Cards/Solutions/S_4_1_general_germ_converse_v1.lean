module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_general_germ_converse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_framed_curvature_bounded
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedDeriv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_jet_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_bound_of_ray_jets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Restricting a marked normal Einstein metric to a smaller positive ball. -/
theorem S_4_1_general_germ_converse_v1.normal_mono {Λ : ℂ} {g : MetricField} {ρ s : ℝ}
    (h : IsMarkedNormalEinsteinOn Λ g ρ) (hs : 0 < s) (hsρ : s ≤ ρ) :
    IsMarkedNormalEinsteinOn Λ g s :=
  ⟨hs, h.2.1, fun x hx => h.2.2 x (Metric.ball_subset_ball hsρ hx)⟩

/-- The final real inequality: `4·6^r (r! K s'^{-r} + L) ≤ C r! (s₀/6)^{-r}`. -/
theorem S_4_1_general_germ_converse_v1.arith (K L s' : ℝ) (hs' : 0 < s') (hL : 0 ≤ L)
    (r : ℕ) :
    4 * 6 ^ r * ((Nat.factorial r : ℝ) * K / s' ^ r + L) ≤
      (4 * (|K| + L) + 1) * (Nat.factorial r : ℝ) * ((min s' 1 / 6) ^ r)⁻¹ := by
  have hm : 0 < min s' 1 := lt_min hs' one_pos
  have hmr : 0 < min s' 1 ^ r := pow_pos hm r
  have hf : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos r)
  have hm1 : min s' 1 ^ r ≤ 1 := pow_le_one₀ hm.le (min_le_right _ _)
  have hq1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) / min s' 1 ^ r := by
    rw [le_div_iff₀ hmr, one_mul]
    exact hm1.trans hf
  have hK : (Nat.factorial r : ℝ) * K / s' ^ r ≤
      |K| * ((Nat.factorial r : ℝ) / min s' 1 ^ r) := by
    have h1 : (Nat.factorial r : ℝ) * K / s' ^ r ≤ (Nat.factorial r : ℝ) * |K| / s' ^ r := by
      gcongr
      exact le_abs_self K
    have h2 : (Nat.factorial r : ℝ) * |K| / s' ^ r ≤
        (Nat.factorial r : ℝ) * |K| / min s' 1 ^ r :=
      div_le_div_of_nonneg_left (by positivity) hmr
        (pow_le_pow_left₀ hm.le (min_le_left _ _) r)
    calc (Nat.factorial r : ℝ) * K / s' ^ r ≤ (Nat.factorial r : ℝ) * |K| / min s' 1 ^ r :=
          h1.trans h2
      _ = |K| * ((Nat.factorial r : ℝ) / min s' 1 ^ r) := by ring
  have hL' : L ≤ L * ((Nat.factorial r : ℝ) / min s' 1 ^ r) := le_mul_of_one_le_right hL hq1
  have hR : ((min s' 1 / 6) ^ r)⁻¹ = 6 ^ r / min s' 1 ^ r := by rw [div_pow, inv_div]
  have hpos : (0 : ℝ) ≤ 6 ^ r * ((Nat.factorial r : ℝ) / min s' 1 ^ r) := by positivity
  calc 4 * 6 ^ r * ((Nat.factorial r : ℝ) * K / s' ^ r + L)
      ≤ 4 * 6 ^ r * (|K| * ((Nat.factorial r : ℝ) / min s' 1 ^ r) +
          L * ((Nat.factorial r : ℝ) / min s' 1 ^ r)) := by gcongr
    _ = 4 * (|K| + L) * (6 ^ r * ((Nat.factorial r : ℝ) / min s' 1 ^ r)) := by ring
    _ ≤ (4 * (|K| + L) + 1) * (6 ^ r * ((Nat.factorial r : ℝ) / min s' 1 ^ r)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = (4 * (|K| + L) + 1) * (Nat.factorial r : ℝ) * ((min s' 1 / 6) ^ r)⁻¹ := by
        rw [hR]
        ring

theorem S_4_1_general_germ_converse_v1
    (hN1 : T_4_1_exists_normal_isometric) (hV1 : T_4_1_record_fixed_mark_invariant)
    (hL1 : T_4_1_radial_frame_exists) (hL4 : T_4_1_framed_curvature_bounded)
    (hL3 : T_holo_iteratedDeriv_cauchy_bound) (hL2 : T_4_1_ray_jet_identity)
    (hL5 : T_4_1_record_bound_of_ray_jets) : T_4_1_general_germ_converse := by
  unfold T_4_1_general_germ_converse
  intro Λ g hg
  obtain ⟨h, ρ, hhE, hhN, hgh, -⟩ := hN1 Λ g hg
  obtain ⟨hP, hM⟩ := hV1 Λ g h hg hhE hgh
  rw [hP, hM]
  obtain ⟨s, hs, hsρ, F, hF⟩ := hL1 Λ h ρ hhN
  have hN : IsMarkedNormalEinsteinOn Λ h s :=
    S_4_1_general_germ_converse_v1.normal_mono hhN hs hsρ
  obtain ⟨hAn, s', K, hs', hs's, hK⟩ := hL4 Λ h s F hN hF
  have key : ∀ r : ℕ,
      residueEvNormPlus r (germPlusRecord Λ h r) ≤
          4 * 6 ^ r * ((Nat.factorial r : ℝ) * K / s' ^ r + ‖Λ‖) ∧
        residueEvNormMinus r (germMinusRecord Λ h r) ≤
          4 * 6 ^ r * ((Nat.factorial r : ℝ) * K / s' ^ r + ‖Λ‖) := by
    intro r
    apply hL5 Λ h r
    intro v hv a b c d
    rw [← hL2 Λ h s F hN hF v r a b c d]
    refine hL3 _ 0 s' s K hs' hs's ?_ ?_ r
    · intro t ht
      have hmem : t • v ∈ Metric.ball (0 : Point) s := by
        rw [mem_ball_zero_iff, norm_smul]
        rw [mem_ball_zero_iff] at ht
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg t) hv) ht
      exact ((hAn a b c d _ hmem).differentiableAt.comp t
        (differentiableAt_id.smul_const v)).differentiableWithinAt
    · intro z hz
      apply hK (z • v) _ a b c d
      rw [norm_smul]
      rw [mem_closedBall_zero_iff] at hz
      exact (mul_le_of_le_one_right (norm_nonneg z) hv).trans hz
  have hC : (0 : ℝ) < 4 * (|K| + ‖Λ‖) + 1 := by positivity
  have hR0 : (0 : ℝ) < min s' 1 / 6 := div_pos (lt_min hs' one_pos) (by norm_num)
  refine ⟨⟨4 * (|K| + ‖Λ‖) + 1, min s' 1 / 6, hC, hR0, fun r => ?_⟩,
    ⟨4 * (|K| + ‖Λ‖) + 1, min s' 1 / 6, hC, hR0, fun r => ?_⟩⟩
  · exact (key r).1.trans
      (S_4_1_general_germ_converse_v1.arith K ‖Λ‖ s' hs' (norm_nonneg Λ) r)
  · exact (key r).2.trans
      (S_4_1_general_germ_converse_v1.arith K ‖Λ‖ s' hs' (norm_nonneg Λ) r)

end ProjectiveTwistorEinsteinGerms.Cards
