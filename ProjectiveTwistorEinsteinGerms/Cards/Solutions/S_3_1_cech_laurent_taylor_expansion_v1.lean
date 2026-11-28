module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_taylor_expansion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_iterated_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_torus_kernel_hasSum
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `ℕ³ ⊕ ℕ³ ≃ ℕ × ℕ × ℤ`: the left copy gives `h ≥ 0`, the right copy `h = -j-1`. -/
def S_3_1_cech_laurent_taylor_expansion_v1.reidx : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ≃ ℕ × ℕ × ℤ where
  toFun := Sum.elim (fun i => (i.1, i.2.1, (i.2.2 : ℤ))) (fun i => (i.1, i.2.1, Int.negSucc i.2.2))
  invFun := fun i => match i with
    | (a, b, Int.ofNat h) => Sum.inl (a, b, h)
    | (a, b, Int.negSucc j) => Sum.inr (a, b, j)
  left_inv := by
    rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
  right_inv := by
    rintro ⟨_, _, _ | _⟩ <;> rfl

/-- Points with `‖x‖ ≤ r` and `1/s ≤ |z| ≤ s` lie in the overlap. -/
theorem S_3_1_cech_laurent_taylor_expansion_v1.mem (δ ρ r s : ℝ) (hs : 1 < s) (hsρ : s < ρ)
    (hr : 0 < r) (hrs : r * s < δ) (x : CechFiber) (z : ℂ) (hx : ‖x‖ ≤ r) (hz1 : s⁻¹ ≤ ‖z‖)
    (hz2 : ‖z‖ ≤ s) : (x, z) ∈ cechOverlapDomain δ ρ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.2 hs0) hz1
  have hzinv : ‖z‖⁻¹ ≤ s := inv_le_of_inv_le₀ hs0 hz1
  have hrδ : r < δ := lt_of_le_of_lt (le_mul_of_one_le_right hr.le hs.le) hrs
  show (‖x‖ < δ ∧ ‖z‖ < ρ) ∧ z ≠ 0 ∧ (‖(fun i => x i / z)‖ < δ ∧ ‖z⁻¹‖ < ρ)
  refine ⟨⟨lt_of_le_of_lt hx hrδ, lt_of_le_of_lt hz2 hsρ⟩, norm_pos_iff.1 hz0,
    (pi_norm_lt_iff (hr.trans hrδ)).2 (fun i => ?_), ?_⟩
  · show ‖x i / z‖ < δ
    rw [norm_div, div_eq_mul_inv]
    calc ‖x i‖ * ‖z‖⁻¹ ≤ r * s :=
          mul_le_mul (le_trans (norm_le_pi_norm x i) hx) hzinv (inv_nonneg.2 hz0.le) hr.le
      _ < δ := hrs
  · rw [norm_inv]
    exact lt_of_le_of_lt hzinv hsρ

theorem S_3_1_cech_laurent_taylor_expansion_v1 (hic : T_3_1_cech_iterated_cauchy)
    (htk : T_3_1_cech_torus_kernel_hasSum) : T_3_1_cech_laurent_taylor_expansion := by
  unfold T_3_1_cech_laurent_taylor_expansion
  intro F δ ρ r s hs hsρ hr hrs hF p hp hp1 hp2
  have hic' := hic
  unfold T_3_1_cech_iterated_cauchy at hic'
  have htk' := htk
  unfold T_3_1_cech_torus_kernel_hasSum at htk'
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsi : s⁻¹ ≤ s := (inv_lt_one_of_one_lt₀ hs).le.trans hs.le
  have hζ0 : 0 < ‖p.2‖ := (inv_pos.2 hs0).trans hp1
  have hζ : p.2 ≠ 0 := norm_pos_iff.1 hζ0
  have hcont : ∀ t : ℝ, s⁻¹ ≤ t → t ≤ s →
      ContinuousOn F {q : CechPt | ‖q.1 0‖ = r ∧ ‖q.1 1‖ = r ∧ ‖q.2‖ = t} :=
    fun _ h1 h2 => hF.continuousOn.mono (fun q hq =>
      S_3_1_cech_laurent_taylor_expansion_v1.mem δ ρ r s hs hsρ hr hrs q.1 q.2
        ((pi_norm_le_iff_of_nonneg hr.le).2 (Fin.forall_fin_two.2 ⟨hq.1.le, hq.2.1.le⟩))
        (by rw [hq.2.2]; exact h1) (by rw [hq.2.2]; exact h2))
  have hneg : ∀ j : ℕ, Int.negSucc j = -(j : ℤ) - 1 := fun j => by
    rw [Int.negSucc_eq j]
    ring
  -- the outer torus: `h ≥ 0`
  have oB : ∀ (h : ℕ) (z : ℂ), ‖z‖ = s → ‖p.2 ^ h * z ^ (-(h : ℤ))‖ ≤ (‖p.2‖ / s) ^ h := by
    intro h z hz
    rw [norm_mul, norm_pow, norm_zpow, hz, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
  have oK : ∀ z : ℂ, ‖z‖ = s →
      HasSum (fun h : ℕ => p.2 ^ h * z ^ (-(h : ℤ))) (1 - p.2 / z)⁻¹ := by
    intro z hz
    have hw : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact hs0)
    have h1 : ‖p.2 / z‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hw), hz]
      exact hp2
    convert hasSum_geometric_of_norm_lt_one h1 using 1
    funext k
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have oC : ∀ h : ℕ, ContinuousOn (fun z : ℂ => p.2 ^ h * z ^ (-(h : ℤ))) (Metric.sphere 0 s) :=
    fun h => continuousOn_const.mul (continuousOn_id.zpow₀ (-(h : ℤ))
      (fun _ hz => Or.inl (Metric.ne_of_mem_sphere hz hs0.ne')))
  have oI : ∀ (h : ℕ) (z : ℂ), z ^ (-(0 : ℤ) - 1) * (p.2 ^ h * z ^ (-(h : ℤ))) =
      p.2 ^ (h : ℤ) * z ^ (-(h : ℤ) - 1) := by
    intro h z
    have e : z ^ (-(h : ℤ) - 1) = z ^ (-(0 : ℤ) - 1) * z ^ (-(h : ℤ)) := by
      rw [← zpow_add' (Or.inr (Or.inl (show -(0 : ℤ) - 1 + -(h : ℤ) ≠ 0 by omega)))]
      congr 1
      ring
    rw [e, zpow_natCast]
    ring
  have Hout := htk' F r s 0 p.1 (fun h : ℕ => p.2 ^ (h : ℤ))
    (fun (h : ℕ) (z : ℂ) => p.2 ^ h * z ^ (-(h : ℤ))) (fun z : ℂ => (1 - p.2 / z)⁻¹)
    (fun h : ℕ => (‖p.2‖ / s) ^ h) (fun h : ℕ => (h : ℤ)) hr hs0 hp (hcont s hsi le_rfl)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hs0.le) ((div_lt_one hs0).2 hp2))
    oB oK oC oI
  -- the inner torus: `h = -j-1 < 0`
  have iB : ∀ (j : ℕ) (z : ℂ), ‖z‖ = s⁻¹ →
      ‖p.2 ^ (Int.negSucc j) * z ^ j‖ ≤ ‖p.2‖⁻¹ * (s⁻¹ / ‖p.2‖) ^ j := by
    intro j z hz
    rw [norm_mul, norm_zpow, norm_pow, hz, hneg, zpow_sub₀ hζ0.ne', zpow_neg, zpow_natCast,
      zpow_one, div_pow]
    exact le_of_eq (by ring)
  have iK : ∀ z : ℂ, ‖z‖ = s⁻¹ →
      HasSum (fun j : ℕ => p.2 ^ (Int.negSucc j) * z ^ j) (p.2 - z)⁻¹ := by
    intro z hz
    have h1 : ‖z / p.2‖ < 1 := by
      rw [norm_div, div_lt_one hζ0, hz]
      exact hp1
    convert (hasSum_geometric_of_norm_lt_one h1).mul_left p.2⁻¹ using 1
    · funext j
      rw [hneg, zpow_sub₀ hζ, zpow_neg, zpow_natCast, zpow_one, div_pow]
      ring
    · rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ z hζ]
  have iC : ∀ j : ℕ, ContinuousOn (fun z : ℂ => p.2 ^ (Int.negSucc j) * z ^ j)
      (Metric.sphere 0 s⁻¹) :=
    fun j => continuousOn_const.mul (continuous_pow j).continuousOn
  have iI : ∀ (j : ℕ) (z : ℂ), z ^ (-(-1 : ℤ) - 1) * (p.2 ^ (Int.negSucc j) * z ^ j) =
      p.2 ^ (Int.negSucc j) * z ^ (-(Int.negSucc j) - 1) := by
    intro j z
    rw [show (-(-1 : ℤ) - 1) = 0 by norm_num, zpow_zero, one_mul,
      show -(Int.negSucc j) - 1 = (j : ℤ) by rw [hneg]; ring, zpow_natCast]
  have Hin := htk' F r s⁻¹ (-1) p.1 (fun j : ℕ => p.2 ^ (Int.negSucc j))
    (fun (j : ℕ) (z : ℂ) => p.2 ^ (Int.negSucc j) * z ^ j) (fun z : ℂ => (p.2 - z)⁻¹)
    (fun j : ℕ => ‖p.2‖⁻¹ * (s⁻¹ / ‖p.2‖) ^ j) Int.negSucc hr (inv_pos.2 hs0) hp
    (hcont s⁻¹ le_rfl hsi)
    ((summable_geometric_of_lt_one (div_nonneg (inv_nonneg.2 hs0.le) (norm_nonneg _))
      ((div_lt_one hζ0).2 hp1)).mul_left ‖p.2‖⁻¹)
    iB iK iC iI
  rw [← hic' F δ ρ r s hs hsρ hr hrs hF p hp hp1 hp2,
    ← S_3_1_cech_laurent_taylor_expansion_v1.reidx.hasSum_iff]
  refine HasSum.sum ?_ ?_
  · refine Hout.congr_fun (fun i => ?_)
    simp only [Function.comp_apply, S_3_1_cech_laurent_taylor_expansion_v1.reidx,
      Equiv.coe_fn_mk, Sum.elim_inl, Nat.cast_nonneg, ↓reduceIte]
  · have hn : ∀ j : ℕ, ¬ (0 : ℤ) ≤ Int.negSucc j := fun j => not_le.2 (Int.negSucc_lt_zero j)
    refine Hin.congr_fun (fun i => ?_)
    simp only [Function.comp_apply, S_3_1_cech_laurent_taylor_expansion_v1.reidx,
      Equiv.coe_fn_mk, Sum.elim_inr, hn, ↓reduceIte]

end ProjectiveTwistorEinsteinGerms.Cards
