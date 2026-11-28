module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_series_split_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_power_series_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_regroup
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- From `x r^n s^k ≤ M` with `s ≥ 1` to `x ≤ M (1/r)^n`. -/
theorem S_3_1_cech_series_split_family_v1.exp_bound {x M r s : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hs : 1 ≤ s) (n k : ℕ) (h : x * r ^ n * s ^ k ≤ M) : x ≤ M * r⁻¹ ^ n := by
  have h1 : x * r ^ n ≤ x * r ^ n * s ^ k :=
    le_mul_of_one_le_right (mul_nonneg hx (pow_nonneg hr.le n)) (one_le_pow₀ hs)
  have h2 : x * r ^ n ≤ M := le_trans h1 h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr n)]
  exact h2

/-- Coefficient bound for the south series in south coordinates. -/
theorem S_3_1_cech_series_split_family_v1.south_bound {b : ℕ → ℕ → ℤ → ℂ} {M r s : ℝ}
    (hM0 : 0 ≤ M) (hr : 0 < r) (hs : 1 < s)
    (hb : ∀ (k0 k1 : ℕ) (h : ℤ), ‖b k0 k1 h‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ M)
    (m : ℤ) (i : ℕ × ℕ × ℕ) :
    ‖(if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
        b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0)‖ *
      r ^ (i.1 + i.2.1) * s ^ i.2.2 ≤ M * s ^ m.toNat := by
  have hs0 : 0 ≤ s := by linarith
  split_ifs with hc
  · have hk : i.2.2 ≤ (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)).natAbs + m.toNat := by
      omega
    have e1 : s ^ i.2.2 ≤
        s ^ (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)).natAbs * s ^ m.toNat := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hs.le hk
    have hb' := hb i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ))
    have e2 := mul_le_mul_of_nonneg_left e1
      (mul_nonneg (norm_nonneg (b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ))))
        (pow_nonneg hr.le (i.1 + i.2.1)))
    refine le_trans e2 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg hs0 _)
  · rw [norm_zero, zero_mul, zero_mul]
    exact mul_nonneg hM0 (pow_nonneg hs0 _)

theorem S_3_1_cech_series_split_family_v1 (h₁ : T_3_1_cech_power_series_family)
    (h₂ : T_3_1_cech_laurent_regroup) : T_3_1_cech_series_split_family := by
  unfold T_3_1_cech_series_split_family
  intro m k T b M r s hT hM0 hr hs hbd hbb
  have hP := h₁
  unfold T_3_1_cech_power_series_family at hP
  have hR := h₂
  unfold T_3_1_cech_laurent_regroup at hR
  have hδ0 : 0 ≤ r / 2 := by linarith
  have hδ : r / 2 < r := by linarith
  have hρ0 : 0 ≤ (1 + s) / 2 := by linarith
  have hρ : (1 + s) / 2 < s := by linarith
  have hNb : ∀ t ∈ T, ∀ i : ℕ × ℕ × ℕ,
      ‖b t i.1 i.2.1 (i.2.2 : ℤ)‖ * r ^ (i.1 + i.2.1) * s ^ i.2.2 ≤ M := by
    intro t ht i
    simpa using hbb t ht i.1 i.2.1 (i.2.2 : ℤ)
  have hSd0 : ∀ i : ℕ × ℕ × ℕ, DifferentiableOn ℂ (fun t => if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
      b t i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) T := by
    intro i
    by_cases hc : m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0
    · exact (hbd _ _ _).congr (fun _ _ => ite_eq_left hc)
    · exact (differentiableOn_const (0 : ℂ)).congr (fun _ _ => ite_eq_right hc)
  obtain ⟨hNd, ⟨KN, hKN⟩, hNs⟩ := hP k T (fun t i => b t i.1 i.2.1 (i.2.2 : ℤ)) M r s
    (r / 2) ((1 + s) / 2) hT hδ0 hδ hρ0 hρ (fun i => hbd _ _ _) hNb
  obtain ⟨hSd, ⟨KS, hKS⟩, hSs⟩ := hP k T (fun t i => if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
      b t i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0)
    (M * s ^ m.toNat) r s (r / 2) ((1 + s) / 2) hT hδ0 hδ hρ0 hρ hSd0
    (fun t ht => S_3_1_cech_series_split_family_v1.south_bound hM0 hr hs (hbb t ht) m)
  let aN : (Fin k → ℂ) → CechPt → ℂ := fun t p => -(∑' i : ℕ × ℕ × ℕ,
    b t i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))
  let aS : (Fin k → ℂ) → CechPt → ℂ := fun t q => ∑' i : ℕ × ℕ × ℕ,
    (if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then b t i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) *
      (q.1 0 ^ i.1 * q.1 1 ^ i.2.1 * q.2 ^ i.2.2)
  refine ⟨fun t n a j => if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then
      b t (n - a) a (-(j : ℤ) - 1) else 0, aN, aS, ?_, hNd.neg, hSd, ?_, ?_⟩
  · unfold IsCechHoloArrayFamily
    refine ⟨hT, ?_, ?_, ?_⟩
    · intro t _
      unfold CechSupported CechSurvivingIndex
      exact fun n a j hn => ite_eq_right hn
    · refine ⟨M, r⁻¹, hM0, inv_pos.2 hr, fun t ht n a j => ?_⟩
      show ‖(if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then b t (n - a) a (-(j : ℤ) - 1) else 0)‖ ≤
        M * r⁻¹ ^ n
      split_ifs with hc
      · have h := hbb t ht (n - a) a (-(j : ℤ) - 1)
        rw [Nat.sub_add_cancel hc.1] at h
        exact S_3_1_cech_series_split_family_v1.exp_bound (norm_nonneg _) hr hs.le n _ h
      · rw [norm_zero]
        exact mul_nonneg hM0 (pow_nonneg (inv_pos.2 hr).le n)
    · intro n a j
      by_cases hc : a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2
      · exact (hbd _ _ _).congr (fun _ _ => ite_eq_left hc)
      · exact (differentiableOn_const (0 : ℂ)).congr (fun _ _ => ite_eq_right hc)
  · refine ⟨max KN KS, fun t ht p hp => ⟨?_, ?_⟩⟩
    · show ‖-(∑' i : ℕ × ℕ × ℕ,
          b t i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))‖ ≤
        max KN KS
      rw [norm_neg]
      exact le_trans (hKN t ht p hp) (le_max_left _ _)
    · exact le_trans (hKS t ht p hp) (le_max_right _ _)
  · intro t ht p hp G hG
    have hp' : (‖p.1‖ < r / 2 ∧ ‖p.2‖ < (1 + s) / 2) ∧ p.2 ≠ 0 ∧
        (‖(cechSouthCoord p).1‖ < r / 2 ∧ ‖(cechSouthCoord p).2‖ < (1 + s) / 2) := hp
    obtain ⟨hpN, h0, hpS⟩ := hp'
    have hAN := (Summable.of_norm (hNs t ht p hpN)).hasSum
    have hAS := (Summable.of_norm (hSs t ht (cechSouthCoord p) hpS)).hasSum
    have key := hR m (b t) p G _ _ h0 hG hAN hAS
    convert key using 1
    show G - (p.2 ^ m * aS t (cechSouthCoord p) - aN t p) = _
    simp only [aN, aS]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
