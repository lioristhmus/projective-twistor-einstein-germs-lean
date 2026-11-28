module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_3_taylor_coeff_bound_v1 : T_6_3_taylor_coeff_bound := by
  unfold T_6_3_taylor_coeff_bound
  intro E _ _ _ Y T M hT hd hc hb n
  have hdc : DiffContOnCl ℂ Y (Metric.ball 0 T) :=
    ⟨hd, by rw [closure_ball (0 : ℂ) hT.ne']; exact hc⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hT hdc
    (fun z hz => hb z (mem_sphere_zero_iff_norm.mp hz))
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold ampTaylorCoeff
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n Y 0‖
      ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * M / T ^ n) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hf.le)
    _ = M / T ^ n := by
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]

end ProjectiveTwistorEinsteinGerms.Cards
