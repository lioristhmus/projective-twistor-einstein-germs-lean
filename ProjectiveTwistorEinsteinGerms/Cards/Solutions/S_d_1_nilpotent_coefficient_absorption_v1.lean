module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_nilpotent_coefficient_absorption

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_d_1_nilpotent_coefficient_absorption_v1 : T_d_1_nilpotent_coefficient_absorption := by
  intro A M _ _ _ m hnil I J h
  have hpow (n : ℕ) : I ≤ J ⊔ m ^ n • I := by
    induction n with
    | zero => simpa only [pow_zero, Ideal.one_eq_top, Submodule.top_smul] using
        (le_sup_right : I ≤ J ⊔ I)
    | succ n ih =>
      calc
        I ≤ J ⊔ m ^ n • I := ih
        _ ≤ J ⊔ m ^ n • (J ⊔ m • I) := sup_le_sup_left (smul_mono_right _ h) J
        _ = J ⊔ m ^ (n + 1) • I := by
          have hJ : J ⊔ m ^ n • J = J := sup_eq_left.mpr Submodule.smul_le_right
          rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ, ← sup_assoc]
          rw [hJ]
  obtain ⟨n, hn⟩ := hnil
  simpa only [hn, Ideal.zero_eq_bot, Submodule.bot_smul, sup_bot_eq] using hpow n

end ProjectiveTwistorEinsteinGerms.Cards
