module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_highest_mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- `𝔪J = 0` and `J² = 0` from `Amplitude.SmallExtension`; `J`-multiplication by
`mul_highestGenerator`. -/
theorem S_5_jet_highest_mul_v1 : T_5_jet_highest_mul := by
  intro N
  have hmj : ∀ a b : JetAlgebra (N + 1), a ∈ parameterIdeal (N + 1) → b ∈ highestIdeal N →
      a * b = 0 := by
    intro a b ha hb
    have h := Ideal.mul_mem_mul ha hb
    rw [parameterIdeal_mul_highestIdeal] at h
    exact Ideal.mem_bot.mp h
  have hjj : ∀ b₁ b₂ : JetAlgebra (N + 1), b₁ ∈ highestIdeal N → b₂ ∈ highestIdeal N →
      b₁ * b₂ = 0 := by
    intro b₁ b₂ h₁ h₂
    have h := Ideal.mul_mem_mul h₁ h₂
    rw [highestIdeal_square_zero] at h
    exact Ideal.mem_bot.mp h
  refine ⟨fun a b ha hb => ⟨hmj a b ha hb, ?_⟩, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact hmj a b ha hb
  · intro c b hb
    obtain ⟨d, rfl⟩ := (mem_highestIdeal_iff N b).mp hb
    rw [mul_smul_comm, mul_highestGenerator, smul_comm]
  · intro b₁ b₂ h₁ h₂
    have h := hjj b₁ b₂ h₁ h₂
    calc (1 + b₁) * (1 + b₂) = 1 + (b₁ + b₂) + b₁ * b₂ := by ring
      _ = 1 + (b₁ + b₂) := by rw [h, add_zero]
  · intro b hb
    have h := hjj b b hb hb
    calc (1 + b) * (1 - b) = 1 - b * b := by ring
      _ = 1 := by rw [h, sub_zero]

end ProjectiveTwistorEinsteinGerms.Cards
