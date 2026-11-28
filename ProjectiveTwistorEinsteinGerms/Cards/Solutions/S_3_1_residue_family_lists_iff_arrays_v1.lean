module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family_lists_iff_arrays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_exp_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_formula
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_family_lists_iff_arrays_v1.dne (p q : ℕ) : (((Nat.factorial p * Nat.factorial q : ℕ)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))

theorem S_3_1_residue_family_lists_iff_arrays_v1 (hu : T_3_1_residue_factorial_exp_uniform) (hsupp : T_3_1_residue_encoder_supported)
    (hform : T_3_1_residue_encoder_formula) : T_3_1_residue_family_lists_iff_arrays := by
  have h := hu
  unfold T_3_1_residue_factorial_exp_uniform at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs := hsupp
  unfold T_3_1_residue_encoder_supported at hs
  obtain ⟨hsP, hsM⟩ := hs
  have hf := hform
  unfold T_3_1_residue_encoder_formula at hf
  obtain ⟨hplus, hlow, hminus⟩ := hf
  unfold T_3_1_residue_family_lists_iff_arrays
  refine ⟨fun k T U => ⟨?_, ?_⟩, fun k T U => ⟨?_, ?_⟩⟩
  · unfold IsResidueHoloPlusFamily IsCechHoloArrayFamily
    rintro ⟨hT, ⟨C, R₀, hC, hR, hb⟩, hd⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h1 C R₀ hC hR
    refine ⟨hT, fun t _ => hsP (U t), ⟨A, B, hA, hB, fun t ht => hAB (U t) (hb t ht)⟩,
      fun n a j => ?_⟩
    show DifferentiableOn ℂ (fun t => residuePlusArray (U t) n a j) T
    by_cases h4 : 4 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      have e : (fun t => residuePlusArray (U t) (r + 4) a j) = fun t =>
          residuePlusComp r (U t r) a j *
            ((((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ))⁻¹ :=
        funext fun t => by rw [hplus (U t) r a j, div_eq_mul_inv]
      rw [e]
      exact (hd r a j).mul_const _
    · have e : (fun t => residuePlusArray (U t) n a j) = fun _ => (0 : ℂ) :=
        funext fun t => hlow (U t) n a j (by omega)
      rw [e]
      exact differentiableOn_const _
  · unfold IsResidueHoloPlusFamily IsCechHoloArrayFamily
    rintro ⟨hT, _, ⟨A, B, hA, hB, hb⟩, hd⟩
    obtain ⟨C, R₀, hC, hR, hCR⟩ := h2 A B hA hB
    refine ⟨hT, ⟨C, R₀, hC, hR, fun t ht => hCR (U t) (hb t ht)⟩, fun r a j => ?_⟩
    by_cases ha : a ≤ r + 4
    · have e : (fun t => residuePlusComp r (U t r) a j) = fun t =>
          residuePlusArray (U t) (r + 4) a j *
            (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ) :=
        funext fun t => by rw [hplus (U t) r a j, div_mul_cancel₀ _ (S_3_1_residue_family_lists_iff_arrays_v1.dne _ _)]
      rw [e]
      exact (hd (r + 4) a j).mul_const _
    · have e : (fun t => residuePlusComp r (U t r) a j) = fun _ => (0 : ℂ) :=
        funext fun t => dite_eq_right (by omega)
      rw [e]
      exact differentiableOn_const _
  · unfold IsResidueHoloMinusFamily IsCechHoloArrayFamily
    rintro ⟨hT, ⟨C, R₀, hC, hR, hb⟩, hd⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h3 C R₀ hC hR
    refine ⟨hT, fun t _ => hsM (U t), ⟨A, B, hA, hB, fun t ht => hAB (U t) (hb t ht)⟩,
      fun n a j => ?_⟩
    show DifferentiableOn ℂ (fun t => residueMinusArray (U t) n a j) T
    have e : (fun t => residueMinusArray (U t) n a j) = fun t =>
        residueMinusComp n (U t n) a j *
          ((((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ))⁻¹ :=
      funext fun t => by rw [hminus (U t) n a j, div_eq_mul_inv]
    rw [e]
    exact (hd n a j).mul_const _
  · unfold IsResidueHoloMinusFamily IsCechHoloArrayFamily
    rintro ⟨hT, _, ⟨A, B, hA, hB, hb⟩, hd⟩
    obtain ⟨C, R₀, hC, hR, hCR⟩ := h4 A B hA hB
    refine ⟨hT, ⟨C, R₀, hC, hR, fun t ht => hCR (U t) (hb t ht)⟩, fun r a j => ?_⟩
    by_cases ha : a ≤ r
    · have e : (fun t => residueMinusComp r (U t r) a j) = fun t =>
          residueMinusArray (U t) r a j *
            (((Nat.factorial (r - a) * Nat.factorial a : ℕ)) : ℂ) :=
        funext fun t => by rw [hminus (U t) r a j, div_mul_cancel₀ _ (S_3_1_residue_family_lists_iff_arrays_v1.dne _ _)]
      rw [e]
      exact (hd r a j).mul_const _
    · have e : (fun t => residueMinusComp r (U t r) a j) = fun _ => (0 : ℂ) :=
        funext fun t => dite_eq_right (by omega)
      rw [e]
      exact differentiableOn_const _

end ProjectiveTwistorEinsteinGerms.Cards
