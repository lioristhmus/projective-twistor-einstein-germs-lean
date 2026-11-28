module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_form_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family_lists_iff_arrays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_arrays_bijective
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_family_v1.transfer (m : ℤ) (k : ℕ) (T : Set (Fin k → ℂ))
    (c c' : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ) (hcc : ∀ t ∈ T, c' t = c t)
    (hc : IsCechHoloArrayFamily m k T c) : IsCechHoloArrayFamily m k T c' := by
  obtain ⟨hT, hsupp, ⟨A, B, hA, hB, hbd⟩, hd⟩ := hc
  refine ⟨hT, fun t ht => ?_, ⟨A, B, hA, hB, fun t ht n a j => ?_⟩, fun n a j => ?_⟩
  · rw [hcc t ht]
    exact hsupp t ht
  · rw [hcc t ht]
    exact hbd t ht n a j
  · refine DifferentiableOn.congr (hd n a j) (fun t ht => ?_)
    show c' t n a j = c t n a j
    rw [hcc t ht]

theorem S_3_1_residue_family_v1 (h₁ : T_3_1_cech_normal_form_family)
    (h₂ : T_3_1_residue_family_lists_iff_arrays)
    (h₃ : T_3_1_residue_encoder_arrays_bijective) :
    T_3_1_residue_family := by
  unfold T_3_1_residue_family
  unfold T_3_1_cech_normal_form_family at h₁
  unfold T_3_1_residue_family_lists_iff_arrays at h₂
  unfold T_3_1_residue_encoder_arrays_bijective at h₃
  obtain ⟨_, surjP, _, surjM⟩ := h₃
  obtain ⟨eP, rP⟩ := h₁ 2 (Or.inl rfl)
  obtain ⟨eM, rM⟩ := h₁ (-6) (Or.inr rfl)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k T δ ρ F hF
    obtain ⟨δ', ρ', hδ', hρ', hle₁, hle₂, c, aN, aS, hc, hN, hS, hM, hsum⟩ :=
      eP k T δ ρ F hF
    have hex : ∀ t, ∃ V : (r : ℕ) → Spinor.FreePlus ℂ r,
        t ∈ T → residuePlusArray V = c t := by
      intro t
      by_cases ht : t ∈ T
      · obtain ⟨_, hsupp, _, _⟩ := hc
        obtain ⟨V, hV⟩ := surjP (c t) (hsupp t ht)
        exact ⟨V, fun _ => hV⟩
      · exact ⟨fun _ => 0, fun h => absurd h ht⟩
    choose U hU using hex
    have hfam : IsCechHoloArrayFamily 2 k T (fun t => residuePlusArray (U t)) :=
      S_3_1_residue_family_v1.transfer 2 k T c _ hU hc
    refine ⟨δ', ρ', hδ', hρ', hle₁, hle₂, U, aN, aS, (h₂.1 k T U).2 hfam, hN, hS, hM,
      fun t ht p hp => ?_⟩
    rw [hU t ht]
    exact hsum t ht p hp
  · intro k T U hU
    exact rP k T (fun t => residuePlusArray (U t)) ((h₂.1 k T U).1 hU)
  · intro k T δ ρ F hF
    obtain ⟨δ', ρ', hδ', hρ', hle₁, hle₂, c, aN, aS, hc, hN, hS, hM, hsum⟩ :=
      eM k T δ ρ F hF
    have hex : ∀ t, ∃ V : (r : ℕ) → Spinor.FreeMinus ℂ r,
        t ∈ T → residueMinusArray V = c t := by
      intro t
      by_cases ht : t ∈ T
      · obtain ⟨_, hsupp, _, _⟩ := hc
        obtain ⟨V, hV⟩ := surjM (c t) (hsupp t ht)
        exact ⟨V, fun _ => hV⟩
      · exact ⟨fun _ => 0, fun h => absurd h ht⟩
    choose U hU using hex
    have hfam : IsCechHoloArrayFamily (-6) k T (fun t => residueMinusArray (U t)) :=
      S_3_1_residue_family_v1.transfer (-6) k T c _ hU hc
    refine ⟨δ', ρ', hδ', hρ', hle₁, hle₂, U, aN, aS, (h₂.2 k T U).2 hfam, hN, hS, hM,
      fun t ht p hp => ?_⟩
    rw [hU t ht]
    exact hsum t ht p hp
  · intro k T U hU
    exact rM k T (fun t => residueMinusArray (U t)) ((h₂.2 k T U).1 hU)

end ProjectiveTwistorEinsteinGerms.Cards
