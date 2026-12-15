module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_background_einstein_weyl
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_comparison_naturality_and_root_lift

/-!
# Solution for `T_7_1_ordinary_background_einstein`

Assembles the full Proposition 7.1 milestone card directly from:
- `T_7_1_physical_scale_exists` (Block OBX),
- `T_7_1_physical_scale_unique` (germ uniqueness of `g_+` and uniqueness of `Λ`),
- `T_7_1_background_einstein_weyl` (Einstein equation `IsMarkedEinsteinGerm Λ g_+`, vanishing
  `negativeWeylSpinor`, and vanishing `germMinusRecord Λ g_+`), and
- `T_7_1_comparison_naturality_and_root_lift` (comparison naturality and unique root- and
  `κ`-calibrated bundle lift `f_L`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proof of `T_7_1_ordinary_background_einstein`. -/
theorem S_7_1_ordinary_background_einstein_v1
    (hExists : T_7_1_physical_scale_exists)
    (hUnique : T_7_1_physical_scale_unique)
    (hEinWeyl : T_7_1_background_einstein_weyl)
    (hComp : T_7_1_comparison_naturality_and_root_lift) :
    T_7_1_ordinary_background_einstein := by
  refine ⟨?_, ?_, hComp.1, hComp.2.1, hComp.2.2⟩
  · intro ι U O φ ℓ lam aK τ β κ hU
    obtain ⟨g, hg⟩ := hExists hU
    obtain ⟨hEin, hLab, hNeg, hRec⟩ := hEinWeyl hU hg
    have hg0 : g 0 = FixedTangent.metric := (hUnique.1 hU hg hg).2.1
    refine ⟨g, markScalarCurvature g / 4, hg, hLab, rfl, hg0, hEin, ?_, ?_, hNeg, hRec⟩
    · intro g' hg'
      exact (hUnique.1 hU hg' hg).1
    · intro Λ' hLab'
      exact hUnique.2 hU hLab' hLab
  · intro ι Λ U O φ ℓ lam aK τ β κ hObj
    obtain ⟨hU, hLab⟩ := hObj
    refine ⟨hExists hU, ?_⟩
    intro g hg
    obtain ⟨hEin, hLab_g, hNeg, hRec⟩ := hEinWeyl hU hg
    have hΛ_eq : Λ = markScalarCurvature g / 4 := hUnique.2 hU hLab hLab_g
    have hg0 : g 0 = FixedTangent.metric := (hUnique.1 hU hg hg).2.1
    refine ⟨hg0, hΛ_eq, ?_, ?_, ?_, ?_⟩
    · rwa [hΛ_eq]
    · intro g' hg'
      exact (hUnique.1 hU hg' hg).1
    · rwa [hΛ_eq]
    · rwa [hΛ_eq]

end ProjectiveTwistorEinsteinGerms.Cards
