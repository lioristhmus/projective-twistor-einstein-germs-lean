module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_prop84_generation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_cech_involution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

private theorem cechCohomologous_refl_gen (m : ℤ) {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (hδ₁ : 0 < δ₁) (hρ₁ : 1 < ρ₁) (hδ₂ : 0 < δ₂) (hρ₂ : 1 < ρ₂) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min hδ₁ hδ₂, lt_min hρ₁ hρ₂,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem prop84_generation_from_record
    (hBridge : T_8_4_real_bridge)
    (hEquiv : T_8_4_record_reality_equiv)
    (hCech : T_8_4_cech_involution)
    (hFactReal : T_4_1_factorial_realization)
    (hMet : T_2_4_metric_level)
    (Λ : ℝ) (Up : (r : ℕ) → Spinor.FreePlus ℂ r)
    (hUp : ResidueFactorialPlus Up) :
    ∃ gR : RealMetricField, ∃ g : MetricField, ∃ ρ : ℝ,
      IsMarkedRealLorentzEinsteinGerm Λ gR ∧
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsMarkedNormalEinsteinOn (Λ : ℂ) g ρ ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      germPlusRecord (Λ : ℂ) g = Up ∧
      germMinusRecord (Λ : ℂ) g = (fun r => recordConjMinus r (Up r)) ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        IsLorentzRealInput (germInput (Λ : ℂ) g δ₀ ρ₀) := by
  rcases hEquiv with ⟨_, _, _, _, hFactPlus, _, hNormIff, _, _, _⟩
  rcases hCech with ⟨_, _, _, _, _, _, hGermRealIff, _, _, _⟩
  let Um : (r : ℕ) → Spinor.FreeMinus ℂ r := fun r => recordConjMinus r (Up r)
  have hUm : ResidueFactorialMinus Um := (hFactPlus Up).mp hUp
  obtain ⟨g, ρ, hgE, hgN, _, hgp, hgm⟩ := hFactReal Up Um (Λ : ℂ) hUp hUm
  have hRecReal : IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g)
      (germMinusRecord (Λ : ℂ) g) := by
    refine ⟨(congrFun Complex.star_def (Λ : ℂ)).trans (Complex.conj_ofReal Λ), fun r => ?_⟩
    rw [hgp, hgm]
  have hgR : IsLorentzRealGerm g := (hNormIff (Λ : ℂ) g ρ hgN).mpr hRecReal
  obtain ⟨hgRealE, hgComp⟩ := hBridge.2.1 Λ g hgE hgR
  obtain ⟨_, _, δ₀, ρ₀, hIn⟩ := (hMet (Λ : ℂ)).2.1 g hgE
  have hInReal : IsLorentzRealInput (germInput (Λ : ℂ) g δ₀ ρ₀) :=
    (hGermRealIff (Λ : ℂ) g δ₀ ρ₀ hgE hIn).mpr hRecReal.2
  exact ⟨restrictToRealMetric g, g, ρ, hgRealE, hgE, hgN, hgComp, Filter.EventuallyEq.rfl,
    hgp, hgm, δ₀, ρ₀, hIn, hInReal⟩

private theorem prop84_generation_from_input
    (hBridge : T_8_4_real_bridge)
    (hEquiv : T_8_4_record_reality_equiv)
    (hCech : T_8_4_cech_involution)
    (hFactReal : T_4_1_factorial_realization)
    (hMet : T_2_4_metric_level)
    (Λ : ℝ) (a : OriginalInputRep)
    (ha : IsLorentzRealInput a) :
    ∃ gR : RealMetricField, ∃ g : MetricField, ∃ ρ : ℝ,
      IsMarkedRealLorentzEinsteinGerm Λ gR ∧
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsMarkedNormalEinsteinOn (Λ : ℂ) g ρ ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        OriginalInputEquiv (germInput (Λ : ℂ) g δ₀ ρ₀) a := by
  rcases ha with ⟨_, Up, δ, ρ', hUp, hEnc, hEqA⟩
  obtain ⟨gR, g, ρ, hgRealE, hgE, hgN, hgComp, hres, hgp, hgm, δ₀, ρ₀, hIn, _⟩ :=
    prop84_generation_from_record hBridge hEquiv hCech hFactReal hMet Λ Up hUp
  rcases hCech with ⟨_, _, _, _, _, _, _, _, hEqSymm, hEqTrans⟩
  have hδ₀ : 0 < δ₀ := hIn.1.1
  have hρ₀ : 1 < ρ₀ := hIn.1.2.1
  have hδ : 0 < δ := hEnc.1.1
  have hρ' : 1 < ρ' := hEnc.1.2.1
  have hSame : OriginalInputEquiv (germInput (Λ : ℂ) g δ₀ ρ₀)
      ((δ, ρ', residueEncoderPlus Up),
       (δ, ρ', residueEncoderMinus (fun r => recordConjMinus r (Up r)))) := by
    unfold germInput
    rw [hgp, hgm]
    exact ⟨cechCohomologous_refl_gen 2 hδ₀ hρ₀ hδ hρ',
      cechCohomologous_refl_gen (-6) hδ₀ hρ₀ hδ hρ'⟩
  exact ⟨gR, g, ρ, hgRealE, hgE, hgN, hgComp, hres, δ₀, ρ₀, hIn,
    hEqTrans _ _ _ hSame (hEqSymm _ _ hEqA)⟩

theorem S_8_4_prop84_generation_v1
    (hBridge : T_8_4_real_bridge)
    (hEquiv : T_8_4_record_reality_equiv)
    (hCech : T_8_4_cech_involution)
    (hFactReal : T_4_1_factorial_realization)
    (hMet : T_2_4_metric_level) :
    T_8_4_prop84_generation :=
  ⟨prop84_generation_from_record hBridge hEquiv hCech hFactReal hMet,
   prop84_generation_from_input hBridge hEquiv hCech hFactReal hMet⟩

end ProjectiveTwistorEinsteinGerms.Cards
