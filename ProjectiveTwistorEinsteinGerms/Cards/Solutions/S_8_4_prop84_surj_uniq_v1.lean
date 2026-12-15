module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_prop84_surj_uniq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_cech_involution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

private theorem cechCohomologous_refl_su (m : ℤ) {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (hδ₁ : 0 < δ₁) (hρ₁ : 1 < ρ₁) (hδ₂ : 0 < δ₂) (hρ₂ : 1 < ρ₂) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min hδ₁ hδ₂, lt_min hρ₁ hρ₂,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem prop84_surjectivity
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hCech : T_8_4_cech_involution)
    (hMet : T_2_4_metric_level)
    (Λ : ℝ) (gR : RealMetricField)
    (hgR : IsMarkedRealLorentzEinsteinGerm Λ gR) :
    ∃ g : MetricField,
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsComplexificationOf g gR ∧
      restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR ∧
      ResidueFactorialPlus (germPlusRecord (Λ : ℂ) g) ∧
      ResidueFactorialMinus (germMinusRecord (Λ : ℂ) g) ∧
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ∧
      ∃ δ₀ ρ₀ : ℝ,
        IsOriginalInput (germInput (Λ : ℂ) g δ₀ ρ₀) ∧
        IsLorentzRealInput (germInput (Λ : ℂ) g δ₀ ρ₀) := by
  rcases hConj with ⟨_, _, _, _, _, _, _, _, _, _, hFwd⟩
  rcases hCech with ⟨_, _, _, _, _, _, hGermRealIff, _, _, _⟩
  obtain ⟨g, hgE, hgReal, hgComp, hres⟩ := hBridge.1 Λ gR hgR
  obtain ⟨hUp, hUm, δ₀, ρ₀, hIn⟩ := (hMet (Λ : ℂ)).2.1 g hgE
  have hRecReal := hFwd (Λ : ℂ) g hgE hgReal
  have hInReal := (hGermRealIff (Λ : ℂ) g δ₀ ρ₀ hgE hIn).mpr hRecReal.2
  exact ⟨g, hgE, hgComp, hres, hUp, hUm, hRecReal, δ₀, ρ₀, hIn, hInReal⟩

private theorem prop84_uniqueness
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hMarkUniq : T_4_1_marked_isometry_uniqueness)
    (hMet : T_2_4_metric_level)
    (Λ : ℝ) (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField)
    (hgR₁ : IsMarkedRealLorentzEinsteinGerm Λ gR₁)
    (hgR₂ : IsMarkedRealLorentzEinsteinGerm Λ gR₂)
    (hgC₁ : IsComplexificationOf g₁ gR₁)
    (hgC₂ : IsComplexificationOf g₂ gR₂) :
    (RealFixedMarkIsometric gR₁ gR₂ ↔
      germPlusRecord (Λ : ℂ) g₁ = germPlusRecord (Λ : ℂ) g₂) ∧
    (∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
      IsOriginalInput (germInput (Λ : ℂ) g₁ δ₁ ρ₁) →
      IsOriginalInput (germInput (Λ : ℂ) g₂ δ₂ ρ₂) →
      (RealFixedMarkIsometric gR₁ gR₂ ↔
        OriginalInputEquiv (germInput (Λ : ℂ) g₁ δ₁ ρ₁) (germInput (Λ : ℂ) g₂ δ₂ ρ₂))) := by
  rcases hConj with ⟨_, _, _, _, _, _, _, _, _, _, hFwd⟩
  rcases hBridge with ⟨_, _, _, hEinComp, _, _, hIsoIff⟩
  have hgE₁ : IsMarkedEinsteinGerm (Λ : ℂ) g₁ := hEinComp Λ g₁ gR₁ hgR₁ hgC₁
  have hgE₂ : IsMarkedEinsteinGerm (Λ : ℂ) g₂ := hEinComp Λ g₂ gR₂ hgR₂ hgC₂
  have hIso : RealFixedMarkIsometric gR₁ gR₂ ↔ FixedMarkIsometric g₁ g₂ :=
    hIsoIff Λ gR₁ gR₂ g₁ g₂ hgR₁ hgR₂ hgC₁ hgC₂
  have hR₁ := hFwd (Λ : ℂ) g₁ hgE₁ hgC₁.2.1
  have hR₂ := hFwd (Λ : ℂ) g₂ hgE₂ hgC₂.2.1
  constructor
  · rw [hIso]
    constructor
    · intro hF
      exact ((hMet (Λ : ℂ)).2.2.2 g₁ g₂ hgE₁ hgE₂ hF).1
    · intro hp
      have hm : germMinusRecord (Λ : ℂ) g₁ = germMinusRecord (Λ : ℂ) g₂ := by
        funext r
        rw [hR₁.2 r, hR₂.2 r, hp]
      exact hMarkUniq (Λ : ℂ) g₁ g₂ hgE₁ hgE₂ hp hm
  · intro δ₁ ρ₁ δ₂ ρ₂ hIn₁ hIn₂
    have hδ₁ : 0 < δ₁ := hIn₁.1.1
    have hρ₁ : 1 < ρ₁ := hIn₁.1.2.1
    have hδ₂ : 0 < δ₂ := hIn₂.1.1
    have hρ₂ : 1 < ρ₂ := hIn₂.1.2.1
    rw [hIso]
    constructor
    · intro hF
      obtain ⟨hp, hm⟩ := (hMet (Λ : ℂ)).2.2.2 g₁ g₂ hgE₁ hgE₂ hF
      unfold germInput
      rw [hp, hm]
      exact ⟨cechCohomologous_refl_su 2 hδ₁ hρ₁ hδ₂ hρ₂,
        cechCohomologous_refl_su (-6) hδ₁ hρ₁ hδ₂ hρ₂⟩
    · intro hEq
      exact (hMet (Λ : ℂ)).2.2.1 g₁ g₂ hgE₁ hgE₂ δ₁ ρ₁ δ₂ ρ₂ hIn₁ hIn₂ hEq

theorem S_8_4_prop84_surj_uniq_v1
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hCech : T_8_4_cech_involution)
    (hMarkUniq : T_4_1_marked_isometry_uniqueness)
    (hMet : T_2_4_metric_level) :
    T_8_4_prop84_surj_uniq :=
  ⟨prop84_surjectivity hConj hBridge hCech hMet,
   prop84_uniqueness hConj hBridge hMarkUniq hMet⟩

end ProjectiveTwistorEinsteinGerms.Cards
