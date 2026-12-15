module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_scalar_ad_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Amplitude
open scoped Topology BigOperators

/-- Two actual K5 windows have a common pair of mapped conic subwindows
on which both prescribed-frame F.7 comparison units agree. -/
def T_9_7_f7_common_actual_reference_windows_v1 : Prop :=
  ∀ (N : ℕ) (i j : K5Chart) (O₁ O₂ O₃ O₄ U₀ V₀ : Set F1PhasePt)
    (Φi Φj Ψ₁ Ψ₂ Ψ₃ Ψ₄ : ℂ → F1PhasePt → F1PhasePt)
    (t₁ t₂ t₃ t₄ : ℝ),
    let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    let S := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
    let Admits := fun (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (O : Set F1PhasePt) (t : ℝ) =>
      IsOpen O ∧ f1IsConic O ∧ 0 < t ∧
      (∀ a ∈ ball (0 : ℂ) t, ∀ v ∈ O, Ψ a (Φ a v) = v ∧ Φ a (Ψ a v) = v) ∧
      (∀ v ∈ O, Ψ 0 v = v ∧ ContinuousAt (fun a : ℂ => Ψ a v) 0)
    let Vtx := fun (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) =>
      f4FiniteFundUnit N (fun r => f1OfDrop 1 (f1SkewLift (fun w =>
        ampTaylorCoeff (fun a => -∑ k : Fin 3, (Φ a (Ψ a w)).2 k *
          (fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (a, Ψ a w) (1,0)).1 k) r)))
    Admits Φi Ψ₁ O₁ t₁ → Admits Φi Ψ₂ O₂ t₂ →
    Admits Φj Ψ₃ O₃ t₃ → Admits Φj Ψ₄ O₄ t₄ →
    IsOpen U₀ → f1IsConic U₀ → IsOpen V₀ → f1IsConic V₀ →
    U₀ ⊆ f1ConicSector → V₀ ⊆ f1ConicSector → U₀ ⊆ O₁ ∩ O₂ → V₀ ⊆ O₃ ∩ O₄ →
    (∀ q ∈ U₀, R q ∈ V₀ → S (R q) = q) → (∀ q ∈ V₀, S q ∈ U₀ → R (S q) = q) →
    ∀ q ∈ U₀, R q ∈ V₀ →
    ∀ (B X₁ X₂ A₁ A₂ : F1JetSym N),
    (∀ n ≤ N, f1ZIsAnalytic 1 U₀ (f1JetCoeff N n X₁)) → f1JetInIdeal N U₀ X₁ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U₀ (f1JetCoeff N n X₂)) → f1JetInIdeal N U₀ X₂ →
    let r := h5K5RefOp i j
    let s := h5K5RefOp j i
    let old := fun Ψi Ψj => f1JetProd N N N (Vtx Φi Ψi)
      (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N (Vtx Φj Ψj))))
    f1JetEqOn N U₀ (f1JetExp N X₁) (old Ψ₁ Ψ₃) →
    f1JetEqOn N U₀ (f1JetExp N X₂) (old Ψ₂ Ψ₄) →
    ∃ (U V : Set F1PhasePt),
      IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧ IsOpen V ∧ f1IsConic V ∧ R q ∈ V ∧ V ⊆ V₀ ∧
      MapsTo R U V ∧ MapsTo S V U ∧
      f1JetEqOn N U (f4FiniteEquivUnit N A₁ X₁) (f4FiniteEquivUnit N A₁ X₂) ∧
      f1JetEqOn N V (f4FiniteEquivUnit N A₂ (f1JetNeg N (f1JetExtend N s X₁)))
        (f4FiniteEquivUnit N A₂ (f1JetNeg N (f1JetExtend N s X₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
