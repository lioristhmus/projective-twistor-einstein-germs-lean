module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Amplitude
open scoped Topology BigOperators

/-- Changing the source or target vertex windows of a fixed prescribed-frame
edge gives the same finite comparison unit on the common mapped windows.
The reverse comparison uses the same inverse reference. -/
def T_9_7_f7_edge_vertex_window_gluing_v1 : Prop :=
  ∀ (N : ℕ) (O₁ O₂ O₃ O₄ U V : Set F1PhasePt)
    (Φi Φj Ψ₁ Ψ₂ Ψ₃ Ψ₄ : ℂ → F1PhasePt → F1PhasePt)
    (t₁ t₂ t₃ t₄ : ℝ),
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
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V → U ⊆ O₁ ∩ O₂ → V ⊆ O₃ ∩ O₄ →
    ∀ (r s : F1ZSym → F1ZSym) (R₁ R₂ : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
      (B X₁ X₂ A₁ A₂ : F1JetSym N),
    f1IsLocalOpMap V U r R₁ → f1IsLocalOpMap U V s R₂ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₁)) → f1JetInIdeal N U X₁ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₂)) → f1JetInIdeal N U X₂ →
    let old := fun Ψi Ψj => f1JetProd N N N (Vtx Φi Ψi)
      (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N (Vtx Φj Ψj))))
    f1JetEqOn N U (f1JetExp N X₁) (old Ψ₁ Ψ₃) →
    f1JetEqOn N U (f1JetExp N X₂) (old Ψ₂ Ψ₄) →
    f1JetEqOn N U (f4FiniteEquivUnit N A₁ X₁) (f4FiniteEquivUnit N A₁ X₂) ∧
    f1JetEqOn N V (f4FiniteEquivUnit N A₂ (f1JetNeg N (f1JetExtend N s X₁)))
      (f4FiniteEquivUnit N A₂ (f1JetNeg N (f1JetExtend N s X₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
