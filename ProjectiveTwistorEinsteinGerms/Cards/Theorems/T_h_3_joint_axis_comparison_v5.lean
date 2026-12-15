module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

/-- H.3, lines 4649 and 4678–4695. Compare two moving normalizations
of the very same original operator chart at any common incidence.
The angular map is the identity and the chosen square root is one.
The two phase maps and the two operator maps use the actual charts.
The inverse module maps preserve joint families on compatible smaller
products and on the specified nested windows. -/
def T_h_3_joint_axis_comparison_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι)
    (a b : H3JointVertexV5 (D × MPt)) (μ0 : D × MPt) (q0 : H3ModQ),
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 O i b →
    μ0 ∈ a.W → μ0 ∈ b.W → q0 ∈ a.V → q0 ∈ b.V →
    let Φ := fun μ z => b.r μ (a.f μ z)
    let ΦInv := fun μ z => a.r μ (b.f μ z)
    let ψ := fun μ P => a.up μ (b.down μ P)
    let ψInv := fun μ P => b.up μ (a.down μ P)
    let lam := fun μ (q : H3ModQ) => (Φ μ (![0,q 0,q 1], ![1,0,0])).2 0
    ∃ (Ω_μ : Set (D × MPt)) (R r : ℝ),
      let V_src := ball q0 R
      let V_tgt := ball q0 r
      IsOpen Ω_μ ∧ μ0 ∈ Ω_μ ∧ 0 < R ∧ 0 < r ∧ Ω_μ ⊆ a.W ∩ b.W ∧
      h3Tube V_tgt r r ⊆ h3Tube a.V a.z a.θ ∧
      h3Tube V_src R R ⊆ h3Tube b.V b.z b.θ ∧
      (∀ μ ∈ Ω_μ, ∀ z ∈ h3Tube V_tgt r r, a.f μ z = b.f μ (Φ μ z)) ∧
      (∀ μ ∈ Ω_μ, ∀ z ∈ h3Tube V_src R R, ΦInv μ z ∈ h3Tube V_tgt r r →
        b.f μ z = a.f μ (ΦInv μ z)) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => Φ p.1 p.2)
        (Ω_μ ×ˢ h3Tube V_tgt r r) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => ΦInv p.1 p.2)
        (Ω_μ ×ˢ h3Tube V_src R R) ∧
      AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt) ∧
      (∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt, q ∈ V_src ∧ lam μ q ≠ 0) ∧
    (∀ μ ∈ Ω_μ,
      Set.MapsTo (Φ μ) (h3Tube V_tgt r r) (h3Tube V_src R R) ∧
      (∀ pt ∈ h3Tube V_tgt r r, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube V_tgt r r, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube V_tgt r r, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, q 0, q 1], ![lam μ q * t, 0, 0]))) ∧
    (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src R R) (h3Tube V_tgt r r) (ψ μ) (Φ μ)) ∧
    (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_tgt r r) (h3Tube V_src R R) (ψInv μ) (ΦInv μ)) ∧
    (∀ μ ∈ Ω_μ, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
      Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) ∧
    (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : (D × MPt) → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
      (∀ μ ∈ B, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m B V1 P → h2FamilyIsAnalytic m B V2 (fun μ => ψ μ (P μ))) ∧
    (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : (D × MPt) → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src R R →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt r r →
      (∀ μ ∈ B, Set.MapsTo (ΦInv μ) V1 V2) →
      h2FamilyIsAnalytic m B V2 Q → h2FamilyIsAnalytic m B V1 (fun μ => ψInv μ (Q μ))) ∧
    ∃ (Ω' : Set (D × MPt)) (V_t' V_s' V₀ : Set H3ModQ) (rZ' rTh' sZ sTh ρ : ℝ)
      (τ τInv : (D × MPt) → OpModSec → OpModSec),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ q0 ∈ V_s' ∧ V_s' ⊆ V_src ∧
      0 < rZ' ∧ rZ' ≤ r ∧ 0 < rTh' ∧ rTh' ≤ r ∧
      0 < sZ ∧ sZ ≤ R ∧ 0 < sTh ∧ sTh ≤ R ∧
      IsOpen V₀ ∧ IsPreconnected V₀ ∧ q0 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
      0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
      (∀ μ ∈ Ω',
        Set.MapsTo id V_s' V_t' ∧
        Set.MapsTo (ΦInv μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
        (∀ p ∈ h3Tube V_s' sZ sTh, Φ μ (ΦInv μ p) = p) ∧
        Set.MapsTo id V₀ V_s' ∧
        Set.MapsTo (Φ μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
        (∀ pt ∈ h1SymbolCone V_t',
          opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = 1) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
          opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
          opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_src → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo id V2 V1 →
          Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
            h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo id V1 V2 →
          Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
            h4GermStdModAct h4GermStdModAct (ψInv μ) (τInv μ)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo id V2 V1 → Set.MapsTo id V1 V2 →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
          (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
        (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
          IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
          Set.MapsTo id Vk₀ Vi → Set.MapsTo id Vi₀ Vk₀ →
          ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
            opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
      (∀ B, IsOpen B → B ⊆ Ω' →
        ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ R → 0 < rTh1 → rTh1 ≤ R →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          ((∀ μ ∈ B, Set.MapsTo id V2 V1) →
            (∀ μ ∈ B, Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
            ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
              h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
          ((∀ μ ∈ B, Set.MapsTo id V1 V2) →
            (∀ μ ∈ B, Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
            ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
              h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
      (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
        h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
      (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
        h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
