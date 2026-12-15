module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
Both normalized generators are retained as joint Gevrey families.

# Appendix H.4 Block B2b: Universal Sheaf-Local `Λ_0`-Preserving Module Intertwiner
(`T_h_4b2b_universal_intertwiner_uniform_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
`T_h_4b2_intertwiner_and_witnesses_v1` Part (2a) verbatim.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2b: exact `T_h_4b2` Part (2a) (universal sheaf-local `Λ_0`-preserving
module intertwiner). -/
def T_h_4b2b_universal_intertwiner_uniform_v1 : Prop :=
  ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (Ω_μ : Set E_μ) (μ0 : E_μ) (V_src V_tgt : Set H3ModQ) (q0 : H3ModQ)
    (rZ_s rTh_s rZ_t rTh_t : ℝ)
    (Φ ΦInv : E_μ → F1PhasePt → F1PhasePt)
    (χ χInv : E_μ → H3ModQ → H3ModQ) (lam J : E_μ → H3ModQ → ℂ)
    (ψ ψInv : E_μ → F1ZSym → F1ZSym),
    IsOpen Ω_μ → μ0 ∈ Ω_μ →
    IsOpen V_src → IsPreconnected V_src →
    IsOpen V_tgt → IsPreconnected V_tgt → q0 ∈ V_tgt →
    0 < rZ_s → 0 < rTh_s → 0 < rZ_t → 0 < rTh_t →
    AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2)
      (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t) →
    AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s) →
    AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt) →
    AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src) →
    AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt) →
    AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J p.1 p.2) (Ω_μ ×ˢ V_tgt) →
    (∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt,
      χ μ q ∈ V_src ∧ χInv μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
      (J μ q) ^ 2 =
        (fderiv ℂ (fun w => χ μ w 0) q ![1, 0] * fderiv ℂ (fun w => χ μ w 1) q ![0, 1] -
         fderiv ℂ (fun w => χ μ w 0) q ![0, 1] * fderiv ℂ (fun w => χ μ w 1) q ![1, 0])) →
    (∀ μ ∈ Ω_μ,
      Set.MapsTo (Φ μ) (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
          ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) →
    (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_src rZ_s rTh_s) (h3Tube V_tgt rZ_t rTh_t) (ψ μ) (Φ μ)) →
    (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) (ψInv μ) (ΦInv μ)) →
    (∀ μ ∈ Ω_μ, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) →
    (∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E_μ → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ Ω_μ, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m Ω_μ V1 P → h2FamilyIsAnalytic m Ω_μ V2 (fun μ => ψ μ (P μ))) →
    (∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E_μ → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ Ω_μ, Set.MapsTo (ΦInv μ) V1 V2) →
      h2FamilyIsAnalytic m Ω_μ V2 Q → h2FamilyIsAnalytic m Ω_μ V1 (fun μ => ψInv μ (Q μ))) →
    ∃ (Ω' : Set E_μ) (V_t' V_s' : Set H3ModQ) (rZ' rTh' : ℝ)
      (τ τInv : E_μ → OpModSec → OpModSec),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ χ μ0 q0 ∈ V_s' ∧ V_s' ⊆ V_src ∧
      0 < rZ' ∧ rZ' ≤ rZ_t ∧ 0 < rTh' ∧ rTh' ≤ rTh_t ∧
      (∀ μ ∈ Ω', Set.MapsTo (χ μ) V_t' V_s') ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ μ) (h3Tube V_t' rZ' rTh') (h3Tube V_src rZ_s rTh_s)) ∧
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s' ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t' ∧ pt.2 ≠ 0}
      (∀ μ ∈ Ω',
        (∀ pt ∈ W_t, opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = J μ ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo (χ μ) V2 V1 →
          Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
            h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo (χInv μ) V1 V2 →
          Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
            h4GermStdModAct h4GermStdModAct (ψInv μ) (τInv μ)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo (χ μ) V2 V1 → Set.MapsTo (χInv μ) V1 V2 →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
          (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
          (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w))) ∧
      (∀ d v, opModIsAnalytic d W_s v →
        ∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × ((ℂ × ℂ) × ℂ) => τ p.1 v (d - (r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_t)) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E_μ × G1ModPt => opModToH3Form 0 (τ x.1 opModGen0) r x.2.1 x.2.2)
        (Ω' ×ˢ g1ConeDom V_t')) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E_μ × G1ModPt => opModToH3Form 0 (τInv x.1 opModGen0) r x.2.1 x.2.2)
        (Ω' ×ˢ g1ConeDom V_s')) ∧
      (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
        IsCompact K → K ⊆ g1ConeDom V_t' →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (τ μ opModGen0)) M A) ∧
      (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
        IsCompact K → K ⊆ g1ConeDom V_s' →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (τInv μ opModGen0)) M A)

end ProjectiveTwistorEinsteinGerms.Cards

end
