module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Root-normalized descent on a moving overlap. The two intertwiners are
constructed, with parameters, from the operator maps. On *any* compatible
nested restrictions the very same selected intertwiner agrees with each
other normalized choice. Compositions through a third patch on those
restrictions have the full twisted module identity, in every order. -/
def T_h_3_one_parent_descent_v5 : Prop :=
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
    (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E_μ → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ B, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m B V1 P → h2FamilyIsAnalytic m B V2 (fun μ => ψ μ (P μ))) →
    (∀ B, IsOpen B → B ⊆ Ω_μ → ∀ (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E_μ → F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ B, Set.MapsTo (ΦInv μ) V1 V2) →
      h2FamilyIsAnalytic m B V2 Q → h2FamilyIsAnalytic m B V1 (fun μ => ψInv μ (Q μ))) →
    ∃ (Ω' : Set E_μ) (V_t' V_s' V₀ : Set H3ModQ) (rZ' rTh' sZ sTh ρ : ℝ)
      (τ τInv : E_μ → OpModSec → OpModSec),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧ V_t' ⊆ V_tgt ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ χ μ0 q0 ∈ V_s' ∧ V_s' ⊆ V_src ∧
      0 < rZ' ∧ rZ' ≤ rZ_t ∧ 0 < rTh' ∧ rTh' ≤ rTh_t ∧
      0 < sZ ∧ sZ ≤ rZ_s ∧ 0 < sTh ∧ sTh ≤ rTh_s ∧
      IsOpen V₀ ∧ IsPreconnected V₀ ∧ q0 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
      0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
      (∀ μ ∈ Ω',
        Set.MapsTo (χInv μ) V_s' V_t' ∧
        (∀ q ∈ V_s', χ μ (χInv μ q) = q) ∧
        Set.MapsTo (ΦInv μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
        (∀ p ∈ h3Tube V_s' sZ sTh, Φ μ (ΦInv μ p) = p) ∧
        Set.MapsTo (χ μ) V₀ V_s' ∧
        Set.MapsTo (Φ μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
        (∀ pt ∈ h1SymbolCone V_t',
          opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = J μ ![pt.1.1, pt.1.2]) ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
          opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
          opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_src → IsOpen V2 → V2 ⊆ V_t' →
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
          (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
        (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
          IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
          Set.MapsTo (χInv μ) Vk₀ Vi → Set.MapsTo (χ μ) Vi₀ Vk₀ →
          ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
            opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
      (∀ B, IsOpen B → B ⊆ Ω' →
        ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          ((∀ μ ∈ B, Set.MapsTo (χ μ) V2 V1) →
            (∀ μ ∈ B, Set.MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
            ∀ (d : ℤ) (v : E_μ → OpModSec), h4JointModuleFamilyV1 B V1 d v →
              h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
          ((∀ μ ∈ B, Set.MapsTo (χInv μ) V1 V2) →
            (∀ μ ∈ B, Set.MapsTo (ΦInv μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
            ∀ (d : ℤ) (w : E_μ → OpModSec), h4JointModuleFamilyV1 B V2 d w →
              h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
      (∀ (d : ℤ) (v : E_μ → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
        h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
      (∀ (d : ℤ) (w : E_μ → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
        h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
      (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
        (q : H3ModQ),
        let Ui := h3Tube Vi zi ti
        let Uk₀ := h3Tube Vk₀ zk₀ tk₀
        let Uk := h3Tube Vk zk tk
        let Wi₀ := h1SymbolCone Vi₀
        let Wi := h1SymbolCone Vi
        let Wk := h1SymbolCone Vk
        Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ V_src → q ∈ Vi₀ →
        zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
        zk ≤ rZ_s → tk ≤ rTh_s →
        MapsTo (χ μ) Vi Vk → MapsTo (χInv μ) Vk₀ Vi → MapsTo (χ μ) Vi₀ Vk₀ →
        MapsTo (Φ μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
        0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
        IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
        Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
        0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
        MapsTo (Φ μ) Ui Uk → MapsTo (ΦInv μ) Uk₀ Ui →
        (∀ F : OpModSec → OpModSec,
          h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct (ψ μ) F →
          opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = (J μ) q →
          ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
        (∀ (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
          (ψij ψjk : F1ZSym → F1ZSym) (τij τjk : OpModSec → OpModSec)
          (C : F1ZSym) (χij : H3ModQ → H3ModQ) (lam : ℂ) (Jij Jjk : H3ModQ → ℂ),
          let Uj := h3Tube Vj zj tj
          let Wj := h1SymbolCone Vj
          IsOpen Vj → 0 < zj → 0 < tj →
          MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
          f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
          g5IsNormalizedUnitary Ui C →
          (∀ m P, f1ZIsAnalytic m Uk P →
            f1ZEqOn Ui (ψij (ψjk P)) (g5Ad C m ((ψ μ) P))) →
          h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
          h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
          Φij (![0, q 0, q 1], ![1, 0, 0]) =
            (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
          opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
          opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
          (J μ) q = Jij q * Jjk (χij q) →
          opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = (J μ) q ∧
          ∀ d v, opModIsAnalytic d Wk v →
            opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))

end ProjectiveTwistorEinsteinGerms.Cards
end
