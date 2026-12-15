module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- H.1 and H.4, with a moving angular map. A standard comparison
is specified in each fibre. The generator principal at just one
fixed angle is a nonzero analytic function of the parameters. On
each true image X of an angular neighbourhood, the inverse need
only be analytic in that fibre and satisfy the inverse laws. Both
maps then transport joint Gevrey families of all orders on pointed
product restrictions. The common reverse output lies in every X,
while the common forward input contains every X. -/
def T_9_12_moving_marked_comparison_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (μ0 : E) (V_src V_tgt : Set H3ModQ) (q0 : H3ModQ)
    (rZ_s rTh_s rZ_t rTh_t : ℝ)
    (Φ ΦInv : E → F1PhasePt → F1PhasePt)
    (χ χInv : E → H3ModQ → H3ModQ) (lam J : E → H3ModQ → ℂ)
    (ψ ψInv : E → F1ZSym → F1ZSym)
    (B BInv : E → OpModSec → OpModSec) (m : E → ℂ),
    IsOpen Ω_μ → μ0 ∈ Ω_μ →
    IsOpen V_src → IsPreconnected V_src →
    IsOpen V_tgt → IsPreconnected V_tgt → q0 ∈ V_tgt →
    0 < rZ_s → 0 < rTh_s → 0 < rZ_t → 0 < rTh_t →
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => Φ p.1 p.2)
      (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t) →
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω_μ ×ˢ V_tgt) →
    AnalyticOnNhd ℂ (fun p : E × H3ModQ => J p.1 p.2) (Ω_μ ×ˢ V_tgt) →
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
    (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
      IsOpen Δ → Δ ⊆ Ω_μ → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ Δ, Set.MapsTo (Φ μ) V2 V1) →
      h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => ψ μ (P μ))) →
    (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
      IsOpen Δ → Δ ⊆ Ω_μ → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_src rZ_s rTh_s →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_tgt rZ_t rTh_t →
      (∀ μ ∈ Δ, Set.MapsTo (ΦInv μ) V1 V2) →
      h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => ψInv μ (Q μ))) →
    AnalyticOnNhd ℂ m Ω_μ → (∀ μ ∈ Ω_μ, m μ ≠ 0) →
    (∀ μ ∈ Ω_μ,
      opModPrincipal 0 (B μ opModGen0) (q0 0,q0 1) 1 = m μ ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ V_src → IsOpen V2 → V2 ⊆ V_tgt →
        0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
        0 < rZ2 → rZ2 ≤ rZ_t → 0 < rTh2 → rTh2 ≤ rTh_t →
        MapsTo (χ μ) V2 V1 →
        MapsTo (Φ μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (ψ μ) (B μ)) ∧
      (∀ Y, IsOpen Y → Y ⊆ V_tgt →
        let X := χ μ '' Y
        (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
          opModEqOn (h1SymbolCone X) (BInv μ (B μ v)) v) ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
          opModIsAnalytic d (h1SymbolCone X) (BInv μ w) ∧
          opModEqOn (h1SymbolCone Y) (B μ (BInv μ w)) w)) →
    ∃ (Ω' : Set E) (St R Ss : Set H3ModQ),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      IsOpen St ∧ IsPreconnected St ∧ q0 ∈ St ∧ St ⊆ V_tgt ∧
      IsOpen R ∧ R ⊆ V_src ∧ IsOpen Ss ∧ χ μ0 q0 ∈ Ss ∧
      (∀ μ ∈ Ω',
        let X := χ μ '' St
        IsOpen X ∧ IsPreconnected X ∧ χ μ q0 ∈ X ∧ X ⊆ R ∧ Ss ⊆ X ∧
        MapsTo (χInv μ) X St ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
          opModIsAnalytic d (h1SymbolCone St) (B μ v) ∧
          opModEqOn (h1SymbolCone X) (BInv μ (B μ v)) v) ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone St) w →
          opModIsAnalytic d (h1SymbolCone X) (BInv μ w) ∧
          opModEqOn (h1SymbolCone St) (B μ (BInv μ w)) w) ∧
      h4JointModuleFamilyV1 Ω' St 0 (fun μ => B μ opModGen0) ∧
      h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => BInv μ opModGen0) ∧
      ∀ (Δ : Set E), IsOpen Δ → Δ ⊆ Ω' →
        (∀ d v, h4JointModuleFamilyV1 Δ R d v →
          h4JointModuleFamilyV1 Δ St d (fun μ => B μ (v μ))) ∧
        (∀ d w, h4JointModuleFamilyV1 Δ St d w →
          h4JointModuleFamilyV1 Δ Ss d (fun μ => BInv μ (w μ)))

end ProjectiveTwistorEinsteinGerms.Cards
end
