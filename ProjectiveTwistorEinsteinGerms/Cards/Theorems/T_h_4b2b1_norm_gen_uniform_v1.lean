module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-! Appendix H.4, B2b1. The same two normalized generator families
carry compact uniform Gevrey bounds, including joint holomorphy in the
reverse direction. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- B2b1 generator construction with its family estimates. -/
def T_h_4b2b1_norm_gen_uniform_v1 : Prop :=
  -- (1) Normalized forward/backward module generators `u1`, `u1Inv`, joint holomorphy of `u1`,
  --     and joint piece holomorphy of `ψ1 μ (P μ)`.
  (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (Ω_1 : Set E_μ) (μ0 : E_μ) (r0 : ℝ)
      (Φ1 Φ1Inv : E_μ → F1PhasePt → F1PhasePt)
      (χ1 χ1Inv : E_μ → H3ModQ → H3ModQ) (lam1 J1 : E_μ → H3ModQ → ℂ)
      (ψ1 ψ1Inv : E_μ → F1ZSym → F1ZSym),
      IsOpen Ω_1 → μ0 ∈ Ω_1 → 0 < r0 →
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1 p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) →
      AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ1Inv p.1 p.2) (Ω_1 ×ˢ h2ConicTube 0 r0) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ1Inv p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => lam1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) →
      AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => J1 p.1 p.2) (Ω_1 ×ˢ Metric.ball (0 : H3ModQ) r0) →
      (∀ μ ∈ Ω_1, χ1 μ 0 = 0 ∧ g2JacQ (χ1 μ) 0 = 1 ∧ lam1 μ 0 = 1 ∧ J1 μ 0 = 1) →
      (∀ μ ∈ Ω_1, ∀ q ∈ Metric.ball (0 : H3ModQ) r0,
        lam1 μ q ≠ 0 ∧ J1 μ q ≠ 0 ∧ (J1 μ q) ^ 2 = (g2JacQ (χ1 μ) q).det ∧
        (χ1 μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1Inv μ (χ1 μ q) = q) ∧
        (χ1Inv μ q ∈ Metric.ball (0 : H3ModQ) r0 → χ1 μ (χ1Inv μ q) = q)) →
      (∀ μ ∈ Ω_1,
        (∀ pt ∈ h2ConicTube 0 r0,
          (Φ1 μ pt ∈ h2ConicTube 0 r0 → Φ1Inv μ (Φ1 μ pt) = pt) ∧
          (Φ1Inv μ pt ∈ h2ConicTube 0 r0 → Φ1 μ (Φ1Inv μ pt) = pt)) ∧
        (∀ pt ∈ h2ConicTube 0 r0, ∀ c : ℂ, c ≠ 0 →
          Φ1 μ (pt.1, c • pt.2) = ((Φ1 μ pt).1, c • (Φ1 μ pt).2) ∧
          Φ1Inv μ (pt.1, c • pt.2) = ((Φ1Inv μ pt).1, c • (Φ1Inv μ pt).2)) ∧
        (∀ pt ∈ h2ConicTube 0 r0, ∀ v : F1PhasePt,
          ∑ a : Fin 3, (Φ1 μ pt).2 a * (fderiv ℂ (Φ1 μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ q ∈ Metric.ball (0 : H3ModQ) r0, ∀ t : ℂ, t ≠ 0 →
          Φ1 μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1 μ q 0, χ1 μ q 1], ![lam1 μ q * t, 0, 0]) ∧
          Φ1Inv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ1Inv μ q 0, χ1Inv μ q 1], ![(lam1 μ (χ1Inv μ q))⁻¹ * t, 0, 0]))) →
      (∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1 μ) (Φ1 μ)) →
      (∀ μ ∈ Ω_1, f1IsSheafLocalOpMap (h2ConicTube 0 r0) (h2ConicTube 0 r0) (ψ1Inv μ) (Φ1Inv μ)) →
      (∀ μ ∈ Ω_1, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h2ConicTube 0 r0 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h2ConicTube 0 r0 →
        Set.MapsTo (Φ1 μ) V2 V1 → Set.MapsTo (Φ1Inv μ) V1 V2 →
        (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ1Inv μ (ψ1 μ P)) P) ∧
        (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ1 μ (ψ1Inv μ Q)) Q)) →
      (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_1 (h2ConicTube 0 r0) (fun μ => ψ1 μ (f1ZCoordY i))) →
      ∃ (Ω' : Set E_μ) (r_fin : ℝ) (u1 u1Inv : E_μ → OpModSec),
        IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_1 ∧ 0 < r_fin ∧ r_fin ≤ r0 ∧
        let V_fin : Set H3ModQ := Metric.ball (0 : H3ModQ) r_fin
        let W_fin : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_fin ∧ pt.2 ≠ 0}
        (∀ μ ∈ Ω',
          opModIsAnalytic 0 W_fin (u1 μ) ∧
          (∀ pt ∈ W_fin, opModPrincipal 0 (u1 μ) pt.1 pt.2 = J1 μ ![pt.1.1, pt.1.2]) ∧
          opModEqOn W_fin (h4GermStdModAct (ψ1 μ g1OpP0) (u1 μ)) (fun _ _ _ => 0) ∧
          (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1 μ (g1OpDq i)) (u1 μ)) (fun _ _ _ => 0)) ∧
          opModIsAnalytic 0 W_fin (u1Inv μ) ∧
          (∀ pt ∈ W_fin, opModPrincipal 0 (u1Inv μ) pt.1 pt.2 = (J1 μ (χ1Inv μ ![pt.1.1, pt.1.2]))⁻¹) ∧
          opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ g1OpP0) (u1Inv μ)) (fun _ _ _ => 0) ∧
          (∀ i : Fin 2, opModEqOn W_fin (h4GermStdModAct (ψ1Inv μ (g1OpDq i)) (u1Inv μ)) (fun _ _ _ => 0))) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × ((ℂ × ℂ) × ℂ) => u1 p.1 (-(r : ℤ)) p.2.1 p.2.2) (Ω' ×ˢ W_fin)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × H3ModPt => opModToH3Form 0 (u1Inv p.1) r p.2.1 p.2.2)
          (Ω' ×ˢ g1ConeDom V_fin)) ∧
        (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
          IsCompact K → K ⊆ g1ConeDom V_fin →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (u1 μ)) M A) ∧
        (∀ (K_μ : Set E_μ) (K : Set G1ModPt), IsCompact K_μ → K_μ ⊆ Ω' →
          IsCompact K → K ⊆ g1ConeDom V_fin →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K (fun μ => opModToH3Form 0 (u1Inv μ)) M A) ∧
        (∀ (Ω_sub : Set E_μ) (r_in : ℝ),
          IsOpen Ω_sub → μ0 ∈ Ω_sub → Ω_sub ⊆ Ω' → 0 < r_in → r_in ≤ r_fin →
          ∃ (Ω'' : Set E_μ) (r_out : ℝ),
            IsOpen Ω'' ∧ μ0 ∈ Ω'' ∧ Ω'' ⊆ Ω_sub ∧ 0 < r_out ∧ r_out ≤ r_in ∧
            (∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_out) (h2ConicTube 0 r_in)) ∧
            (∀ (m : ℤ) (P : E_μ → F1ZSym),
              h2FamilyIsAnalytic m Ω'' (h2ConicTube 0 r_in) P →
              ∀ l : ℕ, AnalyticOnNhd ℂ
                (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2)
                (Ω'' ×ˢ h2ConicTube 0 r_out))))

end ProjectiveTwistorEinsteinGerms.Cards

end
