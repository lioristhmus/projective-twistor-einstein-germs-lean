module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2b1: Normalized `Λ_0`-Preserving Module Generators & Joint Holomorphy Toolkit
(`T_h_4b2b1_norm_gen_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out:
1. The normalized forward/backward module generator construction (`u1`, `u1Inv`) for a normalized
   `Λ_0`-preserving holomorphic quantization `(Φ1, Φ1Inv, χ1, χ1Inv, lam1, J1, ψ1, ψ1Inv)` fixing
   `(0, ![1, 0, 0])` with `Dχ1 0 = I_2`, `lam1 0 = 1`, `J1 0 = 1`, together with joint holomorphy
   of `u1` and joint piece holomorphy of `ψ1 μ (P μ)` (requiring only coordinate-family analyticity
   of `ψ1 μ (f1ZCoordY i)`).
2. Joint holomorphy of `g1Act m (P μ) (f μ)` in `(μ, q, t)`.
3. Family-analyticity preservation for `h4LinearBaseOp (M μ)` and `h2ContactTransOpLift (b μ)`,
   plus sheaf-locality of `h2ContactTransOpLift a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2b1: normalized forward/backward `Λ_0`-preserving module generators,
joint `g1Act` holomorphy, and linear/translation operator-family toolkit. -/
def T_h_4b2b1_norm_gen_v1 : Prop :=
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
        (∀ (Ω_sub : Set E_μ) (r_in : ℝ),
          IsOpen Ω_sub → μ0 ∈ Ω_sub → Ω_sub ⊆ Ω' → 0 < r_in → r_in ≤ r_fin →
          ∃ (Ω'' : Set E_μ) (r_out : ℝ),
            IsOpen Ω'' ∧ μ0 ∈ Ω'' ∧ Ω'' ⊆ Ω_sub ∧ 0 < r_out ∧ r_out ≤ r_in ∧
            (∀ μ ∈ Ω'', Set.MapsTo (Φ1 μ) (h2ConicTube 0 r_out) (h2ConicTube 0 r_in)) ∧
            (∀ (m : ℤ) (P : E_μ → F1ZSym),
              h2FamilyIsAnalytic m Ω'' (h2ConicTube 0 r_in) P →
              ∀ l : ℕ, AnalyticOnNhd ℂ
                (fun p : E_μ × F1PhasePt => ψ1 p.1 (P p.1) (m - (l : ℤ)) p.2.1 p.2.2)
                (Ω'' ×ˢ h2ConicTube 0 r_out)))) ∧
  -- (2) Joint holomorphy of `g1Act m (P μ) (f μ)` in `(μ, q, t)`.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Ω : Set E) (V : Set G1Q) (rZ rTh : ℝ) (m : ℤ)
      (P : E → F1ZSym) (f : E → G1ModForm),
      IsOpen Ω → IsOpen V → 0 < rZ → 0 < rTh →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : E × F1PhasePt => P x.1 (m - (l : ℤ)) x.2.1 x.2.2) (Ω ×ˢ g1Tube V rZ rTh)) →
      (∀ r0 : ℕ, AnalyticOnNhd ℂ
        (fun x : E × G1ModPt => f x.1 r0 x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V)) →
      ∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E × G1ModPt => g1Act m (P x.1) (f x.1) r x.2.1 x.2.2) (Ω ×ˢ g1ConeDom V)) ∧
  -- (3) Family analyticity for `h4LinearBaseOp` and `h2ContactTransOpLift`, plus sheaf-locality
  --     of `h2ContactTransOpLift`.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Ω' : Set E) (U_in U_out : Set F1PhasePt) (m : ℤ)
      (M Minv : E → Matrix (Fin 3) (Fin 3) ℂ) (P : E → F1ZSym),
      IsOpen Ω' →
      (∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => M μ i j) Ω') →
      (∀ i j : Fin 3, AnalyticOnNhd ℂ (fun μ => Minv μ i j) Ω') →
      (∀ μ ∈ Ω', (M μ)⁻¹ = Minv μ) →
      IsOpen U_out → f1IsConic U_out →
      (∀ μ ∈ Ω', ∀ q ∈ U_out, h4LinearBasePhase (M μ) q ∈ U_in) →
      h2FamilyIsAnalytic m Ω' U_in P →
      h2FamilyIsAnalytic m Ω' U_out (fun μ => h4LinearBaseOp (M μ) (P μ))) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Ω' : Set E) (U_in U_out : Set F1PhasePt) (m : ℤ)
      (b : E → H2ContactPt) (P : E → F1ZSym),
      IsOpen Ω' → AnalyticOnNhd ℂ b Ω' →
      IsOpen U_out → f1IsConic U_out →
      (∀ μ ∈ Ω', ∀ q ∈ U_out, h2ContactTransPhase (b μ) q ∈ U_in) →
      h2FamilyIsAnalytic m Ω' U_in P →
      h2FamilyIsAnalytic m Ω' U_out (fun μ => h2ContactTransOpLift (b μ) (P μ))) ∧
   (∀ (a : H2ContactPt),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (h2ContactTransOpLift a) (h2ContactTransPhase a)))

end ProjectiveTwistorEinsteinGerms.Cards

end
