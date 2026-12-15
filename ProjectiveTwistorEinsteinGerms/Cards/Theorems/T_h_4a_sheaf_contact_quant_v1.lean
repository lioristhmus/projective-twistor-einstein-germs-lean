module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block A2: Sheaf-Local Contact Quantization Engine and Normalized Unitary Gluing
(`T_h_4a_sheaf_contact_quant_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
sheaf-local contact quantization engine for Theorem H.4 (the v1.1 manuscript,
L4719–4726):

1. **Sheaf-local contact quantization of holomorphic Darboux contact families**:
   via `T_h_2_contact_factor_v1`, `T_f_4` Clauses (1), (5), (6c), (6e), and `T_f_8` Clause (7),
   produces `(k μ, kInv μ)` satisfying `f1IsSheafLocalOpMap` simultaneously on ALL conic open
   sub-pairs `(V_src, V_tgt)` with sheaf-local two-sided inverses, joint holomorphy, and uniform
   Gevrey-1 bounds.
2. **Sheaf-local normalized unitary gluing & uniqueness**:
   for any two sheaf-local quantizations `φ1, φ2` of the same classical symplectomorphism `Φ`
   (with sheaf-local inverse `φ1Inv`), constructs the unique jointly holomorphic normalized unitary
   unit `P` obeying `φ2 μ A = Ad(P μ) (φ1 μ A)` on every conic open sub-pair `(V_src, V_tgt)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block A2: sheaf-local contact quantization of holomorphic Darboux contact
families with two-sided sheaf-local inverses, joint holomorphy, uniform Gevrey-1 bounds, and
unique normalized unitary gluing. -/
def T_h_4a_sheaf_contact_quant_v1 : Prop :=
  -- (1) Sheaf-local contact quantization of holomorphic Darboux contact families.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (μ0 : E) (r0 : ℝ)
      (Phi PhiInv : E → H2ContactPt → H2ContactPt) (c : E → H2ContactPt → ℂ),
      IsOpen Ω_μ → μ0 ∈ Ω_μ → 0 < r0 →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      c μ0 0 ≠ 0 →
      (∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0,
        ∀ v : H2ContactPt, h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)),
        PhiInv p.1 (Phi p.1 p.2) = p.2) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0),
        Phi p.1 (PhiInv p.1 p.2) = p.2) →
      ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
        IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
        0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r0 ∧
        0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r0 ∧
        let U_src := h2ConicTube (Phi μ0 0) r_src
        let U_tgt := h2ConicTube 0 r_tgt
        let U_rev := h2ConicTube (Phi μ0 0) r_rev
        let U_inv := h2ConicTube 0 r_inv
        let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
          f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y)))
            (fun y => c μ (p9ToH2Pt y))
        let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
          f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y)))
            (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
        (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
        (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ_sym μ)) ∧
        (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
        (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
          Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (k μ P)) P) ∧
        (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (k μ (kInv μ P)) P) ∧
        (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) V_tgt V_src) →
          h2FamilyIsAnalytic m Ω' V_src P →
          h2FamilyIsAnalytic m Ω' V_tgt (fun μ => k μ (P μ))) ∧
        (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
          h2FamilyIsAnalytic m Ω' V_tgt P →
          h2FamilyIsAnalytic m Ω' V_rev (fun μ => kInv μ (P μ)))) ∧
  -- (2) Sheaf-local normalized unitary gluing & uniqueness via T_f_8 Clause (7).
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (U_src U_tgt : Set F1PhasePt)
      (Φ ΦInv : E → F1PhasePt → F1PhasePt)
      (φ1 φ1Inv φ2 : E → F1ZSym → F1ZSym),
      IsOpen Ω_μ → IsOpen U_src → f1IsConic U_src → U_src ⊆ f1ConicSector →
      IsOpen U_tgt → f1IsConic U_tgt → U_tgt ⊆ f1ConicSector →
      (∀ μ ∈ Ω_μ, ContinuousOn (Φ μ) U_tgt ∧ ContinuousOn (ΦInv μ) U_src ∧
        (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ μ (q.1, c • q.2) = ((Φ μ q).1, c • (Φ μ q).2)) ∧
        (∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 → ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
        Set.MapsTo (Φ μ) U_tgt U_src ∧ Set.MapsTo (ΦInv μ) U_src U_tgt ∧
        (∀ q ∈ U_tgt, ΦInv μ (Φ μ q) = q) ∧ (∀ z ∈ U_src, Φ μ (ΦInv μ z) = z)) →
      (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_src U_tgt (φ1 μ) (Φ μ)) →
      (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_tgt U_src (φ1Inv μ) (ΦInv μ)) →
      (∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_src U_tgt (φ2 μ) (Φ μ)) →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ U_tgt →
        ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (φ1 μ (φ1Inv μ P)) P) →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ U_src →
        ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (φ1Inv μ (φ1 μ P)) P) →
      (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => φ2 μ (φ1Inv μ (f1ZCoordY i)))) →
      ∃ P : E → F1ZSym,
        h2FamilyIsAnalytic 0 Ω_μ U_tgt P ∧
        h2FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => f1ZAdjoint 0 (P μ)) ∧
        ∀ μ ∈ Ω_μ,
          f1FirstUnitClass U_tgt (P μ) ∧
          f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
          f1ZEqOn U_tgt (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
          (∀ V_src V_tgt : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            Set.MapsTo (Φ μ) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (φ2 μ A)
                (f1ZProd m 0 (f1ZProd 0 m (P μ) (φ1 μ A)) (f1ZAdjoint 0 (P μ)))) ∧
          (∀ P' : F1ZSym,
            f1ZIsAnalytic 0 U_tgt P' → f1FirstUnitClass U_tgt P' →
            f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
            (∀ i : Fin 3,
              f1ZEqOn U_tgt (φ2 μ (φ1Inv μ (f1ZCoordY i)))
                (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1ZAdjoint 0 P'))) →
            f1ZEqOn U_tgt P' (P μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
