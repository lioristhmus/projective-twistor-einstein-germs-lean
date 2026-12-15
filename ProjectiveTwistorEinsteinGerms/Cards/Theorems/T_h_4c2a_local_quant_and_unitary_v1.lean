module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C2a: Multivariate Holomorphic-to-Analytic Engine, `f1ZConj` Algebra Laws,
Local Darboux Contact Inversion & Quantization, and Universal Unitary Intertwiners
(`T_h_4c2a_local_quant_and_unitary_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out the
foundational analytic, conjugation, contact-quantization, and unitary-intertwiner primitives used
across Blocks C2b, C2c, and C2d of Theorem H.4.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C2a: (1) multivariate complex differentiability to analyticity and global
holomorphic 1-form vanishing on `ℙ¹`; (2) antilinear conjugation `f1ZConj` microdifferential
algebra laws; (3) local analytic inverse of Darboux contact maps on `P9Pt`; (4) shifted local
Darboux contact quantization around arbitrary `y0' ∈ P9Pt`; (5) universal uniqueness of normalized
unitary intertwiners; (6) universal existence and gluing of normalized unitary intertwiners. -/
def T_h_4c2a_local_quant_and_unitary_v1 : Prop :=
  -- (1) Multivariate DifferentiableOn ℂ → AnalyticOnNhd ℂ and global holomorphic 1-form vanishing on ℙ¹.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (U : Set E) (f : E → ℂ), IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (k : ℕ) (U : Set E) (f : E → Fin k → ℂ),
      IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U) ∧
   (∀ (f g : ℂ → ℂ), Differentiable ℂ f → Differentiable ℂ g →
      (∀ z : ℂ, z ≠ 0 → f z = -(z ^ 2)⁻¹ * g z⁻¹) → ∀ z : ℂ, f z = 0)) ∧
  -- (2) Antilinear conjugation `f1ZConj` microdifferential algebra laws.
  ((∀ (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (U : Set F1PhasePt) (P : F1ZSym),
      f1FirstUnitClass U P → f1FirstUnitClass (f1ConjPhaseSet U) (f1ZConj P)) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
        (f1ZProd m n (f1ZConj P) (f1ZConj Q))) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m U P →
      f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P))) ∧
   (∀ (D_src D_tgt : Set F1PhasePt) (psi : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt),
      f1IsSheafLocalOpMap D_src D_tgt psi Φ →
      f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
        (fun P => f1ZConj (psi (f1ZConj P)))
        (fun q => (conjVec (Φ (conjVec q.1, conjVec q.2)).1,
          conjVec (Φ (conjVec q.1, conjVec q.2)).2)))) ∧
  -- (3) Local analytic inverse of any analytic Darboux contact map on `P9Pt`.
  (∀ (U : Set P9Pt) (y0 : P9Pt) (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ),
      IsOpen U → y0 ∈ U →
      AnalyticOnNhd ℂ Φ U → AnalyticOnNhd ℂ c U → c y0 ≠ 0 →
      (∀ y ∈ U, ∀ w : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y w) = c y * p81ContactForm y w) →
      ∃ (r0 : ℝ) (ΦInv : P9Pt → P9Pt), 0 < r0 ∧
        Metric.ball y0 r0 ⊆ U ∧
        AnalyticOnNhd ℂ ΦInv (Metric.ball (Φ y0) r0) ∧
        (∀ᶠ y in 𝓝 y0, ΦInv (Φ y) = y) ∧
        (∀ᶠ z in 𝓝 (Φ y0), Φ (ΦInv z) = z)) ∧
  -- (4) Shifted local Darboux contact quantization around an arbitrary point `y0' ∈ P9Pt`.
  (∀ (y0' : P9Pt) (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
      0 < r0 →
      AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) →
      AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) →
      AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) →
      c_c y0' ≠ 0 →
      (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
        p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) →
      (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) →
      (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) →
      ∃ (r_tgt r_src_in : ℝ) (U_src : Set F1PhasePt) (k kInv : F1ZSym → F1ZSym),
        0 < r_tgt ∧ r_tgt ≤ r0 ∧ 0 < r_src_in ∧ r_src_in ≤ r0 ∧
        let U_tgt := h2ConicTube (p9ToH2Pt y0') r_tgt
        let Φ_sym := f1ContactSymplect Φ_c c_c
        let ΦInv_sym := f1ContactSymplect ΦInv_c (fun z => (c_c (ΦInv_c z))⁻¹)
        IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ f1ConicSector ∧
        h2ConicTube (p9ToH2Pt (Φ_c y0')) r_src_in ⊆ U_src ∧
        U_src ⊆ h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ∧
        ContinuousOn Φ_sym U_tgt ∧ ContinuousOn ΦInv_sym U_src ∧
        Set.MapsTo Φ_sym U_tgt U_src ∧ Set.MapsTo ΦInv_sym U_src U_tgt ∧
        (∀ q ∈ U_tgt, ΦInv_sym (Φ_sym q) = q) ∧
        (∀ z ∈ U_src, Φ_sym (ΦInv_sym z) = z) ∧
        f1IsSheafLocalOpMap U_src U_tgt k Φ_sym ∧
        f1IsSheafLocalOpMap U_tgt U_src kInv ΦInv_sym ∧
        (∀ V, IsOpen V → f1IsConic V → V ⊆ U_tgt →
          ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (k (kInv P)) P) ∧
        (∀ V, IsOpen V → f1IsConic V → V ⊆ U_src →
          ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (kInv (k P)) P)) ∧
  -- (5) Universal uniqueness of normalized unitary intertwiners over local Darboux symplectomorphisms.
  (∀ (D_src D_tgt : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt)
      (psi1 : F1ZSym → F1ZSym) (P1 P2 : F1ZSym),
      IsOpen D_src → f1IsConic D_src → D_src ⊆ f1ConicSector →
      IsOpen D_tgt → f1IsConic D_tgt → D_tgt ⊆ f1ConicSector →
      (∀ q0 ∈ D_tgt,
        let y0' := f1PhaseToContact q0
        ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
          0 < r0 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
          c_c y0' ≠ 0 ∧
          (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y0') r0 ⊆ D_tgt ∧
          h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D_src ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q) →
      f1IsSheafLocalOpMap D_src D_tgt psi1 Φ →
      f1ZIsAnalytic 0 D_tgt P1 → f1FirstUnitClass D_tgt P1 →
      f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P1) P1) f1ZOne →
      f1ZEqOn D_tgt (f1ZProd 0 0 P1 (f1ZAdjoint 0 P1)) f1ZOne →
      f1ZIsAnalytic 0 D_tgt P2 → f1FirstUnitClass D_tgt P2 →
      f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P2) P2) f1ZOne →
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt
            (f1ZProd m 0 (f1ZProd 0 m P1 (psi1 A)) (f1ZAdjoint 0 P1))
            (f1ZProd m 0 (f1ZProd 0 m P2 (psi1 A)) (f1ZAdjoint 0 P2))) →
      f1ZEqOn D_tgt P1 P2) ∧
  -- (6) Universal existence and gluing of normalized unitary intertwiners over local Darboux symplectomorphisms.
  (∀ (D_src D_tgt : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (psi1 psi2 : F1ZSym → F1ZSym),
      IsOpen D_src → f1IsConic D_src → D_src ⊆ f1ConicSector →
      IsOpen D_tgt → f1IsConic D_tgt → D_tgt ⊆ f1ConicSector →
      (∀ q0 ∈ D_tgt,
        let y0' := f1PhaseToContact q0
        ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
          0 < r0 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
          c_c y0' ≠ 0 ∧
          (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y0') r0 ⊆ D_tgt ∧
          h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ D_src ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q) →
      f1IsSheafLocalOpMap D_src D_tgt psi1 Φ →
      f1IsSheafLocalOpMap D_src D_tgt psi2 Φ →
      ∃ P : F1ZSym,
        f1ZIsAnalytic 0 D_tgt P ∧
        f1FirstUnitClass D_tgt P ∧
        f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne ∧
        f1ZEqOn D_tgt (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne ∧
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
          Set.MapsTo Φ V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (psi2 A)
              (f1ZProd m 0 (f1ZProd 0 m P (psi1 A)) (f1ZAdjoint 0 P))))

end ProjectiveTwistorEinsteinGerms.Cards

end
