module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.4a1b1: Universal Sheaf-Local Darboux Extraction & Fiberwise Normalized Unitary Gluing
(`T_h_4c2d_lorentz_family_universal_darboux_gluing_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing:

1. **Universal sheaf-local Darboux extraction**: any sheaf-local operator map
   `f1IsSheafLocalOpMap D_src D_tgt φ Φ` over a homogeneous phase map `Φ` on open conic
   `D_src, D_tgt ⊆ f1ConicSector` has `AnalyticOnNhd ℂ Φ D_tgt` and extracts local analytic
   Darboux contact diffeomorphisms `(Φ_c, ΦInv_c, c_c)` at every `q0 ∈ D_tgt` (with ZERO global
   inverse `ΦInv` required).
2. **Universal fiberwise normalized unitary gluing, uniqueness, & phase-map agreement**: existence
   and uniqueness of normalized unitary intertwiners `P` between any two sheaf-local operator maps
   over the same homogeneous `Φ`, plus automatic phase-map agreement `Φ2 = Φ1` from principal symbols.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.4a1b1: universal sheaf-local Darboux extraction (no global `ΦInv` needed) and
universal fiberwise normalized unitary gluing, uniqueness, & automatic phase-map agreement. -/
def T_h_4c2d_lorentz_family_universal_darboux_gluing_v1 : Prop :=
  -- (1) Universal sheaf-local Darboux extraction (no global ΦInv needed)
  (∀ {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt},
      IsOpen D_src → f1IsConic D_src → D_src ⊆ f1ConicSector →
      IsOpen D_tgt → f1IsConic D_tgt → D_tgt ⊆ f1ConicSector →
      Set.MapsTo Φ D_tgt D_src →
      (∀ q ∈ D_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) →
      f1IsSheafLocalOpMap D_src D_tgt φ Φ →
      AnalyticOnNhd ℂ Φ D_tgt ∧
      ∀ q0 ∈ D_tgt,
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
          ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0, Φ q = f1ContactSymplect Φ_c c_c q) ∧
  -- (2) Universal fiberwise normalized unitary gluing, uniqueness, & phase-map agreement
  ((∀ {D_src D_tgt : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt},
      IsOpen D_src → f1IsConic D_src → D_src ⊆ f1ConicSector →
      IsOpen D_tgt → f1IsConic D_tgt → D_tgt ⊆ f1ConicSector →
      Set.MapsTo Φ D_tgt D_src →
      (∀ q ∈ D_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) →
      f1IsSheafLocalOpMap D_src D_tgt φ1 Φ →
      f1IsSheafLocalOpMap D_src D_tgt φ2 Φ →
      ∃ P : F1ZSym,
        g5IsNormalizedUnitary D_tgt P ∧
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
          Set.MapsTo Φ V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (φ2 A) (g5Ad P m (φ1 A))) ∧
        (∀ P' : F1ZSym,
          f1ZIsAnalytic 0 D_tgt P' → f1FirstUnitClass D_tgt P' →
          f1ZEqOn D_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
          (∀ (V_src V_tgt : Set F1PhasePt),
            IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ D_tgt →
            Set.MapsTo Φ V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A →
              f1ZEqOn V_tgt (φ2 A) (g5Ad P' m (φ1 A))) →
          f1ZEqOn D_tgt P' P)) ∧
   (∀ {D_src D_tgt : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym}
      {Φ1 Φ2 : F1PhasePt → F1PhasePt} {P : F1ZSym},
      IsOpen D_src → f1IsConic D_src → IsOpen D_tgt → f1IsConic D_tgt →
      Set.MapsTo Φ1 D_tgt D_src → Set.MapsTo Φ2 D_tgt D_src →
      f1IsSheafLocalOpMap D_src D_tgt φ1 Φ1 →
      f1IsSheafLocalOpMap D_src D_tgt φ2 Φ2 →
      g5IsNormalizedUnitary D_tgt P →
      (∀ m A, f1ZIsAnalytic m D_src A → f1ZEqOn D_tgt (φ2 A) (g5Ad P m (φ1 A))) →
      ∀ q ∈ D_tgt, Φ2 q = Φ1 q))

end ProjectiveTwistorEinsteinGerms.Cards

end
