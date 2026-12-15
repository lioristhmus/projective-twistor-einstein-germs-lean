module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a1a: Universal `f4FamilyIsAnalytic` Subchart Restriction for
Analytic Conic Symplectomorphism Quantizations (`T_h_4c2d_lorentz_family_subchart_quant_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given ANY jointly analytic conic symplectomorphism `(phi, phiInv)` on `Ω_big × U_tgt ↔ Ω_big × U_src`
and mutually inverse sheaf-local quantizations `(k, kInv)` on `Ω_big` for which `k μ (f1ZCoordY c)`
is `f4FamilyIsAnalytic 0 Ω_big U_tgt` (e.g. any straightening `(phi_st, phiInv_st, straight, straightInv)`
produced by `s3-3b1a`), BOTH `k` and `kInv` preserve `f4FamilyIsAnalytic` on EVERY open subchart
`Ω'' ⊆ Ω_big` and every open conic sub-pair `(V_src, V_tgt)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a1a: universal `f4FamilyIsAnalytic` subchart restriction (`Ω'' ⊆ Ω_big`) for
both `k` and `kInv` of any analytic conic symplectomorphism quantization. -/
def T_h_4c2d_lorentz_family_subchart_quant_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_big : Set E) (U_src U_tgt : Set F1PhasePt)
    (phi phiInv : E → F1PhasePt → F1PhasePt) (k kInv : E → F1ZSym → F1ZSym),
    IsOpen Ω_big →
    IsOpen U_src → f1IsConic U_src → U_src ⊆ f1ConicSector →
    IsOpen U_tgt → f1IsConic U_tgt → U_tgt ⊆ f1ConicSector →
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => phi x.1 x.2) (Ω_big ×ˢ U_tgt) →
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => phiInv x.1 x.2) (Ω_big ×ˢ U_src) →
    (∀ μ ∈ Ω_big,
      Set.MapsTo (phi μ) U_tgt U_src ∧
      (∀ q ∈ U_tgt, phiInv μ (phi μ q) = q) ∧
      (∀ z ∈ U_src, phi μ (phiInv μ z) = z) ∧
      (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → phi μ (q.1, c • q.2) = ((phi μ q).1, c • (phi μ q).2)) ∧
      (∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 → phiInv μ (z.1, c • z.2) = ((phiInv μ z).1, c • (phiInv μ z).2)) ∧
      (∀ q ∈ U_tgt, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi μ q).2 a * (fderiv ℂ (phi μ) q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
      f1IsSheafLocalOpMap U_src U_tgt (k μ) (phi μ) ∧
      f1IsSheafLocalOpMap U_tgt (U_src ∩ phiInv μ ⁻¹' U_tgt) (kInv μ) (phiInv μ) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_src ∩ phiInv μ ⁻¹' U_tgt →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (kInv μ (k μ P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ U_tgt →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (k μ (kInv μ Q)) Q)) →
    (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω_big U_tgt (fun μ => k μ (f1ZCoordY c))) →
    (∀ (Ω'' : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_big →
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      (∀ μ ∈ Ω'', Set.MapsTo (phi μ) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω'' V_src P →
      f4FamilyIsAnalytic m Ω'' V_tgt (fun μ => k μ (P μ))) ∧
    (∀ (Ω'' : Set E) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_big →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_src →
      (∀ μ ∈ Ω'', Set.MapsTo (phiInv μ) V_rev V_tgt) →
      f4FamilyIsAnalytic m Ω'' V_tgt Q →
      f4FamilyIsAnalytic m Ω'' V_rev (fun μ => kInv μ (Q μ)))

end ProjectiveTwistorEinsteinGerms.Cards

end
