module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The same constructed H.2 quantizer and inverse on every smaller open parameter domain. -/
def T_h_4c2d_actual_same_h2_open_quantizer_v1 : Prop :=
  ∀
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (μ0 : E) (r0 : ℝ)
    (Phi PhiInv : E → H2ContactPt → H2ContactPt) (c : E → H2ContactPt → ℂ)
    (_hOΩ : IsOpen Ω_μ) (_hμ0 : μ0 ∈ Ω_μ) (_hr0 : 0 < r0)
    (_hPhi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (_hPhiInv_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2) (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0))
    (_hc_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (_hc0 : c μ0 0 ≠ 0)
    (_hPhi_cont : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v)
    (_hInvL : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)), PhiInv p.1 (Phi p.1 p.2) = p.2)
    (_hInvR : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0), Phi p.1 (PhiInv p.1 p.2) = p.2),
    ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r0 ∧
      0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r0 ∧
      let U_src := h2ConicTube (Phi μ0 0) r_src
      let U_tgt := h2ConicTube 0 r_tgt
      let U_rev := h2ConicTube (Phi μ0 0) r_rev
      let U_inv := h2ConicTube 0 r_inv
      let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
        f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => c μ (p9ToH2Pt y))
      let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
        f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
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
      (∀ (Ωs : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ωs → Ωs ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ μ ∈ Ωs, Set.MapsTo (Φ_sym μ) V_tgt V_src) →
        h2FamilyIsAnalytic m Ωs V_src P →
        h2FamilyIsAnalytic m Ωs V_tgt (fun μ => k μ (P μ))) ∧
      (∀ (Ωs : Set E) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ωs → Ωs ⊆ Ω' →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ μ ∈ Ωs, Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
        h2FamilyIsAnalytic m Ωs V_tgt P →
        h2FamilyIsAnalytic m Ωs V_rev (fun μ => kInv μ (P μ)))

end ProjectiveTwistorEinsteinGerms.Cards
end
