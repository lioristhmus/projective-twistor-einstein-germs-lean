module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- On the same common analytic parent, a variable input is carried by the
given standard intertwiner. The lift uses a fixed linear phase projection;
its joint analyticity and its compact Gevrey estimates are inherited. The
same uniform estimates for the transported generator and symbol give
uniform Gevrey estimates for the resulting representative. -/
def T_h_4c2b_hom_standard_moving_uniform_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (V_s V_t : Set H3ModQ) (rZ_s rTh_s rZ_t rTh_t : ℝ)
    (ψ : E → F1ZSym → F1ZSym) (τ : E → OpModSec → OpModSec)
    (d : ℤ) (v : E → OpModSec),
    let U_s := h3Tube V_s rZ_s rTh_s
    let U_t := h3Tube V_t rZ_t rTh_t
    let W_s := h1SymbolCone V_s
    let W_t := h1SymbolCone V_t
    let P : E → F1ZSym := fun μ k y p => v μ k (y 1, y 2) (p 0)
    let u := fun μ => τ μ opModGen0
    IsOpen Ω → IsOpen V_s → IsOpen V_t → 0 < rZ_s → 0 < rTh_s → 0 < rZ_t → 0 < rTh_t →
    (∀ μ ∈ Ω, h4IsOpModSemiOn U_s W_s W_t h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ)) →
    (∀ (m : ℤ) (Q : E → F1ZSym), h2FamilyIsAnalytic m Ω U_s Q →
      h2FamilyIsAnalytic m Ω U_t (fun μ => ψ μ (Q μ))) →
    (∀ μ ∈ Ω, opModIsAnalytic d W_s (v μ)) →
    (∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × H3ModPt => opModToH3Form d (v x.1) r x.2.1 x.2.2)
      (Ω ×ˢ h3ConeDom V_s)) →
    (∀ (K : Set E) (W : Set H3ModPt), IsCompact K → K ⊆ Ω → IsCompact W → W ⊆ h3ConeDom V_s →
      ∃ M A : ℝ, h3ModHasUniformGevrey K W (fun μ => opModToH3Form d (v μ)) M A) →
    (∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × H3ModPt => opModToH3Form 0 (u x.1) r x.2.1 x.2.2)
      (Ω ×ˢ h3ConeDom V_t)) →
    (∀ (K : Set E) (W : Set H3ModPt), IsCompact K → K ⊆ Ω → IsCompact W → W ⊆ h3ConeDom V_t →
      ∃ M A : ℝ, h3ModHasUniformGevrey K W (fun μ => opModToH3Form 0 (u μ)) M A) →
    h2FamilyIsAnalytic d Ω U_s P ∧
    (∀ μ ∈ Ω, opModEqOn W_t (τ μ (v μ)) (h4GermStdModAct (ψ μ (P μ)) (u μ))) ∧
    (∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × H3ModPt => opModToH3Form d (τ x.1 (v x.1)) r x.2.1 x.2.2)
      (Ω ×ˢ h3ConeDom V_t)) ∧
    (∀ (K : Set E) (W : Set H3ModPt), IsCompact K → K ⊆ Ω → IsCompact W → W ⊆ h3ConeDom V_t →
      ∃ M A : ℝ, h3ModHasUniformGevrey K W (fun μ => opModToH3Form d (τ μ (v μ))) M A)

end ProjectiveTwistorEinsteinGerms.Cards

end
