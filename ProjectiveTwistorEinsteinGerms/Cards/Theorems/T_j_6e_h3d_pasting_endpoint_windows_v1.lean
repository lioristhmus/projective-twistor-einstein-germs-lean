module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H3d endpoint preparation on precisely the frozen quantifier order: before selecting
`g`, choose the target radius; after choosing that very `g` but before selecting `f`,
choose the middle radius. Preserve the same beta and actual, unmodified point maps.
This supplies the prerequisite endpoint-guard data, not the pasted S2 square. -/
def T_j_6e_h3d_pasting_endpoint_windows_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    (∀ (Λ : ℂ) {ι₃ α₃ : Type} [Fintype ι₃] [Fintype α₃]
       (O₃ : IndependentOperatorTuple ι₃)
       (root₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
       (hO₃ : IsIndependentOperatorObjectV2 Λ O₃),
     let B₃ := β Λ O₃ root₃ hO₃
     let M₃ := Can Λ B₃.gE B₃.hgE
     ∃ δ₃ > 0, δ₃ ≤ B₃.data.ρ_O ∧
       ∀ {ι₂ α₂ γ₂ γ₃ α₃' : Type} [Fintype ι₂] [Fintype α₂] [Fintype γ₂] [Fintype γ₃] [Fintype α₃']
         (O₂ : IndependentOperatorTuple ι₂)
         (root₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₂ 0)
         (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
         (g : OpPhysicalComparison ι₂ ι₃)
         (oldO₃_y3 : H4OriginalRootAtEndpointV1 (α := α₃') O₃ (g.affHom.base 0))
         {r2g : MPt → ι₂ → H3ModQ → Prop} {r3g : MPt → ι₃ → H3ModQ → Prop}
         (C2_g : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂)
           (fun _ => (0 : MPt)) r2g)
         (C3_g : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O₃)
           (fun _ => g.affHom.base 0) r3g),
         let B₂ := β Λ O₂ root₂ hO₂
         let M₂ := Can Λ B₂.gE B₂.hgE
         let y₃ : MPt := g.affHom.base 0
         M₃.ψ_can y₃ ∈ Metric.ball (0 : Point) δ₃ →
         j6eRootSliceAnchoredTo root₂ C2_g →
         j6eRootSliceAnchoredTo oldO₃_y3 C3_g →
         IsRootedOpPhysicalComparisonV1 O₂ O₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can g C2_g C3_g →
         y₃ ∈ B₃.data.W_beta ∧ y₃ ∈ M₃.W_can ∧
         B₃.data.h_beta.base y₃ ∈ M₃.W_can ∧
         ∃ δ₂ > 0, δ₂ ≤ B₂.data.ρ_O ∧
           ∀ {ι₁ α₁ σ₁ σ₂ α₂' α₃'' : Type}
             [Fintype ι₁] [Fintype α₁] [Fintype σ₁] [Fintype σ₂] [Fintype α₂'] [Fintype α₃'']
             (O₁ : IndependentOperatorTuple ι₁)
             (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
             (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
             (f : OpPhysicalComparison ι₁ ι₂)
             (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
             (_oldO₃_x3 : H4OriginalRootAtEndpointV1 (α := α₃'') O₃ (g.affHom.base (f.affHom.base 0)))
             {r1f : MPt → ι₁ → H3ModQ → Prop} {r2f : MPt → ι₂ → H3ModQ → Prop}
             (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₁) (fun _ : MPt => O₁)
               (fun _ => (0 : MPt)) r1f)
             (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂)
               (fun _ => f.affHom.base 0) r2f),
             let B₁ := β Λ O₁ root₁ hO₁
             let M₁ := Can Λ B₁.gE B₁.hgE
             let x₂ : MPt := f.affHom.base 0
             let x₃ : MPt := g.affHom.base x₂
             M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ₂ →
             j6eRootSliceAnchoredTo root₁ C1_f →
             j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
             IsRootedOpPhysicalComparisonV1 O₁ O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
               f C1_f C2_f →
             (0 : MPt) ∈ M₁.W_can ∧ (0 : MPt) ∈ M₂.W_can ∧
             x₂ ∈ B₂.data.W_beta ∧ x₂ ∈ M₂.W_can ∧
             B₂.data.h_beta.base x₂ ∈ M₂.W_can ∧
             x₃ ∈ B₃.data.W_beta ∧ x₃ ∈ M₃.W_can)

end ProjectiveTwistorEinsteinGerms.Cards

end
