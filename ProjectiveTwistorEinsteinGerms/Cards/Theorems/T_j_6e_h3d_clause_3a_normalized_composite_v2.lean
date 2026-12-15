module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_normalized_paste_v2


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- J.6, composition for one choice of β at each rooted object.
The incoming arrow varies after both moving windows have been chosen.
Keep the original S2 composite, both actual squares and the canonical
affine composition law. Realize the two mixed paths and compare them
by the unique normalized isomorphism on an actual common refinement. -/
def T_j_6e_h3d_clause_3a_normalized_composite_v2 : Prop :=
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
         -- Uniform δ₂ > 0 chosen from (O₃, B₃, O₂, B₂, g) BEFORE O₁, root₁, f!
         ∃ δ₂ > 0, δ₂ ≤ B₂.data.ρ_O ∧
           ∀ {ι₁ α₁ σ₁ σ₂ α₂' α₃'' : Type}
             [Fintype ι₁] [Fintype α₁] [Fintype σ₁] [Fintype σ₂] [Fintype α₂'] [Fintype α₃'']
             (O₁ : IndependentOperatorTuple ι₁)
             (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
             (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
             (f : OpPhysicalComparison ι₁ ι₂)
             (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
             (oldO₃_x3 : H4OriginalRootAtEndpointV1 (α := α₃'') O₃ (g.affHom.base (f.affHom.base 0)))
             {r1f : MPt → ι₁ → H3ModQ → Prop} {r2f : MPt → ι₂ → H3ModQ → Prop}
             (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₁) (fun _ : MPt => O₁)
               (fun _ => (0 : MPt)) r1f)
             (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂)
               (fun _ => f.affHom.base 0) r2f),
             let B₁ := β Λ O₁ root₁ hO₁
             let M₁ := Can Λ B₁.gE B₁.hgE
             let x₂ : MPt := f.affHom.base 0
             let x₃ : MPt := g.affHom.base x₂
             let C_O₁ := opToCalibratedAffine O₁
             let C_O₂ := opToCalibratedAffine O₂
             let C_O₃ := opToCalibratedAffine O₃
             let C_Q₁ := opToCalibratedAffine M₁.Q_can
             let C_Q₂ := opToCalibratedAffine M₂.Q_can
             let C_Q₃ := opToCalibratedAffine M₃.Q_can
             M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) δ₂ →
             j6eRootSliceAnchoredTo root₁ C1_f →
             j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
             IsRootedOpPhysicalComparisonV1 O₁ O₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
               f C1_f C2_f →
             ∃ (K_gf : FullSpinGroup.Spin)
               (h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can))
               (h_CanRg : CalibratedAffineHom (Fin M₂.n_can) (Fin M₃.n_can))
               (h_CanRgf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₃.n_can))
               (h0₁ : (0 : MPt) ∈ M₁.W_can) (h0₂ : (0 : MPt) ∈ M₂.W_can)
               (hx₂ : B₂.data.h_beta.base x₂ ∈ M₂.W_can)
               (hy₃ : B₃.data.h_beta.base y₃ ∈ M₃.W_can)
               (hx₂_0 : x₂ ∈ M₂.W_can) (hy₃_0 : y₃ ∈ M₃.W_can) (hx₃ : x₃ ∈ M₃.W_can),
               -- Exact §8.3 double-shift spin K_gf shared by O-side and Can-side
               IsArrowComposite M₃.hN_can B₃.data.ρ_O M₃.E_can
                 (M₃.ψ_can y₃) g.spin (M₂.ψ_can x₂) f.spin (M₃.ψ_can x₃) K_gf ∧
               h_CanRf.base = f.affHom.base ∧
               h_CanRg.base = g.affHom.base ∧
               h_CanRgf.base = (fun u => g.affHom.base (f.affHom.base u)) ∧
               -- Left square (O₁ → O₂) and right square (O₂ → O₃) use THE EXACT SAME B₂!
               J6eActualNaturalitySquare Λ O₁ O₂ M₁.Q_can M₂.Q_can
                 f root₁ oldO₂_x2 (M₁.oldQ_can 0 h0₁)
                 B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
                 B₁.data.h_beta B₂.data.h_beta
                 (M₂.oldQ_can (B₂.data.h_beta.base x₂) hx₂)
                 B₁.data.betaLeg B₂.data.betaLeg h_CanRf ∧
               J6eActualNaturalitySquare Λ O₂ O₃ M₂.Q_can M₃.Q_can
                 g root₂ oldO₃_y3 (M₂.oldQ_can 0 h0₂)
                 B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 B₂.data.h_beta B₃.data.h_beta
                 (M₃.oldQ_can (B₃.data.h_beta.base y₃) hy₃)
                 B₂.data.betaLeg B₃.data.betaLeg h_CanRg ∧
               -- Functoriality of Can(ℛ(-)) on full-spin physical arrows
               IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 h_CanRgf K_gf ∧
               IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 (h4CompAffHom C_Q₂ h_CanRf h_CanRg) K_gf ∧
               CalibratedAffinePhysicalArrowGermEq C_Q₁ C_Q₃
                 (h_CanRgf, K_gf) (h4CompAffHom C_Q₂ h_CanRf h_CanRg, K_gf) ∧
               CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₃
                 (h4CompAffHom C_O₃ (h4CompAffHom C_O₂ f.affHom g.affHom) B₃.data.h_beta, K_gf)
                 (h4CompAffHom C_Q₁ B₁.data.h_beta (h4CompAffHom C_Q₂ h_CanRf h_CanRg), K_gf) ∧
               -- The same exact literal arrows are physical, not only compared as germs.
               IsCalibratedAffinePhysicalArrow C_O₁ C_O₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 (h4CompAffHom C_O₂ f.affHom g.affHom) K_gf ∧
               IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 (h4CompAffHom C_O₃ (h4CompAffHom C_O₂ f.affHom g.affHom) B₃.data.h_beta) K_gf ∧
               IsCalibratedAffinePhysicalArrow C_O₁ C_Q₃ B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can
                 (h4CompAffHom C_Q₁ B₁.data.h_beta (h4CompAffHom C_Q₂ h_CanRf h_CanRg)) K_gf ∧
               -- The same original canonical roots at the three moved endpoints.
               (M₂.oldQ_can x₂ hx₂_0).keep =
                 (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₂.Q_can.modDom x₂ i) ∧
               (M₃.oldQ_can y₃ hy₃_0).keep =
                 (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₃.Q_can.modDom y₃ i) ∧
               (M₃.oldQ_can x₃ hx₃).keep =
                 (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M₃.Q_can.modDom x₃ i) ∧
               -- The original-side S2 witness, including its unchanged rooted maps.
               let O₂_gf_pb := h4ReindexPointV1 O₂ f.affHom.base
               let g_gf_pb : CalibratedAffineHom ι₂ ι₃ :=
                 { g.affHom with base := fun u => g.affHom.base (f.affHom.base u) }
               ∃ (C2_gf_pb : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂_gf_pb)
                   (fun _ => (0 : MPt)) (fun _ j q => r2f x₂ j q))
                 (k_gf_x3 : ℕ)
                 (C3_gf_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_gf_x3) (fun _ : MPt => O₃)
                   (fun _ => x₃) (fun _ k q => ((q 0, q 1), (1 : ℂ)) ∈ O₃.modDom x₃ k))
                 (M_gf : h4HasSliceGluedModuleMapsV1 O₂_gf_pb O₃ g_gf_pb g.kOp g.TOp C2_gf_pb C3_gf_x3)
                 (m_gf n_gf : ℕ)
                 (O₁_gf : IndependentOperatorTuple (Fin m_gf))
                 (O₃_gf : IndependentOperatorTuple (Fin n_gf))
                 (p1_gf : Fin m_gf → ι₁) (p3_gf : Fin n_gf → ι₃) (mid_gf : Fin n_gf → ι₂)
                 (c_gf : OpPhysicalComparison (Fin m_gf) (Fin n_gf)),
                 let FMod_g_x3 := Classical.choose (Classical.choose_spec M_gf)
                 -- Actual S2 composite c_gf = g ∘ f (with pinned kOp, TOp, FMod & rooted germ lift)
                 (j6eTransportedRootAt C2_f C2_gf_pb ∧
                  j6eRootSliceAnchoredTo oldO₃_x3 C3_gf_x3 ∧
                  IsIndependentOperatorObjectV2 Λ O₁_gf ∧ IsIndependentOperatorObjectV2 Λ O₃_gf ∧
                  IsOpFiniteRefinementV2 O₁ O₁_gf p1_gf ∧ IsOpFiniteRefinementV2 O₃ O₃_gf p3_gf ∧
                  j6eIsAnchoredRefLift O₁ O₃ O₁_gf O₃_gf p1_gf p3_gf
                    B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can (h4CompAffHom C_O₂ f.affHom g.affHom) K_gf x₃ root₁ oldO₃_x3 c_gf ∧
                  j6eCompDomainGuard O₁ O₂ f.affHom O₂ O₃ g.affHom O₁_gf O₃_gf c_gf.affHom
                    p1_gf mid_gf mid_gf p3_gf ∧
                  (∀ a b, c_gf.kOp a b = g.kOp (mid_gf b) (p3_gf b) ∘ f.kOp (p1_gf a) (mid_gf b)) ∧
                  (∀ a1 a2 b1 b2, c_gf.TOp a1 a2 b1 b2 =
                    j6CompUnit (g.kOp (mid_gf b1) (p3_gf b1))
                      (f.TOp (p1_gf a1) (p1_gf a2) (mid_gf b1) (mid_gf b2))
                      (g.TOp (mid_gf b1) (mid_gf b2) (p3_gf b1) (p3_gf b2))) ∧
                  (∀ a b, c_gf.FMod a b = FMod_g_x3 (mid_gf b) (p3_gf b) ∘ f.FMod (p1_gf a) (mid_gf b))) ∧
                 J6eNormalizedPaste Λ O₁ O₃ M₁.Q_can M₃.Q_can root₁ (M₁.oldQ_can 0 h0₁)
                   x₃ oldO₃_x3 (M₃.oldQ_can x₃ hx₃)
                   B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can K_gf
                   (h4CompAffHom C_O₂ f.affHom g.affHom) (h4CompAffHom C_Q₂ h_CanRf h_CanRg)
                   B₁.data.h_beta B₃.data.h_beta B₁.data.betaLeg B₃.data.betaLeg
                   O₁_gf O₃_gf p1_gf p3_gf c_gf)

end ProjectiveTwistorEinsteinGerms.Cards
end
