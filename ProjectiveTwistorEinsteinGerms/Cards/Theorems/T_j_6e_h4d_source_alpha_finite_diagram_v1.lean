module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4d: Clause (4a.3) of `T_j_6e_shared_beta_naturality_v1` verbatim for any valid germ-invariant `Can` and valid `β`: simultaneous finite source-side diagram naturality for `v ↦ α v = Can(η v) ∘ β(O v)`, across all `Λ : ℂ`. -/
def T_j_6e_h4d_source_alpha_finite_diagram_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ (Λ : ℂ) (gE : MetricField) (hgE : IsMarkedEinsteinGerm Λ gE),
        IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
        (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
        g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
    (∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    (∀ (Λ : ℂ) {V E : Type} [Fintype V] [Fintype E]
          (src tgt : E → V)
          (ι : V → Type) [∀ v : V, Fintype (ι v)]
          (α_r : V → Type) [∀ v : V, Fintype (α_r v)]
          (O : ∀ v : V, IndependentOperatorTuple (ι v))
          (root : ∀ v : V, H4OriginalRootAtEndpointV1 (α := α_r v) (O v) 0)
          (hO : ∀ v : V, IsIndependentOperatorObjectV2 Λ (O v))
          (g : V → MetricField) (hg : ∀ v : V, IsMarkedEinsteinGerm Λ (g v))
          (η : V → MPt → MPt)
          (h_CanEta : ∀ v : V, CalibratedAffineHom
            (Fin (Can Λ (β Λ (O v) (root v) (hO v)).gE (β Λ (O v) (root v) (hO v)).hgE).n_can)
            (Fin (Can Λ (g v) (hg v)).n_can))
          (h_CanEtaInv : ∀ v : V, CalibratedAffineHom
            (Fin (Can Λ (g v) (hg v)).n_can)
            (Fin (Can Λ (β Λ (O v) (root v) (hO v)).gE (β Λ (O v) (root v) (hO v)).hgE).n_can))
          (h_alpha : ∀ v : V, CalibratedAffineHom (ι v) (Fin (Can Λ (g v) (hg v)).n_can))
          (h_alphaInv : ∀ v : V, CalibratedAffineHom (Fin (Can Λ (g v) (hg v)).n_can) (ι v))
          (alphaLeg : ∀ v : V, J6eFixedMarkLegData Λ (O v) (Can Λ (g v) (hg v)).Q_can),
        let B : ∀ v : V, J6eObjectBetaEntry Λ (O v) (root v) Can :=
          fun v => β Λ (O v) (root v) (hO v)
        let M_r : V → J6eCanonicalModelData Λ := fun v => Can Λ (B v).gE (B v).hgE
        let M_g : V → J6eCanonicalModelData Λ := fun v => Can Λ (g v) (hg v)
        (∀ v : V,
          IsFixedMarkIsometryVia (η v) (B v).gE (g v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_r v).Q_can)
            (opToCalibratedAffine (M_g v).Q_can) (h_CanEta v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_g v).Q_can)
            (opToCalibratedAffine (M_r v).Q_can) (h_CanEtaInv v) ∧
          (h_CanEta v).base =ᶠ[𝓝 (0 : MPt)] (η v) ∧
          ((h_CanEtaInv v).base ∘ (h_CanEta v).base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine (M_r v).Q_can)
            (opToCalibratedAffine (M_r v).Q_can)
            (h4CompAffHom (opToCalibratedAffine (M_g v).Q_can) (h_CanEta v) (h_CanEtaInv v))
            (idCalibratedAffineHom (opToCalibratedAffine (M_r v).Q_can)) ∧
          h_alpha v = h4CompAffHom (opToCalibratedAffine (M_r v).Q_can) (B v).data.h_beta (h_CanEta v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (O v))
            (opToCalibratedAffine (M_g v).Q_can) (h_alpha v) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine (M_g v).Q_can)
            (opToCalibratedAffine (O v)) (h_alphaInv v) ∧
          ∃ h0_g : (0 : MPt) ∈ (M_g v).W_can,
            IsValidJ6eFixedMarkLegData Λ (O v) (M_g v).Q_can (h_alpha v) (h_alphaInv v)
              (root v) ((M_g v).oldQ_can 0 h0_g) (alphaLeg v)) →
        ∃ (ρ_g δ_src_diag : V → ℝ),
          (∀ v : V, 0 < ρ_g v ∧ ρ_g v ≤ (M_g v).ρ_can ∧ 0 < δ_src_diag v ∧ δ_src_diag v ≤ (B v).data.ρ_O) ∧
          ∀ (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
            (s_e : E → FullSpinGroup.Spin),
            (∀ e : E,
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (O (tgt e)))
                ((B (tgt e)).data.ρ_O) ((M_r (tgt e)).E_can) ((M_r (tgt e)).φ_can) ((M_r (tgt e)).ψ_can)
                (h_e e) (s_e e) ∧
              (M_r (tgt e)).ψ_can ((h_e e).base 0) ∈ Metric.ball (0 : Point) (δ_src_diag (tgt e))) →
            ∃ h_CanFe : ∀ e : E,
                CalibratedAffineHom (Fin (M_g (src e)).n_can) (Fin (M_g (tgt e)).n_can),
              (∀ e : E,
                IsCalibratedAffinePhysicalArrow
                  (opToCalibratedAffine (M_g (src e)).Q_can) (opToCalibratedAffine (M_g (tgt e)).Q_can)
                  (ρ_g (tgt e)) ((M_g (tgt e)).E_can) ((M_g (tgt e)).φ_can) ((M_g (tgt e)).ψ_can)
                  (h_CanFe e) (s_e e) ∧
                (h_CanFe e).base =ᶠ[𝓝 (0 : MPt)]
                  (fun u => η (tgt e) ((h_e e).base ((h_CanEtaInv (src e)).base u))) ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (M_g (tgt e)).Q_can)
                  (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (h_alpha (tgt e)), s_e e)
                  (h4CompAffHom (opToCalibratedAffine (M_g (src e)).Q_can) (h_alpha (src e))
                    (h_CanFe e), s_e e)) ∧
              (∀ (v_s v_t : V) (k1 : ℕ)
                  (v1 : Fin (k1 + 1) → V) (e1 : Fin k1 → E)
                  (base1 : Fin (k1 + 1) → MPt → MPt) (spin1 : Fin (k1 + 1) → FullSpinGroup.Spin),
                v1 0 = v_s → v1 ⟨k1, Nat.lt_succ_self k1⟩ = v_t →
                (∀ i : Fin k1, src (e1 i) = v1 i.castSucc ∧ tgt (e1 i) = v1 i.succ) →
                base1 0 = id → spin1 0 = 1 →
                (∀ i : Fin k1,
                  base1 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1 i.castSucc u)) ∧
                  IsArrowComposite (M_r (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M_r (v1 i.succ)).E_can
                    ((M_r (v1 i.succ)).ψ_can ((h_e (e1 i)).base 0)) (s_e (e1 i))
                    ((M_r (v1 i.castSucc)).ψ_can (base1 i.castSucc 0)) (spin1 i.castSucc)
                    ((M_r (v1 i.succ)).ψ_can (base1 i.succ 0)) (spin1 i.succ)) →
                let b1 := base1 ⟨k1, Nat.lt_succ_self k1⟩
                let s1 := spin1 ⟨k1, Nat.lt_succ_self k1⟩
                (M_r v_t).ψ_can (b1 0) ∈ Metric.ball (0 : Point) (δ_src_diag v_t) →
                ∀ {α_t' γ₁ γ₂ : Type} [Fintype α_t'] [Fintype γ₁] [Fintype γ₂]
                  (c_p : OpPhysicalComparison (ι v_s) (ι v_t))
                  (oldO_t : H4OriginalRootAtEndpointV1 (α := α_t') (O v_t) (c_p.affHom.base 0))
                  {r_s : MPt → ι v_s → H3ModQ → Prop} {r_t : MPt → ι v_t → H3ModQ → Prop}
                  (Cs_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O v_s)
                    (fun _ => (0 : MPt)) r_s)
                  (Ct_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                    (fun _ => c_p.affHom.base 0) r_t),
                  c_p.affHom.base =ᶠ[𝓝 (0 : Point)] b1 → c_p.spin = s1 →
                  j6eRootSliceAnchoredTo (root v_s) Cs_p →
                  j6eRootSliceAnchoredTo oldO_t Ct_p →
                  IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                    (B v_t).data.ρ_O (M_r v_t).E_can (M_r v_t).φ_can (M_r v_t).ψ_can c_p Cs_p Ct_p →
                  ∃ (h_CanF_p : CalibratedAffineHom (Fin (M_g v_s).n_can) (Fin (M_g v_t).n_can))
                    (h0_gs : (0 : MPt) ∈ (M_g v_s).W_can)
                    (hyt : (h_alpha v_t).base (c_p.affHom.base 0) ∈ (M_g v_t).W_can),
                    h_CanF_p.base =ᶠ[𝓝 (0 : MPt)]
                      (fun u => η v_t (b1 ((h_CanEtaInv v_s).base u))) ∧
                    J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M_g v_s).Q_can (M_g v_t).Q_can
                      c_p (root v_s) oldO_t ((M_g v_s).oldQ_can 0 h0_gs)
                      (ρ_g v_t) (M_g v_t).E_can (M_g v_t).φ_can (M_g v_t).ψ_can
                      (h_alpha v_s) (h_alpha v_t)
                      ((M_g v_t).oldQ_can ((h_alpha v_t).base (c_p.affHom.base 0)) hyt)
                      (alphaLeg v_s) (alphaLeg v_t) h_CanF_p))

end ProjectiveTwistorEinsteinGerms.Cards

end
