module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3e: Clause (3b) — Conditioned Finite Diagram
Naturality Sharing ONE Pre-Chosen `v ↦ β(O v)` (`T_j_6e_h3e_clause_3b_finite_diagram_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) proving **Clause (3b)** verbatim of
`T_j_6e_shared_beta_naturality_v1` for ANY valid pre-chosen `(Can, β)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3e: exact Clause (3b) — conditioned finite diagram naturality over explicit
`Fin k` directed paths sharing syntactically `v ↦ β(O v)` at every vertex `v : V`, for any valid
pre-chosen `(Can, β)` across all `Λ : ℂ`. -/
def T_j_6e_h3e_clause_3b_finite_diagram_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ gE hgE, IsValidJ6eCanonicalModelData Λ gE (Can Λ gE hgE)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
      (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    ∀ (Λ : ℂ) {V E : Type} [Fintype V] [Fintype E]
      (src tgt : E → V)
      (ι : V → Type) [∀ v : V, Fintype (ι v)]
      (α_r : V → Type) [∀ v : V, Fintype (α_r v)]
      (O : ∀ v : V, IndependentOperatorTuple (ι v))
      (root : ∀ v : V, H4OriginalRootAtEndpointV1 (α := α_r v) (O v) 0)
      (hO : ∀ v : V, IsIndependentOperatorObjectV2 Λ (O v)),
      let B : ∀ v : V, J6eObjectBetaEntry Λ (O v) (root v) Can := fun v => β Λ (O v) (root v) (hO v)
      let M : V → J6eCanonicalModelData Λ := fun v => Can Λ (B v).gE (B v).hgE
      ∃ δ_diag : V → ℝ,
        (∀ v : V, 0 < δ_diag v ∧ δ_diag v ≤ (B v).data.ρ_O) ∧
        ∀ (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
          (s_e : E → FullSpinGroup.Spin),
          (∀ e : E,
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (O (tgt e)))
              ((B (tgt e)).data.ρ_O) ((M (tgt e)).E_can) ((M (tgt e)).φ_can) ((M (tgt e)).ψ_can)
              (h_e e) (s_e e) ∧
            (M (tgt e)).ψ_can ((h_e e).base 0) ∈ Metric.ball (0 : Point) (δ_diag (tgt e))) →
          ∃ h_CanRe : ∀ e : E,
              CalibratedAffineHom (Fin (M (src e)).n_can) (Fin (M (tgt e)).n_can),
            (∀ e : E,
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine (M (src e)).Q_can) (opToCalibratedAffine (M (tgt e)).Q_can)
                ((B (tgt e)).data.ρ_O) ((M (tgt e)).E_can) ((M (tgt e)).φ_can) ((M (tgt e)).ψ_can)
                (h_CanRe e) (s_e e) ∧
              (h_CanRe e).base = (h_e e).base ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (M (tgt e)).Q_can)
                (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (B (tgt e)).data.h_beta,
                  s_e e)
                (h4CompAffHom (opToCalibratedAffine (M (src e)).Q_can) (B (src e)).data.h_beta
                  (h_CanRe e), s_e e)) ∧
            (∀ (v_s v_t : V) (k1 k2 : ℕ)
                (v1 : Fin (k1 + 1) → V) (e1 : Fin k1 → E)
                (base1 : Fin (k1 + 1) → MPt → MPt) (spin1 : Fin (k1 + 1) → FullSpinGroup.Spin)
                (v2 : Fin (k2 + 1) → V) (e2 : Fin k2 → E)
                (base2 : Fin (k2 + 1) → MPt → MPt) (spin2 : Fin (k2 + 1) → FullSpinGroup.Spin),
              v1 0 = v_s → v1 ⟨k1, Nat.lt_succ_self k1⟩ = v_t →
              (∀ i : Fin k1, src (e1 i) = v1 i.castSucc ∧ tgt (e1 i) = v1 i.succ) →
              base1 0 = id → spin1 0 = 1 →
              (∀ i : Fin k1,
                base1 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1 i.castSucc u)) ∧
                IsArrowComposite (M (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M (v1 i.succ)).E_can
                  ((M (v1 i.succ)).ψ_can ((h_e (e1 i)).base 0)) (s_e (e1 i))
                  ((M (v1 i.castSucc)).ψ_can (base1 i.castSucc 0)) (spin1 i.castSucc)
                  ((M (v1 i.succ)).ψ_can (base1 i.succ 0)) (spin1 i.succ)) →
              v2 0 = v_s → v2 ⟨k2, Nat.lt_succ_self k2⟩ = v_t →
              (∀ i : Fin k2, src (e2 i) = v2 i.castSucc ∧ tgt (e2 i) = v2 i.succ) →
              base2 0 = id → spin2 0 = 1 →
              (∀ i : Fin k2,
                base2 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e2 i)).base (base2 i.castSucc u)) ∧
                IsArrowComposite (M (v2 i.succ)).hN_can (B (v2 i.succ)).data.ρ_O (M (v2 i.succ)).E_can
                  ((M (v2 i.succ)).ψ_can ((h_e (e2 i)).base 0)) (s_e (e2 i))
                  ((M (v2 i.castSucc)).ψ_can (base2 i.castSucc 0)) (spin2 i.castSucc)
                  ((M (v2 i.succ)).ψ_can (base2 i.succ 0)) (spin2 i.succ)) →
              let b1 := base1 ⟨k1, Nat.lt_succ_self k1⟩
              let s1 := spin1 ⟨k1, Nat.lt_succ_self k1⟩
              let b2 := base2 ⟨k2, Nat.lt_succ_self k2⟩
              let s2 := spin2 ⟨k2, Nat.lt_succ_self k2⟩
              ((∀ (base1' : Fin (k1 + 1) → MPt → MPt) (spin1' : Fin (k1 + 1) → FullSpinGroup.Spin),
                  base1' 0 = id → spin1' 0 = 1 →
                  (∀ i : Fin k1,
                    base1' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_CanRe (e1 i)).base (base1' i.castSucc u)) ∧
                    IsArrowComposite (M (v1 i.succ)).hN_can (B (v1 i.succ)).data.ρ_O (M (v1 i.succ)).E_can
                      ((M (v1 i.succ)).ψ_can ((h_CanRe (e1 i)).base 0)) (s_e (e1 i))
                      ((M (v1 i.castSucc)).ψ_can (base1' i.castSucc 0)) (spin1' i.castSucc)
                      ((M (v1 i.succ)).ψ_can (base1' i.succ 0)) (spin1' i.succ)) →
                  base1' ⟨k1, Nat.lt_succ_self k1⟩ =ᶠ[𝓝 (0 : Point)] b1 ∧
                  spin1' ⟨k1, Nat.lt_succ_self k1⟩ = s1) ∧
               (∀ (base2' : Fin (k2 + 1) → MPt → MPt) (spin2' : Fin (k2 + 1) → FullSpinGroup.Spin),
                  base2' 0 = id → spin2' 0 = 1 →
                  (∀ i : Fin k2,
                    base2' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_CanRe (e2 i)).base (base2' i.castSucc u)) ∧
                    IsArrowComposite (M (v2 i.succ)).hN_can (B (v2 i.succ)).data.ρ_O (M (v2 i.succ)).E_can
                      ((M (v2 i.succ)).ψ_can ((h_CanRe (e2 i)).base 0)) (s_e (e2 i))
                      ((M (v2 i.castSucc)).ψ_can (base2' i.castSucc 0)) (spin2' i.castSucc)
                      ((M (v2 i.succ)).ψ_can (base2' i.succ 0)) (spin2' i.succ)) →
                  base2' ⟨k2, Nat.lt_succ_self k2⟩ =ᶠ[𝓝 (0 : Point)] b2 ∧
                  spin2' ⟨k2, Nat.lt_succ_self k2⟩ = s2)) ∧
              ((M v_t).ψ_can (b1 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) →
               (M v_t).ψ_can (b2 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) →
               ∀ {α_t1 α_t2 γ₁ γ₂ : Type} [Fintype α_t1] [Fintype α_t2] [Fintype γ₁] [Fintype γ₂]
                 (c_p c_q : OpPhysicalComparison (ι v_s) (ι v_t))
                 (oldO_t1 : H4OriginalRootAtEndpointV1 (α := α_t1) (O v_t) (c_p.affHom.base 0))
                 (oldO_t2 : H4OriginalRootAtEndpointV1 (α := α_t2) (O v_t) (c_q.affHom.base 0))
                 {r_s : MPt → ι v_s → H3ModQ → Prop} {r_t : MPt → ι v_t → H3ModQ → Prop}
                 (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O v_s)
                   (fun _ => (0 : MPt)) r_s)
                 (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                   (fun _ => c_p.affHom.base 0) r_t)
                 (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v_t)
                   (fun _ => c_q.affHom.base 0) r_t),
                 c_p.affHom.base =ᶠ[𝓝 (0 : Point)] b1 → c_p.spin = s1 →
                 c_q.affHom.base =ᶠ[𝓝 (0 : Point)] b2 → c_q.spin = s2 →
                 j6eRootSliceAnchoredTo (root v_s) Cs →
                 j6eRootSliceAnchoredTo oldO_t1 Ct1 →
                 j6eRootSliceAnchoredTo oldO_t2 Ct2 →
                 (∀ h0 : c_p.affHom.base 0 = c_q.affHom.base 0, h0 ▸ Ct1 = Ct2) →
                 IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                   (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can c_p Cs Ct1 →
                 IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t)
                   (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can c_q Cs Ct2 →
                 ((b1 =ᶠ[𝓝 (0 : Point)] b2 ∧ s1 = s2) →
                   j6eUniqueCompIsoWithShadow (O v_s) (O v_t) c_p c_q ∧
                   ∃ (h_CanPath : CalibratedAffineHom (Fin (M v_s).n_can) (Fin (M v_t).n_can))
                     (h0_s : (0 : MPt) ∈ (M v_s).W_can)
                     (hxt1 : (B v_t).data.h_beta.base (c_p.affHom.base 0) ∈ (M v_t).W_can)
                     (hxt2 : (B v_t).data.h_beta.base (c_q.affHom.base 0) ∈ (M v_t).W_can),
                     h_CanPath.base =ᶠ[𝓝 (0 : MPt)] b1 ∧
                     J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M v_s).Q_can (M v_t).Q_can
                       c_p (root v_s) oldO_t1 ((M v_s).oldQ_can 0 h0_s)
                       (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can
                       (B v_s).data.h_beta (B v_t).data.h_beta
                       ((M v_t).oldQ_can ((B v_t).data.h_beta.base (c_p.affHom.base 0)) hxt1)
                       (B v_s).data.betaLeg (B v_t).data.betaLeg h_CanPath ∧
                     J6eActualNaturalitySquare Λ (O v_s) (O v_t) (M v_s).Q_can (M v_t).Q_can
                       c_q (root v_s) oldO_t2 ((M v_s).oldQ_can 0 h0_s)
                       (B v_t).data.ρ_O (M v_t).E_can (M v_t).φ_can (M v_t).ψ_can
                       (B v_s).data.h_beta (B v_t).data.h_beta
                       ((M v_t).oldQ_can ((B v_t).data.h_beta.base (c_q.affHom.base 0)) hxt2)
                       (B v_s).data.betaLeg (B v_t).data.betaLeg h_CanPath) ∧
                 (s1 ≠ s2 → ¬ OpPhysicalHomEquivV2 (O v_s) (O v_t) c_p c_q)))

end ProjectiveTwistorEinsteinGerms.Cards

end
