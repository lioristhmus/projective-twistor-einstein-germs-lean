module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a1_rooted_ref_quot_char_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a2_rooted_ref_germ_inj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a3_rooted_ref_lift_exists_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a_rooted_op_quot_equiv_v1

/-!
# Solution of `T_j_6e_h3a1a_rooted_op_quot_equiv_v1`

Each rooted reference `d` carries a base calibrated-affine arrow (chosen from its stored data);
its class in `J6eQCalAff` defines the map. Well-definedness and the characterisation come from
`h3a1a1`, injectivity from `h3a1a2`, surjectivity from `h3a1a3` (with `h3a1a1`), and the
germ relation is an equivalence by germ cancellation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3a1a_germ_equiv
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι₁ ι₂ : Type}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂) :
    Equivalence (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) := by
  have hC1 := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1; have hC2 := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun q => ⟨hAffGerm.2.1.1 hC1 hC2 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩,
    fun {q1 q2} h => ⟨hAffGerm.2.1.2.1 hC1
      (fun i y j hy hIn => (q2.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) h.1, h.2.symm⟩,
    fun {q1 q2 q3} h12 h23 => ⟨hAffGerm.2.1.2.2 hC1 hC2 q2.2.2.2.2.2.2.2.1.1
      (fun i y j hy hIn => (q3.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) h12.1 h23.1, h12.2.trans h23.2⟩⟩

private lemma h3a1a_quot_exact {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b :=
  @Quotient.exact α ⟨r, hr⟩ a b h

private lemma h3a1a_baseEx {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) :
    ∃ h_base : CalibratedAffineHom ι₁ ι₂,
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h_base d.1.2.2.2.2.2.2.2.2.spin ∧
      h_base.base 0 = d.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 h_base)
          d.1.2.2.2.2.2.2.2.1, d.1.2.2.2.2.2.2.2.2.spin) := by
  exact d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def h3a1a_toCal {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) : J6eQCalAff O₁ O₂ ρ E φ ψ :=
  Quot.mk _ ⟨(Classical.choose (h3a1a_baseEx d), d.1.2.2.2.2.2.2.2.2.spin),
    (Classical.choose_spec (h3a1a_baseEx d)).1⟩

theorem S_j_6e_h3a1a_rooted_op_quot_equiv_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hA1 : T_j_6e_h3a1a1_rooted_ref_quot_char_v1)
    (hA2 : T_j_6e_h3a1a2_rooted_ref_germ_inj_v1)
    (hA3 : T_j_6e_h3a1a3_rooted_ref_lift_exists_v1) :
    T_j_6e_h3a1a_rooted_op_quot_equiv_v1 := by
  intro Λ _ _ _ _ _ _ O₁ O₂ ρ E φ ψ root₁ W₂ W_beta oldT₂ hO₁ hO₂ _ hWbeta_o hMov hFlat hIn
  have hEqCal := h3a1a_germ_equiv (ρ := ρ) (E := E) (φ := φ) (ψ := ψ) hAffGerm hO₁ hO₂
  have hChar := hA1 (ρ := ρ) (E := E) (φ := φ) (ψ := ψ) (root₁ := root₁) (oldT₂ := oldT₂) hO₁ hO₂
  have hIff : ∀ (d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) (q : J6eCalAffArrow O₁ O₂ ρ E φ ψ),
      h3a1a_toCal d = Quot.mk _ q ↔
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
          (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom (opToCalibratedAffine O₂)
            (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 q.1.1)
            d.1.2.2.2.2.2.2.2.1, q.1.2) := fun d q =>
    hChar.1 d q (Classical.choose (h3a1a_baseEx d)) (Classical.choose_spec (h3a1a_baseEx d))
  let f : J6eQRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂ → J6eQCalAff O₁ O₂ ρ E φ ψ :=
    Quot.lift h3a1a_toCal (fun d1 d2 hRel =>
      hChar.2 d1 d2 _ _ (Classical.choose_spec (h3a1a_baseEx d1))
        (Classical.choose_spec (h3a1a_baseEx d2)) hRel)
  have hBij : Function.Bijective f := by
    refine ⟨Quot.ind fun d1 => Quot.ind fun d2 h => Quot.sound ?_, Quot.ind fun q => ?_⟩
    · exact hA2 (W_beta := W_beta) hO₁ hO₂ hMov hIn d1 d2 _ _
        (Classical.choose_spec (h3a1a_baseEx d1)) (Classical.choose_spec (h3a1a_baseEx d2))
        (h3a1a_quot_exact hEqCal h)
    · have hS := hA3 (root₁ := root₁) (oldT₂ := oldT₂) hO₁ hO₂ hWbeta_o hMov hFlat hIn q
      exact Exists.elim hS (fun d hd => ⟨Quot.mk _ d, (hIff d q).mpr hd⟩)
  exact ⟨Equiv.ofBijective f hBij, hIff⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
