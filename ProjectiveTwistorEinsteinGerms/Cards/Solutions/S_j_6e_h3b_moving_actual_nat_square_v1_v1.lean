module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b4_moving_bottom_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b_moving_actual_nat_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Helpers (Sky, Refinement Root, Germ Plumbing, Source Root Swap) -/

private lemma h3b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3b_arrow_radius_shrink {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ₁ ρ₂ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hball : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₁)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h s :=
  ⟨hArr.1, hball, hArr.2.2⟩

private lemma h3b_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3b_cal hO).1.1

private lemma h3b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h3b_cast_std {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b))
    (hS : h4RootSliceStandardAtV1 C) : h4RootSliceStandardAtV1 (h.symm ▸ C) := by
  cases h; exact hS

private lemma h3b_cast_fl {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b))
    (hF : C.flat x ((false, false), false) f1CalibratedConePt = O.coneFrame x) :
    (h.symm ▸ C).flat y ((false, false), false) f1CalibratedConePt = O.coneFrame y := by
  cases h; exact hF

private lemma h3b_cast_anc_ref {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref (h.symm ▸ old) (h.symm ▸ C) := by
  cases h; exact hA

private lemma h3b_anc_rt {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h1 h2 : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref old (h1 ▸ (h2.symm ▸ C)) := by
  cases h1; exact hA

private lemma h3b_anc_fix {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h1 h2 : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref old
      (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
        (h2.symm ▸ C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b)) x h1) := by
  cases h1; exact hA

private lemma h3b_comp_sameAt {ι κ μ α β γ : Type} [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
    {O0 : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ} {O2 : IndependentOperatorTuple μ}
    {ref1 : κ → ι} {ref2 : μ → κ} {x y : MPt} (h : y = x)
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O0) (fun _ => x)
      (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O0.modDom x i)}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom x b)}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)}
    {old1 : β → α} {old2 : γ → β}
    (hR2 : IsOpFiniteRefinementV2 O1 O2 ref2) (hNear2 : h4IsOpRefinementNear O1 O2 ref2 x)
    (hSame1 : h4SameOriginalRootSliceV1 C0 C1 old1)
    (hS : (∀ a, (h.symm ▸ C1).index (old2 a) = ref2 (C2.index a)) ∧
      (∀ a, y ∈ (h.symm ▸ C1).X (old2 a) ∧ C2.V a ⊆ (h.symm ▸ C1).V (old2 a)) ∧
      (∀ a, C2.X a = Set.univ) ∧
      (∀ a s, C2.standard a s = (h.symm ▸ C1).standard (old2 a) y) ∧
      (∀ s, C2.flat s = (h.symm ▸ C1).flat y) ∧
      (∀ a s q, (C2.line a).frame.line (s, q) = ((h.symm ▸ C1).line (old2 a)).frame.line (y, q)) ∧
      (∀ a s q, (C2.line a).frame.relativeSquare (s, q) =
        ((h.symm ▸ C1).line (old2 a)).frame.relativeSquare (y, q)) ∧
      (∀ a s, (C2.line a).frame.baseFrame s = ((h.symm ▸ C1).line (old2 a)).frame.baseFrame y) ∧
      ∀ a s (hs : s ∈ C2.X a) p (hp : p ∈ h1SymbolCone (C2.V a)),
        ∃ (hs₀ : y ∈ (h.symm ▸ C1).X (old2 a)) (hp₀ : p ∈ h1SymbolCone ((h.symm ▸ C1).V (old2 a)))
          (e : H1RootGermV1 O2 y (C2.index a) p ≃ H1RootGermV1 O1 y ((h.symm ▸ C1).index (old2 a)) p),
          (∀ v, h1GermAngularReadV1 (C2.line a) s hs p hp v =
            h1GermAngularReadV1 ((h.symm ▸ C1).line (old2 a)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2 y (C2.index a) p,
            ∃ L : OpModDomLiftsInto O1 y ((h.symm ▸ C1).index (old2 a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O1 y ((h.symm ▸ C1).index (old2 a)) p,
            let U := v.U ∩ O2.UOp (C2.index a)
            let W := v.W ∩ O2.modDom y (C2.index a)
            ∃ (L : OpModDomLiftsInto O2 y (C2.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    (∀ b, C1.index (old2 b) = ref2 ((h ▸ C2).index b)) ∧
    (∀ s, (h ▸ C2).flat s = C1.flat x) ∧
    h4SameOriginalRootSliceV1 C0 (h ▸ C2) (old1 ∘ old2) := by
  cases h
  refine ⟨hS.1, hS.2.2.2.2.1,
    fun b => ⟨(hSame1.1 (old2 b)).1, (hS.2.1 b).2.trans (hSame1.1 (old2 b)).2⟩,
    fun b s => (hS.2.2.2.1 b s).trans (hSame1.2.1 (old2 b) x),
    fun b s q => (hS.2.2.2.2.2.2.1 b s q).trans (hSame1.2.2.1 (old2 b) x q),
    fun b s => (hS.2.2.2.2.2.2.2.1 b s).trans (hSame1.2.2.2.1 (old2 b) x),
    fun b s hs p hp => ?_⟩
  rcases hS.2.2.2.2.2.2.2.2 b s hs p hp with ⟨hs1, hp1, e1, he1R, he1F, he1B⟩
  rcases hSame1.2.2.2.2 (old2 b) x hs1 p hp1 with ⟨hs0, hp0, e0, he0R, he0F, he0B⟩
  refine ⟨hs0, hp0, e1.trans e0, fun v => (he1R v).trans (he0R (e1 v)), fun v => ?_, fun v => ?_⟩
  · rcases he1F v with ⟨L1, hL1⟩; rcases he0F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L0, hL0⟩
    exact ⟨L0, by simp [hL1, hL0]⟩
  · rcases he0B v with ⟨L0, hW0, hv0, hEq0⟩
    rcases he1B ⟨v.U ∩ O1.UOp (C1.index (old2 b)), v.W ∩ O1.modDom x (C1.index (old2 b)), L0, hW0, ⟨v.rep.val, hv0⟩⟩ with
      ⟨L1, hW1, hv1, hEq1⟩
    have hUsub : O2.UOp (C2.index b) ⊆ O1.UOp (C1.index (old2 b)) := by rw [hS.1 b]; exact (hR2.1 (C2.index b)).2.2
    have hWsub : O2.modDom x (C2.index b) ⊆ O1.modDom x (C1.index (old2 b)) := by rw [hS.1 b]; exact hNear2.self_of_nhds.2.2.1 (C2.index b)
    have hUeq : (v.U ∩ O1.UOp (C1.index (old2 b))) ∩ O2.UOp (C2.index b) = v.U ∩ O2.UOp (C2.index b) := by
      ext q; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hUsub h.2⟩, h.2⟩⟩
    have hWeq : (v.W ∩ O1.modDom x (C1.index (old2 b))) ∩ O2.modDom x (C2.index b) = v.W ∩ O2.modDom x (C2.index b) := by
      ext q; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hWsub h.2⟩, h.2⟩⟩
    refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
    show e1.symm (e0.symm (Quot.mk _ v)) = _; rw [hEq0, hEq1]
    exact Quot.sound ⟨v.U ∩ O2.UOp (C2.index b), v.W ∩ O2.modDom x (C2.index b),
      hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
      ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

private lemma h3b_cast_root_tgt {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop}
    {x y : MPt} (h1 : c.affHom.base 0 = y) (h2 : y = x)
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)}
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs (h1.symm ▸ Ct)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs ((h1.trans h2).symm ▸ (h2 ▸ Ct)) := by
  cases h2; exact hR

private lemma h3b_cast_root_tgt_fixed {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop}
    {x y : MPt} (h1 : c.affHom.base 0 = y) (h2 : y = x)
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)}
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs
      (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)) Ct (c.affHom.base 0) h1.symm)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs
      (@Eq.rec MPt x (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x b)) (h2 ▸ Ct) (c.affHom.base 0) (h1.trans h2).symm) := by
  cases h2; exact hR

private lemma h3b_ref_id {Λ : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsOpFiniteRefinementV2 O O id :=
  ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩,
   fun _ _ => ⟨Subset.rfl, Subset.rfl⟩, fun _ _ _ => Subset.rfl, fun _ _ _ _ => Subset.rfl,
   by
     filter_upwards [(h3b_cal hO).1.2.2.2] with x hSkyx a b z
     have hSelf : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
       (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
     exact ⟨⟨(O.Q x a b z).1, hSelf, h3b_same_symm (h3b_at hO) (h3b_in_coord hSelf)⟩,
       fun k hk => ⟨h3b_same_symm (h3b_at hO) (h3b_in_coord hk), rfl⟩⟩,
   by
     rcases hO.2.2.2.2.2.2.2.2.1 with ⟨Wph, hWphN, _, hWph⟩
     filter_upwards [hWphN] with x hx a b z t ht
     exact ⟨(hWph x hx a b z t ht).1, (hWph x hx a b z t ht).2.1⟩,
   fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   Filter.Eventually.of_forall fun _ =>
     ⟨fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
   fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   rfl, rfl, rfl, rfl⟩

private lemma h3b_near_id {Λ : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hSky : h4HasLocalSkyModuleDataV1 O x0) :
    h4IsOpRefinementNear O O id x0 := by
  rcases hSky with ⟨Ws, hWsn, _, _, hWs⟩
  filter_upwards [hWsn] with x hx
  have hWx := hWs x hx
  exact ⟨fun a b z =>
    let hSelf : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
      (hWx.1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    ⟨⟨(O.Q x a b z).1, hSelf, h3b_same_symm (h3b_at hO) (h3b_in_coord hSelf)⟩,
      fun k hk => ⟨h3b_same_symm (h3b_at hO) (h3b_in_coord hk), rfl⟩⟩,
    fun a b z t ht => ⟨(hWx.2.1 a b z t ht).1, (hWx.2.1 a b z t ht).2.1⟩,
    fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

private lemma h3b_moving_clock_ref {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref) (hNear : h4IsOpRefinementNear O O' ref x)
    (hClk : ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u) :
    ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O' u := by
  have hA := h3b_at hO; have hA' := h3b_at hO'
  filter_upwards [hClk, hNear] with u hu hNu a b z i j hi hj
  rcases (hNu.1 a b z).2 i hi with ⟨hSi, hTi⟩
  rcases (hNu.1 a b z).2 j hj with ⟨hSj, hTj⟩
  have hSia := h3b_same_symm hA hSi
  have hSja := h3b_same_symm hA hSj
  have hOv := (h3b_same_trans hA' (h3b_same_symm hA' (h3b_in_coord hi)) (h3b_in_coord hj)).1
  have hRij := hRef.2.2.2.2.2.2.1 i j _ hOv
  dsimp only; rw [hTi, hTj, hRij.2.1, hRij.2.2, ← hSia.2]
  exact hu a b z (ref i) (ref j) hSia.1 hSja.1

private lemma h3b_general_actual_nat_square
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hS2H3 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3 : T_j_6e_h3m3_moving_guarded_common_ref_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1)
    (hh3b4 : T_j_6e_h3b4_moving_bottom_path_v1)
    (Λ : ℂ) {ι₂ κ₂ α₂₀ β₂₀ : Type} [Fintype ι₂] [Fintype κ₂] [Fintype α₂₀] [Fintype β₂₀]
    (O₂ : IndependentOperatorTuple ι₂) (Q₂ : IndependentOperatorTuple κ₂)
    (oldO₂_0 : H4OriginalRootAtEndpointV1 (α := α₂₀) O₂ 0)
    (oldQ₂_0 : H4OriginalRootAtEndpointV1 (α := β₂₀) Q₂ 0)
    (g₂ hN₂ : MetricField) (ρ₂ : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_leg₂ : CalibratedAffineHom ι₂ κ₂) (h_leg₂Inv : CalibratedAffineHom κ₂ ι₂)
    (L₂ : J6eFixedMarkLegData Λ O₂ Q₂)
    (W_L₂ : Set MPt)
    (f_Q₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (hO₂ : IsIndependentOperatorObjectV2 Λ O₂) (hQ₂ : IsIndependentOperatorObjectV2 Λ Q₂)
    (hg₂ : IsMarkedEinsteinGerm Λ g₂)
    (_hRecO₂ : CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂)
    (hRecQ₂ : CalibratedAffineRecovers (opToCalibratedAffine Q₂) g₂)
    (_hLeg₂_cmp : IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine Q₂) h_leg₂)
    (hLeg₂_b : h_leg₂.base = id)
    (_hLeg₂i_cmp : IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine O₂) h_leg₂Inv)
    (_hLeg₂i_b : h_leg₂Inv.base = id)
    (_hLeg₂_Veq : h_leg₂Inv.Vsrc = h_leg₂.Vtgt)
    (hL₂ : IsValidJ6eFixedMarkLegData Λ O₂ Q₂ h_leg₂ h_leg₂Inv oldO₂_0 oldQ₂_0 L₂)
    (hWL₂_o : IsOpen W_L₂) (h0_WL₂ : (0 : MPt) ∈ W_L₂)
    (hMov₂ : ∀ x ∈ W_L₂,
      h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u) ∧
      h4HasLocalSkyModuleDataV1 Q₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 Q₂ u) ∧
      h4HasLocalSkyModuleDataV1 L₂.srcObj x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 L₂.srcObj u) ∧
      h4IsOpRefinementNear O₂ L₂.srcObj L₂.srcRef x ∧
      h4HasLocalSkyModuleDataV1 L₂.tgtObj x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 L₂.tgtObj u) ∧
      h4IsOpRefinementNear Q₂ L₂.tgtObj L₂.tgtRef x ∧
      (∀ a b z i, AtlasInChart O₂.OY (O₂.Q x a b z) i →
        atlasCoord O₂.phiY (O₂.Q x a b z) i ∈ L₂.h_to_src.Vsrc i) ∧
      (∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q x a b z) j →
        atlasCoord Q₂.phiY (Q₂.Q x a b z) j ∈ L₂.h_to_tgt.Vsrc j) ∧
      f1IsConeLocalSystemIso (Q₂.coneLocSys x) f1TrivialConeLocalSystem (f_Q₂ x) ∧
      f_Q₂ x ((false, false), false) f1CalibratedConePt = Q₂.coneFrame x ∧
      Q₂.coneFrame x ≠ 0)
    (hFlat₂_an : ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f_Q₂ x I z) W_L₂)
    (hρ₂_pos : 0 < ρ₂)
    (_hAdmO₂ : j6eCalPullbackAdm Λ (opToCalibratedAffine O₂) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdmSrc₂ : j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.srcObj) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdmQ₂ : j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hAdmTgt₂ : j6eCalPullbackAdm Λ (opToCalibratedAffine L₂.tgtObj) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ δ > 0, δ ≤ ρ₂ ∧
      (∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ → φ₂ (ψ₂ x) = x → x ∈ W_L₂) ∧
      ∀ {ι₁ κ₁ α₁ β₁ γ₁ γ₂ α₂' β₂' : Type}
        [Fintype ι₁] [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂'] [Fintype β₂']
        (O₁ : IndependentOperatorTuple ι₁) (Q₁ : IndependentOperatorTuple κ₁)
        (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
        (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
        (h_leg₁ : CalibratedAffineHom ι₁ κ₁) (h_leg₁Inv : CalibratedAffineHom κ₁ ι₁)
        (L₁ : J6eFixedMarkLegData Λ O₁ Q₁)
        (f : OpPhysicalComparison ι₁ ι₂)
        (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') O₂ (f.affHom.base 0))
        (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂') Q₂ (h_leg₂.base (f.affHom.base 0)))
        {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
        (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁) (fun _ => (0 : MPt)) r1)
        (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O₂) (fun _ => f.affHom.base 0) r2)
        (h_can : CalibratedAffineHom κ₁ κ₂),
        IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ Q₁ →
        (∃ g₁ : MetricField, IsMarkedEinsteinGerm Λ g₁ ∧ CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁) →
        IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine Q₁) h_leg₁ →
        h_leg₁.base = id →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁) (opToCalibratedAffine O₁) h_leg₁Inv →
        h_leg₁Inv.base = id →
        IsValidJ6eFixedMarkLegData Λ O₁ Q₁ h_leg₁ h_leg₁Inv root₁ oldQ₁ L₁ →
        ψ₂ (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ →
        j6eRootSliceAnchoredTo root₁ C1_f →
        j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
        IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ₂ E₂ φ₂ ψ₂ f C1_f C2_f →
        h_can.base 0 = f.affHom.base 0 →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₂) ρ₂ E₂ φ₂ ψ₂ h_can f.spin →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂) ρ₂ E₂ φ₂ ψ₂
          (h4CompAffHom (opToCalibratedAffine O₂) f.affHom h_leg₂) f.spin →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂) ρ₂ E₂ φ₂ ψ₂
          (h4CompAffHom (opToCalibratedAffine Q₁) h_leg₁ h_can) f.spin →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine Q₂)
          (h4CompAffHom (opToCalibratedAffine O₂) f.affHom h_leg₂, f.spin)
          (h4CompAffHom (opToCalibratedAffine Q₁) h_leg₁ h_can, f.spin) →
        J6eActualNaturalitySquare Λ O₁ O₂ Q₁ Q₂
          f root₁ oldO₂_x2 oldQ₁ ρ₂ E₂ φ₂ ψ₂ h_leg₁ h_leg₂ oldQ₂_y2 L₁ L₂ h_can := by
  let C_O₂ := opToCalibratedAffine O₂; let C_Q₂ := opToCalibratedAffine Q₂
  have hL₂_srcO : IsIndependentOperatorObjectV2 Λ L₂.srcObj := hL₂.1
  have hL₂_tgtO : IsIndependentOperatorObjectV2 Λ L₂.tgtObj := hL₂.2.1
  have hL₂_srcRef : IsOpFiniteRefinementV2 O₂ L₂.srcObj L₂.srcRef := hL₂.2.2.1
  have hL₂_tgtRef : IsOpFiniteRefinementV2 Q₂ L₂.tgtObj L₂.tgtRef := hL₂.2.2.2.1
  have hL₂_tail1 := hL₂.2.2.2.2.2.2.2.2.2.2
  have hL₂_htoSrc_b := hL₂_tail1.2.2.2.2.1
  have hL₂_htoSrc_Vt := hL₂_tail1.2.2.2.2.2.1
  have hL₂_htoSrc_fi := hL₂_tail1.2.2.2.2.2.2.1
  have hL₂_htoSrc_c := hL₂_tail1.2.2.2.2.2.2.2.1
  have hL₂_tail2 := hL₂_tail1.2.2.2.2.2.2.2.2.2
  have hL₂_hfromTgt_b := hL₂_tail2.1
  have hL₂_hfromTgt_Vs := hL₂_tail2.2.1
  have hL₂_hfromTgt_c := hL₂_tail2.2.2.2.1
  have hL₂_htoTgt_b := hL₂_tail2.2.2.2.2.1
  have hL₂_htoTgt_Vt := hL₂_tail2.2.2.2.2.2.1
  have hL₂_htoTgt_fi := hL₂_tail2.2.2.2.2.2.2.1
  have hL₂_htoTgt_c := hL₂_tail2.2.2.2.2.2.2.2.1
  have hL₂_tail3 := hL₂_tail2.2.2.2.2.2.2.2.2.2
  have hL₂_cTo_spin : L₂.cTo.spin = 1 := hL₂_tail3.2.2.2.2.1
  have hL₂_cTo_base : L₂.cTo.affHom.base = id := hL₂_tail3.2.2.2.2.2.2.1.trans hLeg₂_b
  have hL₂_cTo_cmp := hL₂_tail3.2.2.2.2.2.2.2.2.1
  rcases hL₂_tail3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hTo₂0, _, hL₂_cTo_root0, _, _, _, _⟩
  have hL₂_cTo_root : IsRootedOpPhysicalComparisonV1 L₂.srcObj L₂.tgtObj ρ₂ E₂ φ₂ ψ₂ L₂.cTo L₂.N1 (hTo₂0.symm ▸ L₂.N2) :=
    hh3b1.1.2 L₂.N1 (hTo₂0.symm ▸ L₂.N2) hAdmTgt₂.1 hρ₂_pos hL₂_cTo_base hL₂_cTo_spin hL₂_cTo_cmp hL₂_cTo_root0
  have hRecSrc₂ : CalibratedAffineRecovers (opToCalibratedAffine L₂.srcObj) g₂ := hh3b2.2.2.1 hρ₂_pos hAdmSrc₂
  have hRecTgt₂ : CalibratedAffineRecovers (opToCalibratedAffine L₂.tgtObj) g₂ := hh3b2.2.2.1 hρ₂_pos hAdmTgt₂
  -- Uniform δ_S2 from S2 H3 Clause (2a) for L₂.cTo : L₂.srcObj → L₂.tgtObj (chosen BEFORE O₁, f!).
  rcases hS2H3.1 L₂.N1 (hTo₂0.symm ▸ L₂.N2) hL₂_srcO hL₂_tgtO hRecSrc₂ hRecTgt₂ hAdmSrc₂ hAdmTgt₂
      (by rw [hTo₂0]; exact (hMov₂ 0 h0_WL₂).2.2.2.2.2.2.2.1)
      (by rw [hTo₂0]; exact (hMov₂ 0 h0_WL₂).2.2.2.2.2.2.2.2.1) hL₂_cTo_root with
    ⟨δ_S2, hδS2_pos, hδS2_le, hS2_comp⟩
  -- Uniform T_5_7 uniqueness radii ρ_Q₂ and ρ_Tgt₂ (chosen BEFORE O₁, f!).
  rcases hj6a.2.2.2.2.2 Λ κ₂ Q₂ g₂ hQ₂ hRecQ₂ hg₂ with
    ⟨κ_ray₂, hfin_ray₂, _, S_ray₂, _, _, _, _, _, _, hRay2_spec⟩
  rcases h83pb.1 Λ κ_ray₂ hfin_ray₂ S_ray₂ hRay2_spec.1.1 g₂ hRay2_spec.1.2.1
      hN₂ ρ₂ E₂ φ₂ ψ₂ hAdmQ₂.1 with ⟨ρ_adm, _, _, hRayAdm⟩
  rcases h57.2.1.2 Λ κ₂ κ_ray₂ hfin_ray₂ C_Q₂ S_ray₂ g₂
      (h3b_cal hQ₂) hRecQ₂ hRay2_spec.1.1 hRay2_spec.1.2.1
      hN₂ ρ_adm E₂ φ₂ ψ₂ hRayAdm with ⟨ρ_Q₂, hρQ₂_pos, _, _, hEquiv_Q₂, _⟩
  rcases h57.2.1.2 Λ (Fin L₂.n) κ_ray₂ hfin_ray₂ (opToCalibratedAffine L₂.tgtObj) S_ray₂ g₂
      (h3b_cal hL₂_tgtO) hRecTgt₂ hRay2_spec.1.1 hRay2_spec.1.2.1
      hN₂ ρ_adm E₂ φ₂ ψ₂ hRayAdm with ⟨ρ_Tgt₂, hρTgt₂_pos, _, _, hEquiv_Tgt₂, _⟩
  -- Pullback neighborhood for right-composition by L₂.h_to_tgt (Q₂ → L₂.tgtObj)
  rcases hh3a1.1.1 hL₂_htoTgt_c hL₂_htoTgt_b hL₂_hfromTgt_c hL₂_hfromTgt_b
      (by rw [hL₂_hfromTgt_Vs, hL₂_htoTgt_Vt]) hAdmQ₂ hAdmTgt₂ with ⟨W_pbT, hWpbT_o, h0_WpbT, hCompR_Tgt⟩
  have hW_pre : φ₂ ⁻¹' (W_L₂ ∩ W_pbT) ∈ 𝓝 (0 : Point) :=
    hAdmQ₂.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdmQ₂.1.2.2.2.1]; exact (hWL₂_o.inter hWpbT_o).mem_nhds ⟨h0_WL₂, h0_WpbT⟩)
  rcases Metric.mem_nhds_iff.mp hW_pre with ⟨ρ_W, hρW_pos, hρW_sub⟩
  let δ : ℝ := min δ_S2 (min ρ_Q₂ (min ρ_Tgt₂ ρ_W))
  have hδ_pos : 0 < δ := lt_min hδS2_pos (lt_min hρQ₂_pos (lt_min hρTgt₂_pos hρW_pos))
  have hδ_le_S2 : δ ≤ δ_S2 := min_le_left _ _
  have hδ_le_ρ₂ : δ ≤ ρ₂ := hδ_le_S2.trans hδS2_le
  have hδ_le_Q₂ : δ ≤ ρ_Q₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_Tgt₂ : δ ≤ ρ_Tgt₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_W : δ ≤ ρ_W := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_in_W : ∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ → φ₂ (ψ₂ x) = x → x ∈ W_L₂ ∧ x ∈ W_pbT := fun x hb hφψ => by
    have hm : φ₂ (ψ₂ x) ∈ W_L₂ ∩ W_pbT := hρW_sub (Metric.ball_subset_ball hδ_le_W hb)
    rwa [hφψ] at hm
  refine ⟨δ, hδ_pos, hδ_le_ρ₂, fun x hb hφψ => (hδ_in_W x hb hφψ).1, ?_⟩
  intro ι₁ κ₁ α₁ β₁ γ₁ γ₂ α₂' β₂' _ _ _ _ _ _ _ O₁ Q₁ root₁ oldQ₁ h_leg₁ h_leg₁Inv L₁ f
    oldO₂_x2 oldQ₂_y2 r1 r2 C1_f C2_f h_can hO₁ hQ₁ ⟨g₁, hg₁, hRecO₁⟩
    hLeg₁_cmp hLeg₁_b hLeg₁i_cmp hLeg₁i_b hL₁ hBall hAnc1f hAnc2f hfRoot hCanBase
    hhCan hhTopO hhBotO hGermSq
  let C_O₁ := opToCalibratedAffine O₁; let C_Q₁ := opToCalibratedAffine Q₁
  let x₂ : MPt := f.affHom.base 0
  let y₂ : MPt := h_leg₂.base x₂
  have hy₂Eq : y₂ = x₂ := by simp [y₂, hLeg₂_b]
  have hx₂W : x₂ ∈ W_L₂ ∧ x₂ ∈ W_pbT := hδ_in_W x₂ hBall hfRoot.1.2.2.1
  have hMovX2 := hMov₂ x₂ hx₂W.1
  have hMovY2 := hy₂Eq.symm ▸ hMovX2
  rcases hj6a.2.2.2.2.2 Λ ι₁ O₁ g₁ hO₁ hRecO₁ hg₁ with
    ⟨κ_ray₁, hfin_ray₁, _, S_ray₁, _, _, _, _, _, _, hRay1_spec⟩
  -- ==================== PART 1: TOP PATH (S2 H3 Clause 2a on L₂.cTo ∘ f_E) ====================
  rcases hh3b1.2.2.2.1 O₁ O₂ O₁ O₂ L₂.srcObj id id L₂.srcRef L₂.h_to_src ρ₂ E₂ φ₂ ψ₂ f root₁ oldO₂_x2 C1_f C2_f
      hO₁ hO₂ hO₁ hO₂ hL₂_srcO (h3b_ref_id hO₁) (h3b_ref_id hO₂) hL₂_srcRef
      hMovX2.1 hMovX2.1 hMovX2.2.2.2.2.1 (h3b_near_id hO₂ hMovX2.1) hMovX2.2.2.2.2.2.2.1
      hL₂_htoSrc_b hL₂_htoSrc_Vt hL₂_htoSrc_fi hL₂_htoSrc_c hMovX2.2.2.2.2.2.2.2.2.2.2.1
      hAnc1f hAnc2f hfRoot with
    ⟨mE, O₁_E, r1_E, h_from1E, f_E, kE1, k_pb, Cs_E, C₂_x2, hfE0,
      hO1E, hR1OE, hFEb, hFEs, hFEf, hFEc, hfEb, hfEspin, hfEK, hfET, hfEF, hfEDtgt,
      _, hAncSE, hAncC2x2, hStdSE, hStdC2x2, hFlSE, hFlC2x2, hfERoot⟩
  rcases hh3m2.1 Q₂ L₂.tgtObj L₂.tgtRef y₂ oldQ₂_y2 hQ₂ hL₂_tgtO hL₂_tgtRef
      hMovY2.2.2.1 hMovY2.2.2.2.2.2.2.2.1 hMovY2.2.2.2.2.2.2.2.2.2.1 with
    ⟨k_y2, C_Q₂_y2_raw, hAncQ2y2, hStdQ2y2, hFlQ2y2⟩
  let g₂_pb : CalibratedAffineHom (Fin L₂.m) (Fin L₂.n) :=
    { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (f.affHom.base u) }
  have hg2pb0 : g₂_pb.base 0 = y₂ := by change L₂.cTo.affHom.base x₂ = h_leg₂.base x₂; rw [hL₂_cTo_base, hLeg₂_b]
  have hfE_y2 : L₂.cTo.affHom.base (f_E.affHom.base 0) = y₂ := by rw [hfE0, hL₂_cTo_base, id_eq, hy₂Eq]
  rcases hS2_comp Cs_E (hfE0.symm ▸ C₂_x2) (hfE_y2.symm ▸ C_Q₂_y2_raw) hO1E
      (by rw [hfE0]; exact Metric.ball_subset_ball hδ_le_S2 hBall)
      hStdSE (h3b_cast_std hfE0 C₂_x2 hStdC2x2) (h3b_cast_std hfE_y2 C_Q₂_y2_raw hStdQ2y2)
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      hFlSE (h3b_cast_fl hfE0 C₂_x2 hFlC2x2) (h3b_cast_fl hfE_y2 C_Q₂_y2_raw hFlQ2y2) hfERoot with
    ⟨K_AB, C₂_pb_raw, M₂_raw, m_top, n_top, O₁_top, Q₂_top, p1_E, p2_top, mid_top,
      h_from_topE, h_to_top2, c_top, γt1, γt3, fγt1, fγt3, C1_top_raw, C3_top_raw, old1_t, old3_t, _,
      hTrans_raw, hArrComp_top, hTopMidArr, hO1top, hQ2top, hR1_Etop, hR2_L2top, hSkyQ2top, hNear_L2top,
      hFtopEb, hFtopEs, hFtopEf, hFtopEc, _, hTtop2b, hTtop2t, hTtop2i, hTtop2c, hTtop2cov, _,
      hSameTop1, hSameAtTop1, hSameAtTop3, _, _, hctopBase_raw, hctopSpin_raw,
      hctopK_raw, hctopT_raw, hctopF_raw, hctopGerm_raw, hctopRoot_raw, _, hctopDtgt_raw⟩
  let _ := fγt1; let _ := fγt3
  -- Dependent cast of (C₂_pb_raw, M₂_raw) across hfEb : f_E.affHom.base = f.affHom.base preserving FMod!
  have hCastTop : ∀ {b1 b2 : MPt → MPt} {x : MPt} (hb : b1 = b2)
      (hb0 : b1 0 = x) (hby : L₂.cTo.affHom.base (b1 0) = y₂)
      (Cx : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => L₂.srcObj) (fun _ => x)
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom x j))
      (C2pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb)
        (fun _ => h4ReindexPointV1 L₂.srcObj b1) (fun _ => (0 : MPt))
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom (b1 0) j))
      (M : h4HasSliceGluedModuleMapsV1 (h4ReindexPointV1 L₂.srcObj b1) L₂.tgtObj
        { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (b1 u) }
        L₂.cTo.kOp L₂.cTo.TOp C2pb (hby.symm ▸ C_Q₂_y2_raw)),
      j6eTransportedRootAt (hb0.symm ▸ Cx) C2pb →
      ∃ (C₂_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb)
          (fun _ => h4ReindexPointV1 L₂.srcObj b2) (fun _ => (0 : MPt))
          (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 L₂.srcObj b2).modDom 0 j))
        (M₂ : h4HasSliceGluedModuleMapsV1 (h4ReindexPointV1 L₂.srcObj b2) L₂.tgtObj
          { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (b2 u) }
          L₂.cTo.kOp L₂.cTo.TOp C₂_pb ((hb ▸ hby).symm ▸ C_Q₂_y2_raw)),
        j6eTransportedRootAt Cx C₂_pb ∧
        Classical.choose (Classical.choose_spec M₂) = Classical.choose (Classical.choose_spec M) := by
    rintro b1 _ _ rfl rfl hby Cx C2pb M hTr
    exact ⟨C2pb, M, hTr, rfl⟩
  rcases hCastTop hfEb hfE0 hfE_y2 C₂_x2 C₂_pb_raw M₂_raw hTrans_raw with ⟨C₂_pb, M₂, hTrans_pb, hFModL2_eq⟩
  let C_Q₂_y2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_y2) (fun _ : MPt => L₂.tgtObj)
      (fun _ => g₂_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom (g₂_pb.base 0) b) :=
    (hfEb ▸ hfE_y2).symm ▸ C_Q₂_y2_raw
  have hKAB : K_AB = f.spin := by
    rcases hArrComp_top with ⟨K, hDS, hEq⟩
    have hDS0 : IsDoubleShift hN₂ ρ₂ E₂ 0 (ψ₂ x₂) (ψ₂ x₂) 1 :=
      (hSpin.2.2.2.2.1 Λ hN₂ ρ₂ E₂ (ψ₂ x₂) hAdmTgt₂.1.1 hAdmTgt₂.1.2.1
        (Metric.ball_subset_ball hδ_le_ρ₂ hBall)).2.2.2.1
    have hDS' : IsDoubleShift hN₂ ρ₂ E₂ 0 (ψ₂ x₂) (ψ₂ (L₂.cTo.affHom.base (f_E.affHom.base 0))) K := by
      simpa [hL₂_cTo_base, hAdmTgt₂.1.2.2.2.2.2.2.1, hL₂_cTo_spin, map_one FullSpinGroup.vectorAction, hfE0] using hDS
    have hK1 : K = 1 := (hSpin.2.2.2.2.2.1 Λ hN₂ ρ₂ E₂ hAdmTgt₂.1.1 hAdmTgt₂.1.2.1).1
      0 (ψ₂ x₂) _ (ψ₂ x₂) K 1 hDS' hDS0 |>.2
    rw [hEq, hK1, hL₂_cTo_spin, hfEspin, one_mul, one_mul]
  have hTop_base : c_top.affHom.base = (fun u => L₂.cTo.affHom.base (f.affHom.base u)) := by rw [hctopBase_raw, hfEb]
  have hTop0 : c_top.affHom.base 0 = y₂ := by rw [hTop_base]; exact hg2pb0
  have hTop_spin : c_top.spin = f.spin := hctopSpin_raw.trans hKAB
  let p1_top : Fin m_top → ι₁ := r1_E ∘ p1_E
  have hR1_O1top : IsOpFiniteRefinementV2 O₁ O₁_top p1_top := hAffGerm.1 hO₁ hO1E hO1top hR1OE hR1_Etop
  have hR2_Q2top : IsOpFiniteRefinementV2 Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) :=
    hAffGerm.1 hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top
  have hNear_Q2top : h4IsOpRefinementNear Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) y₂ :=
    hh3b2.2.2.2.1 hL₂_tgtO hR2_L2top hMovY2.2.2.2.2.2.2.2.2.2.1 (hfE_y2 ▸ hNear_L2top)
  have hSkyQ2top_y2 : h4HasLocalSkyModuleDataV1 Q₂_top y₂ := hfE_y2 ▸ hSkyQ2top
  rcases hAncSE.2 with ⟨CsA_t, oldSE, hAncSE_O, hIdxSE_O, hFlSE_O, hSameSE_O⟩
  rcases hAncQ2y2.2 with ⟨CtA_t, oldQ2y, hAncQ2y_O, hIdxQ2y_O, hFlQ2y_O, hSameQ2y_O⟩
  have hSameTop1_O : h4SameOriginalRootSliceV1 CsA_t C1_top_raw (oldSE ∘ old1_t) :=
    hCoverAnc.2.2.2.2.2.2.1 hR1_Etop (h3b_near0 hR1_Etop) hSameAtTop1.1 hSameSE_O hSameTop1
  have hSAT3 := h3b_comp_sameAt hfE_y2 hR2_L2top (hfE_y2 ▸ hNear_L2top) hSameQ2y_O hSameAtTop3
  rcases hh3m2.2 Λ O₁ Q₂ O₁_top Q₂_top p1_top (L₂.tgtRef ∘ p2_top) r1_E L₂.tgtRef ρ₂ E₂ φ₂ ψ₂ y₂ c_top
      root₁ oldQ₂_y2 CsA_t CtA_t C1_top_raw (hfE_y2 ▸ C3_top_raw) (oldSE ∘ old1_t) (oldQ2y ∘ old3_t) hTop0
      hO₁ hQ₂ hO1top hQ2top hR1_O1top hR2_Q2top hMovY2.2.2.1 hSkyQ2top_y2 hNear_Q2top hAncSE_O hAncQ2y_O
      (fun a => by dsimp [Function.comp, p1_top]; rw [hIdxSE_O, hSameAtTop1.1]; rfl)
      (fun b => by dsimp [Function.comp]; rw [hIdxQ2y_O, hSAT3.1]; rfl)
      (fun s => by rw [hSameAtTop1.2.2.2.2.1, hFlSE_O])
      (fun s => by rw [hSAT3.2.1, hFlQ2y_O])
      (fun _ _ h => h) (fun _ _ h => h)
      hSameTop1_O hSAT3.2.2 (h3b_cast_root_tgt_fixed (congrFun hctopBase_raw 0) hfE_y2 hctopRoot_raw) with
    ⟨k_top1, k_top2, Cs_top, Ct_top_y2, hAncTopS, hAncTopT, _, _, hctopRoot_fin⟩
  let Ct_top := hTop0.symm ▸ Ct_top_y2
  have hctopSlitAll := hh3b1.2.2.2.2 Cs_top Ct_top hO1top hQ2top (hTop0.symm ▸ hSkyQ2top_y2) hctopRoot_fin
  rcases hh3b1.2.2.1.1 O₁ O₁_E O₁_top r1_E p1_E h_from1E h_from_topE hO₁ hO1E hO1top hR1OE hR1_Etop
      hFEb hFEs hFEf hFEc hFtopEb hFtopEs hFtopEf hFtopEc with
    ⟨h_from_topO, hFtopOb, hFtopOs, hFtopOf, hFtopOc⟩
  rcases hh3b1.2.2.1.2.1 Q₂ L₂.tgtObj Q₂_top L₂.tgtRef p2_top y₂ L₂.h_to_tgt h_to_top2
      hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top hMovY2.2.2.2.2.2.2.2.2.2.1
      hL₂_htoTgt_b hL₂_htoTgt_Vt hL₂_htoTgt_fi hL₂_htoTgt_c (by rw [hy₂Eq]; exact hMovX2.2.2.2.2.2.2.2.2.2.2.2.1)
      hTtop2b hTtop2t hTtop2i hTtop2c (hfE_y2 ▸ hTtop2cov) with
    ⟨h_to_topQ, hTtopQb, hTtopQt, hTtopQi, hTtopQc, hTtopQcov⟩
  -- Prove hTop_germ_O : c_top ~ h_to_topQ ∘ (h_leg₂ ∘ f) ∘ h_from_topO cleanly via hEquiv_Tgt₂ + hh3m3b.2.1 + hh3b1.2.1 + hh3b2!
  let hTopO := h4CompAffHom C_O₂ f.affHom h_leg₂
  let hTopMid := h4CompAffHom (opToCalibratedAffine L₂.srcObj) f_E.affHom L₂.cTo.affHom
  have hTopO_E := hh3a1.1.2 (h3b_cal hO1E) (h3b_cal hO₁) hFEc hFEb hAdmQ₂ le_rfl hhTopO
  have hTopO_ET := hCompR_Tgt (h3b_cal hO1E) le_rfl hTopO_E.2 (by rw [hTopO_E.1]; change h_leg₂.base (f.affHom.base 0) ∈ W_pbT; rw [hLeg₂_b]; exact hx₂W.2)
  have hTopO_top := hh3a1.1.2 (h3b_cal hO1top) (h3b_cal hO₁) hFtopOc hFtopOb hAdmQ₂ le_rfl hhTopO
  have hTopO_Etop := hh3a1.1.2 (h3b_cal hO1top) (h3b_cal hO1E) hFtopEc hFtopEb hAdmQ₂ le_rfl hTopO_E.2
  have hTopO_EtopT := hCompR_Tgt (h3b_cal hO1top) le_rfl hTopO_Etop.2 (by rw [hTopO_Etop.1, hTopO_E.1]; change h_leg₂.base x₂ ∈ W_pbT; rw [hLeg₂_b]; exact hx₂W.2)
  have hTopO_topT := hCompR_Tgt (h3b_cal hO1top) le_rfl hTopO_top.2 (by rw [hTopO_top.1]; change h_leg₂.base x₂ ∈ W_pbT; rw [hLeg₂_b]; exact hx₂W.2)
  have hTopMid_base : hTopMid.base = f.affHom.base := by
    funext u; change L₂.cTo.affHom.base (f_E.affHom.base u) = f.affHom.base u; rw [hL₂_cTo_base, id_eq, hfEb]
  have hTopO_base : hTopO.base = f.affHom.base := by funext u; change h_leg₂.base (f.affHom.base u) = f.affHom.base u; rw [hLeg₂_b, id_eq]
  have hTopMid_germ : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine L₂.tgtObj)
      hTopMid (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from1E hTopO) L₂.h_to_tgt) := by
    have hRec1E : CalibratedAffineRecovers (opToCalibratedAffine O₁_E) g₁ :=
      hh3b2.2.1 (h3b_cal hO1E) (h3b_cal hO₁) hRecO₁ hFEc hFEb
    exact ((hEquiv_Tgt₂ (Fin mE) κ_ray₁ hfin_ray₁ (opToCalibratedAffine O₁_E) S_ray₁ g₁
        (h3b_cal hO1E) hRec1E hRay1_spec.1.1 hRay1_spec.1.2.1 δ hδ_pos hδ_le_Tgt₂).2.1
      _ _ f.spin f.spin
      (h3b_arrow_radius_shrink (by change ψ₂ (hTopMid.base 0) ∈ _; rw [hTopMid_base]; exact hBall) (hKAB ▸ hTopMidArr))
      (h3b_arrow_radius_shrink (by rw [hTopO_ET.1, hTopO_E.1, hTopO_base]; exact hBall) hTopO_ET.2)
      (by change hTopMid.base =ᶠ[𝓝 0] _; rw [hTopMid_base, hTopO_ET.1, hTopO_E.1, hTopO_base]) rfl).1
  have hTop_germ_O : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₂_top)
      (c_top.affHom, c_top.spin)
      (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) h_to_topQ, f.spin) := by
    have hy₂f : y₂ = f.affHom.base 0 := hy₂Eq
    have hTtop2cov_y2 : ∀ a b z j, AtlasInChart L₂.tgtObj.OY (L₂.tgtObj.Q y₂ a b z) j →
        atlasCoord L₂.tgtObj.phiY (L₂.tgtObj.Q y₂ a b z) j ∈ h_to_top2.Vsrc j := hfE_y2 ▸ hTtop2cov
    have h1 := hh3m3b.2.1 hO1E hL₂_tgtO hO1top hQ2top hR1_Etop hR2_L2top hFtopEb hFtopEs hFtopEf hFtopEc
      hTtop2b hTtop2t hTtop2i hTtop2c (by rw [hTopMid_base, ← hy₂f]; exact hTtop2cov_y2)
      (hKAB ▸ hTopMidArr) hTopO_ET.2 hTopMid_germ
    have h2_mid : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine L₂.tgtObj)
        (h4CompAffHom (opToCalibratedAffine O₁_E) h_from_topE (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from1E hTopO) L₂.h_to_tgt))
        (h4CompAffHom C_Q₂ (h4CompAffHom (opToCalibratedAffine O₁_E) h_from_topE (h4CompAffHom C_O₁ h_from1E hTopO)) L₂.h_to_tgt) :=
      hh3b1.2.1 (h3b_cal hO1top) (h3b_cal hO1E) (h3b_cal hQ₂) (h3b_cal hL₂_tgtO)
        hFtopEb hFtopEc hTopO_E.2 hL₂_htoTgt_b hL₂_htoTgt_c
        (by rw [hTopO_E.1, hTopO_base]; exact hMovX2.2.2.2.2.2.2.2.2.2.2.2.1)
    have h2_src : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_top) C_Q₂
        (h4CompAffHom (opToCalibratedAffine O₁_E) h_from_topE (h4CompAffHom C_O₁ h_from1E hTopO))
        (h4CompAffHom C_O₁ h_from_topO hTopO) :=
      hh3b2.2.2.2.2.2 hO₁ hO1E hO1top (h3b_cal hQ₂) hR1OE hR1_Etop hFEb hFEs hFEf hFEc
        hFtopEb hFtopEs hFtopEf hFtopEc hFtopOb hFtopOc hhTopO
    have h2_srcT := hh3b3.2.2.2.1 (h3b_cal hO1top) (h3b_cal hQ₂) (h3b_cal hL₂_tgtO)
      hTopO_Etop.2 hTopO_top.2 hL₂_htoTgt_c hL₂_htoTgt_b
      (by rw [hTopO_Etop.1, hTopO_E.1, hTopO_base]; exact hMovX2.2.2.2.2.2.2.2.2.2.2.2.1) h2_src
    have h2_fullL := hh3a1.1.2 (h3b_cal hO1top) (h3b_cal hO1E) hFtopEc hFtopEb hAdmTgt₂ le_rfl hTopO_ET.2
    have h2_eqT := hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hL₂_tgtO)
      hTopO_EtopT.2.2.2.2.2.2.2.1.1 (fun i y j hy hIn => (hTopO_topT.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      h2_mid h2_srcT
    have h2 := hh3b3.2.2.2.1 (h3b_cal hO1top) (h3b_cal hL₂_tgtO) (h3b_cal hQ2top)
      h2_fullL.2 hTopO_topT.2 hTtop2c hTtop2b
      (by rw [h2_fullL.1, hTopO_ET.1, hTopO_E.1, hTopO_base, ← hy₂f]; exact hTtop2cov_y2) h2_eqT
    have h3 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₂_top)
        (h4CompAffHom (opToCalibratedAffine L₂.tgtObj) (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) L₂.h_to_tgt) h_to_top2)
        (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) h_to_topQ) :=
      hh3b2.2.2.2.2.1 hO1top hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top hR2_Q2top
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hMovY2.2.2.1)
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hMovY2.2.2.2.2.2.2.2.1)
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hSkyQ2top_y2)
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hMovY2.2.2.2.2.2.2.2.2.2.1)
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hfE_y2 ▸ hNear_L2top)
        (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hNear_Q2top)
        hL₂_htoTgt_b hL₂_htoTgt_Vt hL₂_htoTgt_fi hL₂_htoTgt_c
        (by rw [hTopO_top.1, hTopO_base]; exact hMovX2.2.2.2.2.2.2.2.2.2.2.2.1)
        hTtop2b hTtop2t hTtop2i hTtop2c (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hTtop2cov_y2)
        hTtopQb hTtopQt hTtopQi hTtopQc (by rw [hTopO_top.1, hTopO_base, ← hy₂f]; exact hTtopQcov) hTopO_top.2
    have hMU_a := hh3b3.1 (h3b_cal hL₂_tgtO)
      (hh3b3.1 (h3b_cal hO1E) hFtopEc.2.2.2.2.2.1.1 hTopMidArr.2.2.2.2.2.2.1.1
        (fun i y j hy hIn => (hFtopEc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
        (fun i y j hy hIn => (hTopMidArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)).1
      hTtop2c.2.2.2.2.2.1.1
      (hh3b3.1 (h3b_cal hO1E) hFtopEc.2.2.2.2.2.1.1 hTopMidArr.2.2.2.2.2.2.1.1
        (fun i y j hy hIn => (hFtopEc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
        (fun i y j hy hIn => (hTopMidArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)).2
      (fun j w k hw hIn => (hTtop2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_b := hh3b3.1 (h3b_cal hL₂_tgtO) h2_fullL.2.2.2.2.2.2.2.1.1 hTtop2c.2.2.2.2.2.1.1
      (fun i y j hy hIn => (h2_fullL.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtop2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_c := hh3b3.1 (h3b_cal hL₂_tgtO) hTopO_topT.2.2.2.2.2.2.2.1.1 hTtop2c.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hTopO_topT.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtop2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_d := hh3b3.1 (h3b_cal hQ₂) hTopO_top.2.2.2.2.2.2.2.1.1 hTtopQc.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hTopO_top.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtopQc.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hChain := hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hQ2top) hMU_a.1 hMU_d.2 hctopGerm_raw.1
      (hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hQ2top) hMU_b.1 hMU_d.2 h1
        (hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hQ2top) hMU_c.1 hMU_d.2 h2 h3))
    exact ⟨hChain, hTop_spin⟩
  -- ==================== PART 2: BOTTOM PATH (via hh3b4) ====================
  rcases hh3b4 Λ O₁ Q₁ Q₂ root₁ oldQ₁ h_leg₁ h_leg₁Inv L₁ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ h_can f.spin y₂ oldQ₂_y2 W_L₂ f_Q₂
      hO₁ hQ₁ hQ₂ hLeg₁_cmp hLeg₁_b hLeg₁i_cmp hLeg₁i_b hL₁ hρ₂_pos hAdmQ₂ hWL₂_o (by rw [hy₂Eq]; exact hx₂W.1)
      hMovY2.2.2.1 hMovY2.2.2.2.1
      (fun x hx => ⟨(hMov₂ x hx).2.2.2.2.2.2.2.2.2.2.2.2.1, (hMov₂ x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hMov₂ x hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩) hFlat₂_an (by rw [hCanBase, hy₂Eq]) hhCan hhBotO
      (fun O_b h_from h1 h2 hOb hFromC hFromB hA1 hA2 hb1 hb2 => by
        have hRecBot : CalibratedAffineRecovers (opToCalibratedAffine O_b) g₁ :=
          hh3b2.2.1 (h3b_cal hOb) (h3b_cal hO₁) hRecO₁ hFromC hFromB
        exact ((hEquiv_Q₂ _ κ_ray₁ hfin_ray₁ (opToCalibratedAffine O_b) S_ray₁ g₁
            (h3b_cal hOb) hRecBot hRay1_spec.1.1 hRay1_spec.1.2.1 δ hδ_pos hδ_le_Q₂).2.1
          h1 h2 f.spin f.spin
          (h3b_arrow_radius_shrink (by rw [congrFun hb1 0, hCanBase]; exact hBall) hA1)
          (h3b_arrow_radius_shrink (by rw [congrFun hb2 0, hCanBase]; exact hBall) hA2)
          (Filter.EventuallyEq.of_eq (hb1.trans hb2.symm)) rfl).1) with
    ⟨m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, c_can, m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, p2_bot, mid_bot,
      h_from_botO, h_to_botQ, c_bot, k_bot1, k_bot2, Cs_bot, Ct_bot_y2, hBot0,
      hQ1c, hQ2c, hR1_L1c, hR1_Q1c, hR2_Q2c, hCcanLift,
      hO1bot, hQ2bot, hR1_L1bot, hR1_O1bot, hR2_cbot, hR2_Q2bot, hSkyQ2bot, hNear_Q2bot,
      hFbotOb, hFbotOs, hFbotOf, hFbotOc, hTbotQb, hTbotQt, hTbotQi, hTbotQc, hTbotQcov,
      hBot_base, hBot_spin, hBotGuard_raw, hBotK_raw, hBotT_raw, hBotF_raw,
      hBot_germ_O, hAncBotS, hAncBotT, hcbotRoot_fin, hcbotSlitAll⟩
  let Ct_bot := hBot0.symm ▸ Ct_bot_y2
  let hBotO := h4CompAffHom C_Q₁ h_leg₁ h_can
  -- ==================== PART 3: COMMON REFINEMENT (hh3m3) & CENTRAL SPIN SEP ====================
  have hTop_eq_Bot : CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₂ (hTopO, c_top.spin) (hBotO, c_bot.spin) := by
    rw [hTop_spin, hBot_spin]; exact hGermSq
  rcases hh3m3 Λ O₁ Q₂ O₁_top Q₂_top O₁_bot Q₂_bot p1_top (L₂.tgtRef ∘ p2_top) (L₁.srcRef ∘ p1_bot) (r2_c ∘ p2_bot)
      h_from_topO h_to_topQ h_from_botO h_to_botQ ρ₂ E₂ φ₂ ψ₂ hTopO hBotO c_top c_bot root₁
      oldQ₂_y2 Cs_top Ct_top Cs_bot Ct_bot hTop0 hBot0
      hO₁ hQ₂ hO1top hQ2top hO1bot hQ2bot hMovY2.2.2.1 hMovY2.2.2.2.1
      hR1_O1top hR2_Q2top hR1_O1bot hR2_Q2bot hSkyQ2top_y2 hSkyQ2bot hNear_Q2top hNear_Q2bot
      hFtopOb hFtopOs hFtopOf hFtopOc hTtopQb hTtopQt hTtopQi hTtopQc hTtopQcov
      hFbotOb hFbotOs hFbotOf hFbotOc hTbotQb hTbotQt hTbotQi hTbotQc hTbotQcov
      (hTop_spin.symm ▸ hhTopO) (hBot_spin.symm ▸ hhBotO)
      ⟨hTop_germ_O.1, rfl⟩ ⟨hBot_germ_O.1, rfl⟩ hTop_eq_Bot
      hAncTopS (h3b_anc_fix hTop0 hTop0 hAncTopT) hAncBotS (h3b_anc_fix hBot0 hBot0 hAncBotT)
      hctopRoot_fin hcbotRoot_fin with
    ⟨mC, nC, O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, _, _, c_top_C, c_bot_C, kC1, kC2, Cs_C, Ct_C,
      hTopC0, hBotC0, hO1C, hQ2C, hR1_O1C, hR2_Q2C, hR1_topC, hR2_topC, hSkyQ2C, hNearQ2C, _,
      _, _, _, _, _, _, _, _, _, hTopCspin, hBotCspin, hTopCbase, hBotCbase,
      hTopCDtgt, hTopCk, hTopCT, hTopCF, hBotGuard, hBotCk, hBotCT, hBotCF, _, _,
      hAncCsC, hAncCtC, hcTopC, hcBotC, hUniqueIso⟩
  have hCenSep : ∀ (c_cen : OpPhysicalComparison (Fin mC) (Fin nC)),
      c_cen.spin = FullSpinGroup.central * f.spin →
      ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_top_C c_cen ∧ ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_bot_C c_cen := by
    intro c_cen hCen
    have hNe : FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) :=
      hSpin.2.2.2.2.2.2.1
    refine ⟨fun hEq => hNe ?_, fun hEq => hNe ?_⟩
    · have hS : f.spin = FullSpinGroup.central * f.spin := (hTopCspin.trans hTop_spin).symm.trans ((by obtain ⟨_, hP⟩ := hEq; exact hP.1.2 : c_top_C.spin = c_cen.spin).trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul f.spin).symm)
    · have hS : f.spin = FullSpinGroup.central * f.spin := (hBotCspin.trans hBot_spin).symm.trans ((by obtain ⟨_, hP⟩ := hEq; exact hP.1.2 : c_bot_C.spin = c_cen.spin).trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul f.spin).symm)
  refine ⟨hhCan, hhTopO, hhBotO, hGermSq,
    k_pb, k_y2, C₂_x2, C₂_pb, C_Q₂_y2, M₂, m_top, n_top, O₁_top, Q₂_top, p1_top, p2_top, mid_top,
    c_top, k_top1, k_top2, Cs_top, Ct_top,
    m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, c_can, m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, p2_bot, mid_bot,
    c_bot, k_bot1, k_bot2, Cs_bot, Ct_bot,
    mC, nC, O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, c_top_C, c_bot_C, kC1, kC2, Cs_C, Ct_C,
    hTopC0, hBotC0, ?_, ?_, ?_⟩
  · -- Top path conjuncts
    refine ⟨hAncC2x2, hTrans_pb, ⟨hg2pb0, h3b_anc_rt hg2pb0 (show L₂.cTo.affHom.base (f.affHom.base 0) = y₂ from hfEb ▸ hfE_y2) hAncQ2y2⟩,
      hO1top, hQ2top, hR1_O1top, hR2_L2top, hR2_Q2top,
      hMovX2.2.2.2.2.1, hMovX2.2.2.2.2.2.2.1, hMovY2.2.2.2.2.2.2.2.1, hMovY2.2.2.2.2.2.2.2.2.2.1,
      hSkyQ2top_y2, hNear_Q2top, hTop_base, hTop_spin,
      fun a b => ⟨(hctopDtgt_raw a b).1, (hctopDtgt_raw a b).2.mono_right (hfEDtgt (p1_E a) (mid_top b))⟩,
      fun a b => by rw [hctopK_raw a b, hfEK (p1_E a) (mid_top b)]; rfl,
      fun a1 a2 b1 b2 => by rw [hctopT_raw a1 a2 b1 b2, hfET]; rfl,
      fun a b => by rw [hctopF_raw a b, hFModL2_eq, hfEF (p1_E a) (mid_top b)]; rfl,
      hAncTopS, ⟨hTop0, h3b_anc_rt hTop0 hTop0 hAncTopT⟩, hctopRoot_fin, hctopSlitAll⟩
  · -- Bottom path conjuncts
    refine ⟨hQ1c, hQ2c, hR1_L1c, hR1_Q1c, hR2_Q2c, hCcanLift,
      hO1bot, hQ2bot, hR1_L1bot, hR1_O1bot, hR2_cbot, hR2_Q2bot, hSkyQ2bot, hNear_Q2bot,
      hBot_base, hBot_spin,
      hBotGuard_raw, hBotK_raw, hBotT_raw, hBotF_raw,
      hAncBotS, ⟨hBot0, h3b_anc_rt hBot0 hBot0 hAncBotT⟩, hcbotRoot_fin, hcbotSlitAll⟩
  · -- Common refinement conjuncts
    refine ⟨hO1C, hQ2C, hR1_topC, hR2_topC, hR1_O1C, hR2_Q2C,
      hSkyQ2C, hNearQ2C,
      hTopCspin.trans hTop_spin, hBotCspin.trans hBot_spin, hTopCbase, hBotCbase,
      hTopCDtgt, hTopCk, hTopCT, hTopCF, hBotGuard, hBotCk, hBotCT, hBotCF,
      hAncCsC, hAncCtC, hcTopC, hcBotC,
      hUniqueIso, hCenSep⟩

/-! ### Section 3: Clause (2c) Verbatim Wrapper -/

theorem S_j_6e_h3b_moving_actual_nat_square_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hS2H3 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3 : T_j_6e_h3m3_moving_guarded_common_ref_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1)
    (hh3b4 : T_j_6e_h3b4_moving_bottom_path_v1) :
    T_j_6e_h3b_moving_actual_nat_square_v1 := by
  refine ⟨fun Λ _ _ _ _ _ _ _ _ O₂ Q₂ oldO₂_0 oldQ₂_0 g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ h_leg₂ h_leg₂Inv L₂ W_L₂ f_Q₂ =>
      h3b_general_actual_nat_square h57 hSpin h83pb hAffGerm hCoverAnc hS2H3 hj6a
        hh3m2 hh3m3b hh3m3 hh3a1 hh3b1 hh3b2 hh3b3 hh3b4 Λ O₂ Q₂ oldO₂_0 oldQ₂_0 g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ h_leg₂ h_leg₂Inv L₂ W_L₂ f_Q₂,
    ?_⟩
  intro Can β hCan hβ Λ ι₂ α₂ _ _ O₂ root₂ hO₂
  let B₂ := β Λ O₂ root₂ hO₂
  let M₂ := Can Λ B₂.gE B₂.hgE
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  rcases hh3a1.2 Can β hCan hβ Λ O₂ root₂ hO₂ with ⟨δ_aff, hδaff_pos, hδaff_le, hδaff_W, hAffNat, _⟩
  rcases hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨h0_M₂, _, hBetaLeg₂, _⟩
  have hB₂_tail := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWbeta₂_o : IsOpen B₂.data.W_beta := hB₂_tail.1
  have h0_Wbeta₂ : (0 : MPt) ∈ B₂.data.W_beta := hB₂_tail.2.1
  have hWbeta₂_sub : B₂.data.W_beta ⊆ M₂.W_can := hB₂_tail.2.2.1
  have hMovB₂ := hB₂_tail.2.2.2.2.1
  have hρO₂_pos : 0 < B₂.data.ρ_O := hB₂_tail.2.2.2.2.2.1
  have hAdmO₂ := hB₂_tail.2.2.2.2.2.2.2.1
  have hAdmSrc₂ := hB₂_tail.2.2.2.2.2.2.2.2.1
  have hAdmQ₂ := hB₂_tail.2.2.2.2.2.2.2.2.2.1
  have hAdmTgt₂ := hB₂_tail.2.2.2.2.2.2.2.2.2.2
  have hMovM₂ := hM₂.2.2.2.2.2.2.2.2.1
  have hFlatM₂_an := hM₂.2.2.2.2.2.2.2.2.2.1
  rcases h3b_general_actual_nat_square h57 hSpin h83pb hAffGerm hCoverAnc hS2H3 hj6a
      hh3m2 hh3m3b hh3m3 hh3a1 hh3b1 hh3b2 hh3b3 hh3b4 Λ O₂ M₂.Q_can root₂ (M₂.oldQ_can 0 h0_M₂) B₂.gE M₂.hN_can
      B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can B₂.data.h_beta B₂.data.h_betaInv B₂.data.betaLeg
      B₂.data.W_beta M₂.f_can hO₂ hQcan₂ B₂.hgE hB₂.1 hM₂.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hBetaLeg₂ hWbeta₂_o h0_Wbeta₂
      (fun x hx =>
        let h1 := hMovB₂ x hx; let h2 := hMovM₂ x (hWbeta₂_sub hx)
        ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
         h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
         h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩)
      (fun I z hz => (hFlatM₂_an I z hz).mono hWbeta₂_sub)
      hρO₂_pos hAdmO₂ hAdmSrc₂ hAdmQ₂ hAdmTgt₂ with
    ⟨δ_sq, hδsq_pos, hδsq_le, _, hBuildSq⟩
  let δ : ℝ := min δ_aff δ_sq
  refine ⟨δ, lt_min hδaff_pos hδsq_pos, (min_le_left _ _).trans hδaff_le,
    fun x hb hφψ => hδaff_W x (Metric.ball_subset_ball (min_le_left _ _) hb) hφψ, ?_⟩
  intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 r1 r2 C1_f C2_f B₁ M₁ x₂ hBall hAnc1 hAnc2 hfRoot
  have hM₁ := hCan Λ B₁.gE B₁.hgE
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
  rcases hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨h0_M₁, _, hBetaLeg₁, _⟩
  have hBall_aff : M₂.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_aff :=
    Metric.ball_subset_ball (min_le_left _ _) hBall
  have hBall_sq : M₂.ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_sq :=
    Metric.ball_subset_ball (min_le_right _ _) hBall
  have hAff := hAffNat O₁ root₁ hO₁ B₂.data.ρ_O f.affHom f.spin hρO₂_pos le_rfl hfRoot.1 hBall_aff
  have hx₂_M₂ : B₂.data.h_beta.base (f.affHom.base 0) ∈ M₂.W_can := by
    rw [hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id_eq]
    exact (hδaff_W (f.affHom.base 0) hBall_aff hfRoot.1.2.2.1).2
  exact ⟨_, h0_M₁, hx₂_M₂, hAff.1,
    hBuildSq O₁ M₁.Q_can root₁ (M₁.oldQ_can 0 h0_M₁) B₁.data.h_beta B₁.data.h_betaInv B₁.data.betaLeg
      f oldO₂_x2 (M₂.oldQ_can (B₂.data.h_beta.base (f.affHom.base 0)) hx₂_M₂) C1_f C2_f _
      hO₁ hQcan₁ ⟨B₁.gE, B₁.hgE, hB₁.1⟩
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hBetaLeg₁ hBall_sq hAnc1 hAnc2 hfRoot (congrFun hAff.1 0) hAff.2.2.1 hAff.2.2.2.1 hAff.2.2.2.2.1 hAff.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
