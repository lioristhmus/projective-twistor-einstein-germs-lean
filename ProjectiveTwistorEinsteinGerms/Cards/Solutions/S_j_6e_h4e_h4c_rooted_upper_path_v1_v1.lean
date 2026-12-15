module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e2_eta_physical_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e5_eta_leg_moving_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_canonical_refinement_moving_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_eta_rooted_chart_retag_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_eta_neutral_spin_composite_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_top_horizontal_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_rooted_upper_path_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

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


set_option maxHeartbeats 1400000 in
theorem S_j_6e_h4e_h4c_rooted_upper_path_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hS2H3 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1)
    (hObjNbhd : T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1)
    (hResize : T_j_6e_h4e2_eta_physical_comp_v1)
    (hLegNbhd : T_j_6e_h4e5_eta_leg_moving_nbhd_v1)
    (hCover : T_j_6e_h4e_canonical_refinement_moving_cover_v1)
    (hRetag : T_j_6e_h4e_eta_rooted_chart_retag_v1)
    (hNeutral : T_j_6e_h4e_eta_neutral_spin_composite_v1)
    (hTopBase : T_j_6e_h4e_top_horizontal_base_v1) :
    T_j_6e_h4e_h4c_rooted_upper_path_v1 := by
  intro Λ ι₂ κ₂ α₂₀ β₂₀ _ _ _ O₂ Q₂ root₂ oldQ₂₀ h_leg₂ h_leg₂Inv L₂
    g_read hN_read ρ_read E_read φ_read ψ_read g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ W_Q₂
    hO₂ hQ₂ hAlBC hL₂ hWQ₂_o h0B hLocalQ₂ hRecSrc hRecTgt hAdmSrc hAdmQ₂ hAdmTgt₂ hUniqTgt
  let C_O₂ := opToCalibratedAffine O₂
  let C_Q₂ := opToCalibratedAffine Q₂
  have hρ₂_pos := hAdmTgt₂.1.1.1
  have hL₂_srcO := hL₂.1
  have hL₂_tgtO := hL₂.2.1
  have hL₂_srcRef := hL₂.2.2.1
  have hL₂_tgtRef := hL₂.2.2.2.1
  have hL₂_tail1 := hL₂.2.2.2.2.2.2.2.2.2.2
  have hL₂_tail2 := hL₂_tail1.2.2.2.2.2.2.2.2.2
  have hL₂_tail3 := hL₂_tail2.2.2.2.2.2.2.2.2.2
  have hL₂_cTo_spin : L₂.cTo.spin = 1 := hL₂_tail3.2.2.2.2.1
  have hL₂_cTo_base : L₂.cTo.affHom.base = h_leg₂.base := hL₂_tail3.2.2.2.2.2.2.1
  rcases hL₂_tail3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hTo₂0, _, hRootFlat, _, _, _, _⟩
  rcases hCover O₂ L₂.srcObj L₂.srcRef L₂.h_from_src hO₂ hL₂_srcO hL₂_srcRef
      hL₂_tail1.1 hL₂_tail1.2.1 hL₂_tail1.2.2.1 hL₂_tail1.2.2.2.1 with
    ⟨toS, hSB, hSV, hSF, hSC, hS_cov⟩
  rcases hCover Q₂ L₂.tgtObj L₂.tgtRef L₂.h_from_tgt hQ₂ hL₂_tgtO hL₂_tgtRef
      hL₂_tail2.1 hL₂_tail2.2.1 hL₂_tail2.2.2.1 hL₂_tail2.2.2.2.1 with
    ⟨toT, hTB, hTV, hTF, hTC, hT_cov⟩
  have hL₂_cTo_root := hRetag L₂.N1 (hTo₂0.symm ▸ L₂.N2) hAdmTgt₂.1 hρ₂_pos hTo₂0 hRootFlat
  have hSkyTgt0 := h3b_sky0 hL₂_tgtO
  have hClockTgt0 := h3b_moving_clock_ref hQ₂ hL₂_tgtO hL₂_tgtRef (h3b_near0 hL₂_tgtRef)
    ((hLocalQ₂ 0 h0B).2)
  rcases hS2H3.1 L₂.N1 (hTo₂0.symm ▸ L₂.N2) hL₂_srcO hL₂_tgtO hRecSrc hRecTgt hAdmSrc hAdmTgt₂
      (hTo₂0.symm ▸ hSkyTgt0) (hTo₂0.symm ▸ hClockTgt0) hL₂_cTo_root with
    ⟨δ_S2, hδS2_pos, hδS2_le, hS2_comp⟩
  rcases hh3a1.1.1 hTC hTB hL₂_tail2.2.2.2.1 hL₂_tail2.1
      (by rw [hL₂_tail2.2.1, hTV]) hAdmQ₂ hAdmTgt₂ with
    ⟨W_pbT, hWpbT_o, h0_WpbT, hCompR_Tgt⟩
  rcases hLegNbhd L₂ hO₂ hQ₂ hL₂ with ⟨W_L₂, _, hWL₂_o, h0_WL₂, hMov, _, _⟩
  rcases hObjNbhd.1 O₂ hO₂ with ⟨W_O₂, hWO₂_o, h0_WO₂, hO₂loc, _, _⟩
  let W := (W_L₂ ∩ W_O₂) ∩ h_leg₂.base ⁻¹' (W_pbT ∩ W_Q₂)
  have hW : W ∈ 𝓝 (0 : MPt) := by
    refine Filter.inter_mem ((hWL₂_o.inter hWO₂_o).mem_nhds ⟨h0_WL₂, h0_WO₂⟩) ?_
    exact hAlBC.1.continuousAt.preimage_mem_nhds
      (by rw [hAlBC.2.1]; exact (hWpbT_o.inter hWQ₂_o).mem_nhds ⟨h0_WpbT, h0B⟩)
  have hW_read : φ_read ⁻¹' W ∈ 𝓝 (0 : MPt) :=
    hAdmSrc.1.2.2.1.continuousAt.preimage_mem_nhds (by rw [hAdmSrc.1.2.2.2.1]; exact hW)
  rcases Metric.mem_nhds_iff.mp hW_read with ⟨δ_W, hδW, hδW_sub⟩
  let δ := min ρ₂ (min δ_S2 δ_W)
  have hδ_le_ρ₂ : δ ≤ ρ₂ := min_le_left _ _
  have hδ_le_S2 : δ ≤ δ_S2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_W : δ ≤ δ_W := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min hρ₂_pos (lt_min hδS2_pos hδW), ?_⟩
  intro ι₁ α₁ γ₁ γ₂ α₂' β₂' _ _ _ _ _ _ O₁ root₁ f oldO₂_x2 oldQ₂_y2
    r1 r2 C1_f C2_f ρ_init g₁ hO₁ hg₁ hRecO₁ hb hAnc1f hAnc2f hfRoot hψ hhTopO
  let C_O₁ := opToCalibratedAffine O₁
  let x₂ := f.affHom.base 0
  let y₂ := h_leg₂.base x₂
  have hxW : x₂ ∈ W := by
    have hmem : φ_read (ψ_read x₂) ∈ W := hδW_sub (Metric.ball_subset_ball hδ_le_W hb)
    change φ_read (ψ_read (f.affHom.base 0)) ∈ W at hmem
    change f.affHom.base 0 ∈ W
    rwa [hfRoot.1.2.2.1] at hmem
  have hyW : y₂ ∈ W_pbT ∩ W_Q₂ := hxW.2
  have hSkyO₂ := (hO₂loc x₂ hxW.1.2).1
  have hL₂loc := hMov x₂ hxW.1.1
  have hSkySrc := hL₂loc.1
  have hNearSrc := hL₂loc.2.2.1
  have hyLeg : L₂.cTo.affHom.base x₂ = y₂ := congrFun hL₂_cTo_base x₂
  have hSkyTgt : h4HasLocalSkyModuleDataV1 L₂.tgtObj y₂ := hyLeg ▸ hL₂loc.2.2.2.1
  have hNearTgt : h4IsOpRefinementNear Q₂ L₂.tgtObj L₂.tgtRef y₂ := hyLeg ▸ hL₂loc.2.2.2.2.1
  have hCovSrc := hS_cov x₂ hNearSrc
  have hCovTgt := hT_cov y₂ hNearTgt
  have hSkyQ₂ := (hLocalQ₂ y₂ hyW.2).1
  have hfRead : IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ_read E_read φ_read ψ_read f C1_f C2_f :=
    ⟨hResize.2.2 C_O₁ C_O₂ ρ_init ρ_read E_read φ_read ψ_read f.affHom f.spin hfRoot.1
      (Metric.ball_subset_ball (hδ_le_S2.trans hδS2_le) hb), hfRoot.2⟩
  have hBall : ψ_read x₂ ∈ Metric.ball (0 : Point) ρ₂ :=
    Metric.ball_subset_ball hδ_le_ρ₂ hb
  rcases hh3b1.2.2.2.1 O₁ O₂ O₁ O₂ L₂.srcObj id id L₂.srcRef toS ρ_read E_read φ_read ψ_read f root₁ oldO₂_x2 C1_f C2_f
      hO₁ hO₂ hO₁ hO₂ hL₂_srcO (h3b_ref_id hO₁) (h3b_ref_id hO₂) hL₂_srcRef
      hSkyO₂ hSkyO₂ hSkySrc (h3b_near_id hO₂ hSkyO₂) hNearSrc
      hSB hSV hSF hSC hCovSrc
      hAnc1f hAnc2f hfRead with
    ⟨mE, O₁_E, r1_E, h_from1E, f_E, kE1, k_pb, Cs_E, C₂_x2, hfE0,
      hO1E, hR1OE, hFEb, hFEs, hFEf, hFEc, hfEb, hfEspin, hfEK, hfET, hfEF, hfEDtgt,
      _, hAncSE, hAncC2x2, hStdSE, hStdC2x2, hFlSE, hFlC2x2, hfERoot⟩
  rcases hh3m2.1 Q₂ L₂.tgtObj L₂.tgtRef y₂ oldQ₂_y2 hQ₂ hL₂_tgtO hL₂_tgtRef
      hSkyQ₂ hSkyTgt hNearTgt with
    ⟨k_y2, C_Q₂_y2_raw, hAncQ2y2, hStdQ2y2, hFlQ2y2⟩
  let g₂_pb : CalibratedAffineHom (Fin L₂.m) (Fin L₂.n) :=
    { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (f.affHom.base u) }
  have hg2pb0 : g₂_pb.base 0 = y₂ := by change L₂.cTo.affHom.base x₂ = h_leg₂.base x₂; rw [hL₂_cTo_base]
  have hfE_y2 : L₂.cTo.affHom.base (f_E.affHom.base 0) = y₂ := by rw [hfE0, hL₂_cTo_base]
  rcases hS2_comp Cs_E (hfE0.symm ▸ C₂_x2) (hfE_y2.symm ▸ C_Q₂_y2_raw) hO1E
      (by rw [hfE0]; exact Metric.ball_subset_ball hδ_le_S2 hb)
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
  let C_at (b : MPt → MPt) (hby : L₂.cTo.affHom.base (b 0) = y₂) :
      H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_y2) (fun _ => L₂.tgtObj)
        (fun _ => L₂.cTo.affHom.base (b 0))
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom (L₂.cTo.affHom.base (b 0)) j) :=
    @Eq.rec MPt y₂
      (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_y2) (fun _ => L₂.tgtObj)
        (fun _ => z) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom z j))
      C_Q₂_y2_raw (L₂.cTo.affHom.base (b 0)) hby.symm
  have hCastTop : ∀ {b1 b2 : MPt → MPt} {x : MPt} (hb : b1 = b2)
      (hb0 : b1 0 = x) (hby : L₂.cTo.affHom.base (b1 0) = y₂)
      (Cx : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => L₂.srcObj) (fun _ => x)
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom x j))
      (C2pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb)
        (fun _ => h4ReindexPointV1 L₂.srcObj b1) (fun _ => (0 : MPt))
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom (b1 0) j))
      (M : h4HasSliceGluedModuleMapsV1 (h4ReindexPointV1 L₂.srcObj b1) L₂.tgtObj
        { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (b1 u) }
        L₂.cTo.kOp L₂.cTo.TOp C2pb (C_at b1 hby)),
      j6eTransportedRootAt (hb0.symm ▸ Cx) C2pb →
      ∃ (C₂_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb)
          (fun _ => h4ReindexPointV1 L₂.srcObj b2) (fun _ => (0 : MPt))
          (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 L₂.srcObj b2).modDom 0 j))
        (M₂ : h4HasSliceGluedModuleMapsV1 (h4ReindexPointV1 L₂.srcObj b2) L₂.tgtObj
          { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (b2 u) }
          L₂.cTo.kOp L₂.cTo.TOp C₂_pb (C_at b2 (hb ▸ hby))),
        j6eTransportedRootAt Cx C₂_pb ∧
        Classical.choose (Classical.choose_spec M₂) = Classical.choose (Classical.choose_spec M) := by
    rintro b1 _ _ rfl rfl hby Cx C2pb M hTr
    exact ⟨C2pb, M, hTr, rfl⟩
  rcases hCastTop hfEb hfE0 hfE_y2 C₂_x2 C₂_pb_raw M₂_raw hTrans_raw with
    ⟨C₂_pb, M₂, hTrans_pb, hFModL2_eq⟩
  let C_Q₂_y2 := C_at f.affHom.base (hfEb ▸ hfE_y2)
  have hKAB : K_AB = f.spin := by
    rw [hTo₂0, hAdmTgt₂.1.2.2.2.2.2.2.1, hfE0, hL₂_cTo_base, hfEspin] at hArrComp_top
    exact hNeutral hAdmTgt₂.1 hBall hψ hL₂_cTo_spin hArrComp_top
  have hTop_base : c_top.affHom.base = (fun u => L₂.cTo.affHom.base (f.affHom.base u)) := by rw [hctopBase_raw, hfEb]
  have hTop0 : c_top.affHom.base 0 = y₂ := by rw [hTop_base]; exact hg2pb0
  have hTop_spin : c_top.spin = f.spin := hctopSpin_raw.trans hKAB
  let p1_top : Fin m_top → ι₁ := r1_E ∘ p1_E
  have hR1_O1top : IsOpFiniteRefinementV2 O₁ O₁_top p1_top := hAffGerm.1 hO₁ hO1E hO1top hR1OE hR1_Etop
  have hR2_Q2top : IsOpFiniteRefinementV2 Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) :=
    hAffGerm.1 hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top
  have hNear_Q2top : h4IsOpRefinementNear Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) y₂ :=
    hh3b2.2.2.2.1 hL₂_tgtO hR2_L2top hNearTgt (hfE_y2 ▸ hNear_L2top)
  have hSkyQ2top_y2 : h4HasLocalSkyModuleDataV1 Q₂_top y₂ := hfE_y2 ▸ hSkyQ2top
  rcases hAncSE.2 with ⟨CsA_t, oldSE, hAncSE_O, hIdxSE_O, hFlSE_O, hSameSE_O⟩
  rcases hAncQ2y2.2 with ⟨CtA_t, oldQ2y, hAncQ2y_O, hIdxQ2y_O, hFlQ2y_O, hSameQ2y_O⟩
  have hSameTop1_O : h4SameOriginalRootSliceV1 CsA_t C1_top_raw (oldSE ∘ old1_t) :=
    hCoverAnc.2.2.2.2.2.2.1 hR1_Etop (h3b_near0 hR1_Etop) hSameAtTop1.1 hSameSE_O hSameTop1
  have hSAT3 := h3b_comp_sameAt hfE_y2 hR2_L2top (hfE_y2 ▸ hNear_L2top) hSameQ2y_O hSameAtTop3
  rcases hh3m2.2 Λ O₁ Q₂ O₁_top Q₂_top p1_top (L₂.tgtRef ∘ p2_top) r1_E L₂.tgtRef ρ₂ E₂ φ₂ ψ₂ y₂ c_top
      root₁ oldQ₂_y2 CsA_t CtA_t C1_top_raw (hfE_y2 ▸ C3_top_raw) (oldSE ∘ old1_t) (oldQ2y ∘ old3_t) hTop0
      hO₁ hQ₂ hO1top hQ2top hR1_O1top hR2_Q2top hSkyQ₂ hSkyQ2top_y2 hNear_Q2top hAncSE_O hAncQ2y_O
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
  rcases hh3b1.2.2.1.2.1 Q₂ L₂.tgtObj Q₂_top L₂.tgtRef p2_top y₂ toT h_to_top2
      hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top hNearTgt
      hTB hTV hTF hTC hCovTgt
      hTtop2b hTtop2t hTtop2i hTtop2c (hfE_y2 ▸ hTtop2cov) with
    ⟨h_to_topQ, hTtopQb, hTtopQt, hTtopQi, hTtopQc, hTtopQcov⟩
  -- Prove hTop_germ_O : c_top ~ h_to_topQ ∘ (h_leg₂ ∘ f) ∘ h_from_topO cleanly via hEquiv_Tgt₂ + hh3m3b.2.1 + hh3b1.2.1 + hh3b2!
  let hTopO := h4CompAffHom C_O₂ f.affHom h_leg₂
  let hTopMid := h4CompAffHom (opToCalibratedAffine L₂.srcObj) f_E.affHom L₂.cTo.affHom
  have hTopO_top := hh3a1.1.2 (h3b_cal hO1top) (h3b_cal hO₁) hFtopOc hFtopOb hAdmQ₂ le_rfl hhTopO
  have hTopO_topT := hCompR_Tgt (h3b_cal hO1top) le_rfl hTopO_top.2
    (by rw [hTopO_top.1]; exact hyW.1)
  have hBases := hTopBase C_O₁ C_O₂ (opToCalibratedAffine L₂.srcObj) C_Q₂
    f.affHom f_E.affHom h_leg₂ L₂.cTo.affHom h_from1E toT hfEb hL₂_cTo_base hFEb hTB
  have hTopMid_base : hTopMid.base = h_leg₂.base ∘ f.affHom.base := hBases.1
  have hTopO_base : hTopO.base = h_leg₂.base ∘ f.affHom.base := rfl
  have hTopO0 : hTopO.base 0 = y₂ := rfl
  have hMidTop := hh3a1.1.2 (h3b_cal hO1top) (h3b_cal hO1E) hFtopEc hFtopEb hAdmTgt₂ le_rfl
    (hKAB ▸ hTopMidArr)
  have hGermTop : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine L₂.tgtObj)
      (h4CompAffHom (opToCalibratedAffine O₁_E) h_from_topE hTopMid)
      (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) toT) :=
    hUniqTgt hO₁ hg₁ hRecO₁ f.spin (h_leg₂.base ∘ f.affHom.base)
      O₁_top h_from_topO _ _ hO1top hFtopOc hFtopOb hMidTop.2 hTopO_topT.2
      (hMidTop.1.trans hTopMid_base) (hTopO_topT.1.trans (hTopO_top.1.trans hTopO_base))
  have hTop_germ_O : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₂_top)
      (c_top.affHom, c_top.spin)
      (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) h_to_topQ, f.spin) := by
    have hTtop2cov_y2 : ∀ a b z j, AtlasInChart L₂.tgtObj.OY (L₂.tgtObj.Q y₂ a b z) j →
        atlasCoord L₂.tgtObj.phiY (L₂.tgtObj.Q y₂ a b z) j ∈ h_to_top2.Vsrc j := hfE_y2 ▸ hTtop2cov
    have h2 := hh3b3.2.2.2.1 (h3b_cal hO1top) (h3b_cal hL₂_tgtO) (h3b_cal hQ2top)
      hMidTop.2 hTopO_topT.2 hTtop2c hTtop2b
      (by rw [hMidTop.1, hBases.2.2.1]; exact hTtop2cov_y2) hGermTop
    have h3 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₂_top)
        (h4CompAffHom (opToCalibratedAffine L₂.tgtObj) (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) toT) h_to_top2)
        (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO hTopO) h_to_topQ) :=
      hh3b2.2.2.2.2.1 hO1top hQ₂ hL₂_tgtO hQ2top hL₂_tgtRef hR2_L2top hR2_Q2top
        (by rw [hTopO_top.1, hTopO0]; exact hSkyQ₂)
        (by rw [hTopO_top.1, hTopO0]; exact hSkyTgt)
        (by rw [hTopO_top.1, hTopO0]; exact hSkyQ2top_y2)
        (by rw [hTopO_top.1, hTopO0]; exact hNearTgt)
        (by rw [hTopO_top.1, hTopO0]; exact hfE_y2 ▸ hNear_L2top)
        (by rw [hTopO_top.1, hTopO0]; exact hNear_Q2top)
        hTB hTV hTF hTC
        (by rw [hTopO_top.1, hTopO0]; exact hCovTgt)
        hTtop2b hTtop2t hTtop2i hTtop2c (by rw [hTopO_top.1, hTopO0]; exact hTtop2cov_y2)
        hTtopQb hTtopQt hTtopQi hTtopQc (by rw [hTopO_top.1, hTopO0]; exact hTtopQcov) hTopO_top.2
    have hMU_a := hh3b3.1 (h3b_cal hL₂_tgtO) hMidTop.2.2.2.2.2.2.2.1.1 hTtop2c.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hMidTop.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtop2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_c := hh3b3.1 (h3b_cal hL₂_tgtO) hTopO_topT.2.2.2.2.2.2.2.1.1 hTtop2c.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hTopO_topT.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtop2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_d := hh3b3.1 (h3b_cal hQ₂) hTopO_top.2.2.2.2.2.2.2.1.1 hTtopQc.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hTopO_top.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTtopQc.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hChain := hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hQ2top) hMU_a.1 hMU_d.2 hctopGerm_raw.1
      (hAffGerm.2.1.2.2 (h3b_cal hO1top) (h3b_cal hQ2top) hMU_c.1 hMU_d.2 h2 h3)
    exact ⟨hChain, hTop_spin⟩
  refine ⟨k_pb, k_y2, C₂_x2, C₂_pb, C_Q₂_y2, M₂, m_top, n_top, O₁_top, Q₂_top, p1_top, p2_top, mid_top,
    c_top, k_top1, k_top2, Cs_top, Ct_top, h_from_topO, h_to_topQ, hTop0, ?_,
    hFtopOb, hFtopOs, hFtopOf, hFtopOc, hTtopQb, hTtopQt, hTtopQi, hTtopQc, hTtopQcov,
    h3b_anc_fix hTop0 hTop0 hAncTopT, hTop_germ_O⟩
  · refine ⟨hAncC2x2, hTrans_pb, ⟨hg2pb0, h3b_anc_rt hg2pb0 (show L₂.cTo.affHom.base (f.affHom.base 0) = y₂ from hfEb ▸ hfE_y2) hAncQ2y2⟩,
      hO1top, hQ2top, hR1_O1top, hR2_L2top, hR2_Q2top,
      hSkySrc, hNearSrc, hSkyTgt, hNearTgt,
      hSkyQ2top_y2, hNear_Q2top, hTop_base, hTop_spin,
      fun a b => ⟨(hctopDtgt_raw a b).1, (hctopDtgt_raw a b).2.mono_right (hfEDtgt (p1_E a) (mid_top b))⟩,
      fun a b => by rw [hctopK_raw a b, hfEK (p1_E a) (mid_top b)]; rfl,
      fun a1 a2 b1 b2 => by rw [hctopT_raw a1 a2 b1 b2, hfET]; rfl,
      fun a b => by rw [hctopF_raw a b, hFModL2_eq, hfEF (p1_E a) (mid_top b)]; rfl,
      hAncTopS, ⟨hTop0, h3b_anc_rt hTop0 hTop0 hAncTopT⟩, hctopRoot_fin, hctopSlitAll⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
