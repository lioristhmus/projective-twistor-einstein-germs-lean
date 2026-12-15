module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_unconditional_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b4_moving_bottom_path_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3b4_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b4_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3b4_cal hO).1.1

private lemma h3b4_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3b4_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3b4_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3b4_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3b4_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b4_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b4_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h3b4_cast_std {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b))
    (hS : h4RootSliceStandardAtV1 C) : h4RootSliceStandardAtV1 (h.symm ▸ C) := by
  cases h; exact hS

private lemma h3b4_cast_fl {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b))
    (hF : C.flat x ((false, false), false) f1CalibratedConePt = O.coneFrame x) :
    (h.symm ▸ C).flat y ((false, false), false) f1CalibratedConePt = O.coneFrame y := by
  cases h; exact hF

private lemma h3b4_cast_anc_ref {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref (h.symm ▸ old) (h.symm ▸ C) := by
  cases h; exact hA

private lemma h3b4_cast_root_tgt {ι κ α β : Type} [Fintype α] [Fintype β]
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

private lemma h3b4_cast_root_fix {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop}
    {w y : MPt} (h1 : c.affHom.base 0 = w) (h2 : w = y)
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => w)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom w b)}
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs
      (@Eq.rec MPt w (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom w b)) Ct (c.affHom.base 0) h1.symm)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 ρ E φ ψ c Cs
      (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
        (h2 ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
        (c.affHom.base 0) (h1.trans h2).symm) := by
  cases h2; exact hR

private lemma h3b4_comp_sameAt {ι κ μ α β γ : Type} [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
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

private lemma h3b4_moving_clock_ref {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref) (hNear : h4IsOpRefinementNear O O' ref x)
    (hClk : ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u) :
    ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O' u := by
  have hA := h3b4_at hO; have hA' := h3b4_at hO'
  filter_upwards [hClk, hNear] with u hu hNu a b z i j hi hj
  rcases (hNu.1 a b z).2 i hi with ⟨hSi, hTi⟩
  rcases (hNu.1 a b z).2 j hj with ⟨hSj, hTj⟩
  have hSia := h3b4_same_symm hA hSi
  have hSja := h3b4_same_symm hA hSj
  have hOv := (h3b4_same_trans hA' (h3b4_same_symm hA' (h3b4_in_coord hi)) (h3b4_in_coord hj)).1
  have hRij := hRef.2.2.2.2.2.2.1 i j _ hOv
  dsimp only; rw [hTi, hTj, hRij.2.1, hRij.2.2, ← hSia.2]
  exact hu a b z (ref i) (ref j) hSia.1 hSja.1

private lemma h3b4_aff_base_eq {ι κ : Type} (h : CalibratedAffineHom ι κ) {b : MPt → MPt}
    (hb : h.base = b) : ({ h with base := b } : CalibratedAffineHom ι κ) = h := by
  subst hb; rfl

private lemma h3b4_pb_eq {ι κ : Type} (c : OpPhysicalComparison ι κ) {b : MPt → MPt} (hb : b = id) :
    ({ c with affHom := { c.affHom with base := fun u => c.affHom.base (b u) } } :
      OpPhysicalComparison ι κ) = c := by
  subst hb; rfl

private lemma h3b4_arr_pb {α ν μ : Type} {CA : CalibratedAffineTuple α} {CB : CalibratedAffineTuple ν}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {Qm Q : IndependentOperatorTuple μ} {h1 h1' : CalibratedAffineHom α μ}
    {c2 c2' : OpPhysicalComparison μ ν}
    (hQ : Qm = Q) (hh : h1 = h1') (hc : c2 = c2')
    (h : IsCalibratedAffinePhysicalArrow CA CB ρ E φ ψ
      (h4CompAffHom (opToCalibratedAffine Qm) h1 c2.affHom) c2.spin) :
    IsCalibratedAffinePhysicalArrow CA CB ρ E φ ψ
      (h4CompAffHom (opToCalibratedAffine Q) h1' c2'.affHom) c2'.spin := by
  subst hQ hh hc; exact h

private lemma h3b4_germ_pb {α β ε μ ν : Type} {CA : CalibratedAffineTuple α} {CB : CalibratedAffineTuple β}
    {CQ : CalibratedAffineTuple ν} {CE : CalibratedAffineTuple ε}
    {hb : CalibratedAffineHom α β} {sb : FullSpinGroup.Spin}
    {hf : CalibratedAffineHom α ε} {ht : CalibratedAffineHom ν β}
    {Qm Q : IndependentOperatorTuple μ} {h1 h1' : CalibratedAffineHom ε μ}
    {c2 c2' : OpPhysicalComparison μ ν}
    (hQ : Qm = Q) (hh : h1 = h1') (hc : c2 = c2')
    (h : CalibratedAffinePhysicalArrowGermEq CA CB (hb, sb)
      (h4CompAffHom CQ (h4CompAffHom CE hf (h4CompAffHom (opToCalibratedAffine Qm) h1 c2.affHom)) ht,
        c2.spin)) :
    CalibratedAffineComparisonGermEq CA CB hb
      (h4CompAffHom CQ (h4CompAffHom CE hf (h4CompAffHom (opToCalibratedAffine Q) h1' c2'.affHom)) ht) := by
  subst hQ hh hc; exact h.1

private lemma h3b4_dtgt_pb {α β ε μ ν : Type} {Os : IndependentOperatorTuple α}
    {Ot : IndependentOperatorTuple β} {OE : IndependentOperatorTuple ε} {Q3 : IndependentOperatorTuple ν}
    {hc3 : CalibratedAffineHom α β} {h1 : CalibratedAffineHom ε μ}
    {Qm Q : IndependentOperatorTuple μ} {c2 c2' : OpPhysicalComparison μ ν}
    {p1 : α → ε} {mid : β → μ} {p3 : β → ν}
    (hQ : Qm = Q) (hc : c2 = c2')
    (h : ∀ a b, opCompDtgt Os Ot hc3 a b ⊆ opCompDtgt Qm Q3 c2.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap Qm c2.affHom (mid b) (p3 b)) (opCompDtgt Os Ot hc3 a b)
        (opCompDtgt OE Q h1 (p1 a) (mid b))) :
    ∀ a b, opCompDtgt Os Ot hc3 a b ⊆ opCompDtgt Q Q3 c2'.affHom (mid b) (p3 b) ∧
      Set.MapsTo (opCompPhaseMap Q c2'.affHom (mid b) (p3 b)) (opCompDtgt Os Ot hc3 a b)
        (opCompDtgt OE Q h1 (p1 a) (mid b)) := by
  subst hQ hc; exact h

set_option maxHeartbeats 800000 in
theorem S_j_6e_h3b4_moving_bottom_path_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hLift : T_h_4c2c_unconditional_arrow_lift_v1)
    (hS2H3 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1) :
    T_j_6e_h3b4_moving_bottom_path_v1 := by
  intro Λ ι₁ κ₁ κ₂ α₁ β₁ β₂' _ _ _ O₁ Q₁ Q₂ root₁ oldQ₁ h_leg₁ h_leg₁Inv L₁
    g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ h_can s y₂ oldQ₂_y2 W_Q₂ f_Q₂
    hO₁ hQ₁ hQ₂ _ hLeg₁_b _ _ hL₁ hρ₂_pos hAdmQ₂ hWQ₂_o hy₂_W hSkyQ₂ hClkQ₂
    hFlatQ₂_iso hFlatQ₂_an hCanBase hhCan hhBotO hUniq
  let C_O₁ := opToCalibratedAffine O₁
  let C_Q₁ := opToCalibratedAffine Q₁
  let C_Q₂ := opToCalibratedAffine Q₂
  have hL₁_srcO : IsIndependentOperatorObjectV2 Λ L₁.srcObj := hL₁.1
  have hL₁_tgtO : IsIndependentOperatorObjectV2 Λ L₁.tgtObj := hL₁.2.1
  have hL₁_srcRef : IsOpFiniteRefinementV2 O₁ L₁.srcObj L₁.srcRef := hL₁.2.2.1
  have hL₁_tgtRef : IsOpFiniteRefinementV2 Q₁ L₁.tgtObj L₁.tgtRef := hL₁.2.2.2.1
  have hL₁_t1 := hL₁.2.2.2.2.2.2.2.2.2.2
  have hL₁_hfromSrc_b := hL₁_t1.1; have hL₁_hfromSrc_Vs := hL₁_t1.2.1
  have hL₁_hfromSrc_f := hL₁_t1.2.2.1; have hL₁_hfromSrc_c := hL₁_t1.2.2.2.1
  have hL₁_t2 := hL₁_t1.2.2.2.2.2.2.2.2.2
  have hL₁_hfromTgt_b := hL₁_t2.1; have hL₁_hfromTgt_Vs := hL₁_t2.2.1
  have hL₁_hfromTgt_f := hL₁_t2.2.2.1; have hL₁_hfromTgt_c := hL₁_t2.2.2.2.1
  have hL₁_t3 := hL₁_t2.2.2.2.2.2.2.2.2.2
  have hL₁_N2std := hL₁_t3.2.1
  have hL₁_N1anc := hL₁_t3.2.2.1
  have hL₁_N2anc := hL₁_t3.2.2.2.1
  have hL₁_cTo_spin : L₁.cTo.spin = 1 := hL₁_t3.2.2.2.2.1
  have hL₁_cTo_base : L₁.cTo.affHom.base = id := hL₁_t3.2.2.2.2.2.2.1.trans hLeg₁_b
  have hL₁_cTo_cmp := hL₁_t3.2.2.2.2.2.2.2.2.1
  rcases hL₁_t3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hTo₁0, _, hL₁_cTo_root0, _, _, _, _⟩
  let h_can_L1 := h4CompAffHom C_Q₁ L₁.h_from_tgt h_can
  have hhCanL1 := hh3a1.1.2 (h3b4_cal hL₁_tgtO) (h3b4_cal hQ₁) hL₁_hfromTgt_c hL₁_hfromTgt_b hAdmQ₂ le_rfl hhCan
  have hCanL1_b0 : h_can_L1.base 0 = y₂ := by rw [congrFun hhCanL1.1 0, hCanBase]
  rcases hh3b3.2.2.2.2.2.1 oldQ₁ L₁.N2 hQ₁ hL₁_tgtO hL₁_tgtRef hL₁_N2std hL₁_N2anc with
    ⟨oldL1_tgt, hOldL1Keep, hOldL1Atlas⟩
  rcases hLift L₁.tgtObj Q₂ ρ₂ E₂ φ₂ ψ₂ h_can_L1 s oldL1_tgt (hCanL1_b0.symm ▸ oldQ₂_y2)
      hL₁_tgtO hQ₂ hhCanL1.2 (hCanL1_b0.symm ▸ hSkyQ₂) (hCanL1_b0.symm ▸ hClkQ₂)
      ⟨W_Q₂, f_Q₂, hWQ₂_o.mem_nhds (by rw [hCanL1_b0]; exact hy₂_W), hWQ₂_o, hFlatQ₂_iso, hFlatQ₂_an⟩ with
    ⟨m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, h_from_c, h_to_c, c_can, γc1, γc2, fγc1, fγc2,
      Cs_c_anc, Ct_c_anc, N1_c, N2_c, old1_c, old2_c, hccan0_raw,
      hQ1c, hQ2c, hR1_L1c, hR2_Q2c, hSkyQ2c_raw, hNear_Q2c_raw,
      hFcb, hFcs, hFcf, hFcc, hTcb, hTct, hTci, hTcc, hTccov_raw,
      hccanBase_raw, hccanSpin, hccanGerm_raw, hAncCsc, hAncCtc, hIdxC1, hIdxC2, hFlC1, hFlC2,
      hSameC1, hSameC2, hccanRoot_raw⟩
  let _ : Fintype γc1 := fγc1; let _ : Fintype γc2 := fγc2
  have hccanBase : c_can.affHom.base = h_can.base := hccanBase_raw.trans hhCanL1.1
  have hccan0 : c_can.affHom.base 0 = y₂ := hccan0_raw.trans hCanL1_b0
  have hR1_Q1c : IsOpFiniteRefinementV2 Q₁ Q₁_c (L₁.tgtRef ∘ r1_c) := hAffGerm.1 hQ₁ hL₁_tgtO hQ1c hL₁_tgtRef hR1_L1c
  have hSkyQ2c : h4HasLocalSkyModuleDataV1 Q₂_c y₂ := hCanL1_b0 ▸ hSkyQ2c_raw
  have hNear_Q2c : h4IsOpRefinementNear Q₂ Q₂_c r2_c y₂ := hCanL1_b0 ▸ hNear_Q2c_raw
  have hTccov : ∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q y₂ a b z) j → atlasCoord Q₂.phiY (Q₂.Q y₂ a b z) j ∈ h_to_c.Vsrc j :=
    hCanL1_b0 ▸ hTccov_raw
  rcases hh3b1.2.2.1.1 Q₁ L₁.tgtObj Q₁_c L₁.tgtRef r1_c L₁.h_from_tgt h_from_c
      hQ₁ hL₁_tgtO hQ1c hL₁_tgtRef hR1_L1c hL₁_hfromTgt_b hL₁_hfromTgt_Vs hL₁_hfromTgt_f hL₁_hfromTgt_c
      hFcb hFcs hFcf hFcc with
    ⟨h_from_cQ1, hFcQ1b, hFcQ1s, hFcQ1f, hFcQ1c⟩
  rcases hh3b1.2.2.1.2.2 L₁.tgtObj Q₁_c r1_c h_from_c hL₁_tgtO hQ1c hR1_L1c hFcb hFcs hFcf hFcc with
    ⟨h_to_cL1, hTcL1b, hTcL1t, hTcL1i, hTcL1c, hTcL1cov⟩
  have hL₁_cTo_root : IsRootedOpPhysicalComparisonV1 L₁.srcObj L₁.tgtObj ρ₂ E₂ φ₂ ψ₂ L₁.cTo L₁.N1 (hTo₁0.symm ▸ L₁.N2) :=
    hh3b1.1.2 L₁.N1 (hTo₁0.symm ▸ L₁.N2) hAdmQ₂.1 hρ₂_pos hL₁_cTo_base hL₁_cTo_spin hL₁_cTo_cmp hL₁_cTo_root0
  rcases hh3b1.2.2.2.1 O₁ Q₁ L₁.srcObj L₁.tgtObj Q₁_c L₁.srcRef L₁.tgtRef r1_c h_to_cL1 ρ₂ E₂ φ₂ ψ₂ L₁.cTo
      root₁ (hTo₁0.symm ▸ oldQ₁) L₁.N1 (hTo₁0.symm ▸ L₁.N2)
      hO₁ hQ₁ hL₁_srcO hL₁_tgtO hQ1c hL₁_srcRef hL₁_tgtRef hR1_L1c
      (hTo₁0.symm ▸ h3b4_sky0 hQ₁) (hTo₁0.symm ▸ h3b4_sky0 hL₁_tgtO) (hTo₁0.symm ▸ h3b4_sky0 hQ1c)
      (hTo₁0.symm ▸ h3b4_near0 hL₁_tgtRef) (hTo₁0.symm ▸ h3b4_near0 hR1_L1c)
      hTcL1b hTcL1t hTcL1i hTcL1c (hTo₁0.symm ▸ hTcL1cov)
      hL₁_N1anc (h3b4_cast_anc_ref hTo₁0 hL₁_N2anc) hL₁_cTo_root with
    ⟨mE1, L₁_src_E, r1_L1E, h_from_L1E, L₁_r, kE1s, kE1t, Cs_L1E, Ct_L1E_raw, hL1r0_raw,
      hL1srcE, hR1_L1E, hFL1Eb, hFL1Es, hFL1Ef, hFL1Ec, hL1rb_raw, _,
      hL1rK, hL1rT, hL1rF, hL1rDtgt, _, hAncSL1E, hAncTL1E_raw, hStdSL1E, hStdTL1E_raw,
      hFlSL1E, hFlTL1E_raw, hL1rRoot_raw⟩
  have hL1rb : L₁_r.affHom.base = id := hL1rb_raw.trans hL₁_cTo_base
  have hL1r0 : L₁_r.affHom.base 0 = 0 := by rw [hL1rb, id_eq]
  let Ct_L1E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1t) (fun _ => Q₁_c) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom 0 b) := hTo₁0 ▸ Ct_L1E_raw
  have hAncTL1E_Q1 : j6eRefRootSliceAnchoredTo (L₁.tgtRef ∘ r1_c) oldQ₁ Ct_L1E := by
    have hG : ∀ {y : MPt} (hy : y = 0)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1t) (fun _ => Q₁_c) (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom y b)),
        j6eRefRootSliceAnchoredTo (L₁.tgtRef ∘ r1_c) (hy.symm ▸ oldQ₁) C →
        j6eRefRootSliceAnchoredTo (L₁.tgtRef ∘ r1_c) oldQ₁ (hy ▸ C) := by rintro _ rfl _ h; exact h
    exact hG hTo₁0 Ct_L1E_raw hAncTL1E_raw
  have hStdTL1E : h4RootSliceStandardAtV1 Ct_L1E := by
    have hG : ∀ {y : MPt} (hy : y = 0)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1t) (fun _ => Q₁_c) (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom y b)),
        h4RootSliceStandardAtV1 C → h4RootSliceStandardAtV1 (hy ▸ C) := by rintro _ rfl _ h; exact h
    exact hG hTo₁0 Ct_L1E_raw hStdTL1E_raw
  have hFlTL1E : Ct_L1E.flat 0 ((false, false), false) f1CalibratedConePt = Q₁_c.coneFrame 0 := by
    have hG : ∀ {y : MPt} (hy : y = 0)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1t) (fun _ => Q₁_c) (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom y b)),
        C.flat y ((false, false), false) f1CalibratedConePt = Q₁_c.coneFrame y →
        (hy ▸ C).flat 0 ((false, false), false) f1CalibratedConePt = Q₁_c.coneFrame 0 := by rintro _ rfl _ h; exact h
    exact hG hTo₁0 Ct_L1E_raw hFlTL1E_raw
  have hCastCcan : ∀ {y : MPt} (hy : y = y₂) (h0 : c_can.affHom.base 0 = y)
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_c × β₂') (fun _ => Q₂) (fun _ => y)
        (fun _ j q => (∃ b, r2_c b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ Q₂.modDom y j))
      (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => y)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom y b)),
      h4AnchoredEndpointRootV1 (C := hy.symm ▸ oldQ₂_y2) r2_c CtA →
      (∀ b, CtA.index (old2_c b) = r2_c (N2.index b)) →
      (∀ s, N2.flat s = CtA.flat 0) →
      h4SameOriginalRootSliceV1 CtA N2 old2_c →
      IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can N1_c
        (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom y b)) N2 (c_can.affHom.base 0) h0.symm) →
      ∃ (kc1 kc2 : ℕ)
        (C1_c : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kc1) (fun _ => Q₁_c) (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom 0 a))
        (C2_c : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kc2) (fun _ => Q₂_c) (fun _ => y₂)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom y₂ b)),
        j6eRefRootSliceAnchoredTo (L₁.tgtRef ∘ r1_c) oldQ₁ C1_c ∧
        j6eRefRootSliceAnchoredTo r2_c oldQ₂_y2 C2_c ∧
        h4RootSliceStandardAtV1 C1_c ∧ h4RootSliceStandardAtV1 C2_c ∧
        IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can C1_c ((h0.trans hy).symm ▸ C2_c) := by
    rintro y₂ rfl h0 CtA N2 hA hI hF hS hR
    have hR' : IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can N1_c (h0.symm ▸ N2) := by
      have hG : ∀ {z : MPt} (hz : c_can.affHom.base 0 = z)
          (N : H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => z)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom z b)),
          IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can N1_c
            (@Eq.rec MPt z (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => w)
              (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom z b)) N (c_can.affHom.base 0) hz.symm) →
          IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can N1_c (hz.symm ▸ N) := by
        rintro _ rfl _ h; exact h
      exact hG h0 N2 hR
    have hStdN2 : h4RootSliceStandardAtV1 (h0.symm ▸ N2) :=
      h3b4_cast_std h0 N2 (hCoverAnc.2.2.2.2.2.1 hQ₂ hSkyQ₂ oldQ₂_y2 CtA hA N2 old2_c hS)
    have hFlN2 : (h0.symm ▸ N2).flat (c_can.affHom.base 0) ((false, false), false) f1CalibratedConePt =
        Q₂_c.coneFrame (c_can.affHom.base 0) :=
      h3b4_cast_fl h0 N2 (by rw [hF y₂, hA.2.2.2.1 0, oldQ₂_y2.reference, congrFun hR2_Q2c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y₂])
    have hSwap := hh3b3.2.2.2.2.2.2 oldQ₁ L₁.N2 oldL1_tgt N1_c Ct_L1E (h0.symm ▸ N2)
      hQ₁ hL₁_tgtO hQ1c hQ2c hL₁_tgtRef hR1_L1c (h0.symm ▸ hSkyQ2c) hOldL1Keep hOldL1Atlas hL₁_N2anc
      ⟨fun _ _ h => h, Cs_c_anc, old1_c, hAncCsc, hIdxC1, hFlC1, hSameC1⟩ hAncTL1E_Q1
      hStdTL1E hStdN2 hFlTL1E hFlN2 hR'
    have hSwap' : IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can Ct_L1E
        (@Eq.rec MPt y₂ (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom y₂ b)) N2 (c_can.affHom.base 0) h0.symm) := by
      have hG : ∀ {z : MPt} (hz : c_can.affHom.base 0 = z)
          (N : H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => z)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom z b)),
          IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can Ct_L1E (hz.symm ▸ N) →
          IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can Ct_L1E
            (@Eq.rec MPt z (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := γc2) (fun _ => Q₂_c) (fun _ => w)
              (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom z b)) N (c_can.affHom.base 0) hz.symm) := by
        rintro _ rfl _ h; exact h
      exact hG h0 N2 hSwap
    rcases hAncTL1E_Q1.2 with ⟨C_Q1_E, oldTE, hAncQ1E, hIdxQ1E, hFlQ1E, hSameQ1E⟩
    exact hh3m2.2 Λ Q₁ Q₂ Q₁_c Q₂_c (L₁.tgtRef ∘ r1_c) r2_c (L₁.tgtRef ∘ r1_c) r2_c ρ₂ E₂ φ₂ ψ₂ y₂ c_can
      oldQ₁ oldQ₂_y2 C_Q1_E CtA Ct_L1E N2 oldTE old2_c h0
      hQ₁ hQ₂ hQ1c hQ2c hR1_Q1c hR2_Q2c hSkyQ₂ hSkyQ2c hNear_Q2c
      hAncQ1E hA hIdxQ1E hI hFlQ1E hF (fun _ _ h => h) (fun _ _ h => h) hSameQ1E hS hSwap'
  rcases hCastCcan hCanL1_b0 hccan0_raw Ct_c_anc N2_c hAncCtc hIdxC2 hFlC2 hSameC2 hccanRoot_raw with
    ⟨kc1, kc2, C1_c, C2_c_y2, hAncC1c, hAncC2c, _, hStdC2c, hccanRoot_fin⟩
  have hccanGerm_Q1 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁_c) (opToCalibratedAffine Q₂_c)
      (c_can.affHom, c_can.spin) (h4CompAffHom C_Q₂ (h4CompAffHom C_Q₁ h_from_cQ1 h_can) h_to_c, s) := by
    have hSrc := hh3b2.2.2.2.2.2 hQ₁ hL₁_tgtO hQ1c (h3b4_cal hQ₂) hL₁_tgtRef hR1_L1c
      hL₁_hfromTgt_b hL₁_hfromTgt_Vs hL₁_hfromTgt_f hL₁_hfromTgt_c hFcb hFcs hFcf hFcc hFcQ1b hFcQ1c hhCan
    have hArrL := hh3a1.1.2 (h3b4_cal hQ1c) (h3b4_cal hL₁_tgtO) hFcc hFcb hAdmQ₂ le_rfl hhCanL1.2
    have hArrR := hh3a1.1.2 (h3b4_cal hQ1c) (h3b4_cal hQ₁) hFcQ1c hFcQ1b hAdmQ₂ le_rfl hhCan
    have hR := hh3b3.2.2.2.1 (h3b4_cal hQ1c) (h3b4_cal hQ₂) (h3b4_cal hQ2c)
      hArrL.2 hArrR.2 hTcc hTcb (by rw [hArrL.1, hCanL1_b0]; exact hTccov) hSrc
    have hMUm := hh3b3.1 (h3b4_cal hQ₂) hArrL.2.2.2.2.2.2.2.1.1 hTcc.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hArrL.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTcc.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMUr := hh3b3.1 (h3b4_cal hQ₂) hArrR.2.2.2.2.2.2.2.1.1 hTcc.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hArrR.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTcc.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    exact ⟨hAffGerm.2.1.2.2 (h3b4_cal hQ1c) (h3b4_cal hQ2c) hMUm.1 hMUr.2 hccanGerm_raw.1 hR, hccanSpin⟩
  have hAncC2c_rt : j6eRefRootSliceAnchoredTo r2_c oldQ₂_y2 (hccan0 ▸ (hccan0.symm ▸ C2_c_y2)) := by
    have hG : ∀ {y : MPt} (h : y = y₂)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kc2) (fun _ => Q₂_c) (fun _ => y₂)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom y₂ b)),
        j6eRefRootSliceAnchoredTo r2_c oldQ₂_y2 C →
        j6eRefRootSliceAnchoredTo r2_c oldQ₂_y2 (h ▸ (h.symm ▸ C)) := by rintro _ rfl _ h; exact h
    exact hG hccan0 C2_c_y2 hAncC2c
  have hCcanLift : j6eIsAnchoredRefLift Q₁ Q₂ Q₁_c Q₂_c (L₁.tgtRef ∘ r1_c) r2_c ρ₂ E₂ φ₂ ψ₂ h_can s y₂ oldQ₁ oldQ₂_y2 c_can :=
    ⟨hccanBase, hccanSpin, hSkyQ2c, hNear_Q2c, hccan0,
      ⟨h_from_cQ1, h_to_c, hFcQ1b, hFcQ1s, hFcQ1f, hFcQ1c, hTcb, hTct, hTci, hTcc, hTccov, hccanGerm_Q1⟩,
      kc1, kc2, C1_c, hccan0.symm ▸ C2_c_y2, hAncC1c, hAncC2c_rt, hccanRoot_fin⟩
  have hFlC2c : C2_c_y2.flat y₂ ((false, false), false) f1CalibratedConePt = Q₂_c.coneFrame y₂ := by
    rcases hAncC2c.2 with ⟨C, _, hA, _, hF, _⟩
    rw [hF y₂, hA.2.2.2.1 0, oldQ₂_y2.reference, congrFun hR2_Q2c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y₂]
  have hccanRoot_mid : IsRootedOpPhysicalComparisonV1 Q₁_c Q₂_c ρ₂ E₂ φ₂ ψ₂ c_can Ct_L1E (hccan0.symm ▸ C2_c_y2) :=
    hh3b3.2.2.2.2.1 oldQ₁ C1_c Ct_L1E (hccan0.symm ▸ C2_c_y2)
      hQ₁ hQ1c hQ2c hR1_Q1c (hccan0.symm ▸ hSkyQ2c) hAncC1c hAncTL1E_Q1
      hStdTL1E (h3b4_cast_std hccan0 C2_c_y2 hStdC2c) hFlTL1E (h3b4_cast_fl hccan0 C2_c_y2 hFlC2c) hccanRoot_fin
  have hReidxId : h4ReindexPointV1 Q₁_c L₁_r.affHom.base = Q₁_c := by rw [hL1rb]; cases Q₁_c; rfl
  have hL1rRoot_0 : IsRootedOpPhysicalComparisonV1 L₁_src_E Q₁_c ρ₂ E₂ φ₂ ψ₂ L₁_r Cs_L1E (hL1r0.symm ▸ Ct_L1E) :=
    h3b4_cast_root_tgt hL1r0_raw hTo₁0 hL1rRoot_raw
  have hTransMid : j6eTransportedRootAt (hL1r0.symm ▸ Ct_L1E) (hReidxId.symm ▸ Ct_L1E) := by
    have hG : ∀ {Qmid : IndependentOperatorTuple (Fin m_c)} {y : MPt} (hQ : Qmid = Q₁_c) (hy : y = 0),
        j6eTransportedRootAt (hy.symm ▸ Ct_L1E) (hQ.symm ▸ Ct_L1E) := by
      rintro _ _ rfl rfl; exact ⟨fun _ => ⟨rfl, rfl, Iff.rfl⟩, fun _ => rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    exact hG hReidxId hL1r0
  have hStdMid : h4RootSliceStandardAtV1 (hReidxId.symm ▸ Ct_L1E) := by
    have hG : ∀ {Qmid : IndependentOperatorTuple (Fin m_c)} (hQ : Qmid = Q₁_c),
        h4RootSliceStandardAtV1 (hQ.symm ▸ Ct_L1E) := by rintro _ rfl; exact hStdTL1E
    exact hG hReidxId
  have hFlMid : (hReidxId.symm ▸ Ct_L1E).flat 0 ((false, false), false) f1CalibratedConePt =
      (h4ReindexPointV1 Q₁_c L₁_r.affHom.base).coneFrame 0 := by
    have hG : ∀ {Qmid : IndependentOperatorTuple (Fin m_c)} (hQ : Qmid = Q₁_c),
        (hQ.symm ▸ Ct_L1E).flat 0 ((false, false), false) f1CalibratedConePt = Qmid.coneFrame 0 := by
      rintro _ rfl; exact hFlTL1E
    exact hG hReidxId
  have hccan0_pb : c_can.affHom.base (L₁_r.affHom.base 0) = y₂ := by rw [hL1r0]; exact hccan0
  have hccanRoot_pb : IsRootedOpPhysicalComparisonV1 (h4ReindexPointV1 Q₁_c L₁_r.affHom.base) Q₂_c ρ₂ E₂ φ₂ ψ₂
      { c_can with affHom := { c_can.affHom with base := fun u => c_can.affHom.base (L₁_r.affHom.base u) } }
      (hReidxId.symm ▸ Ct_L1E) (hccan0_pb.symm ▸ C2_c_y2) := by
    have hG : ∀ {Qmid : IndependentOperatorTuple (Fin m_c)} {b : MPt → MPt} (hQ : Qmid = Q₁_c) (hb : b = id)
        (h0 : c_can.affHom.base (b 0) = y₂),
        IsRootedOpPhysicalComparisonV1 Qmid Q₂_c ρ₂ E₂ φ₂ ψ₂
          { c_can with affHom := { c_can.affHom with base := fun u => c_can.affHom.base (b u) } }
          (hQ.symm ▸ Ct_L1E) (h0.symm ▸ C2_c_y2) := by
      rintro _ _ rfl rfl h0; exact hccanRoot_mid
    exact hG hReidxId hL1rb hccan0_pb
  rcases hS2H3.2 (c1 := L₁_r)
      (c2_x2 := { c_can with affHom := { c_can.affHom with base := fun u => c_can.affHom.base (L₁_r.affHom.base u) } })
      (r2x := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_c.modDom (L₁_r.affHom.base 0) b)
      (r3x := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_c.modDom (c_can.affHom.base (L₁_r.affHom.base 0)) b)
      Cs_L1E (hL1r0.symm ▸ Ct_L1E)
      (show H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1t)
          (fun _ => h4ReindexPointV1 Q₁_c L₁_r.affHom.base) (fun _ => (0 : MPt))
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 Q₁_c L₁_r.affHom.base).modDom 0 b)
        from hReidxId.symm ▸ Ct_L1E)
      (hccan0_pb.symm ▸ C2_c_y2)
      hL1srcE hQ1c hQ2c (hReidxId.symm ▸ hQ1c) (hccan0_pb.symm ▸ hSkyQ2c)
      (by
        show ∀ᶠ u in 𝓝 (c_can.affHom.base (L₁_r.affHom.base 0)), h4MovingAffineClockAtV1 Q₂_c u
        rw [hccan0_pb]; exact h3b4_moving_clock_ref hQ₂ hQ2c hR2_Q2c hNear_Q2c hClkQ₂)
      hStdSL1E (h3b4_cast_std hL1r0 Ct_L1E hStdTL1E) hStdMid (h3b4_cast_std hccan0_pb C2_c_y2 hStdC2c)
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      hFlSL1E (h3b4_cast_fl hL1r0 Ct_L1E hFlTL1E) hFlMid (h3b4_cast_fl hccan0_pb C2_c_y2 hFlC2c)
      hTransMid hL1rRoot_0 hccanRoot_pb with
    ⟨m_bot, n_bot, O₁_bot, Q₂_bot, p1_botE, p2_bot, mid_bot, h_from_botE, h_to_bot2, c_bot,
      γb1, γb3, fγb1, fγb3, C1_bot_raw, C3_bot_raw, old1_b, old3_b, hbot0_raw,
      hBotMidArr, hO1bot, hQ2bot, hR1_Ebot, hR2_cbot, hSkyQ2bot_raw, hNear_cbot_raw,
      hFbotEb, hFbotEs, hFbotEf, hFbotEc, hTbot2b, hTbot2t, hTbot2i, hTbot2c, hTbot2cov_raw,
      hSameBot1, hSameAtBot1, hSameAtBot3, hcbotBase_raw, hcbotSpin_raw,
      hcbotK_raw, hcbotT_raw, hcbotF_raw, hcbotGerm_raw, hcbotRoot_raw, _, hcbotDtgt_raw⟩
  let _ : Fintype γb1 := fγb1; let _ : Fintype γb3 := fγb3
  let p1_bot : Fin m_bot → Fin L₁.m := r1_L1E ∘ p1_botE
  have hR1_L1bot : IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_bot := hAffGerm.1 hL₁_srcO hL1srcE hO1bot hR1_L1E hR1_Ebot
  have hR1_O1bot : IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_bot) := hAffGerm.1 hO₁ hL₁_srcO hO1bot hL₁_srcRef hR1_L1bot
  have hR2_Q2bot : IsOpFiniteRefinementV2 Q₂ Q₂_bot (r2_c ∘ p2_bot) := hAffGerm.1 hQ₂ hQ2c hQ2bot hR2_Q2c hR2_cbot
  have hSkyQ2bot : h4HasLocalSkyModuleDataV1 Q₂_bot y₂ := hccan0_pb ▸ hSkyQ2bot_raw
  have hNear_Q2bot : h4IsOpRefinementNear Q₂ Q₂_bot (r2_c ∘ p2_bot) y₂ :=
    hh3b2.2.2.2.1 hQ2c hR2_cbot hNear_Q2c (hccan0_pb ▸ hNear_cbot_raw)
  have hBot_base : c_bot.affHom.base = (fun u => c_can.affHom.base (L₁.cTo.affHom.base u)) := by
    rw [hcbotBase_raw]; funext u
    show c_can.affHom.base (L₁_r.affHom.base u) = c_can.affHom.base (L₁.cTo.affHom.base u)
    rw [hL1rb, hL₁_cTo_base]
  have hBot0 : c_bot.affHom.base 0 = y₂ := hbot0_raw.trans hccan0_pb
  have hBot_spin : c_bot.spin = s := hcbotSpin_raw.trans hccanSpin
  rcases hAncSL1E.2 with ⟨C_O1_SE, oldSL1E, hAncO1SE, hIdxSL1E, hFlSL1E_m, hSameSL1E⟩
  have hSameBot1_O : h4SameOriginalRootSliceV1 C_O1_SE C1_bot_raw (oldSL1E ∘ old1_b) :=
    hCoverAnc.2.2.2.2.2.2.1 hR1_Ebot (h3b4_near0 hR1_Ebot) hSameAtBot1.1 hSameSL1E hSameBot1
  rcases hAncC2c.2 with ⟨C_Q2_c2, oldC2c, hAncC2c_O, hIdxC2c_O, hFlC2c_O, hSameC2c_O⟩
  have hSAB3 := h3b4_comp_sameAt hccan0_pb hR2_cbot (hccan0_pb ▸ hNear_cbot_raw) hSameC2c_O hSameAtBot3
  rcases hh3m2.2 Λ O₁ Q₂ O₁_bot Q₂_bot (L₁.srcRef ∘ p1_bot) (r2_c ∘ p2_bot) (L₁.srcRef ∘ r1_L1E) r2_c ρ₂ E₂ φ₂ ψ₂ y₂ c_bot
      root₁ oldQ₂_y2 C_O1_SE C_Q2_c2 C1_bot_raw (hccan0_pb ▸ C3_bot_raw)
      (oldSL1E ∘ old1_b) (oldC2c ∘ old3_b) hBot0
      hO₁ hQ₂ hO1bot hQ2bot hR1_O1bot hR2_Q2bot hSkyQ₂ hSkyQ2bot hNear_Q2bot hAncO1SE hAncC2c_O
      (fun a => by dsimp [Function.comp, p1_bot]; rw [hIdxSL1E, hSameAtBot1.1]; rfl)
      (fun b => by dsimp [Function.comp]; rw [hIdxC2c_O, hSAB3.1])
      (fun u => by rw [hSameAtBot1.2.2.2.2.1, hFlSL1E_m 0])
      (fun u => by rw [hSAB3.2.1, hFlC2c_O])
      (fun _ _ h => h) (fun _ _ h => h)
      hSameBot1_O hSAB3.2.2 (h3b4_cast_root_fix hbot0_raw hccan0_pb hcbotRoot_raw) with
    ⟨k_bot1, k_bot2, Cs_bot, Ct_bot_y2, hAncBotS, hAncBotT, _, _, hcbotRoot_fin⟩
  let Ct_bot := hBot0.symm ▸ Ct_bot_y2
  have hcbotSlitAll := hh3b1.2.2.2.2 Cs_bot Ct_bot hO1bot hQ2bot (hBot0.symm ▸ hSkyQ2bot) hcbotRoot_fin
  rcases hh3b1.2.2.1.1 L₁.srcObj L₁_src_E O₁_bot r1_L1E p1_botE h_from_L1E h_from_botE
      hL₁_srcO hL1srcE hO1bot hR1_L1E hR1_Ebot hFL1Eb hFL1Es hFL1Ef hFL1Ec hFbotEb hFbotEs hFbotEf hFbotEc with
    ⟨h_from_botL1, hFbotL1b, hFbotL1s, hFbotL1f, hFbotL1c⟩
  rcases hh3b1.2.2.1.1 O₁ L₁.srcObj O₁_bot L₁.srcRef p1_bot L₁.h_from_src h_from_botL1
      hO₁ hL₁_srcO hO1bot hL₁_srcRef hR1_L1bot hL₁_hfromSrc_b hL₁_hfromSrc_Vs hL₁_hfromSrc_f hL₁_hfromSrc_c
      hFbotL1b hFbotL1s hFbotL1f hFbotL1c with
    ⟨h_from_botO, hFbotOb, hFbotOs, hFbotOf, hFbotOc⟩
  rcases hh3b1.2.2.1.2.1 Q₂ Q₂_c Q₂_bot r2_c p2_bot y₂ h_to_c h_to_bot2
      hQ₂ hQ2c hQ2bot hR2_Q2c hR2_cbot hNear_Q2c hTcb hTct hTci hTcc hTccov
      hTbot2b hTbot2t hTbot2i hTbot2c (hccan0_pb ▸ hTbot2cov_raw) with
    ⟨h_to_botQ, hTbotQb, hTbotQt, hTbotQi, hTbotQc, hTbotQcov⟩
  let hBotO := h4CompAffHom C_Q₁ h_leg₁ h_can
  have hBot_germ_O : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_bot) (opToCalibratedAffine Q₂_bot)
      (c_bot.affHom, c_bot.spin)
      (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_botO hBotO) h_to_botQ, s) := by
    have hL1r_cmp : IsCalibratedAffineComparison (opToCalibratedAffine L₁_src_E) (opToCalibratedAffine Q₁_c) L₁_r.affHom := by
      have hArr := hL1rRoot_raw.1
      have h0 : L₁_r.affHom.base 0 = 0 := hL1r0
      have hDF : HasFDerivAt L₁_r.affHom.base (ContinuousLinearMap.id ℂ MPt) 0 := by rw [hL1rb]; exact hasFDerivAt_id 0
      exact ⟨hArr.1, h0, hDF, hArr.2.2.2.2.1, by rw [← h0]; exact hArr.2.2.2.2.2.1,
        hArr.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.1,
        hArr.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hArr.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hL1r_pb_eq : ({ L₁_r.affHom with base := id } : CalibratedAffineHom (Fin mE1) (Fin m_c)) = L₁_r.affHom :=
      h3b4_aff_base_eq L₁_r.affHom hL1rb
    have hBotMid_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine L₁_src_E) (opToCalibratedAffine Q₂_c)
        ρ₂ E₂ φ₂ ψ₂ (h4CompAffHom (opToCalibratedAffine Q₁_c) L₁_r.affHom c_can.affHom) s := by
      have h := h3b4_arr_pb hReidxId hL1r_pb_eq (h3b4_pb_eq c_can hL1rb) hBotMidArr
      rw [hccanSpin] at h; exact h
    have hCan_Q1c := hh3a1.1.2 (h3b4_cal hQ1c) (h3b4_cal hQ₁) hFcQ1c hFcQ1b hAdmQ₂ le_rfl hhCan
    have hCan_L1E := hh3a1.1.2 (h3b4_cal hL1srcE) (h3b4_cal hQ1c) hL1r_cmp hL1rb hAdmQ₂ le_rfl hCan_Q1c.2
    have hCan_bot := hh3a1.1.2 (h3b4_cal hO1bot) (h3b4_cal hL1srcE) hFbotEc hFbotEb hAdmQ₂ le_rfl hCan_L1E.2
    have hBotO_bot := hh3a1.1.2 (h3b4_cal hO1bot) (h3b4_cal hO₁) hFbotOc hFbotOb hAdmQ₂ le_rfl hhBotO
    have hBotO_base : hBotO.base = h_can.base := by
      funext u; change h_can.base (h_leg₁.base u) = h_can.base u; rw [hLeg₁_b, id_eq]
    have hEq_Q2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_bot) C_Q₂
        (h4CompAffHom (opToCalibratedAffine L₁_src_E) h_from_botE
          (h4CompAffHom (opToCalibratedAffine Q₁_c) L₁_r.affHom (h4CompAffHom C_Q₁ h_from_cQ1 h_can)))
        (h4CompAffHom C_O₁ h_from_botO hBotO) :=
      hUniq O₁_bot h_from_botO _ _ hO1bot hFbotOc hFbotOb hCan_bot.2 hBotO_bot.2
        (by rw [hCan_bot.1, hCan_L1E.1, hCan_Q1c.1]) (by rw [hBotO_bot.1, hBotO_base])
    have hL1r_sky : ∀ a b z, ∃ a' b' z', AtlasMapsTo L₁_src_E.OY L₁_src_E.phiY Q₁_c.OY Q₁_c.phiY
        L₁_r.affHom.Vsrc L₁_r.affHom.f (L₁_src_E.Q 0 a b z) (Q₁_c.Q 0 a' b' z') := by
      intro a b z; rcases hL1r_cmp.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr'⟩
      rw [hL1rb, id_eq] at hr'; exact ⟨(r1' a z.1).1, (r2' b z.2).1, ((r1' a z.1).2, (r2' b z.2).2), (hr' a b z).1⟩
    have hFbot_sky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₁_bot.OY O₁_bot.phiY L₁_src_E.OY L₁_src_E.phiY
        h_from_botE.Vsrc h_from_botE.f (O₁_bot.Q 0 a b z) (L₁_src_E.Q 0 a' b' z') := by
      intro a b z; rcases hFbotEc.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr'⟩
      rw [hFbotEb, id_eq] at hr'; exact ⟨(r1' a z.1).1, (r2' b z.2).1, ((r1' a z.1).2, (r2' b z.2).2), (hr' a b z).1⟩
    have hP_Q1c := hh3b3.2.1 (h3b4_cal hQ1c) (h3b4_cal hQ₂) (h3b4_cal hQ2c) hCan_Q1c.2 hTcc
      (by rw [congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov)
    have hP_L1E := hh3b3.2.1 (h3b4_cal hL1srcE) (h3b4_cal hQ₂) (h3b4_cal hQ2c) hCan_L1E.2 hTcc
      (by rw [congrFun hCan_L1E.1 0, congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov)
    have hP_bot := hh3b3.2.1 (h3b4_cal hO1bot) (h3b4_cal hQ₂) (h3b4_cal hQ2c) hCan_bot.2 hTcc
      (by rw [congrFun hCan_bot.1 0, congrFun hCan_L1E.1 0, congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov)
    have hP_botO := hh3b3.2.1 (h3b4_cal hO1bot) (h3b4_cal hQ₂) (h3b4_cal hQ2c) hBotO_bot.2 hTcc
      (by rw [congrFun hBotO_bot.1 0, congrFun hBotO_base 0, hCanBase]; exact hTccov)
    have hS1_a := hAffGerm.2.2.1 (h3b4_cal hL1srcE) (h3b4_cal hQ1c) (h3b4_cal hQ2c)
      (by rw [hL1rb]; exact continuousAt_id) hL1r0
      hL1r_cmp.2.2.2.1 hL1r_cmp.2.2.2.1 hccanRoot_fin.1.2.2.2.2.1 hP_Q1c.1
      hL1r_cmp.2.2.2.2.2.1 hL1r_cmp.2.2.2.2.2.1 hccanRoot_fin.1.2.2.2.2.2.2.1 hP_Q1c.2.1
      hL1r_sky
      (fun i y j hy hIn => (hL1r_cmp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hL1r_cmp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hccanRoot_fin.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hP_Q1c.2.2.1
      hL1r_cmp.2.2.2.2.2.2.2.2.2.2.2.1 hL1r_cmp.2.2.2.2.2.2.2.2.2.2.2.1
      hccanRoot_fin.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hP_Q1c.2.2.2
      (hAffGerm.2.1.1 (h3b4_cal hL1srcE) (h3b4_cal hQ1c) hL1r_cmp.2.2.2.1 hL1r_cmp.2.2.2.2.2.2.2.2.2.2.2.1)
      hccanGerm_Q1.1
    have hS1_b := hh3b1.2.1 (h3b4_cal hL1srcE) (h3b4_cal hQ1c) (h3b4_cal hQ₂) (h3b4_cal hQ2c)
      hL1rb hL1r_cmp hCan_Q1c.2 hTcb hTcc (by rw [congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov)
    have hMU_s1a := hh3b3.1 (h3b4_cal hQ1c) hL1r_cmp.2.2.2.2.2.1.1 hP_Q1c.2.1.1
      (fun i y j hy hIn => (hL1r_cmp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hP_Q1c.2.2.1
    have hS1 := hAffGerm.2.1.2.2 (h3b4_cal hL1srcE) (h3b4_cal hQ2c) hMU_s1a.1 hP_L1E.2.2.1 hS1_a hS1_b
    have hS2_a := hAffGerm.2.2.1 (h3b4_cal hO1bot) (h3b4_cal hL1srcE) (h3b4_cal hQ2c)
      (by rw [hFbotEb]; exact continuousAt_id) (by rw [hFbotEb, id_eq])
      hFbotEc.2.2.2.1 hFbotEc.2.2.2.1 hBotMid_arr.2.2.2.2.1 hP_L1E.1
      hFbotEc.2.2.2.2.2.1 hFbotEc.2.2.2.2.2.1 hBotMid_arr.2.2.2.2.2.2.1 hP_L1E.2.1
      hFbot_sky
      (fun i y j hy hIn => (hFbotEc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hFbotEc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun i y j hy hIn => (hBotMid_arr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hP_L1E.2.2.1
      hFbotEc.2.2.2.2.2.2.2.2.2.2.2.1 hFbotEc.2.2.2.2.2.2.2.2.2.2.2.1
      hBotMid_arr.2.2.2.2.2.2.2.2.2.2.2.2.1 hP_L1E.2.2.2
      (hAffGerm.2.1.1 (h3b4_cal hO1bot) (h3b4_cal hL1srcE) hFbotEc.2.2.2.1 hFbotEc.2.2.2.2.2.2.2.2.2.2.2.1) hS1
    have hS2_b := hh3b1.2.1 (h3b4_cal hO1bot) (h3b4_cal hL1srcE) (h3b4_cal hQ₂) (h3b4_cal hQ2c)
      hFbotEb hFbotEc hCan_L1E.2 hTcb hTcc (by rw [congrFun hCan_L1E.1 0, congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov)
    have hS2_c := hh3b3.2.2.2.1 (h3b4_cal hO1bot) (h3b4_cal hQ₂) (h3b4_cal hQ2c)
      hCan_bot.2 hBotO_bot.2 hTcc hTcb (by rw [congrFun hCan_bot.1 0, congrFun hCan_L1E.1 0, congrFun hCan_Q1c.1 0, hCanBase]; exact hTccov) hEq_Q2
    have hMU_s2a := hh3b3.1 (h3b4_cal hL1srcE) hFbotEc.2.2.2.2.2.1.1 hP_L1E.2.1.1
      (fun i y j hy hIn => (hFbotEc.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hP_L1E.2.2.1
    have hS2 := hAffGerm.2.1.2.2 (h3b4_cal hO1bot) (h3b4_cal hQ2c) hMU_s2a.1 hP_botO.2.2.1 hS2_a
      (hAffGerm.2.1.2.2 (h3b4_cal hO1bot) (h3b4_cal hQ2c) hP_bot.2.1.1 hP_botO.2.2.1 hS2_b hS2_c)
    have hBotL_props := hh3b3.2.2.1 (h3b4_cal hL1srcE) (h3b4_cal hQ2c) hFbotEc hFbotEb hBotMid_arr
    have hBotL_b0 : (h4CompAffHom (opToCalibratedAffine L₁_src_E) h_from_botE
        (h4CompAffHom (opToCalibratedAffine Q₁_c) L₁_r.affHom c_can.affHom)).base 0 = c_can.affHom.base 0 := by
      change c_can.affHom.base (L₁_r.affHom.base (h_from_botE.base 0)) = c_can.affHom.base 0
      rw [hFbotEb, id_eq, hL1r0]
    have hS3 := hAffGerm.2.2.2.1.2.2.2.1 (h3b4_cal hO1bot) (h3b4_cal hQ2c) (h3b4_cal hQ2bot) hTbot2b
      hBotL_props.1 hP_botO.1 hBotL_props.2.1 hP_botO.2.1 hTbot2c.2.2.2.2.2.1 hTbot2c.2.2.2.1.1
      hBotL_props.2.2.2.2 (by rw [hBotL_b0, ← hL1r0]; exact hTbot2cov_raw)
      hBotL_props.2.2.1 hP_botO.2.2.1 (fun j w k hw hIn => (hTbot2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
      hBotL_props.2.2.2.1 hP_botO.2.2.2 hTbot2c.2.2.2.2.2.2.2.2.2.2.2.1 hS2
    have hS4 := hh3b2.2.2.2.2.1 hO1bot hQ₂ hQ2c hQ2bot hR2_Q2c hR2_cbot hR2_Q2bot
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hSkyQ₂)
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hSkyQ2c)
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hSkyQ2bot)
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hNear_Q2c)
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hccan0_pb ▸ hNear_cbot_raw)
      (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hNear_Q2bot)
      hTcb hTct hTci hTcc (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hTccov)
      hTbot2b hTbot2t hTbot2i hTbot2c (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hccan0_pb ▸ hTbot2cov_raw)
      hTbotQb hTbotQt hTbotQi hTbotQc (by rw [hBotO_bot.1, hBotO_base, hCanBase]; exact hTbotQcov) hBotO_bot.2
    have hMU_l := hh3b3.1 (h3b4_cal hQ2c) hBotL_props.2.1.1 hTbot2c.2.2.2.2.2.1.1
      hBotL_props.2.2.1 (fun j w k hw hIn => (hTbot2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_m := hh3b3.1 (h3b4_cal hQ2c) hP_botO.2.1.1 hTbot2c.2.2.2.2.2.1.1
      hP_botO.2.2.1 (fun j w k hw hIn => (hTbot2c.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hMU_r := hh3b3.1 (h3b4_cal hQ₂) hBotO_bot.2.2.2.2.2.2.2.1.1 hTbotQc.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hBotO_bot.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
      (fun j w k hw hIn => (hTbotQc.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    have hBotGerm0 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_bot) (opToCalibratedAffine Q₂_bot)
        c_bot.affHom (h4CompAffHom (opToCalibratedAffine Q₂_c)
          (h4CompAffHom (opToCalibratedAffine L₁_src_E) h_from_botE
            (h4CompAffHom (opToCalibratedAffine Q₁_c) L₁_r.affHom c_can.affHom)) h_to_bot2) := by
      exact h3b4_germ_pb hReidxId hL1r_pb_eq (h3b4_pb_eq c_can hL1rb) hcbotGerm_raw
    exact ⟨hAffGerm.2.1.2.2 (h3b4_cal hO1bot) (h3b4_cal hQ2bot) hMU_l.1 hMU_r.2 hBotGerm0
      (hAffGerm.2.1.2.2 (h3b4_cal hO1bot) (h3b4_cal hQ2bot) hMU_m.1 hMU_r.2 hS3 hS4), hBot_spin⟩
  have hDtgt := h3b4_dtgt_pb hReidxId (h3b4_pb_eq c_can hL1rb) hcbotDtgt_raw
  exact ⟨m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, c_can,
    m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, p2_bot, mid_bot,
    h_from_botO, h_to_botQ, c_bot, k_bot1, k_bot2, Cs_bot, Ct_bot_y2, hBot0,
    hQ1c, hQ2c, hR1_L1c, hR1_Q1c, hR2_Q2c, hCcanLift,
    hO1bot, hQ2bot, hR1_L1bot, hR1_O1bot, hR2_cbot, hR2_Q2bot, hSkyQ2bot, hNear_Q2bot,
    hFbotOb, hFbotOs, hFbotOf, hFbotOc, hTbotQb, hTbotQt, hTbotQi, hTbotQc, hTbotQcov,
    hBot_base, hBot_spin,
    fun a b => ⟨(hDtgt a b).1, (hDtgt a b).2.mono_right (hL1rDtgt (p1_botE a) (mid_bot b))⟩,
    fun a b => (hcbotK_raw a b).trans
      (congrArg (fun g : F1ZSym → F1ZSym => c_can.kOp (mid_bot b) (p2_bot b) ∘ g) (hL1rK (p1_botE a) (mid_bot b))),
    fun a1 a2 b1 b2 => (hcbotT_raw a1 a2 b1 b2).trans
      (by rw [hL1rT (p1_botE a1) (p1_botE a2) (mid_bot b1) (mid_bot b2)]; rfl),
    fun a b => (hcbotF_raw a b).trans
      (congrArg (fun g : OpModSec → OpModSec => c_can.FMod (mid_bot b) (p2_bot b) ∘ g) (hL1rF (p1_botE a) (mid_bot b))),
    hBot_germ_O, hAncBotS, hAncBotT, hcbotRoot_fin, hcbotSlitAll⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
