module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_original_local_root_chart_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Anchoring, and Reindexing Helpers -/

private lemma h2a2_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2a2_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h2a2_cal hO).1.1

private lemma h2a2_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2a2_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hMod, _⟩ := h2a2_locMod hO; hMod 0 (mem_of_mem_nhds hWn)

private lemma h2a2_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2a2_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2a2_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2a2_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h2a2_near0 {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h2a2_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h2a2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h2a2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h2a2_p1p1Same_coord {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h2⟩ | ⟨hne, _, h2⟩ <;> simp [p1p1Coord, p1FactorCoord, *]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩ <;> simp [p1p1Coord, p1FactorCoord, *]

private lemma h2a2_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι}
    (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2a2_at hO; have hA' := h2a2_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMapA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h2a2_same_refl hA' hyUa, by rw [hV]; exact hyUa,
      by rw [hf]; exact h2a2_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMapB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f
      (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2a2_same_refl hA' hyUb, by rw [hV]; exact hyUb,
      by rw [hf]; exact h2a2_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2a2_same_trans hA (h2a2_same_symm hA hq1S) hq2S)
  exact (h2a2_same_trans hA' (h2a2_same_symm hA' hq1F) (h2a2_same_trans hA' hF hq2F)).1

private lemma h2a2_oy_full_comp {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α}
    (hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hF1 : ∀ a b, O.OY (r1 a) (r1 b) ∩ O1.UY a ∩ (O.phiY (r1 a) (r1 b)) ⁻¹' O1.UY b ⊆ O1.OY a b)
    (hF2 : ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have h1 : y ∈ O1.OY (r2 a) (r2 b) :=
    hF1 (r2 a) (r2 b) ⟨⟨hyO, (hRef2.1 a).2.1 hyUa⟩, (hRef2.1 b).2.1 hyUb⟩
  exact hF2 a b ⟨⟨h1, hyUa⟩, by show O1.phiY (r2 a) (r2 b) y ∈ O2.UY b
                                rw [(hRef1.2.2.2.2.2.2.1 (r2 a) (r2 b) y h1).1]; exact hyUb⟩

private lemma h2a2_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ}
    (hc1 : IsCalibratedAffineComparison C1 C2 h1) (hc2 : IsCalibratedAffineComparison C1 C2 h2)
    (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, _, _, _, _, _, _, _, _, hg1, _⟩ := h57cal.1.2.1 Lam ι C1 hC1
  obtain ⟨g2, _, _, _, _, _, _, _, _, hg2, _⟩ := h57cal.1.2.1 Lam κ C2 hC2
  exact (h57aff.2.2.1 Lam ι κ C1 C2 hC1 hC2 g1 g2 hg1 hg2).2.2 h1 h2 hc1 hc2 hb

private lemma h2a2_relLT_one {ι' κ' : Type} (c1 c2 : OpPhysicalComparison ι' κ')
    (h1 : c1.spin = 1) (h2 : c2.spin = 1) : j3RelativeLTMatrix c1 c2 = 1 := by
  have hId : i3FullSpinMatrix 1 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [i3FullSpinMatrix, i3Block4]
  unfold j3RelativeLTMatrix j3InducedLTMatrix
  rw [h1, h2, hId, Matrix.mul_nonsing_inv _ (by simp)]

private lemma h2a2_coneIso_of_objs {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hAn : AnalyticAt ℂ h.base 0) (h0 : h.base 0 = 0) :
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x) := by
  rcases h2a2_locMod hO1 with ⟨W1, hW1n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf1, h1, hh1i, _, hh1c⟩
  rcases h2a2_locMod hO2 with ⟨W2, hW2n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf2, h2, hh2i, _, hh2c⟩
  refine ⟨fun x I q => h2 (h.base x) I q / h1 x I q, ?_⟩
  filter_upwards [hW1n, hAn.continuousAt.preimage_mem_nhds (by rwa [h0])] with x hx1 hx2
  have h1i := hh1i x hx1; have h2i := hh2i (h.base x) hx2
  refine ⟨hcf1 x hx1, hcf2 (h.base x) hx2, ⟨fun I q hq => ?_, fun I q hq => div_ne_zero (h2i.2.1 I q hq) (h1i.2.1 I q hq),
    fun I J q hq => ?_⟩, by rw [hh1c x hx1, hh2c (h.base x) hx2]; exact div_mul_cancel₀ _ (hcf1 x hx1)⟩
  · rcases h1i.1 I q hq with ⟨r1, hr1, hc1'⟩; rcases h2i.1 I q hq with ⟨r2, hr2, hc2'⟩
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hdy => by
      dsimp only; rw [hc2' y hy (hdy.trans_le (min_le_right _ _)), hc1' y hy (hdy.trans_le (min_le_left _ _))]⟩
  · have h1j := h1i.2.2 I J q hq; have h2j := h2i.2.2 I J q hq
    simp only [f1TrivialConeLocalSystem, mul_one] at h1j h2j
    rw [eq_div_of_mul_eq (h1i.2.1 J q hq.2) h1j.symm, eq_div_of_mul_eq (h2i.2.1 J q hq.2) h2j.symm]
    have h1I := h1i.2.1 I q hq.1; have h2J := h2i.2.1 J q hq.2
    calc h2 (h.base x) I q / h1 x I q * (h1 x I q / h1 x J q)
        = (h2 (h.base x) I q * h1 x I q) / (h1 x I q * h1 x J q) := div_mul_div_comm _ _ _ _
      _ = h2 (h.base x) I q / h1 x J q := by rw [mul_comm (h2 (h.base x) I q), mul_div_mul_left _ _ h1I]
      _ = (h2 (h.base x) I q * h2 (h.base x) J q) / (h2 (h.base x) J q * h1 x J q) := by
            rw [mul_comm (h2 (h.base x) J q), mul_div_mul_right _ _ h2J]
      _ = h2 (h.base x) I q / h2 (h.base x) J q * (h2 (h.base x) J q / h1 x J q) := (div_mul_div_comm _ _ _ _).symm

private def h2a2_reindex_atlas {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ : MPt => x) r)
    (e : β ≃ α) :
    H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O) (fun _ : MPt => x) r where
  index := fun b => N.index (e b)
  X := fun b => N.X (e b)
  V := fun b => N.V (e b)
  open_base := fun b => N.open_base (e b)
  open_angle := fun b => N.open_angle (e b)
  standard := fun b => N.standard (e b)
  line := fun b => N.line (e b)
  lift := fun b => N.lift (e b)
  cover := fun s i q h => let ⟨a, ha⟩ := N.cover s i q h; ⟨e.symm a, by simpa using ha⟩
  flat := N.flat
  flat_iso := fun s ⟨b, hb⟩ => N.flat_iso s ⟨e b, hb⟩
  square := fun b1 b2 => N.square (e b1) (e b2)
  angular := fun b1 b2 => N.angular (e b1) (e b2)

private lemma h2a2_same_reindex {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {x : MPt → MPt} {y : MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => y) rt}
    {old : β → α} (hSame : h4SameOriginalRootSliceV1 C N old) (e : γ ≃ β) :
    h4SameOriginalRootSliceV1 C (h2a2_reindex_atlas N e) (old ∘ e) :=
  ⟨fun c => hSame.1 (e c), fun c s => hSame.2.1 (e c) s,
   fun c s q => hSame.2.2.1 (e c) s q, fun c s => hSame.2.2.2.1 (e c) s,
   fun c s hs p hp => hSame.2.2.2.2 (e c) s hs p hp⟩

private def h2a2_canon_idx {ι ν : Type} (ref : ν → ι) (u : ν) : ν :=
  Classical.choose (⟨u, rfl⟩ : ∃ u' : ν, ref u' = ref u)

private lemma h2a2_canon_idx_spec {ι ν : Type} (ref : ν → ι) (u : ν) :
    ref (h2a2_canon_idx ref u) = ref u :=
  Classical.choose_spec (⟨u, rfl⟩ : ∃ u' : ν, ref u' = ref u)

private lemma h2a2_canon_idx_eq {ι ν : Type} (ref : ν → ι) {u1 u2 : ν} (h : ref u1 = ref u2) :
    h2a2_canon_idx ref u1 = h2a2_canon_idx ref u2 := by
  unfold h2a2_canon_idx; congr 1; funext u'; exact propext (by rw [h])

private def h2a2_pull_anchored {ι ν μ α₀ : Type} [Fintype ν] [Fintype μ] [Fintype α₀]
    {O : IndependentOperatorTuple ι} {x : MPt} {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {ref : ν → ι} (p : μ → ν)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α₀) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun _ i q => (∃ n, ref n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) ref Cs) :
    H1SlitProjectiveCalibrationAtlasV1 (α := μ × α₀) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun _ i q => (∃ j, (ref ∘ p) j = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i) where
  index := fun jb => Cs.index (h2a2_canon_idx ref (p jb.1), jb.2)
  X := fun jb => Cs.X (h2a2_canon_idx ref (p jb.1), jb.2)
  V := fun jb => Cs.V (h2a2_canon_idx ref (p jb.1), jb.2)
  open_base := fun jb => Cs.open_base _
  open_angle := fun jb => Cs.open_angle _
  standard := fun jb => Cs.standard _
  line := fun jb => Cs.line _
  lift := fun jb => Cs.lift _
  cover := fun s i q ⟨⟨j, hj⟩, hq⟩ => by
    rcases Cs.cover s i q ⟨⟨p j, hj⟩, hq⟩ with ⟨⟨u, b⟩, hIdx, hX, hV⟩
    have hEq : ref (h2a2_canon_idx ref (p j)) = ref u := by
      rw [h2a2_canon_idx_spec ref (p j), show ref (p j) = i from hj, ← hAnc.1 u b, hIdx]
    have hVeq : Cs.V (h2a2_canon_idx ref (p j), b) = Cs.V (u, b) := by rw [hAnc.2.1, hAnc.2.1, hEq]
    have hXeq : s ∈ Cs.X (h2a2_canon_idx ref (p j), b) ↔ s ∈ Cs.X (u, b) := by rw [hAnc.2.2.1, hAnc.2.2.1, hVeq]
    exact ⟨(j, b), by rw [hAnc.1, h2a2_canon_idx_spec ref (p j)]; exact hj, hXeq.mpr hX, hVeq.symm ▸ hV⟩
  flat := Cs.flat
  flat_iso := fun s ⟨jb, h⟩ => Cs.flat_iso s ⟨_, h⟩
  square := fun jb1 jb2 => Cs.square _ _
  angular := fun jb1 jb2 => Cs.angular _ _

private lemma h2a2_pull_anchored_spec {ι ν μ α₀ : Type} [Fintype ν] [Fintype μ] [Fintype α₀]
    {O : IndependentOperatorTuple ι} {x : MPt} {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {ref : ν → ι} (p : μ → ν)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α₀) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun _ i q => (∃ n, ref n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) ref Cs) :
    h4AnchoredEndpointRootV1 (C := old) (ref ∘ p) (h2a2_pull_anchored p Cs hAnc) := by
  have hE : ∀ j : μ, ref (h2a2_canon_idx ref (p j)) = (ref ∘ p) j := fun j => h2a2_canon_idx_spec ref (p j)
  refine ⟨fun j a => by show Cs.index _ = _; rw [hAnc.1, hE],
    fun j a => by show Cs.V _ = _; rw [hAnc.2.1, hE],
    fun j a s => by show s ∈ Cs.X _ ↔ _; rw [hAnc.2.2.1]; rfl,
    hAnc.2.2.2.1,
    fun j a s hs q hq => by
      dsimp only [h2a2_pull_anchored]
      simpa only [hE] using hAnc.2.2.2.2.1 (h2a2_canon_idx ref (p j)) a s hs q hq,
    fun j a s v d q t => by
      dsimp only [h2a2_pull_anchored]
      simpa only [hE] using hAnc.2.2.2.2.2.1 (h2a2_canon_idx ref (p j)) a s v d q t,
    fun j a s hs pq1 pq2 hp hq hX hcoord v w hw => by
      dsimp only [h2a2_pull_anchored]
      simpa only [hE] using hAnc.2.2.2.2.2.2 (h2a2_canon_idx ref (p j)) a s hs pq1 pq2 hp hq hX
        (by rwa [hE]) v w (by rwa [hE])⟩

private lemma h2a2_anchor_step (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {ι₀ α_0 γ_0 α_f : Type} [Fintype α_0] [Fintype γ_0] [Fintype α_f] {m0 m1 : ℕ}
    {O₀ : IndependentOperatorTuple ι₀} {O_mid : IndependentOperatorTuple (Fin m0)}
    {O_fin : IndependentOperatorTuple (Fin m1)}
    {r0 : Fin m0 → ι₀} {r1 : Fin m1 → Fin m0}
    (old0 : H4OriginalRootAtEndpointV1 (α := α_0) O₀ 0)
    (C_raw : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m0 × α_0) (fun _ : MPt => O₀) (fun _ : MPt => (0 : MPt))
      (fun _ i q => (∃ a, r0 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₀.modDom 0 i))
    (hAncR : h4AnchoredEndpointRootV1 (C := old0) r0 C_raw)
    (Amid : H1SlitProjectiveCalibrationAtlasV1 (α := γ_0) (fun _ : MPt => O_mid) (fun _ : MPt => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O_mid.modDom 0 a))
    (Nfin : H1SlitProjectiveCalibrationAtlasV1 (α := α_f) (fun _ : MPt => O_fin) (fun _ : MPt => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O_fin.modDom 0 a))
    (oM : γ_0 → Fin m0 × α_0) (oF : α_f → γ_0)
    (hRf : IsOpFiniteRefinementV2 O_mid O_fin r1)
    (hIm : ∀ a, (h2a2_pull_anchored id C_raw hAncR).index (oM a) = r0 (Amid.index a))
    (hIf : ∀ a, Amid.index (oF a) = r1 (Nfin.index a))
    (hFm : ∀ s, Amid.flat s = (h2a2_pull_anchored id C_raw hAncR).flat 0)
    (hFf : ∀ s, Nfin.flat s = Amid.flat 0)
    (hSm : h4SameOriginalRootSliceV1 (h2a2_pull_anchored id C_raw hAncR) Amid oM)
    (hSf : h4SameOriginalRootSliceV1 Amid Nfin oF) :
    j6eRefRootSliceAnchoredTo (r0 ∘ r1) old0 Nfin := by
  let C_fin := h2a2_pull_anchored r1 C_raw hAncR
  have hAncF := h2a2_pull_anchored_spec r1 C_raw hAncR
  have hS12 := hCoverAnc.2.2.2.2.2.2.1 hRf (h2a2_near0 hRf) hIf hSm hSf
  have hCan : ∀ a, h2a2_canon_idx r0 (oM (oF a)).1 = h2a2_canon_idx r0 (r1 (Nfin.index a)) := fun a => by
    apply h2a2_canon_idx_eq r0
    have h1 := hIm (oF a); rw [hIf a] at h1
    rw [(h2a2_pull_anchored_spec id C_raw hAncR).1 (oM (oF a)).1 (oM (oF a)).2] at h1; exact h1
  refine ⟨fun _ _ h => h, C_fin, fun a => (Nfin.index a, (oM (oF a)).2), hAncF,
    fun a => by show C_raw.index _ = _; rw [hAncR.1, h2a2_canon_idx_spec r0 (r1 (Nfin.index a))]; rfl,
    fun s => by rw [hFf s, hFm 0]; rfl,
    ⟨fun a => by
        show 0 ∈ C_raw.X (h2a2_canon_idx r0 (r1 (Nfin.index a)), _) ∧
          Nfin.V a ⊆ C_raw.V (h2a2_canon_idx r0 (r1 (Nfin.index a)), _)
        rw [← hCan a]; exact hS12.1 a,
     fun a s => by
        show Nfin.standard a s = C_raw.standard (h2a2_canon_idx r0 (r1 (Nfin.index a)), _) 0
        rw [← hCan a]; exact hS12.2.1 a s,
     fun a s q => by
        show (Nfin.line a).frame.relativeSquare (s, q) =
          (C_raw.line (h2a2_canon_idx r0 (r1 (Nfin.index a)), _)).frame.relativeSquare (0, q)
        rw [← hCan a]; exact hS12.2.2.1 a s q,
     fun a s => by
        show (Nfin.line a).frame.baseFrame s =
          (C_raw.line (h2a2_canon_idx r0 (r1 (Nfin.index a)), _)).frame.baseFrame 0
        rw [← hCan a]; exact hS12.2.2.2.1 a s,
     fun a s hs p hp => by
        have h := hS12.2.2.2.2 a s hs p hp
        have hTr : ∀ (u1 u2 : Fin m0), u1 = u2 →
            (∃ (hs₀ : 0 ∈ C_raw.X (u1, (oM (oF a)).2))
              (hp₀ : p ∈ h1SymbolCone (C_raw.V (u1, (oM (oF a)).2)))
              (e : H1RootGermV1 O_fin 0 (Nfin.index a) p ≃ H1RootGermV1 O₀ 0 (C_raw.index (u1, (oM (oF a)).2)) p),
              (∀ v, h1GermAngularReadV1 (Nfin.line a) s hs p hp v =
                h1GermAngularReadV1 (C_raw.line (u1, (oM (oF a)).2)) 0 hs₀ p hp₀ (e v)) ∧
              (∀ v : H1RootGermRepV1 O_fin 0 (Nfin.index a) p,
                ∃ L : OpModDomLiftsInto O₀ 0 (C_raw.index (u1, (oM (oF a)).2)) v.U v.W,
                  e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
              ∀ v : H1RootGermRepV1 O₀ 0 (C_raw.index (u1, (oM (oF a)).2)) p,
                let U := v.U ∩ O_fin.UOp (Nfin.index a)
                let W := v.W ∩ O_fin.modDom 0 (Nfin.index a)
                ∃ (L : OpModDomLiftsInto O_fin 0 (Nfin.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
                  e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) →
            (∃ (hs₀ : 0 ∈ C_raw.X (u2, (oM (oF a)).2))
              (hp₀ : p ∈ h1SymbolCone (C_raw.V (u2, (oM (oF a)).2)))
              (e : H1RootGermV1 O_fin 0 (Nfin.index a) p ≃ H1RootGermV1 O₀ 0 (C_raw.index (u2, (oM (oF a)).2)) p),
              (∀ v, h1GermAngularReadV1 (Nfin.line a) s hs p hp v =
                h1GermAngularReadV1 (C_raw.line (u2, (oM (oF a)).2)) 0 hs₀ p hp₀ (e v)) ∧
              (∀ v : H1RootGermRepV1 O_fin 0 (Nfin.index a) p,
                ∃ L : OpModDomLiftsInto O₀ 0 (C_raw.index (u2, (oM (oF a)).2)) v.U v.W,
                  e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
              ∀ v : H1RootGermRepV1 O₀ 0 (C_raw.index (u2, (oM (oF a)).2)) p,
                let U := v.U ∩ O_fin.UOp (Nfin.index a)
                let W := v.W ∩ O_fin.modDom 0 (Nfin.index a)
                ∃ (L : OpModDomLiftsInto O_fin 0 (Nfin.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
                  e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) := by
          rintro _ _ rfl; exact id
        exact hTr _ _ (hCan a) h⟩⟩

/-! ### Section 2: Clean Reindexing of Rooted Slice Windows -/

private lemma h2a2_slit_reindex {ι α₁ α₂ : Type} [Fintype α₁] [Fintype α₂]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => O) (fun _ : MPt => x) r)
    (e : α₂ ≃ α₁) (a : α₁) {i : ι} (hx : x ∈ N.X a) (hIdx : N.index a = i)
    (hx' : x ∈ (h2a2_reindex_atlas N e).X (e.symm a))
    (hIdx' : (h2a2_reindex_atlas N e).index (e.symm a) = i)
    (I : F1ConeCoverIdx) (z : F1QuadricPt)
    (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (N.V a))
    (hp' : h1RootOpMarkV1 I z ∈ h1SymbolCone ((h2a2_reindex_atlas N e).V (e.symm a)))
    (v : H1RootGermV1 O x i (h1RootOpMarkV1 I z)) :
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h2a2_reindex_atlas N e) hx' hIdx') x (Set.mem_singleton _)
      ((h2a2_reindex_atlas N e).flat x) I z hp' v =
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 N hx hIdx) x (Set.mem_singleton _) (N.flat x) I z hp v := by
  have hEq : e (e.symm a) = a := e.apply_symm_apply a
  cases hIdx; unfold h1GermSlitReadV1; congr 1
  have hGen : ∀ (b : α₁) (hb : b = a) (h1 : x ∈ N.X b) (h2 : N.index b = N.index a)
      (hp1 : h1RootOpMarkV1 I z ∈ h1SymbolCone (N.V b)),
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 N h1 h2) x (Set.mem_singleton _) _ hp1 v =
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 N hx rfl) x (Set.mem_singleton _) _ hp v := by
    rintro _ rfl _ _ _; rfl
  exact hGen (e (e.symm a)) hEq hx' hIdx' hp'

private lemma h2a2_cast_reindex_props {κ' β₁ β₂ : Type} [Fintype β₁] [Fintype β₂]
    {Ob : IndependentOperatorTuple κ'} {rb : MPt → MPt → κ' → H3ModQ → Prop}
    (Nb : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => Ob) (fun _ : MPt => (0 : MPt)) (rb 0))
    (eb : β₂ ≃ β₁) {z : MPt} (hz : z = 0) (t0 : β₁) :
    let M1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => Ob) (fun _ : MPt => z) (rb z) :=
      hz.symm ▸ Nb
    let M2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ : MPt => Ob) (fun _ : MPt => z) (rb z) :=
      hz.symm ▸ h2a2_reindex_atlas Nb eb
    M2.index (eb.symm t0) = M1.index t0 ∧ (z ∈ M2.X (eb.symm t0) ↔ z ∈ M1.X t0) ∧
    M2.V (eb.symm t0) = M1.V t0 ∧ M2.flat z = M1.flat z ∧
    ∀ (ht1 : z ∈ M1.X t0) (ht2 : z ∈ M2.X (eb.symm t0)) (j : κ')
      (hI1 : M1.index t0 = j) (hI2 : M2.index (eb.symm t0) = j)
      (I : F1ConeCoverIdx) (z0 : F1QuadricPt)
      (hp1 : h1RootOpMarkV1 I z0 ∈ h1SymbolCone (M1.V t0))
      (hp2 : h1RootOpMarkV1 I z0 ∈ h1SymbolCone (M2.V (eb.symm t0)))
      (v : H1RootGermV1 Ob z j (h1RootOpMarkV1 I z0)),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 M2 ht2 hI2) z (Set.mem_singleton _) (M2.flat z) I z0 hp2 v =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 M1 ht1 hI1) z (Set.mem_singleton _) (M1.flat z) I z0 hp1 v := by
  subst hz
  refine ⟨by show Nb.index (eb (eb.symm t0)) = _; rw [eb.apply_symm_apply],
    by show 0 ∈ Nb.X (eb (eb.symm t0)) ↔ _; rw [eb.apply_symm_apply],
    by show Nb.V (eb (eb.symm t0)) = _; rw [eb.apply_symm_apply], rfl,
    fun ht1 ht2 j hI1 hI2 I z0 hp1 hp2 v => h2a2_slit_reindex Nb eb t0 ht1 hI1 ht2 hI2 I z0 hp1 hp2 v⟩

private lemma h2a2_reindex_window {ι' κ' α₁ β₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {Oa : IndependentOperatorTuple ι'} {Ob : IndependentOperatorTuple κ'}
    {c : OpPhysicalComparison ι' κ'} (hc0 : c.affHom.base 0 = 0)
    {ra : MPt → ι' → H3ModQ → Prop} {rb : MPt → MPt → κ' → H3ModQ → Prop}
    (Na : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => Oa) (fun _ : MPt => (0 : MPt)) ra)
    (Nb : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => Ob) (fun _ : MPt => (0 : MPt)) (rb 0))
    (ea : α₂ ≃ α₁) (eb : β₂ ≃ β₁)
    (W : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Na (hc0.symm ▸ Nb)) :
    ∃ W1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp)
        (h2a2_reindex_atlas Na ea) (hc0.symm ▸ h2a2_reindex_atlas Nb eb),
      W1.P = W.P ∧ W1.center = W.center ∧ W1.radius = W.radius ∧
      (h4GluedSliceWindowSlitMarkComparisonV1 W c.FMod → h4GluedSliceWindowSlitMarkComparisonV1 W1 c.FMod) := by
  rcases h2a2_cast_reindex_props (rb := rb) Nb eb hc0 W.t with ⟨hTI, hTX, hTV, hTFl, hTSlit⟩
  let W1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp)
      (h2a2_reindex_atlas Na ea) (hc0.symm ▸ h2a2_reindex_atlas Nb eb) :=
    { P := W.P, s := ea.symm W.s, t := eb.symm W.t,
      source_index := by show Na.index (ea (ea.symm W.s)) = _; rw [ea.apply_symm_apply]; exact W.source_index,
      target_index := hTI.trans W.target_index,
      source_base := by show 0 ∈ Na.X (ea (ea.symm W.s)); rw [ea.apply_symm_apply]; exact W.source_base,
      target_base := hTX.mpr W.target_base,
      center := W.center, radius := W.radius, positive_radius := W.positive_radius,
      in_parent := W.in_parent,
      in_target := hTV.symm ▸ W.in_target,
      in_source := by show MapsTo _ _ (Na.V (ea (ea.symm W.s))); rw [ea.apply_symm_apply]; exact W.in_source }
  refine ⟨W1, rfl, rfl, rfl, fun hWs => ⟨fun q hq => ?_,
      fun q hq Vs Vt hVsO hVs hVtO hVt hM hMI Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩⟩
  · rcases hWs.1 q hq with ⟨Vs, Vt, Us, Ut, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
    exact ⟨Vs, Vt, Us, Ut, h1', h2', h3', h4',
      by show Vs ⊆ W.P.source ∩ Na.V (ea (ea.symm W.s)); rw [ea.apply_symm_apply]; exact h5',
      h6', h7', h8', h9', h10'⟩
  · have hVeq : (h2a2_reindex_atlas Na ea).V (ea.symm W.s) = Na.V W.s := by
      show Na.V (ea (ea.symm W.s)) = _; rw [ea.apply_symm_apply]
    have hVs' : Vs ⊆ W.P.source ∩ Na.V W.s := hVeq ▸ hVs
    rcases hWs.2 q hq Vs Vt hVsO hVs' hVtO hVt hM hMI Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v with ⟨hf', hE1, hE2⟩
    have hS_eq := h2a2_slit_reindex Na ea W.s W.source_base W.source_index W1.source_base W1.source_index Is zs
      ⟨(hVs' hs.1).2, hs.2⟩ ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, _, Ls, hs, v⟩)
    have hT_eq := hTSlit W.target_base W1.target_base W.P.j W.target_index W1.target_index It zt
      ⟨W.in_target (hVt ht.1), ht.2⟩ ⟨W1.in_target (hVt ht.1), ht.2⟩
      (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c.FMod W.P.i W.P.j v.val, hf'⟩⟩)
    refine ⟨hf', ?_, ?_⟩
    · rw [hS_eq, hT_eq, hTFl]; exact hE1
    · rw [hS_eq, hT_eq, hTFl]; exact hE2

private lemma h2a2_reindex_rooted {ι' κ' α₁ β₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {Oa : IndependentOperatorTuple ι'} {Ob : IndependentOperatorTuple κ'}
    {c : OpPhysicalComparison ι' κ'} (hc0 : c.affHom.base 0 = 0)
    {ra : MPt → ι' → H3ModQ → Prop} {rb : MPt → MPt → κ' → H3ModQ → Prop}
    (Na : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => Oa) (fun _ : MPt => (0 : MPt)) ra)
    (Nb : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => Ob) (fun _ : MPt => (0 : MPt)) (rb 0))
    (ea : α₂ ≃ α₁) (eb : β₂ ≃ β₁)
    (hRoot : IsRootedOpPhysicalComparisonV1 Oa Ob 1 (fun _ => 1) id id c Na (hc0.symm ▸ Nb)) :
    IsRootedOpPhysicalComparisonV1 Oa Ob 1 (fun _ => 1) id id c
      (h2a2_reindex_atlas Na ea) (hc0.symm ▸ h2a2_reindex_atlas Nb eb) := by
  rcases hRoot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, cov, hCov, hSl⟩
  let mapW := fun W => Classical.choose (h2a2_reindex_window (rb := rb) hc0 Na Nb ea eb W)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, cov.image mapW, fun a b z => ?_, fun R hR => ?_⟩
  · rcases hCov a b z with ⟨W, hW, w, hw1, hw2⟩
    have hSp := Classical.choose_spec (h2a2_reindex_window (rb := rb) hc0 Na Nb ea eb W)
    refine ⟨mapW W, Finset.mem_image_of_mem _ hW, w, hSp.1.symm ▸ hw1, ?_⟩
    change (![w.1, w.2] : H3ModQ) ∈ Metric.ball (mapW W).center (mapW W).radius
    rw [hSp.2.1, hSp.2.2.1]; exact hw2
  · rcases Finset.mem_image.mp hR with ⟨W, hW, rfl⟩
    exact (Classical.choose_spec (h2a2_reindex_window (rb := rb) hc0 Na Nb ea eb W)).2.2.2 (hSl W hW)

/-! ### Section 3: Endpoint Preparation, Fixed-Mark Leg Builder, and Symmetric Reversal -/

private lemma h2a2_eq_motive {κ β : Type} [Fintype β] {Ob : IndependentOperatorTuple κ} {y : MPt} (hy : y = 0)
    (Nb : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Ob) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Ob.modDom 0 b))
    (P : ∀ (r : MPt → κ → H3ModQ → Prop),
      H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Ob) (fun _ => y) r → Prop)
    (h : P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Ob.modDom 0 b)
      (Eq.rec (motive := fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Ob) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Ob.modDom 0 b)) Nb hy.symm)) :
    P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Ob.modDom y b) (hy.symm ▸ Nb) := by
  subst hy; exact h

private lemma h2a2_init_endpoint
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hOrigRef : T_h_4c2c_original_local_root_chart_refinement_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι α₀ : Type} [Fintype α₀]
    (O : IndependentOperatorTuple ι) (old : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∃ (m₀ : ℕ) (ref₀ : Fin m₀ → ι) (U₀ : Fin m₀ → Set P9Pt)
      (R₀ : H4C2cChosenRefinement Lam O ref₀ U₀)
      (C_raw : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m₀ × α₀) (fun _ : MPt => O) (fun _ : MPt => (0 : MPt))
        (fun _ i q => (∃ a, ref₀ a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
      (hAncR : h4AnchoredEndpointRootV1 (C := old) ref₀ C_raw)
      (γ : Type) (fγ : Fintype γ),
      letI := fγ
      ∃ (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R₀.object) (fun _ : MPt => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R₀.object.modDom 0 a))
        (oM : γ → Fin m₀ × α₀),
        (∀ a, (h2a2_pull_anchored id C_raw hAncR).index (oM a) = ref₀ (A.index a)) ∧
        (∀ s, A.flat s = (h2a2_pull_anchored id C_raw hAncR).flat 0) ∧
        h4SameOriginalRootSliceV1 (h2a2_pull_anchored id C_raw hAncR) A oM ∧
        h4RootSliceStandardAtV1 A ∧
        A.flat 0 ((false, false), false) f1CalibratedConePt = R₀.object.coneFrame 0 := by
  have hCov : ∀ (a b : Bool) (q : ℂ × ℂ), ∃ g₀ : α₀, 0 ∈ old.atlas.X g₀ ∧
      let τ := O.modPatch (old.atlas.index g₀)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a, b) τ q; (![w.1, w.2] : H3ModQ) ∈ old.atlas.V g₀ := by
    intro a b q
    rcases old.cover a b q with ⟨g₀, w0, hX, hV, hS⟩
    rcases h2a2_p1p1Same_coord hS with ⟨h1, h2, h3⟩
    exact ⟨g₀, hX, h1, h2, by
      have hEq : (![(p1p1Coord (a, b) (O.modPatch (old.atlas.index g₀)) q).1,
          (p1p1Coord (a, b) (O.modPatch (old.atlas.index g₀)) q).2] : H3ModQ) = w0 := by
        rw [h3]; funext k; fin_cases k <;> rfl
      dsimp only; rwa [hEq]⟩
  rcases hOrigRef Lam O (fun _ => 0) old.keep old.atlas hO rfl hCov with ⟨m₀, ref₀, U₀, R₀, _⟩
  rcases hRetRoot (x := 0) ref₀ (fun _ => 0) old.atlas rfl hO (h2a2_sky0 hO)
      old.standard old.rootAnalytic old.canonical old.canonicalBase
      (fun k q _ => old.cover (O.modPatch (ref₀ k)).1 (O.modPatch (ref₀ k)).2 (q 0, q 1)) with
    ⟨C_raw, hCa, hCb, hCc, hCd, hCe, hCf, hCg, _⟩
  have hAncR : h4AnchoredEndpointRootV1 (C := old) ref₀ C_raw := ⟨hCa, hCb, hCc, hCd, hCe, hCf, hCg⟩
  let C_p := h2a2_pull_anchored id C_raw hAncR
  have hAncP := h2a2_pull_anchored_spec id C_raw hAncR
  rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C_p 0 R₀.object ref₀
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R₀.object.modDom 0 a) (h2a2_at hO) R₀.finite (h2a2_near0 R₀.finite)
      (h2a2_mod0 hO) (h2a2_mod0 R₀.independent) (fun a => R₀.independent.1.1 a)
      (fun a q hq => ⟨hq, ⟨a, rfl⟩, (R₀.finite.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a hq⟩) with
    ⟨γ, fγ, A, oM, hIdx, hx, hV, _, hStd, hFl, _, hSq, hBf, _, _, hGerm⟩
  let _ : Fintype γ := fγ
  have hSame : h4SameOriginalRootSliceV1 C_p A oM :=
    ⟨fun a => ⟨hx a, by rw [hV a]; exact Set.inter_subset_left⟩, hStd, hSq, hBf,
     fun a s hs p hp => ⟨hx a, ⟨(hV a ▸ hp.1).1, hp.2⟩, hGerm a s hs p hp⟩⟩
  have hStdA := hCoverAnc.2.2.2.2.2.1 hO (h2a2_sky0 hO) old C_p hAncP A oM hSame
  have hFlA : A.flat 0 ((false, false), false) f1CalibratedConePt = R₀.object.coneFrame 0 := by
    rw [hFl 0, hAncP.2.2.2.1 0, R₀.finite.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact old.reference
  exact ⟨m₀, ref₀, U₀, R₀, C_raw, hAncR, γ, fγ, A, oM, hIdx, hFl, hSame, hStdA, hFlA⟩

private lemma h2a2_build_fixed_mark_leg
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hOrigRef : T_h_4c2c_original_local_root_chart_refinement_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hCounit : T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2)
    (hAsmId : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) g)
    (hgh : (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hhg : (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id) :
    ∃ L : J6eFixedMarkLegData Lam O1 O2,
      IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L ∧
      (∀ i, L.h_to_src.Vsrc i =
        {y ∈ O1.UY i | ∃ a : Fin L.m, y ∈ O1.OY i (L.srcRef a) ∧
          O1.phiY i (L.srcRef a) y ∈ L.srcObj.UY a}) ∧
      (∀ j, L.h_to_tgt.Vsrc j =
        {y ∈ O2.UY j | ∃ b : Fin L.n, y ∈ O2.OY j (L.tgtRef b) ∧
          O2.phiY j (L.tgtRef b) y ∈ L.tgtObj.UY b}) := by
  rcases h2a2_init_endpoint hRefSlice hOrigRef hRetRoot hCoverAnc O1 oldS hO1 with
    ⟨m₀, ref₁, U₁, R₁, Cs₁_raw, hAnc₁_raw, γ₁, fγ₁, A₁, old₁, hIdx₁, hFl₁, hSame₁, hStdA₁, hFlA₁⟩
  rcases h2a2_init_endpoint hRefSlice hOrigRef hRetRoot hCoverAnc O2 oldT hO2 with
    ⟨n₀, ref₂, U₂, R₂, Ct₁_raw, hAnc₂_raw, γ₂, fγ₂, A₂, old₂, hIdx₂, hFl₂, hSame₂, hStdA₂, hFlA₂⟩
  let _ : Fintype γ₁ := fγ₁; let _ : Fintype γ₂ := fγ₂
  let C := opToCalibratedAffine O1; let D := opToCalibratedAffine O2
  let CO₁ := opToCalibratedAffine R₁.object; let CO₂ := opToCalibratedAffine R₂.object
  let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
  let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
  have hh₀ : IsCalibratedAffineComparison CO₁ CO₂ h₀ :=
    hAffComp Lam _ _ _ CO₁ D CO₂ _ R₂.toHom (h2a2_cal R₁.independent) (h2a2_cal hO2) (h2a2_cal R₂.independent)
      (hAffComp Lam _ _ _ CO₁ C D R₁.fromHom h (h2a2_cal R₁.independent) (h2a2_cal hO1) (h2a2_cal hO2) R₁.backward hh) R₂.forward
  have hg₀ : IsCalibratedAffineComparison CO₂ CO₁ g₀ :=
    hAffComp Lam _ _ _ CO₂ C CO₁ _ R₁.toHom (h2a2_cal R₂.independent) (h2a2_cal hO1) (h2a2_cal R₁.independent)
      (hAffComp Lam _ _ _ CO₂ D C R₂.fromHom g (h2a2_cal R₂.independent) (h2a2_cal hO2) (h2a2_cal hO1) R₂.backward hg) R₁.forward
  have hh₀b : h₀.base = h.base := by funext x; change R₂.toHom.base (h.base (R₁.fromHom.base x)) = _; rw [R₂.toBase, R₁.fromBase]; rfl
  have hg₀b : g₀.base = g.base := by funext x; change R₁.toHom.base (g.base (R₂.fromHom.base x)) = _; rw [R₁.toBase, R₂.fromBase]; rfl
  rcases hCounit Lam (Fin m₀) (Fin n₀) γ₁ γ₂ R₁.object R₂.object 1 (fun _ => 1) id id h₀ g₀
      R₁.independent R₂.independent zero_lt_one rfl rfl rfl (hasFDerivAt_id 0)
      hh₀ hg₀ (by rw [hh₀b, hg₀b]; exact hgh) (by rw [hh₀b, hg₀b]; exact hhg)
      (fun _ => 0) (fun _ => 0) A₁ A₂ rfl rfl hStdA₁ hStdA₂
      (fun _ _ hq => by simpa using hq) (fun _ _ hq => by simpa using hq) hFlA₁ hFlA₂ with
    ⟨m, n, ref1, ref2, U1, U2, R1, R2, hTo, hFrom, kTo, kFrom, TTo, TFrom, hC1⟩
  have hRef1 := hC1.1; have hRef2 := hC1.2.1; have hQTo := hC1.2.2.1; have hQFrom := hC1.2.2.2.1
  have hUTo := hC1.2.2.2.2.1; have hUFrom := hC1.2.2.2.2.2.1
  have hToB := hC1.2.2.2.2.2.2.1; have hFromB := hC1.2.2.2.2.2.2.2.1
  have hRt1 := hC1.2.2.2.2.2.2.2.2.2.2.1; have hRt2 := hC1.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hC1.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hTo0, hFrom0, α', β', fα', fβ', N1raw, N2raw, old1, old2, hC3⟩
  have hIdxN1 := hC3.1; have hIdxN2 := hC3.2.1
  have hFlN1 := hC3.2.2.2.2.1; have hFlN2 := hC3.2.2.2.2.2.1
  have hSameN1 := hC3.2.2.2.2.2.2.1; have hSameN2 := hC3.2.2.2.2.2.2.2.1
  have hStdN1 := hC3.2.2.2.2.2.2.2.2.1; have hStdN2 := hC3.2.2.2.2.2.2.2.2.2.1
  have hCmpTo := hC3.2.2.2.2.2.2.2.2.2.2.1; have hCmpFrom := hC3.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hC3.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hMTo, hMFrom, p, R, S, outer, mid, hC4⟩
  have hRefR := hC4.1; have hRefS := hC4.2.1; have hIndR := hC4.2.2.1; have hIndS := hC4.2.2.2.1
  rcases hC4.2.2.2.2 with ⟨W, Z, hC4b⟩
  have hW := hC4b.1; have hZ := hC4b.2.1
  rcases hC4b.2.2 with ⟨P, Q, UR, US, TR, TS, hC5⟩
  have hRtUnits := hC5.1; have hIsoR := hC5.2.2.2.2.2.1; have hIsoS := hC5.2.2.2.2.2.2.1
  have hUR := hC5.2.2.2.2.2.2.2.1; have hUS := hC5.2.2.2.2.2.2.2.2
  let _ : Fintype α' := fα'; let _ : Fintype β' := fβ'
  have hSrcRef : IsOpFiniteRefinementV2 O1 R1.object (ref₁ ∘ ref1) :=
    hAffGerm.1 hO1 R₁.independent R1.independent R₁.finite hRef1
  have hTgtRef : IsOpFiniteRefinementV2 O2 R2.object (ref₂ ∘ ref2) :=
    hAffGerm.1 hO2 R₂.independent R2.independent R₂.finite hRef2
  have hFullS := h2a2_oy_full_comp R₁.finite hRef1
    (h2a2_oy_full_of_from hO1 R₁.independent (R₁.fromSrc.trans R₁.chart.symm) R₁.fromMap R₁.backward)
    (h2a2_oy_full_of_from R₁.independent R1.independent (R1.fromSrc.trans R1.chart.symm) R1.fromMap R1.backward)
  have hFullT := h2a2_oy_full_comp R₂.finite hRef2
    (h2a2_oy_full_of_from hO2 R₂.independent (R₂.fromSrc.trans R₂.chart.symm) R₂.fromMap R₂.backward)
    (h2a2_oy_full_of_from R₂.independent R2.independent (R2.fromSrc.trans R2.chart.symm) R2.fromMap R2.backward)
  rcases hh2a1.1 Lam O1 R1.object (ref₁ ∘ ref1) hO1 R1.independent hSrcRef hFullS with
    ⟨h_from_src, h_to_src, hfsB, hfsV, hfsF, hfsC, htsB, htsV, htsF, htsC, htsSrc⟩
  rcases hh2a1.1 Lam O2 R2.object (ref₂ ∘ ref2) hO2 R2.independent hTgtRef hFullT with
    ⟨h_from_tgt, h_to_tgt, hftB, hftV, hftF, hftC, httB, httV, httF, httC, httSrc⟩
  let e1 : Fin (Fintype.card α') ≃ α' := (Fintype.equivFin α').symm
  let e2 : Fin (Fintype.card β') ≃ β' := (Fintype.equivFin β').symm
  let N1 := h2a2_reindex_atlas N1raw e1; let N2 := h2a2_reindex_atlas N2raw e2
  let cTo : OpPhysicalComparison (Fin m) (Fin n) := ⟨hTo, 1, kTo, TTo, Classical.choose (Classical.choose_spec hMTo)⟩
  let cFrom : OpPhysicalComparison (Fin n) (Fin m) := ⟨hFrom, 1, kFrom, TFrom, Classical.choose (Classical.choose_spec hMFrom)⟩
  have hAncN1 := h2a2_anchor_step hCoverAnc oldS Cs₁_raw hAnc₁_raw A₁ N1 old₁ (old1 ∘ e1) hRef1 hIdx₁
    (fun a => hIdxN1 (e1 a)) hFl₁ hFlN1 hSame₁ (h2a2_same_reindex hSameN1 e1)
  have hAncN2 := h2a2_anchor_step hCoverAnc oldT Ct₁_raw hAnc₂_raw A₂ N2 old₂ (old2 ∘ e2) hRef2 hIdx₂
    (fun a => hIdxN2 (e2 a)) hFl₂ hFlN2 hSame₂ (h2a2_same_reindex hSameN2 e2)
  have hRToRaw : IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id
      cTo N1raw (hTo0.symm ▸ N2raw) := by
    have h := hAsmId.1 R1.independent R2.independent hQTo hUTo (h2a2_sky0 R1.independent)
      (by rw [hTo0]; exact h2a2_sky0 R2.independent)
      (h2a2_coneIso_of_objs R1.independent R2.independent hCmpTo.1 hTo0) hMTo
    dsimp only at h
    exact h2a2_eq_motive hTo0 N2raw
      (fun _ C => IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1raw C) h
  have hRFromRaw : IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id
      cFrom N2raw (hFrom0.symm ▸ N1raw) := by
    have h := hAsmId.1 R2.independent R1.independent hQFrom hUFrom (h2a2_sky0 R2.independent)
      (by rw [hFrom0]; exact h2a2_sky0 R1.independent)
      (h2a2_coneIso_of_objs R2.independent R1.independent hCmpFrom.1 hFrom0) hMFrom
    dsimp only at h
    exact h2a2_eq_motive hFrom0 N1raw
      (fun _ C => IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2raw C) h
  have hRTo := h2a2_reindex_rooted (rb := fun z _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom z a)
    hTo0 N1raw N2raw e1 e2 hRToRaw
  have hRFrom := h2a2_reindex_rooted (rb := fun z _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom z a)
    hFrom0 N2raw N1raw e2 e1 hRFromRaw
  have hSlitTo := hFaith.2.2.2 N1 (hTo0.symm ▸ N2) (hTo0.symm ▸ N2) R1.independent R2.independent
    (hTo0.symm ▸ h2a2_sky0 R2.independent) (fun _ => rfl) hRTo
    (fun i j Ws Wt hP d v hv => ((hRTo.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
    (hFaith.2.2.1.1 N1 (hTo0.symm ▸ N2) R1.independent R2.independent hRTo)
  have hSlitFrom := hFaith.2.2.2 N2 (hFrom0.symm ▸ N1) (hFrom0.symm ▸ N1) R2.independent R1.independent
    (hFrom0.symm ▸ h2a2_sky0 R1.independent) (fun _ => rfl) hRFrom
    (fun i j Ws Wt hP d v hv => ((hRFrom.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
    (hFaith.2.2.1.1 N2 (hFrom0.symm ▸ N1) R2.independent R1.independent hRFrom)
  have hC1' := h2a2_cal R1.independent; have hC2' := h2a2_cal R2.independent
  have hC1 := h2a2_cal hO1; have hC2 := h2a2_cal hO2
  have hSrcRt := h2a2_germ_eq_of_base h57aff h57cal hC1' hC1'
    (hAffComp Lam _ _ _ _ C _ h_from_src h_to_src hC1' hC1 hC1' hfsC htsC)
    (h57aff.2.1.1 Lam _ _ hC1') (Eventually.of_forall fun x => by change h_to_src.base (h_from_src.base x) = x; rw [hfsB, htsB]; rfl)
  have hTgtRt := h2a2_germ_eq_of_base h57aff h57cal hC2' hC2'
    (hAffComp Lam _ _ _ _ D _ h_from_tgt h_to_tgt hC2' hC2 hC2' hftC httC)
    (h57aff.2.1.1 Lam _ _ hC2') (Eventually.of_forall fun x => by change h_to_tgt.base (h_from_tgt.base x) = x; rw [hftB, httB]; rfl)
  have hToGerm : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine R1.object) (opToCalibratedAffine R2.object)
      (cTo.affHom, 1) (h4CompAffHom D (h4CompAffHom C h_from_src h) h_to_tgt, 1) :=
    ⟨h2a2_germ_eq_of_base h57aff h57cal hC1' hC2' hCmpTo
      (hAffComp Lam _ _ _ _ D _ _ h_to_tgt hC1' hC2 hC2'
        (hAffComp Lam _ _ _ _ C D h_from_src h hC1' hC1 hC2 hfsC hh) httC)
      (Eventually.of_forall fun x => by
        change hTo.base x = h_to_tgt.base (h.base (h_from_src.base x))
        rw [hToB, hh₀b, hfsB, httB]; rfl), rfl⟩
  have hFromGerm : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine R2.object) (opToCalibratedAffine R1.object)
      (cFrom.affHom, 1) (h4CompAffHom C (h4CompAffHom D h_from_tgt g) h_to_src, 1) :=
    ⟨h2a2_germ_eq_of_base h57aff h57cal hC2' hC1' hCmpFrom
      (hAffComp Lam _ _ _ _ C _ _ h_to_src hC2' hC1 hC1'
        (hAffComp Lam _ _ _ _ D C h_from_tgt g hC2' hC2 hC1 hftC hg) htsC)
      (Eventually.of_forall fun x => by
        change hFrom.base x = h_to_src.base (g.base (h_from_tgt.base x))
        rw [hFromB, hg₀b, hftB, htsB]; rfl), rfl⟩
  let L : J6eFixedMarkLegData Lam O1 O2 :=
    ⟨m₀, n₀, ref₁, ref₂, U₁, U₂, R₁, R₂, m, n, ref1, ref2, U1, U2, R1, R2,
      h_from_src, h_to_src, h_from_tgt, h_to_tgt, Fintype.card α', Fintype.card β', N1, N2, cTo, cFrom⟩
  refine ⟨L, ?_, htsSrc, httSrc⟩
  refine ⟨R1.independent, R2.independent, hSrcRef, hTgtRef, hRef1, hRef2, hh₀, hg₀, hh₀b, hg₀b, ?_⟩
  refine ⟨hfsB, hfsV, hfsF, hfsC, htsB, htsV, htsF, htsC, hSrcRt, ?_⟩
  refine ⟨hftB, hftV, hftF, hftC, httB, httV, httF, httC, hTgtRt, ?_⟩
  refine ⟨fun a => hStdN1 (e1 a), fun a => hStdN2 (e2 a), hAncN1, hAncN2,
    rfl, rfl, hToB.trans hh₀b, hFromB.trans hg₀b, hCmpTo, hCmpFrom,
    hToGerm, hFromGerm, hRt1, hRt2, ?_⟩
  refine ⟨hTo0, hFrom0, hRTo, hRFrom, hSlitTo, hSlitFrom,
    p, R, S, outer, mid, W, Z, P, Q, UR, US, TR, TS, ?_⟩
  exact ⟨hRefR, hRefS, hIndR, hIndS, hW, hZ, hRtUnits, hIsoR, hIsoS, hUR, hUS,
    h2a2_relLT_one _ _ rfl rfl, h2a2_relLT_one _ _ rfl rfl⟩

private lemma h2a2_leg_symm {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0}
    {L : J6eFixedMarkLegData Lam O1 O2}
    (hL : IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L) :
    IsValidJ6eFixedMarkLegData Lam O2 O1 g h oldT oldS L.symm := by
  have hB1 := hL.2.2.2.2.2.2.2.2.2.2
  have hB2 := hB1.2.2.2.2.2.2.2.2.2
  have hB3 := hB2.2.2.2.2.2.2.2.2.2
  rcases hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hTo0, hFrom0, hB4⟩
  rcases hB4.2.2.2.2 with ⟨p, R, S, outer, mid, W, Z, P, Q, UR, US, TR, TS, hB5⟩
  exact ⟨hL.2.1, hL.1, hL.2.2.2.1, hL.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.1,
    hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1,
    hB2.1, hB2.2.1, hB2.2.2.1, hB2.2.2.2.1, hB2.2.2.2.2.1, hB2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2.1,
    hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2.1, hB1.2.2.2.2.1, hB1.2.2.2.2.2.1, hB1.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.1,
    hB3.2.1, hB3.1, hB3.2.2.2.1, hB3.2.2.1, hB3.2.2.2.2.2.1, hB3.2.2.2.2.1,
    hB3.2.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.2.2.1,
    hB3.2.2.2.2.2.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB3.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFrom0, hTo0, hB4.2.1, hB4.1, hB4.2.2.2.1, hB4.2.2.1,
    p, S, R, mid, outer, Z, W, fun b c => Q c b, fun b c => P c b, US, UR, TS, TR,
    hB5.2.1, hB5.1, hB5.2.2.2.1, hB5.2.2.1, hB5.2.2.2.2.2.1, hB5.2.2.2.2.1,
    fun b c => ⟨(hB5.2.2.2.2.2.2.1 c b).2, (hB5.2.2.2.2.2.2.1 c b).1⟩,
    hB5.2.2.2.2.2.2.2.2.1, hB5.2.2.2.2.2.2.2.1, hB5.2.2.2.2.2.2.2.2.2.2.1, hB5.2.2.2.2.2.2.2.2.2.1,
    hB5.2.2.2.2.2.2.2.2.2.2.2.2, hB5.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ### Section 4: Main Theorem -/

theorem S_j_6e_h2a2_fixed_mark_leg_v1_v1
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hOrigRef : T_h_4c2c_original_local_root_chart_refinement_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hCounit : T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2)
    (hAsmId : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1) :
    T_j_6e_h2a2_fixed_mark_leg_v1 :=
  ⟨fun Lam _ _ _ _ _ _ O1 O2 h g oldS oldT hO1 hO2 hh hg hgh hhg =>
      h2a2_build_fixed_mark_leg h57aff h57cal hRefSlice hAffComp hOrigRef hRetRoot
        hCounit hAsmId hFaith hAffGerm hCoverAnc hh2a1 Lam O1 O2 h g oldS oldT hO1 hO2 hh hg hgh hhg,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => h2a2_leg_symm hL⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
