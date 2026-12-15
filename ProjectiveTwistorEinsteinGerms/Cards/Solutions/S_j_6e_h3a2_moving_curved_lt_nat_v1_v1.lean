module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_rooted_composition_and_coherence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6b_curved_lt_naturality_and_lorentz_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d1_off_origin_flag_and_pencil_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a2_moving_curved_lt_nat_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Refinement-Recovery, and Reindexing Utilities -/

private lemma h3a2_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3a2_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3a2_cal hO).1.1

private lemma h3a2_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3a2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3a2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3a2_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3a2_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3a2_cal hO).1.2.1.1.2.2 i j i y hy ((h3a2_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3a2_cal hO).1.2.1.1.2.1 i y (((h3a2_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm

private lemma h3a2_id_aff_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O)
      (idCalibratedAffineHom (opToCalibratedAffine O)) := by
  have hC := h3a2_cal hO; have hA := h3a2_at hO
  have hIdHol : ∀ p : ι × P9Pt, p.2 ∈ O.UY p.1 →
      ∃ j, IsAtlasHolAt O.OY O.phiY (fun x => (p.1, x)) p.2 j := fun p hp =>
    ⟨p.1, Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => by show y ∈ O.OY p.1 p.1; rw [(hA.2.2.1 p.1).1]; exact hy,
      differentiableAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => (hA.2.2.1 p.1).2 y hy)⟩
  have hNb : IsAtlasNbhd O.UY O.OY O.phiY O.UY {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hIn := (hC.1.2.2.2.self_of_nhds).1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ |>.1
      have hMem := (hA.2.1 _ _).2 hIn
      exact ⟨O.Q 0 a b z, h3a2_same_refl hA hMem, hMem⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb, hNb,
    ⟨fun _ _ _ _ h => h, hIdHol⟩, ⟨fun _ _ _ _ h => h, hIdHol⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3a2_same_symm hA h3, h2, h3a2_same_symm hA h1⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3a2_same_symm hA h3, h2, h3a2_same_symm hA h1⟩,
    fun i j => ⟨(hC.1.2.1.1.1 i j).mono fun _ hy => hy.2, (hC.2.2.2.1.1 i j).mono fun _ hy => hy.2⟩,
    fun i y j _ hIn => ⟨h3a2_cY_ne_zero hO i j y hIn, fun v => hC.1.2.1.2.2.2.2 i j y hIn v⟩,
    fun i i2 j j2 y y2 _ _ hSame hIn1 hIn2 => by
      dsimp only [idCalibratedAffineHom, opToCalibratedAffine] at hSame hIn1 hIn2 ⊢
      have hSame' : y ∈ O.OY i i2 ∧ O.phiY i i2 y = y2 := hSame
      have h1 := hC.1.2.1.1.2.2 i i2 j2 y hSame'.1 (by dsimp only [opToCalibratedAffine]; rw [hSame'.2]; exact hIn2)
      have hIn12 := (h3a2_same_trans hA (h3a2_same_symm hA (h3a2_in_coord hIn1))
        (h3a2_same_trans hA hSame (h3a2_in_coord hIn2))).1
      have h2 := hC.1.2.1.1.2.2 i j j2 y hIn1 hIn12
      have ha1 := hC.2.2.2.1.2.2 i i2 j2 y hSame'.1 (by dsimp only [opToCalibratedAffine]; rw [hSame'.2]; exact hIn2)
      have ha2 := hC.2.2.2.1.2.2 i j j2 y hIn1 hIn12
      dsimp only [opToCalibratedAffine, atlasCoord, id_eq] at h1 h2 ha1 ha2 ⊢
      refine ⟨by rw [← hSame'.2, h1, h2], ?_⟩; rw [← hSame'.2]; linear_combination ha2 - ha1,
    ?_⟩
  filter_upwards [hC.1.2.2.2, hC.2.2.2.2.1] with x hx hLift
  refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ hj _ => ?_⟩⟩
  · have hMem := (hA.2.1 _ _).2 (hx.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨O.Q x ab1 ab2 z, h3a2_same_refl hA hMem, hMem, h3a2_same_refl hA hMem⟩
  · have hj' : AtlasInChart O.OY (O.Q x ab1 ab2 z) j :=
      (h3a2_same_trans hA (h3a2_in_coord hi) (h3a2_in_coord hj)).1
    exact hLift.2.2.2.1 ab1 ab2 z i j hi hj'

private lemma h3a2_recovers_of_germ {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₁ =ᶠ[𝓝 (0 : MPt)] g₂) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => congrFun (congrFun hx p) q), ?_⟩
  filter_upwards [hRec.2, hEq] with x hx hgx
  simpa [hgx] using hx

private lemma h3a2_recovers_of_ref {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {g : MetricField}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) g) :
    CalibratedAffineRecovers (opToCalibratedAffine O') g := by
  have hA := h3a2_at hO; have hA' := h3a2_at hO'
  rcases (h3a2_cal hO').1.2.2.1 with ⟨W', hW'n, hW'hol⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW'n hRef.2.2.2.2.1) with ⟨W0, hW0sub, hW0o, h0W0⟩
  refine ⟨hRec.1, ?_⟩
  filter_upwards [hRec.2, hW0o.mem_nhds h0W0] with x hx hxW0
  refine ⟨hx.1, hx.2.1, fun ab1 ab2 z i hi v w hker u => ?_⟩
  have hSameX := ((hW0sub hxW0).2 ab1 ab2 z).2 i hi
  have hiO : AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref i) := (h3a2_same_symm hA hSameX.1).1
  have hCoordX : atlasCoord O'.phiY (O'.Q x ab1 ab2 z) i = atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref i) :=
    (h3a2_same_symm hA hSameX.1).2.symm
  -- Locally near (x, z), O'.Q stays in chart i so coord and tau match O at (ref i)
  have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart O'.OY (O'.Q p.1 ab1 ab2 p.2) i := by
    rcases hW'hol ab1 ab2 (x, z) ⟨(hW0sub hxW0).1, trivial⟩ with ⟨i0, hIn0, hDiff0⟩
    have hInO : atlasCoord O'.phiY (O'.Q x ab1 ab2 z) i0 ∈ O'.OY i0 i :=
      (h3a2_same_trans hA' (h3a2_same_symm hA' (h3a2_in_coord hIn0.self_of_nhds)) (h3a2_in_coord hi)).1
    exact (hIn0.and (hDiff0.continuousAt.preimage_mem_nhds ((hA'.2.1 i0 i).1.mem_nhds hInO))).mono
      fun p ⟨h0, hO⟩ =>
        (h3a2_same_trans hA' (h3a2_in_coord h0)
          (show AtlasSame O'.OY O'.phiY (i0, atlasCoord O'.phiY (O'.Q p.1 ab1 ab2 p.2) i0)
            (i, O'.phiY i0 i (atlasCoord O'.phiY (O'.Q p.1 ab1 ab2 p.2) i0)) from ⟨hO, rfl⟩)).1
  have hW0ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), p.1 ∈ W0 :=
    continuous_fst.continuousAt.preimage_mem_nhds (hW0o.mem_nhds hxW0)
  have hCoordEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord O'.phiY (O'.Q p.1 ab1 ab2 p.2) i) =ᶠ[𝓝 (x, z)]
      (fun p : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q p.1 ab1 ab2 p.2) (ref i)) :=
    (hInEv.and hW0ev).mono fun p ⟨hpi, hpW0⟩ =>
      (h3a2_same_symm hA (((hW0sub hpW0).2 ab1 ab2 p.2).2 i hpi).1).2.symm
  have hTauEv : (fun p : MPt × (ℂ × ℂ) => O'.tau p.1 ab1 ab2 p.2 i) =ᶠ[𝓝 (x, z)]
      (fun p : MPt × (ℂ × ℂ) => O.tau p.1 ab1 ab2 p.2 (ref i)) :=
    (hInEv.and hW0ev).mono fun p ⟨hpi, hpW0⟩ => (((hW0sub hpW0).2 ab1 ab2 p.2).2 i hpi).2
  have hKerO : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q y.1 ab1 ab2 y.2) (ref i)) (x, z) (v, w) = 0 := by
    rw [← hCoordEv.fderiv_eq]; exact hker
  have hBase := hx.2.2 ab1 ab2 z (ref i) hiO v w hKerO u
  rw [hBase]
  unfold affineVerticalPairing skyKod
  dsimp only [opToCalibratedAffine]
  rw [hTauEv.fderiv_eq]
  have hCoordBaseEv : (fun y : MPt => atlasCoord O'.phiY (O'.Q y ab1 ab2 z) i) =ᶠ[𝓝 x]
      (fun y : MPt => atlasCoord O.phiY (O.Q y ab1 ab2 z) (ref i)) := by
    have hComp : ContinuousAt (fun y : MPt => (y, z)) x := continuousAt_id.prodMk continuousAt_const
    exact hComp.eventually hCoordEv
  rw [hCoordBaseEv.fderiv_eq]
  have hyU' : atlasCoord O'.phiY (O'.Q x ab1 ab2 z) i ∈ O'.UY i :=
    (hA'.2.1 i _).2 (hA'.2.2.2.2.1 _ i hi)
  rw [hRef.2.2.2.2.2.2.2.1 i _ hyU', hCoordX]

/-! ### Section 2: Moving Point-Reindex Operator Object, Transported Root Atlas, and Gluing Helper -/

private lemma h3a2_reindex_ind {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    {F : MPt → MPt} {Wph Wmod Wmar : Set MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hFan : AnalyticAt ℂ F 0)
    (hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine (h4ReindexPointV1 O F)))
    (hWph : IsOpen Wph ∧ F 0 ∈ Wph ∧ ∀ x ∈ Wph, ∀ a b z t, t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x a b z) i → f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x a b z) i → AtlasInChart O.OY (O.Q x a b z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x a b z) i → AtlasInChart O.OY (O.Q x a b z) j →
        AtlasInChart O.OY (O.Q x a b z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x a b z) i → AtlasInChart O.OY (O.Q x a b z) j →
        AtlasInChart O.OY (O.Q x a b z) k → AtlasInChart O.OY (O.Q x a b z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t ∈ O.O4Op i j k l))
    (hWmod : IsOpen Wmod ∧ F 0 ∈ Wmod ∧
      (∀ x ∈ Wmod, OpIsLocallyStandardModuleAtV2 O x) ∧
      (∀ i, ∀ x ∈ Wmod, ∀ pt ∈ O.modDom x i,
        AnalyticAt ℂ (fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2) (x, pt.1)) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
        O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
        (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
        O.totalCanonCocycle i j x ab1 ab2 p =
          O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
      (∀ i (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
        O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
      (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ Wmod, ∀ p : ℂ × ℂ,
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
        O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
        O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
          O.rootSquareId i k x ab1 ab2 p) ∧
      (∀ i j x σ τ p, x ∈ Wmod →
        (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
        AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
        O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
        O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p)) ∧
      (∀ i j, AnalyticOnNhd ℂ (O.baseCanonFactor i j) Wmod ∧
        ∀ x ∈ Wmod, O.baseCanonFactor i j x ≠ 0) ∧
      (∀ i, ∀ x ∈ Wmod, O.baseCanonFactor i i x = 1) ∧
      (∀ i j k, ∀ x ∈ Wmod, O.baseCanonFactor i j x * O.baseCanonFactor j k x = O.baseCanonFactor i k x) ∧
      (∀ x ∈ Wmod, f1IsConeLocalSystem (O.coneLocSys x)) ∧
      (∀ I J, ∀ q ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J, AnalyticOnNhd ℂ (fun x => O.coneLocSys x I J q) Wmod) ∧
      AnalyticOnNhd ℂ O.coneFrame Wmod ∧
      (∀ x ∈ Wmod, O.coneFrame x ≠ 0) ∧
      (∃ h : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ Wmod, f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (h x)) ∧
        (∀ I, ∀ q ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => h x I q) Wmod) ∧
        ∀ x ∈ Wmod, h x ((false, false), false) f1CalibratedConePt = O.coneFrame x))
    (hWmar : IsOpen Wmar ∧ F 0 ∈ Wmar ∧ ∃ rLo rHi fLo fHi : ℝ,
      0 < rLo ∧ rLo ≤ rHi ∧ 0 < fLo ∧ fLo ≤ fHi ∧
      (∀ x ∈ Wmar, fLo ≤ ‖O.coneFrame x‖ ∧ ‖O.coneFrame x‖ ≤ fHi) ∧
      (∀ i j (ab1 ab2 : Bool), ∀ x ∈ Wmar, ∀ p : ℂ × ℂ, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 1 →
        AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
        rLo ≤ ‖O.rootTrans i j x ab1 ab2 p‖ ∧ ‖O.rootTrans i j x ab1 ab2 p‖ ≤ rHi)) :
    IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) ∧
    h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0 := by
  obtain ⟨Wfan, hWfan_sub, hWfan_o, h0_Wfan⟩ := _root_.mem_nhds_iff.mp hFan.eventually_analyticAt
  have hFcont : ContinuousOn F Wfan := fun x hx => (hWfan_sub hx).continuousAt.continuousWithinAt
  let W1 := Wfan ∩ F ⁻¹' Wph; have hW1_o := hFcont.isOpen_inter_preimage hWfan_o hWph.1
  let W2 := Wfan ∩ F ⁻¹' Wmod; have hW2_o := hFcont.isOpen_inter_preimage hWfan_o hWmod.1
  let W3 := Wfan ∩ F ⁻¹' Wmar; have hW3_o := hFcont.isOpen_inter_preimage hWfan_o hWmar.1
  rcases hWmod.2.2 with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    ⟨hCone, hCone1, hCone2, hCone3⟩⟩
  rcases hWmar.2.2 with ⟨rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2, hMf, hMr⟩
  have hInd : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O F) := by
    refine ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1, hO.2.2.2.2.2.1,
      hO.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.1,
      ⟨W1, hW1_o.mem_nhds ⟨h0_Wfan, hWph.2.1⟩, hW1_o, fun x hx => hWph.2.2 (F x) hx.2⟩,
      hO.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2.2.2.1,
      hCal, ?_, hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨W3, hW3_o.mem_nhds ⟨h0_Wfan, hWmar.2.1⟩, rLo, rHi, fLo, fHi, hr1, hr2, hf1, hf2,
        fun x hx => hMf (F x) hx.2, fun i j a b x hx => hMr i j a b (F x) hx.2⟩⟩
    refine ⟨W2, hW2_o.mem_nhds ⟨h0_Wfan, hWmod.2.1⟩, hW2_o,
      fun x hx => hm1 (F x) hx.2,
      fun i x hx pt hpt =>
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        AnalyticAt.comp (g := fun xq : MPt × (ℂ × ℂ) => O.skyFrame xq.1 i xq.2)
          (f := fun xq : MPt × (ℂ × ℂ) => (F xq.1, xq.2)) (hm2 i (F x) hx.2 pt hpt)
          ((hFx.comp analyticAt_fst).prod analyticAt_snd),
      fun i j a b x hx p h1 h2 =>
        have hFx : AnalyticAt ℂ F x := hWfan_sub hx.1
        ⟨AnalyticAt.comp (g := fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 a b xp.2)
          (f := fun xp : MPt × (ℂ × ℂ) => (F xp.1, xp.2)) (hm3 i j a b (F x) hx.2 p h1 h2).1
          ((hFx.comp analyticAt_fst).prod analyticAt_snd),
         (hm3 i j a b (F x) hx.2 p h1 h2).2⟩,
      fun i a b x hx p h1 => hm4 i a b (F x) hx.2 p h1,
      fun i j k a b x hx p h1 h2 h3 => hm5 i j k a b (F x) hx.2 p h1 h2 h3,
      fun i j x σ τ p hx => hm6 i j (F x) σ τ p hx.2,
      fun i j => ⟨fun x hx => ((hm7 i j).1 (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => (hm7 i j).2 (F x) hx.2⟩,
      fun i x hx => hm8 i (F x) hx.2,
      fun i j k x hx => hm9 i j k (F x) hx.2,
      fun x hx => hm10 (F x) hx.2,
      fun I J q hq x hx => (hm11 I J q hq (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => (hm12 (F x) hx.2).comp (hWfan_sub hx.1),
      fun x hx => hm13 (F x) hx.2,
      ⟨fun x => hCone (F x), fun x hx => hCone1 (F x) hx.2,
        fun I q hq x hx => (hCone2 I q hq (F x) hx.2).comp (hWfan_sub hx.1),
        fun x hx => hCone3 (F x) hx.2⟩⟩
  rcases hCal.1.2.2.1 with ⟨Whol, hWhol_mem, hWhol⟩
  rcases _root_.mem_nhds_iff.mp hWhol_mem with ⟨W4, hW4_sub, hW4_o, h0_W4⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨W5, hW5_sub, hW5_o, h0_W5⟩
  let Wloc := W1 ∩ W2 ∩ W4 ∩ W5
  have hWloc_o := ((hW1_o.inter hW2_o).inter hW4_o).inter hW5_o
  refine ⟨hInd, Wloc, hWloc_o.mem_nhds ⟨⟨⟨⟨h0_Wfan, hWph.2.1⟩, ⟨h0_Wfan, hWmod.2.1⟩⟩, h0_W4⟩, h0_W5⟩,
    hWloc_o, fun a b y hy => hWhol a b y ⟨hW4_sub hy.1.1.2, hy.2⟩,
    fun x hx => ⟨hW5_sub hx.2, hWph.2.2 (F x) hx.1.1.1.2, hm1 (F x) hx.1.1.2.2⟩⟩

private def h3a2_rootFiber_fwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p → H1SymbolFiber O (f 0) i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)

private def h3a2_rootFiber_bwd {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolFiber O (f 0) i U W p → H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p :=
  Quot.lift (Quot.mk _) fun _ _ h => by
    cases h with
    | agree h1 => exact Quot.sound (H1SymbolFiberRel.agree h1)
    | lower v hv ha => exact Quot.sound (H1SymbolFiberRel.lower v hv ha)
    | balance P hP v w ha hb => exact Quot.sound (H1SymbolFiberRel.balance P hP v w ha hb)

private def h3a2_rootGerm_equiv {ι : Type} (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    (i : ι) (p : (ℂ × ℂ) × ℂ) :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p := by
  let fwd : H1RootGermV1 (h4ReindexPointV1 O f) 0 i p → H1RootGermV1 O (f 0) i p :=
    Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
      fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
        Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb,
          congrArg (h3a2_rootFiber_fwd O f i U W p) he⟩
  let bwd : H1RootGermV1 O (f 0) i p → H1RootGermV1 (h4ReindexPointV1 O f) 0 i p :=
    Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
      fun _ _ ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ =>
        Quot.sound ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb,
          congrArg (h3a2_rootFiber_bwd O f i U W p) he⟩
  exact ⟨fwd, bwd, Quot.ind fun _ => rfl, Quot.ind fun _ => rfl⟩

private def h3a2_transport_root_atlas {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (f : MPt → MPt)
    {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => f 0) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α)
      (fun _ : MPt => h4ReindexPointV1 O f) (fun _ => (0 : MPt)) (fun _ j q => r (f 0) j q) where
  index := C.index
  X := fun a => if f 0 ∈ C.X a then Set.univ else ∅
  V := C.V
  open_base := fun a => by by_cases h : f 0 ∈ C.X a <;> simp [h]
  open_angle := C.open_angle
  standard := fun a _ => C.standard a (f 0)
  line := fun a =>
    let ha : ∀ s, s ∈ (if f 0 ∈ C.X a then (Set.univ : Set MPt) else ∅) → f 0 ∈ C.X a := fun s hs => by
      by_cases h : f 0 ∈ C.X a; exact h; simp [h] at hs
    { frame :=
        { line := fun pt => (C.line a).frame.line (f 0, pt.2)
          line_analytic := fun pt hpt =>
            AnalyticAt.comp (g := fun point : MPt × H3ModQ => ((C.line a).frame.line point) 1)
              (f := fun point : MPt × H3ModQ => (f 0, point.2))
              ((C.line a).frame.line_analytic (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩)
              (analyticAt_const.prod analyticAt_snd)
          relativeSquare := fun pt => (C.line a).frame.relativeSquare (f 0, pt.2)
          relativeSquare_analytic := fun pt hpt =>
            AnalyticAt.comp (g := (C.line a).frame.relativeSquare)
              (f := fun point : MPt × H3ModQ => (f 0, point.2))
              ((C.line a).frame.relativeSquare_analytic (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩)
              (analyticAt_const.prod analyticAt_snd)
          relativeSquare_ne := fun pt hpt =>
            (C.line a).frame.relativeSquare_ne (f 0, pt.2) ⟨ha pt.1 hpt.1, hpt.2⟩
          baseFrame := fun _ => (C.line a).frame.baseFrame (f 0)
          baseFrame_analytic := fun _ _ => analyticAt_const
          baseFrame_ne := fun s hs => (C.line a).frame.baseFrame_ne (f 0) (ha s hs) }
      model := fun s hs p hp =>
        (h3a2_rootGerm_equiv O f (C.index a) p).trans ((C.line a).model (f 0) (ha s hs) p hp)
      model_reads := fun s hs p hp v hv =>
        (C.line a).model_reads (f 0) (ha s hs) p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv }
  lift := fun a s hs => by by_cases h : f 0 ∈ C.X a; exact C.lift a (f 0) h; simp [h] at hs
  cover := fun _ j q hq => let ⟨a, ha1, ha2, ha3⟩ := C.cover (f 0) j q hq; ⟨a, ha1, by simp [ha2], ha3⟩
  flat := fun _ => C.flat (f 0)
  flat_iso := fun s ⟨a, ha⟩ => by by_cases h : f 0 ∈ C.X a; exact C.flat_iso (f 0) ⟨a, h⟩; simp [h] at ha
  square := fun a b s hs p hp h1 h2 => by
    have ha : f 0 ∈ C.X a := by by_cases h : f 0 ∈ C.X a; exact h; simp [h] at hs
    have hb : f 0 ∈ C.X b := by by_cases h : f 0 ∈ C.X b; exact h; simp [h] at hs
    exact C.square a b (f 0) ⟨ha, hb⟩ p hp h1 h2
  angular := fun a b s hsA hsB Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp hpa hpb ra rb v hv => by
    have ha : f 0 ∈ C.X a := by by_cases h : f 0 ∈ C.X a; exact h; simp [h] at hsA
    have hb : f 0 ∈ C.X b := by by_cases h : f 0 ∈ C.X b; exact h; simp [h] at hsB
    exact C.angular a b (f 0) ha hb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp hpa hpb ra rb v hv

private lemma h3a2_glued_slitMark_all {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct) :
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct,
      h4GluedSliceWindowSlitMarkComparisonV1 R (Classical.choose (Classical.choose_spec M)) := by
  let FMod := Classical.choose (Classical.choose_spec M)
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M))
  have hSlitAll := hSpec.2.2.2.2.2.2.1
  have hGlueAll := hSpec.2.2.2.2.2.2.2.2.2.1
  intro R
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base
    obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
    have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by simpa [R.source_index] using hLs
    have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by simpa [R.target_index] using hLt
    rcases R.P.spec with ⟨_, hSrcOpen, _, _, _, _, hAngInvAn, hAng_spec, hAngInv_spec, _⟩
    let Vt : Set H3ModQ := R.window
    let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
    have hVto : IsOpen Vt := Metric.isOpen_ball
    have hVso : IsOpen Vs := hAngInvAn.continuousOn.isOpen_inter_preimage hSrcOpen hVto
    have hConeO : ∀ {V : Set H3ModQ}, IsOpen V → IsOpen (h1SymbolCone V) := fun hVo =>
      (hVo.preimage (continuous_pi fun j => by
        fin_cases j
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
    have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu =>
      ⟨hu.1, by have h1 := R.in_source hu.2; rwa [(hAngInv_spec u hu.1).2] at h1⟩
    have hAngq := hAng_spec q (R.in_parent hq)
    refine ⟨Vs, Vt, Us, Ut, hVso, hVto, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
      hVsSub, Subset.rfl,
      fun u hu => ⟨(hAng_spec u (R.in_parent hu)).1, by simpa [(hAng_spec u (R.in_parent hu)).2.1] using hu⟩,
      fun u hu => hu.2,
      ⟨hLs'.1, hLs'.2.1, hLs'.2.2.1, hConeO hVso, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
        fun pt hpt => hLs'.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩,
        fun pt hpt => hLs'.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩,
      ⟨hLt'.1, hLt'.2.1, hLt'.2.2.1, hConeO hVto, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
        fun pt hpt => hLt'.2.2.2.2.2.1 ⟨R.in_target hpt.1, hpt.2⟩,
        fun pt hpt => hLt'.2.2.2.2.2.2 pt ⟨R.in_target hpt.1, hpt.2⟩⟩⟩
  · intro q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt
      hzs hzt ps pt hps hpt hs ht v
    rcases R.P.spec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFwd_spec, _⟩
    have hFwdA : opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val) :=
      (hFwd_spec Vs Vt hVso (fun u hu => (hVs hu).1) hVto (hVt.trans R.in_parent) hMap).2.2.2.1 0 v.val v.property
    obtain ⟨hfR, hEq1, hEq2⟩ := hSlitAll R q hq Vs Vt hVso hVs hVto
      (fun u hu => ⟨R.in_parent (hVt hu), R.in_target (hVt hu)⟩) hMap
      Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v hFwdA
    have hGlue := (hGlueAll R Vs Vt hVso (fun u hu => (hVs hu).1) hVto hVt hMap hMapInv).1 0 v.val v.property
    refine ⟨hGlue.2.1, ?_⟩
    have hGerm : (Quot.mk (H1RootGermRelV1 (O := O2) (x := h.base 0) (i := R.P.j) (p := pt))
        ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hGlue.2.1⟩⟩ : H1RootGermV1 O2 (h.base 0) R.P.j pt) =
      Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht,
        ⟨opModSmul (O2.coneFrame (h.base 0) / O1.coneFrame 0 / R.eta R.center) (R.P.forward v.val), hfR⟩⟩ :=
      Quot.sound ⟨Ut, h1SymbolCone Vt, Lt, ht, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
        ⟨_, hfR⟩, ⟨_, hfR⟩, hGlue.1, fun _ _ _ => rfl, rfl⟩
    rw [hGerm]; exact ⟨hEq1, hEq2⟩

/-! ### Section 3: Main Theorem Assembly (`T_j_6e_h3a2_moving_curved_lt_nat_v1`) -/

theorem S_j_6e_h3a2_moving_curved_lt_nat_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1)
    (hS2 : T_h_4c2c_moving_rooted_composition_and_coherence_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj6b : T_j_6b_curved_lt_naturality_and_lorentz_ode_v1)
    (hj6d1 : T_j_6d1_off_origin_flag_and_pencil_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1) :
    T_j_6e_h3a2_moving_curved_lt_nat_v1 := by
  intro Can β hCan hβ Λ ι₂ α₂ _ _ O₂ root₂ hO₂
  let B₂ := β Λ O₂ root₂ hO₂
  let M₂ := Can Λ B₂.gE B₂.hgE
  let C_O₂ := opToCalibratedAffine O₂
  let C_Qcan₂ := opToCalibratedAffine M₂.Q_can
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  have hC_O₂ : IsCalibratedAffineObject Λ C_O₂ := h3a2_cal hO₂
  have hRec_O₂ : CalibratedAffineRecovers C_O₂ B₂.gE := hB₂.1
  have hRec_Qcan₂ : CalibratedAffineRecovers C_Qcan₂ B₂.gE := hM₂.2.2.2.2.1
  have h0_M₂ : (0 : MPt) ∈ M₂.W_can := hM₂.2.2.2.2.2.2.2.1
  have hB₂_tail := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAdm_O₂ : j6eCalPullbackAdm Λ C_O₂ B₂.gE M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can :=
    hB₂_tail.2.2.2.2.2.2.2.1
  have hAdm_Qcan₂ : j6eCalPullbackAdm Λ C_Qcan₂ B₂.gE M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can :=
    hB₂_tail.2.2.2.2.2.2.2.2.2.1
  -- 1. Pinned calibrated-affine square radius δ₁ from hh3a1.2
  rcases hh3a1.2 Can β hCan hβ Λ O₂ root₂ hO₂ with ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_in, h2a_aff, _⟩
  -- 2. J.6a canonical model for literal B₂.gE (for Part 3 of J6SimultaneousNaturality)
  rcases hj6a.2.2.2.2.2 Λ ι₂ O₂ B₂.gE hO₂ hRec_O₂ B₂.hgE with
    ⟨κ_j2, hfin_j2, n_j2, S_j2, C_j2, Q_j2, h_to_j2, h_from_j2, h_beta_j2, h_betaInv_j2, hJ2_spec⟩
  have hSj2 : IsRayObjectT Λ S_j2 := hJ2_spec.1.1
  have hSj2_rec : RayRecoversT S_j2 B₂.gE := hJ2_spec.1.2.1
  have hQj2 : IsIndependentOperatorObjectV2 Λ Q_j2 := hJ2_spec.1.2.2.2.2.2.2.1
  have hRec_Qj2 : CalibratedAffineRecovers (opToCalibratedAffine Q_j2) B₂.gE :=
    hJ2_spec.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  rcases h83pb.1 Λ κ_j2 hfin_j2 S_j2 hSj2 B₂.gE hSj2_rec
      M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can hAdm_O₂.1 with
    ⟨ρ_adm, hρadm_pos, hρadm_le, hRayAdm⟩
  rcases h57.2.1.2 Λ (Fin n_j2) κ_j2 hfin_j2 (opToCalibratedAffine Q_j2) S_j2 B₂.gE
      (h3a2_cal hQj2) hRec_Qj2 hSj2 hSj2_rec M₂.hN_can ρ_adm M₂.E_can M₂.φ_can M₂.ψ_can hRayAdm with
    ⟨ρ_Qj2, hρQj2_pos, hρQj2_le, hAdm_Qj2_fn, hEquiv_Qj2, _⟩
  have hAdm_Qj2 : j6eCalPullbackAdm Λ (opToCalibratedAffine Q_j2) B₂.gE M₂.hN_can ρ_Qj2 M₂.E_can M₂.φ_can M₂.ψ_can :=
    ⟨⟨⟨hρQj2_pos, hAdm_O₂.1.1.2.1,
        fun x hx => hAdm_O₂.1.1.2.2 x (Metric.ball_subset_ball (hρQj2_le.trans hρadm_le) hx)⟩,
      ⟨hAdm_O₂.1.2.1.1,
        fun x hx => hAdm_O₂.1.2.1.2 x (Metric.ball_subset_ball (hρQj2_le.trans hρadm_le) hx)⟩,
      hAdm_O₂.1.2.2.1, hAdm_O₂.1.2.2.2.1, hAdm_O₂.1.2.2.2.2.1,
      hAdm_O₂.1.2.2.2.2.2.1, hAdm_O₂.1.2.2.2.2.2.2.1, hAdm_O₂.1.2.2.2.2.2.2.2.1,
      hAdm_O₂.1.2.2.2.2.2.2.2.2.1, hAdm_O₂.1.2.2.2.2.2.2.2.2.2.1,
      fun x hx => hAdm_O₂.1.2.2.2.2.2.2.2.2.2.2 x (Metric.ball_subset_ball (hρQj2_le.trans hρadm_le) hx)⟩,
      hAdm_Qj2_fn⟩
  have hAdm_O2_j2 : j6eCalPullbackAdm Λ C_O₂ B₂.gE M₂.hN_can ρ_Qj2 M₂.E_can M₂.φ_can M₂.ψ_can :=
    ⟨hAdm_Qj2.1, fun F A hF hb hφ hD => hAdm_O₂.2 F A hF (Metric.ball_subset_ball (hρQj2_le.trans hρadm_le) hb) hφ hD⟩
  rcases hh3a1.1.1 hJ2_spec.2.1 hJ2_spec.2.2.1 hJ2_spec.2.2.2.1 hJ2_spec.2.2.2.2.1 hJ2_spec.2.2.2.2.2.1
      hAdm_O2_j2 hAdm_Qj2 with ⟨W_pb_j2, hWpbj2_o, h0_Wpbj2, hCompR_j2⟩
  -- 3. Fixed saturated identity refinement R_id of M₂.Q_can + T_j_6b.1.1 on R_id (chosen BEFORE O₁, comp!)
  have hIdArrQ2 : IsCalibratedAffinePhysicalArrow C_Qcan₂ C_Qcan₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can
      (idCalibratedAffineHom C_Qcan₂) 1 := by
    rw [h57.2.1.1]
    have hψ0 : M₂.ψ_can 0 = 0 := hAdm_O₂.1.2.2.2.2.2.2.1
    have hφ0 : M₂.φ_can 0 = 0 := hAdm_O₂.1.2.2.2.1
    have hJac0 : ActualNonlinearMetricPullback.jacobian M₂.φ_can 0 = 1 := by
      ext a b
      simp [ActualNonlinearMetricPullback.jacobian, hAdm_O₂.1.2.2.2.2.1.fderiv, Matrix.one_apply, Pi.single_apply]
    have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian M₂.φ_can (M₂.ψ_can 0) * M₂.E_can (M₂.ψ_can 0)) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
      rw [hψ0, hJac0, hAdm_O₂.1.2.1.1, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
    refine ⟨⟨analyticAt_id, ?_, ?_, ?_⟩, h3a2_id_aff_comp hQcan₂⟩
    · change M₂.ψ_can 0 ∈ Metric.ball (0 : Point) B₂.data.ρ_O
      rw [hψ0]; exact Metric.mem_ball_self hB₂_tail.2.2.2.2.2.1
    · change M₂.φ_can (M₂.ψ_can 0) = 0; rw [hψ0, hφ0]
    · change HasFDerivAt id
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian M₂.φ_can (M₂.ψ_can 0) * M₂.E_can (M₂.ψ_can 0)) *
          FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0
      rw [hL]; exact hasFDerivAt_id 0
  rcases hS2.2.2.2.2.1.2 (M₂.oldQ_can 0 h0_M₂).atlas hQcan₂ hIdArrQ2
      (fun a ha W hWo hW => ⟨((M₂.oldQ_can 0 h0_M₂).standard a ha W hWo hW).1,
        ((M₂.oldQ_can 0 h0_M₂).standard a ha W hWo hW).2.1⟩)
      (fun i q hq => by rw [hM₂.2.2.2.2.2.2.2.2.2.2.2 0 h0_M₂]; exact hq)
      (M₂.oldQ_can 0 h0_M₂).reference with
    ⟨n_id, R_id, ref_id, γ_id, fγ_id, CR_id, old_id, hR_id, hRef_id, _, _, hId_root, _, _, _⟩
  let _ : Fintype γ_id := fγ_id
  have hRec_Rid : CalibratedAffineRecovers (opToCalibratedAffine R_id) B₂.gE :=
    h3a2_recovers_of_ref hQcan₂ hR_id hRef_id hRec_Qcan₂
  rcases (hS2.1 R_id hR_id).2 B₂.gE M₂.hN_can B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can hRec_Rid hAdm_O₂.1 with
    ⟨ρ_id_adm, hρidadm_pos, hρidadm_le, hAdm_Rid⟩
  rcases hj6b.1.1 Λ (Fin n_id) κ_j2 hfin_j2 R_id S_j2 B₂.gE hR_id hRec_Rid hSj2 hSj2_rec
      M₂.hN_can ρ_adm M₂.E_can M₂.φ_can M₂.ψ_can hRayAdm with
    ⟨ρ_j6b, hρj6b_pos, hρj6b_le, hJ6b_at_Rid⟩
  -- Extract open neighborhoods of 0 on R_id for reindexing + local sky + refinement near + cone iso
  rcases hR_id.2.2.2.2.2.2.2.2.1 with ⟨Wph, hWph_n, hWph_o, hWph_p⟩
  rcases hR_id.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨Wmod, hWmod_n, hWmod_o, hWmod_p⟩
  rcases hR_id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨Wmar0, hWmar0_n, hWmar0_p⟩
  rcases _root_.mem_nhds_iff.mp hWmar0_n with ⟨Wmar, hWmar_sub, hWmar_o, h0_Wmar⟩
  rcases (h3a2_cal hR_id).1.2.2.1 with ⟨Whol_id, hWhol_n, hWhol_p⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hWhol_n (h3a2_cal hR_id).1.2.2.2) with ⟨Wsky_id, hWsky_sub, hWsky_o, h0_Wsky⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hRef_id.2.2.2.2.1
      (Filter.inter_mem hRef_id.2.2.2.2.2.1 hRef_id.2.2.2.2.2.2.2.2.2.2.2.1)) with ⟨Wref_id, hWref_sub, hWref_o, h0_Wref⟩
  rcases hId_root.2.2.2.2.2.2.2.2.2.1 with ⟨hF_id, hF_id_ev⟩
  rcases _root_.mem_nhds_iff.mp hF_id_ev with ⟨WhF_id, hWhF_sub, hWhF_o, h0_WhF⟩
  let W_all : Set MPt := W_pb_j2 ∩ Wph ∩ Wmod ∩ Wmar ∩ Wsky_id ∩ Wref_id ∩ WhF_id
  have hWall_o : IsOpen W_all :=
    (((((hWpbj2_o.inter hWph_o).inter hWmod_o).inter hWmar_o).inter hWsky_o).inter hWref_o).inter hWhF_o
  have h0_Wall : (0 : MPt) ∈ W_all :=
    ⟨⟨⟨⟨⟨⟨h0_Wpbj2, mem_of_mem_nhds hWph_n⟩, mem_of_mem_nhds hWmod_n⟩, h0_Wmar⟩, h0_Wsky⟩, h0_Wref⟩, h0_WhF⟩
  have hWall_pre : M₂.φ_can ⁻¹' W_all ∈ 𝓝 (0 : Point) :=
    hAdm_O₂.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm_O₂.1.2.2.2.1]; exact hWall_o.mem_nhds h0_Wall)
  rcases Metric.mem_nhds_iff.mp hWall_pre with ⟨ρ_all, hρall_pos, hρall_sub⟩
  let δ : ℝ := min δ₁ (min ρ_Qj2 (min ρ_id_adm (min ρ_j6b ρ_all)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hρQj2_pos (lt_min hρidadm_pos (lt_min hρj6b_pos hρall_pos)))
  have hδ_le_δ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_Qj2 : δ ≤ ρ_Qj2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_idadm : δ ≤ ρ_id_adm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_j6b : δ ≤ ρ_j6b := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_all : δ ≤ ρ_all := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ, hδ_pos, hδ_le_δ1.trans hδ₁_le,
    fun x hb hφψ => hδ₁_in x (Metric.ball_subset_ball hδ_le_δ1 hb) hφψ, ?_⟩
  intro ι₁ α₁ _ O₁ root₁ hO₁ comp B₁ M₁ C_O₁ C_Qcan₁ hArr hball
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hC_O₁ : IsCalibratedAffineObject Λ C_O₁ := h3a2_cal hO₁
  have hBall₁ : M₂.ψ_can (comp.affHom.base 0) ∈ Metric.ball (0 : Point) δ₁ :=
    Metric.ball_subset_ball hδ_le_δ1 hball
  have hAffRes := h2a_aff O₁ root₁ hO₁ B₂.data.ρ_O comp.affHom comp.spin hB₂_tail.2.2.2.2.2.1 le_rfl hArr hBall₁
  have hPinSq : ∃ h_CanRf : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₁.Q_can) C_Qcan₂
        B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can h_CanRf comp.spin ∧
      h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C_Qcan₂
        B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can (h4CompAffHom C_O₂ comp.affHom B₂.data.h_beta) comp.spin ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C_Qcan₂
        B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_CanRf) comp.spin ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) C_Qcan₂
        (h4CompAffHom C_O₂ comp.affHom B₂.data.h_beta, comp.spin)
        (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_CanRf, comp.spin) :=
    ⟨_, hAffRes.2.2.1, by rw [hAffRes.1], hAffRes.2.2.2.1, hAffRes.2.2.2.2.1, hAffRes.2.2.2.2.2⟩
  -- Build Part 3 of J6SimultaneousNaturality using hj6a on literal (B₁.gE, B₂.gE)
  have h0_Wall_x : comp.affHom.base 0 ∈ W_all := by
    rw [← hArr.2.2.1]; exact hρall_sub (Metric.ball_subset_ball hδ_le_all hball)
  have hNatSq_j6a : ∃ (κ_can₁ : Type) (_ : Fintype κ_can₁) (n_can₁ : ℕ)
      (S_can₁ : RayTuple κ_can₁) (C_can₁ : CalibratedAffineTuple κ_can₁)
      (Q_can₁ : IndependentOperatorTuple (Fin n_can₁))
      (h_can_to₁ : CalibratedAffineHom κ_can₁ (Fin n_can₁))
      (h_can_from₁ : CalibratedAffineHom (Fin n_can₁) κ_can₁)
      (κ_can₂ : Type) (_ : Fintype κ_can₂) (n_can₂ : ℕ)
      (S_can₂ : RayTuple κ_can₂) (C_can₂ : CalibratedAffineTuple κ_can₂)
      (Q_can₂ : IndependentOperatorTuple (Fin n_can₂))
      (h_can_to₂ : CalibratedAffineHom κ_can₂ (Fin n_can₂))
      (h_can_from₂ : CalibratedAffineHom (Fin n_can₂) κ_can₂)
      (h_beta₁ : CalibratedAffineHom ι₁ (Fin n_can₁))
      (h_betaInv₁ : CalibratedAffineHom (Fin n_can₁) ι₁)
      (h_beta₂ : CalibratedAffineHom ι₂ (Fin n_can₂))
      (h_betaInv₂ : CalibratedAffineHom (Fin n_can₂) ι₂)
      (h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂)),
      let C_Qcan₁ := opToCalibratedAffine Q_can₁
      let C_Qcan₂ := opToCalibratedAffine Q_can₂
      J6CanonicalModel Λ B₁.gE S_can₁ C_can₁ Q_can₁ h_can_to₁ h_can_from₁ ∧
      J6CanonicalModel Λ B₂.gE S_can₂ C_can₂ Q_can₂ h_can_to₂ h_can_from₂ ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁) C_Qcan₁ h_beta₁ ∧ h_beta₁.base = id ∧
      IsCalibratedAffineComparison C_Qcan₁ (opToCalibratedAffine O₁) h_betaInv₁ ∧ h_betaInv₁.base = id ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₁)
        (h4CompAffHom C_Qcan₁ h_beta₁ h_betaInv₁) (idCalibratedAffineHom (opToCalibratedAffine O₁)) ∧
      CalibratedAffineComparisonGermEq C_Qcan₁ C_Qcan₁
        (h4CompAffHom (opToCalibratedAffine O₁) h_betaInv₁ h_beta₁) (idCalibratedAffineHom C_Qcan₁) ∧
      IsCalibratedAffineComparison C_O₂ C_Qcan₂ h_beta₂ ∧ h_beta₂.base = id ∧
      IsCalibratedAffineComparison C_Qcan₂ C_O₂ h_betaInv₂ ∧ h_betaInv₂.base = id ∧
      CalibratedAffineComparisonGermEq C_O₂ C_O₂
        (h4CompAffHom C_Qcan₂ h_beta₂ h_betaInv₂) (idCalibratedAffineHom C_O₂) ∧
      CalibratedAffineComparisonGermEq C_Qcan₂ C_Qcan₂
        (h4CompAffHom C_O₂ h_betaInv₂ h_beta₂) (idCalibratedAffineHom C_Qcan₂) ∧
      IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can h_CanRf comp.spin ∧
      h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C_Qcan₂
        B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can (h4CompAffHom C_O₂ comp.affHom h_beta₂) comp.spin ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C_Qcan₂
        B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf) comp.spin ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) C_Qcan₂
        (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin)
        (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin) := by
    rcases hj6a.2.2.2.2.2 Λ ι₁ O₁ B₁.gE hO₁ hB₁.1 B₁.hgE with
      ⟨κ_j1, hfin_j1, n_j1, S_j1, C_j1, Q_j1, h_to_j1, h_from_j1, h_beta_j1, h_betaInv_j1, hJ1_spec⟩
    have hQj1 : IsIndependentOperatorObjectV2 Λ Q_j1 := hJ1_spec.1.2.2.2.2.2.2.1
    have hArr_Qj2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) C_O₂ ρ_Qj2 M₂.E_can M₂.φ_can M₂.ψ_can
        comp.affHom comp.spin := ⟨hArr.1, Metric.ball_subset_ball hδ_le_Qj2 hball, hArr.2.2⟩
    have hS1 := hCompR_j2 hC_O₁ le_rfl hArr_Qj2 h0_Wall_x.1.1.1.1.1.1
    have hCR := hh3a1.1.2 (h3a2_cal hQj1) hC_O₁ hJ1_spec.2.2.2.1 hJ1_spec.2.2.2.2.1 hAdm_Qj2 le_rfl hS1.2
    have hS2' := hh3a1.1.2 hC_O₁ (h3a2_cal hQj1) hJ1_spec.2.1 hJ1_spec.2.2.1 hAdm_Qj2 le_rfl hCR.2
    have hEq := (hEquiv_Qj2 ι₁ κ_j1 hfin_j1 (opToCalibratedAffine O₁) S_j1 B₁.gE
        hC_O₁ hB₁.1 hJ1_spec.1.1 hJ1_spec.1.2.1 ρ_Qj2 hρQj2_pos le_rfl).2.1
      _ _ comp.spin comp.spin hS1.2 hS2'.2 (by rw [hS1.1, hS2'.1, hCR.1, hS1.1]) rfl
    have hLe := hρQj2_le.trans hρadm_le
    exact ⟨κ_j1, hfin_j1, n_j1, S_j1, C_j1, Q_j1, h_to_j1, h_from_j1,
      κ_j2, hfin_j2, n_j2, S_j2, C_j2, Q_j2, h_to_j2, h_from_j2,
      h_beta_j1, h_betaInv_j1, h_beta_j2, h_betaInv_j2, _,
      hJ1_spec.1, hJ2_spec.1,
      hJ1_spec.2.1, hJ1_spec.2.2.1, hJ1_spec.2.2.2.1, hJ1_spec.2.2.2.2.1,
      hJ1_spec.2.2.2.2.2.2.1, hJ1_spec.2.2.2.2.2.2.2,
      hJ2_spec.2.1, hJ2_spec.2.2.1, hJ2_spec.2.2.2.1, hJ2_spec.2.2.2.2.1,
      hJ2_spec.2.2.2.2.2.2.1, hJ2_spec.2.2.2.2.2.2.2,
      ⟨hCR.2.1, Metric.ball_subset_ball hLe hCR.2.2.1, hCR.2.2.2⟩,
      by rw [hCR.1, hS1.1],
      ⟨hS1.2.1, Metric.ball_subset_ball hLe hS1.2.2.1, hS1.2.2.2⟩,
      ⟨hS2'.2.1, Metric.ball_subset_ball hLe hS2'.2.2.1, hS2'.2.2.2⟩, hEq⟩
  -- Build R_pb := h4ReindexPointV1 R_id comp.affHom.base and c_pb : R_pb → R_id to invoke T_j_6b.1.1 on R_id!
  let F := comp.affHom.base
  let x₂ := F 0
  let R_pb := h4ReindexPointV1 R_id F
  have hBall_id : M₂.ψ_can x₂ ∈ Metric.ball (0 : Point) ρ_id_adm := Metric.ball_subset_ball hδ_le_idadm hball
  have hCalPb := hAdm_Rid.2 F comp.spin hArr.1 hBall_id hArr.2.2.1 hArr.2.2.2.1
  have hIndPb := h3a2_reindex_ind hR_id hArr.1 hCalPb.1
    ⟨hWph_o, h0_Wall_x.1.1.1.1.1.2, hWph_p⟩
    ⟨hWmod_o, h0_Wall_x.1.1.1.1.2, hWmod_p⟩
    ⟨hWmar_o, h0_Wall_x.1.1.1.2, by
      rcases hWmar0_p with ⟨rLo, rHi, fLo, fHi, h1, h2, h3, h4, h5, h6⟩
      exact ⟨rLo, rHi, fLo, fHi, h1, h2, h3, h4, fun x hx => h5 x (hWmar_sub hx),
        fun i j a b x hx => h6 i j a b x (hWmar_sub hx)⟩⟩
  have hRecPb : CalibratedAffineRecovers (opToCalibratedAffine R_pb) B₁.gE :=
    h3a2_recovers_of_germ hCalPb.2 hAffRes.2.1.2.2.2.2
  have hSkyRid_x2 : h4HasLocalSkyModuleDataV1 R_id x₂ :=
    ⟨Wph ∩ Wmod ∩ Wsky_id,
      ((hWph_o.inter hWmod_o).inter hWsky_o).mem_nhds ⟨⟨h0_Wall_x.1.1.1.1.1.2, h0_Wall_x.1.1.1.1.2⟩, h0_Wall_x.1.1.2⟩,
      (hWph_o.inter hWmod_o).inter hWsky_o,
      fun a b y hy => hWhol_p a b y ⟨(hWsky_sub hy.1.2).1, hy.2⟩,
      fun x hx => ⟨(hWsky_sub hx.2).2, hWph_p x hx.1.1, hWmod_p.1 x hx.1.2⟩⟩
  have hRefNear_x2 : h4IsOpRefinementNear M₂.Q_can R_id ref_id x₂ := by
    filter_upwards [hWref_o.mem_nhds h0_Wall_x.1.2] with x hx
    have h := hWref_sub hx
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hx2_M2 : x₂ ∈ M₂.W_can := (hδ₁_in x₂ hBall₁ hArr.2.2.1).2
  rcases hh3m2.1 M₂.Q_can R_id ref_id x₂ (M₂.oldQ_can x₂ hx2_M2) hQcan₂ hR_id hRef_id
      (hM₂.2.2.2.2.2.2.2.2.1 x₂ hx2_M2).1 hSkyRid_x2 hRefNear_x2 with
    ⟨k_id, C_id_x, _, hStd_id_x, hFl_id_x⟩
  let C_pb := h3a2_transport_root_atlas R_id F C_id_x
  have hStd_pb : h4RootSliceStandardAtV1 C_pb := fun a ha W hWo hWsub =>
    hStd_id_x a (by by_cases h : x₂ ∈ C_id_x.X a; exact h; exact absurd (by simpa [C_pb, h3a2_transport_root_atlas] using ha) h) W hWo hWsub
  let h_pb : CalibratedAffineHom (Fin n_id) (Fin n_id) :=
    { idCalibratedAffineHom (opToCalibratedAffine R_id) with base := F }
  have hpb_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine R_pb) (opToCalibratedAffine R_id)
      δ M₂.E_can M₂.φ_can M₂.ψ_can h_pb comp.spin := by
    rw [h57.2.1.1]
    exact ⟨⟨hArr.1, hball, hArr.2.2.1, hArr.2.2.2.1⟩, h3a2_id_aff_comp hIndPb.1⟩
  have hCovPb : ∀ a b z i, AtlasInChart R_pb.OY (R_pb.Q 0 a b z) i →
      atlasCoord R_pb.phiY (R_pb.Q 0 a b z) i ∈ h_pb.Vsrc i :=
    fun _ _ _ i hi => ((h3a2_at hR_id).2.1 i _).2 ((h3a2_at hR_id).2.2.2.2.1 _ i hi)
  have hCovTgt : ∀ a b z j, AtlasInChart R_id.OY (R_id.Q x₂ a b z) j →
      atlasCoord R_id.phiY (R_id.Q x₂ a b z) j ∈ h_pb.Vtgt j :=
    fun _ _ _ j hj => ((h3a2_at hR_id).2.1 j _).2 ((h3a2_at hR_id).2.2.2.2.1 _ j hj)
  have hCoverS : h4c2c_chartsCoverSky R_pb 0 id h_pb.Vsrc := fun a b z => by
    rcases (hIndPb.2.choose_spec.2.2.2 0 (mem_of_mem_nhds hIndPb.2.choose_spec.1)).2.2.2.2.2.1 a b z with ⟨i, h1, h2, hi⟩
    exact ⟨i, h1, h2, hi, hCovPb _ _ _ i hi⟩
  have hCoverT : h4c2c_chartsCoverSky R_id x₂ id h_pb.Vtgt := fun a b z => by
    rcases (hSkyRid_x2.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hSkyRid_x2.choose_spec.1)).2.2.2.2.2.1 a b z with ⟨j, h1, h2, hj⟩
    exact ⟨j, h1, h2, hj, hCovTgt _ _ _ j hj⟩
  have M_pb : h4HasSliceGluedModuleMapsV1 R_pb R_id h_pb
      (h4IdOpComparison R_id 1).kOp (h4IdOpComparison R_id 1).TOp C_pb C_id_x :=
    hGluing R_pb R_id h_pb comp.spin (h4IdOpComparison R_id 1).kOp hIndPb.1 hR_id hpb_arr
      hId_root.2.2.2.2.1 hArr.1.continuousAt hpb_arr.2.2.2.2.2.2.2.2.2.2.2.2.2
      hIndPb.2 hSkyRid_x2 hCoverS hCoverT (h4IdOpComparison R_id 1).TOp hId_root.2.2.2.2.2.1
      C_pb C_id_x hStd_pb hStd_id_x (fun _ _ _ hq => hq.1.1) (fun _ _ _ hq => hq.1.1) hFl_id_x hFl_id_x
  have hMod_pb := hSheaf hpb_arr hIndPb.1 hR_id hIndPb.2 hSkyRid_x2 M_pb
  let c_pb : OpPhysicalComparison (Fin n_id) (Fin n_id) :=
    ⟨h_pb, comp.spin, (h4IdOpComparison R_id 1).kOp, (h4IdOpComparison R_id 1).TOp,
      Classical.choose (Classical.choose_spec M_pb)⟩
  have hc_pb : IsRootedOpPhysicalComparisonV1 R_pb R_id δ M₂.E_can M₂.φ_can M₂.ψ_can c_pb C_pb C_id_x := by
    have hx2_at := hSkyRid_x2.choose_spec.2.2.2 x₂ (mem_of_mem_nhds hSkyRid_x2.choose_spec.1)
    exact ⟨hpb_arr, hx2_at.2.2, hCovPb,
      fun a b z j hj => ⟨hCovTgt a b z j hj, fun t' ht' => (hx2_at.2.1 a b z t' ht').1 j hj⟩,
      hId_root.2.2.2.2.1, hId_root.2.2.2.2.2.1, hId_root.2.2.2.2.2.2.1,
      fun j k => ⟨(hMod_pb.1 j k).1, ⟨_, (hMod_pb.1 j k).2.1⟩, (hMod_pb.1 j k).2.2⟩,
      hMod_pb.2,
      ⟨fun x => hF_id (F x),
        Filter.Eventually.mono (hArr.1.continuousAt.preimage_mem_nhds (hWhF_o.mem_nhds h0_Wall_x.2))
          fun x hx => hWhF_sub hx⟩,
      ⟨Classical.choose M_pb, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M_pb))).1,
        fun R _ => h3a2_glued_slitMark_all M_pb R⟩⟩
  have hNat_pb : J6SimultaneousNaturality Λ R_pb R_id B₁.gE B₂.gE δ M₂.E_can M₂.φ_can M₂.ψ_can c_pb :=
    hJ6b_at_Rid (Fin n_id) (Fin k_id) (Fin k_id) R_pb B₁.gE hIndPb.1 hRecPb δ hδ_pos hδ_le_j6b c_pb C_pb C_id_x hc_pb
  have hSimNat : J6SimultaneousNaturality Λ O₁ O₂ B₁.gE B₂.gE B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can comp :=
    ⟨hArr, hAffRes.2.1, hNatSq_j6a, hNat_pb.2.2.2⟩
  have hOffOrig : J6eOffOriginMovingFlagPencilCov Λ B₁.gE B₂.gE M₂.E_can M₂.φ_can M₂.ψ_can comp := by
    rcases hj6d1 Λ O₁ O₂ B₁.gE B₂.gE B₂.data.ρ_O M₂.E_can M₂.φ_can M₂.ψ_can comp hSimNat with
      ⟨F₁, γ₁, ρ₁, r₁, K₁, T₁, P_LT₁, F₂, γ₂, ρ₂, r₂, K₂, T₂, P_LT₂, U₁', f_ray, B, r_Q, S_Φ, S_Q₂,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        h21, h22, h23, h24, hPt⟩
    refine ⟨F₁, γ₁, ρ₁, r₁, K₁, T₁, P_LT₁, F₂, γ₂, ρ₂, r₂, K₂, T₂, P_LT₂, U₁', f_ray, B, r_Q, S_Φ, S_Q₂,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, fun i w hw => ?_⟩
    rcases hPt i w hw with ⟨k₂, lam, s, τ, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10,
      hp11, hp12, hp13, _hpAnn, _hpPair, hpPen, _hpEx1, _hpEx2, hpCov, hpContra, _⟩
    exact ⟨k₂, lam, s, τ, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13,
      fun a b hab =>
        let h := hpPen a b hab
        let ⟨a', b', hab', heq, _⟩ := h.2.2.2.2.2.2
        ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, a', b', hab', heq⟩,
      hpCov, hpContra⟩
  exact ⟨hPinSq, hSimNat, hOffOrig⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
