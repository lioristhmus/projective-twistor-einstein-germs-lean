module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_clause_2a_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_mod_slit_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_gluing_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S2 Helper H3d (`T_h_4c2c_moving_comp_clause_2a_v1`)

Slim 5-seed assembly card proving full Clause (2a) of S2 (canonically recentered `FMod2_x2`) plus
the inline `opCompDtgt` domain inclusions on `mid` (`j6eCompDomainGuard` for S4).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3d_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3d_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h3d_cal hO).1.1

private lemma h3d_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1; hM 0 (mem_of_mem_nhds hWn)

private lemma h3d_loc_mod {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x :=
  let ⟨_, hWn, _, _, hAt⟩ := hLoc; (hAt x (mem_of_mem_nhds hWn)).2.2

private lemma h3d_loc_sky {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x :=
  let ⟨_, hWn, _, _, hAt⟩ := hLoc; (hAt x (mem_of_mem_nhds hWn)).1

private lemma h3d_loc_ph {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hLoc : h4HasLocalSkyModuleDataV1 O x) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i :=
  let ⟨_, hWn, _, _, hAt⟩ := hLoc
  fun ab1 ab2 z t ht => ((hAt x (mem_of_mem_nhds hWn)).2.1 ab1 ab2 z t ht).1

private lemma h3d_ref_near_zero {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3d_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h3d_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h3d_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h3d_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3d_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h3d_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hAt1 : IsHoloAtlas 5 U1 O1 phi1)
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt} (hp : AtlasSame O1 phi1 p p')
    (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h3d_same_trans hAt1 (h3d_same_symm hAt1 hp) hpp0, hp0V, h3d_same_trans hAt2 hfp0q hq⟩

private lemma h3d_sky_surj_of_cover {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {Os : IndependentOperatorTuple ι} {Ot : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => Os) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Ot) (fun _ => h.base 0) rt}
    (hOs : IsIndependentOperatorObjectV2 Lam Os) (hOt : IsIndependentOperatorObjectV2 Lam Ot)
    (hSkyT : IsSkyChartCompatible Ot.OY Ot.phiY (Ot.Q (h.base 0)))
    (cover : Finset (H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct))
    (hCov : ∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
      P1P1Same a b z (Ot.modPatch R.P.j).1 (Ot.modPatch R.P.j).2 w ∧
      (![w.1, w.2] : H3ModQ) ∈ R.window) :
    ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo Os.OY Os.phiY Ot.OY Ot.phiY h.Vsrc h.f
        (Os.Q 0 a1 b1 z1) (Ot.Q (h.base 0) ab1 ab2 z) := by
  have hAtS := h3d_at hOs; have hAtT := h3d_at hOt; have hModS := h3d_mod0 hOs
  intro a b w
  rcases hCov a b w with ⟨R, _, w1, hSw, hw1⟩
  have hA := R.P.spec.2.2.2.2.2.2.2.1 ![w1.1, w1.2] (R.in_parent hw1)
  have hSrc : ((R.P.angle ![w1.1, w1.2] 0, R.P.angle ![w1.1, w1.2] 1), (1 : ℂ)) ∈
      h4ModSrcAtV1 Os Ot h 0 R.P.i R.P.j :=
    R.P.spec.2.2.2.1 ⟨by rw [h3d_fin2_eta]; exact hA.1, one_ne_zero⟩
  have hInS := ((hModS.2.1 R.P.i _ 1).mp hSrc.1.1).2
  exact ⟨(Os.modPatch R.P.i).1, (Os.modPatch R.P.i).2,
    (R.P.angle ![w1.1, w1.2] 0, R.P.angle ![w1.1, w1.2] 1),
    h3d_mapsTo_congr hAtS hAtT (h3d_same_refl hAtS (h3d_in_mem hAtS hInS).1)
      (h3d_same_symm hAtT (hSkyT a b w _ _ w1 hSw)) hA.2.2⟩

private lemma h3d_cone_iso_comp
    {g1 g2 g3 : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {f1 f2 : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (h1 : f1IsConeLocalSystemIso g2 g1 f1)
    (h2 : f1IsConeLocalSystemIso g3 g2 f2) :
    f1IsConeLocalSystemIso g3 g1 (fun I z => f2 I z * f1 I z) :=
  ⟨fun I z hz =>
    let ⟨r1, hr1, h1'⟩ := h1.1 I z hz
    let ⟨r2, hr2, h2'⟩ := h2.1 I z hz
    ⟨min r1 r2, lt_min hr1 hr2, fun w hw hd => by
      dsimp only
      rw [h2' w hw (lt_of_lt_of_le hd (min_le_right _ _)),
        h1' w hw (lt_of_lt_of_le hd (min_le_left _ _))]⟩,
   fun I z hz => mul_ne_zero (h2.2.1 I z hz) (h1.2.1 I z hz),
   fun I J z hz => by
     dsimp only
     rw [mul_assoc, h1.2.2 I J z hz, ← mul_assoc, h2.2.2 I J z hz, mul_assoc]⟩

private lemma h3d_refine_root_at {Lam : ℂ} {ι κ α : Type} [Fintype κ] [Fintype α]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    {x0 : MPt} {r : MPt → ι → H3ModQ → Prop}
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) r)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsIndependentOperatorObjectV2 Lam R)
    (hRef : IsOpFiniteRefinementV2 O R ref) (hNear : h4IsOpRefinementNear O R ref x0)
    (hModO : OpIsLocallyStandardModuleAtV2 O x0) (hModR : OpIsLocallyStandardModuleAtV2 R x0)
    (hr : ∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x0 i → r x0 i q) :
    ∃ (γ : Type) (fγ : Fintype γ),
      letI := fγ
      ∃ (C' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => x0)
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom x0 a))
        (old : γ → α),
        (∀ a, C.index (old a) = ref (C'.index a)) ∧
        (∀ a, x0 ∈ C.X (old a) ∧ C'.V a ⊆ C.V (old a)) ∧
        (∀ a, C'.X a = Set.univ) ∧
        (∀ a s, C'.standard a s = C.standard (old a) x0) ∧
        (∀ s, C'.flat s = C.flat x0) ∧
        (∀ a s q, (C'.line a).frame.line (s, q) = (C.line (old a)).frame.line (x0, q)) ∧
        (∀ a s q, (C'.line a).frame.relativeSquare (s, q) =
          (C.line (old a)).frame.relativeSquare (x0, q)) ∧
        (∀ a s, (C'.line a).frame.baseFrame s = (C.line (old a)).frame.baseFrame x0) ∧
        ∀ a s (hs : s ∈ C'.X a) p (hp : p ∈ h1SymbolCone (C'.V a)),
          ∃ (hs₀ : x0 ∈ C.X (old a)) (hp₀ : p ∈ h1SymbolCone (C.V (old a)))
            (e : H1RootGermV1 R x0 (C'.index a) p ≃ H1RootGermV1 O x0 (C.index (old a)) p),
            (∀ v, h1GermAngularReadV1 (C'.line a) s hs p hp v =
              h1GermAngularReadV1 (C.line (old a)) x0 hs₀ p hp₀ (e v)) ∧
            (∀ v : H1RootGermRepV1 R x0 (C'.index a) p,
              ∃ L : OpModDomLiftsInto O x0 (C.index (old a)) v.U v.W,
                e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
            ∀ v : H1RootGermRepV1 O x0 (C.index (old a)) p,
              let U := v.U ∩ R.UOp (C'.index a)
              let W := v.W ∩ R.modDom x0 (C'.index a)
              ∃ (L : OpModDomLiftsInto R x0 (C'.index a) U W) (hW : p ∈ W)
                (hv : opModIsAnalytic 0 W v.rep.val),
                e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩ := by
  rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => x0) C x0 R ref
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom x0 a)
      (h3d_at hO) hRef hNear hModO hModR (fun a => hR.1.1 a)
      (fun a q hq => ⟨hq, hr (ref a) q (hNear.self_of_nhds.2.2.1 a hq)⟩) with
    ⟨γ, fγ, C', old, hi, hx, hV, hX, hStd, hFl, hLn, hSq, hBf, _, _, hGerm⟩
  exact ⟨γ, fγ, C', old, hi, fun a => ⟨hx a, by rw [hV a]; exact Set.inter_subset_left⟩,
    hX, hStd, hFl, hLn, hSq, hBf,
    fun a s hs p hp => ⟨hx a, ⟨(hV a ▸ hp.1).1, hp.2⟩, hGerm a s hs p hp⟩⟩

/-- Proof of S2 Helper H3d (`T_h_4c2c_moving_comp_clause_2a_v1`). -/
theorem S_h_4c2c_moving_comp_clause_2a_v1_v1
    (hH3c : T_h_4c2c_moving_comp_two_part_refinement_v1)
    (hH2 : T_h_4c2c_moving_comp_mod_slit_helper_v1)
    (hH1a1 : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hH1a2 : T_h_4c2c_moving_recenter_gluing_and_unit_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1) :
    T_h_4c2c_moving_comp_clause_2a_v1 := by
  dsimp only [T_h_4c2c_moving_comp_clause_2a_v1]
  intro Lam ι₂ ι₃ α₂₀ α₃₀ _ _ _ _ O2 O3 g2 g3 hN2 hN3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
    c2 r2₀ r3₀ C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLocY3 hClockY3 hc2
  rcases hH1a1.2 C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLocY3 hClockY3 hc2 with
    ⟨δ₁, hδ1pos, hδ1le, hH1spec⟩
  rcases hc2.2.2.2.2.2.2.2.2.2.1 with ⟨hF2, hF2ev⟩
  rcases mem_nhds_iff.mp hF2ev with ⟨W_hF2, hWhF2sub, hWhF2o, h0WhF2⟩
  rcases hH3c.1 hO3 hLocY3 (fun k => (hc2.1.2.2.2.2.2.1.1 k).1)
      (fun a b z k hk => (hc2.2.2.2.1 a b z k hk).1) with ⟨W_sat, hWsatN, hWsatSpec⟩
  have hS2n : W_hF2 ∩ c2.affHom.base ⁻¹' W_sat ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem (hWhF2o.mem_nhds h0WhF2) (hc2.1.1.continuousAt.preimage_mem_nhds hWsatN)
  have hPhi2C : ContinuousAt phi2 (0 : Point) := hAdm2.1.2.2.1.continuousAt
  have hPhi20 : phi2 (0 : Point) = (0 : MPt) := hAdm2.1.2.2.2.1
  rcases Metric.mem_nhds_iff.mp
      (hPhi2C.preimage_mem_nhds (by rw [hPhi20]; exact hS2n)) with ⟨δ₂, hδ2pos, hδ2sub⟩
  refine ⟨min δ₁ δ₂, lt_min hδ1pos hδ2pos, le_trans (min_le_left _ _) hδ1le, ?_⟩
  intro ι₁ α₁ α₂ α₃ _ _ _ _ O1 c1 r1 r2x r3x C1 C2_x2 C3_x3
    hO1 hPsi2 hStd1 hStd2 hStd3 hr1 hr2x hr3x hFl1 hFl2 hFl3 hc1
  let x2 : MPt := c1.affHom.base 0
  let x3 : MPt := c2.affHom.base x2
  let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
  let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
    { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
  have hPsi2_1 : psi2 x2 ∈ Metric.ball (0 : Point) δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hPsi2
  have hPsi2_2 : psi2 x2 ∈ Metric.ball (0 : Point) δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hPsi2
  have hx2InS2 : x2 ∈ W_hF2 ∩ c2.affHom.base ⁻¹' W_sat := by
    have h := hδ2sub hPsi2_2; rwa [Set.mem_preimage, hc1.1.2.2.1] at h
  have hH1 := hH1spec C1 C2_x2 hO1 hPsi2_1 hc1
  have hO2_pb := hH1.1
  have hLoc2pb := hH1.2.2.1
  have hLoc3 := hH1.2.2.2.1
  have hClock3 := hH1.2.2.2.2.1
  have h2SrcCov := hH1.2.2.2.2.2.1
  have h2TgtCov := hH1.2.2.2.2.2.2.1
  have hAffSky2 := hH1.2.2.2.2.2.2.2.1
  rcases hH1.2.2.2.2.2.2.2.2.2 with ⟨c_end, K_AB, hSpin⟩
  have hArrComp := hSpin.2.1
  have hcEndEq := hSpin.2.2.1
  have hg2Arr := hSpin.2.2.2.2.2
  have hH12 := hH1a2 C1 C2_0 C3_y3 C2_x2 C3_x3 hO1 hO2 hO2_pb hO3 hc1 hc2 hg2Arr hLoc2pb hLoc3
    h2SrcCov h2TgtCov hAffSky2 hStd2 hStd3 hr2x hr3x hFl2 hFl3
  have hCompArr := hH12.1
  rcases hH12.2 with ⟨C2_pb, hC2pb⟩
  have hTransp := hC2pb.1
  have hStd2pb := hC2pb.2.1
  have hFl2pb := hC2pb.2.2.1
  rcases hC2pb.2.2.2 with ⟨M2, _⟩
  have h1SkySurj : ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo O1.OY O1.phiY O2_pb.OY O2_pb.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 a1 b1 z1) (O2_pb.Q 0 ab1 ab2 z) := by
    rcases hc1.2.2.2.2.2.2.2.2.2.2 with ⟨cov1, hCov1, _⟩
    exact h3d_sky_surj_of_cover hO1 hO2 (h3d_cal hO2_pb).1.2.2.2.self_of_nhds.1 cov1 hCov1
  have h2SkySurj : ∀ ab1 ab2 z, ∃ a2 b2 z2,
      AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY g2_pb.Vsrc g2_pb.f
        (O2_pb.Q 0 a2 b2 z2) (O3.Q x3 ab1 ab2 z) := by
    rcases M2 with ⟨cov2, _, _, hCov2, _⟩
    exact h3d_sky_surj_of_cover hO2_pb hO3 (h3d_loc_sky hLoc3).1 cov2 hCov2
  have h0Sat : ∀ (s t : Bool) (z : ℂ × ℂ), ∃ k : ι₃,
      let τ := O3.modPatch k
      let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
      (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧ AtlasInChart O3.OY p k ∧
      ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
        atlasCoord O3.phiY p k ∈ g2_pb.Vtgt k) :=
    hWsatSpec x3 hx2InS2.2
  rcases hH3c.2 hO1 hO2 hO2_pb hO3 hLoc3 hClock3 hc1.1 hc1.2.2.1
      (fun a b z j hj => (hc1.2.2.2.1 a b z j hj).1) h1SkySurj hg2Arr h2SrcCov h2TgtCov
      h2SkySurj h0Sat hCompArr with
    ⟨m, n, O1', O3', p1, p3, mid, h_from1, h_to1, h_to3, h_from3, g, hG⟩
  have hO1' := hG.1
  have hO3' := hG.2.1
  have hRef1 := hG.2.2.1
  have hRef3 := hG.2.2.2.1
  have hLoc3' := hG.2.2.2.2.1
  have hRef3Near := hG.2.2.2.2.2.1
  have hF1 := hG.2.2.2.2.2.2
  have hT3 := hF1.2.2.2.2.2.2.2
  have hGg := hT3.2.2.2.2.2.2.2.2
  have hFac := hGg.2.2.2.2.2.2
  have hgB := hGg.1
  have hgArr := hGg.2.1
  have hgGerm := hGg.2.2.1
  have hgSrc0 := hGg.2.2.2.1
  have hgTgt0 := hGg.2.2.2.2.1
  have hgInvV := hGg.2.2.2.2.2.1
  have hDtgt := hFac.1
  have hg0 : g.base 0 = x3 := congrArg (fun f => f 0) hgB
  rcases h3d_refine_root_at hRefSlice C1 hO1 hO1' hRef1 (h3d_ref_near_zero hRef1)
      (h3d_mod0 hO1) (h3d_mod0 hO1') hr1 with ⟨γ₁, fγ₁, C1', old1, hSame1⟩
  rcases h3d_refine_root_at hRefSlice C3_x3 hO3 hO3' hRef3 hRef3Near
      (h3d_loc_mod hLoc3) (h3d_loc_mod hLoc3') hr3x with ⟨γ₃, fγ₃, C3'_raw, old3, hSame3⟩
  let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom x3 b
  let C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O3') (fun _ => x3) keep3 :=
    C3'_raw
  have hSame1Old : h4SameOriginalRootSliceV1 C1 C1' old1 :=
    ⟨hSame1.2.1, hSame1.2.2.2.1, hSame1.2.2.2.2.2.2.1, hSame1.2.2.2.2.2.2.2.1,
     hSame1.2.2.2.2.2.2.2.2⟩
  let FMod2_x2 := Classical.choose (Classical.choose_spec M2)
  let k3 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b => c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)
  let T3 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
    f1ZProd 0 0
      (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
      (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))
  let F3 : Fin m → Fin n → OpModSec → OpModSec :=
    fun a b => FMod2_x2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)
  let c3 : OpPhysicalComparison (Fin m) (Fin n) := ⟨g, K_AB, k3, T3, F3⟩
  have hM := hH2 C1 C2_x2 C2_pb C3_x3 C1' C3' old1 old3 hg0
      hO1 hO2 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near
      hStd1 hStd2pb hStd3 hr1 hr2x hr3x (fun _ _ h => h) (fun _ _ h => h)
      hFl1 hFl2pb hFl3 hTransp hSame1 hSame3 hc1 hg2Arr
      hc2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc2.2.2.2.2.2.2.1 (Or.inl ⟨M2, rfl⟩)
      hgArr hgSrc0 hgTgt0 hgInvV hDtgt hFac.2.1 hFac.2.2.1 hFac.2.2.2.1 hFac.2.2.2.2
  rcases hM.2.2.2.2.2 with ⟨cov3, hCov3, hSlit3⟩
  rcases hc1.2.2.2.2.2.2.2.2.2.1 with ⟨hF1iso, hF1ev⟩
  have hF3 : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), O1'.coneFrame x ≠ 0 ∧ O3'.coneFrame (c3.affHom.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O3'.coneLocSys (c3.affHom.base x)) (O1'.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1'.coneFrame x =
          O3'.coneFrame (c3.affHom.base x) := by
    refine ⟨fun x I z => hF2 (c1.affHom.base x) I z * hF1iso x I z, ?_⟩
    filter_upwards [hF1ev, hc1.1.1.continuousAt.preimage_mem_nhds (hWhF2o.mem_nhds hx2InS2.1)]
      with x hx1 hx2in
    have hx2 := hWhF2sub hx2in
    change O1'.coneFrame x ≠ 0 ∧ O3'.coneFrame (g.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O3'.coneLocSys (g.base x)) (O1'.coneLocSys x)
        (fun I z => hF2 (c1.affHom.base x) I z * hF1iso x I z) ∧
      hF2 (c1.affHom.base x) ((false, false), false) f1CalibratedConePt *
        hF1iso x ((false, false), false) f1CalibratedConePt * O1'.coneFrame x =
        O3'.coneFrame (g.base x)
    rw [hgB, hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hRef3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact ⟨hx1.1, hx2.2.1, h3d_cone_iso_comp hx1.2.2.1 hx2.2.2.1,
      by rw [mul_assoc, hx1.2.2.2, hx2.2.2.2]⟩
  have hFl1C : C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 := by
    rw [hSame1.2.2.2.2.1 0, hRef1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hFl1
  have hFl3C : C3'.flat x3 ((false, false), false) f1CalibratedConePt = O3'.coneFrame x3 := by
    rw [hSame3.2.2.2.2.1 x3, hRef3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hFl3
  have hgGerm' : CalibratedAffineComparisonGermEq
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') c3.affHom
      (h4CompAffHom (opToCalibratedAffine O3)
        (h4CompAffHom (opToCalibratedAffine O1) h_from1
          (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
        h_to3) := by
    have hEq : h4CompAffHom (opToCalibratedAffine O2_pb) { c1.affHom with base := id } g2_pb =
        h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom := rfl
    rwa [hEq] at hgGerm
  have hc3Rooted : IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (hg0.symm ▸ C3') :=
    ⟨hgArr, by change OpIsLocallyStandardModuleAtV2 O3' (g.base 0); rw [hg0]; exact h3d_loc_mod hLoc3',
     hgSrc0,
     fun ab1 ab2 z b hb =>
       ⟨by change atlasCoord O3'.phiY (O3'.Q (g.base 0) ab1 ab2 z) b ∈ g.Vtgt b
           rw [hg0] at hb ⊢; exact hgTgt0 ab1 ab2 z b hb,
        fun t ht => by
          change f1ContactToPhase (atlasCoord O3'.phiY (O3'.Q (g.base 0) ab1 ab2 z) b) t ∈ O3'.UOp b
          rw [hg0] at hb ⊢; exact h3d_loc_ph hLoc3' ab1 ab2 z t ht b hb⟩,
     hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hF3, ⟨cov3, hCov3, fun R _ => hSlit3 R⟩⟩
  exact ⟨K_AB, C2_pb, M2, m, n, O1', O3', p1, p3, mid, h_from1, h_to3, c3,
    γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1, old3, hg0,
    hTransp, hcEndEq ▸ hArrComp, hCompArr,
    hO1', hO3', hRef1, hRef3, hLoc3', hRef3Near,
    hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1,
    ⟨h_to1, hF1.2.2.2.2.1, hF1.2.2.2.2.2.1, hF1.2.2.2.2.2.2.1⟩,
    hT3.1, hT3.2.1, hT3.2.2.1, hT3.2.2.2.1, hT3.2.2.2.2.1,
    ⟨h_from3, hT3.2.2.2.2.2.1, hT3.2.2.2.2.2.2.1, hT3.2.2.2.2.2.2.2.1⟩,
    hSame1Old, hSame1, hSame3, hFl1C, hFl3C,
    hgB, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
    ⟨hgGerm', rfl⟩, hc3Rooted, hSlit3,
    fun a b => ⟨(hDtgt a b).1, (hDtgt a b).2.1⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
