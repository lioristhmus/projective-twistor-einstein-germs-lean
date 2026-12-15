module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1b2_restricted_leg_op_data_v1

/-!
# Solution of `T_j_6e_h3c1b2_restricted_leg_op_data_v1`

Pull the leg's operator data back along the finite refinement chart by chart: the pullback
phase map agrees with the leg's phase map on the restricted target domain, so sheaf-locality,
the transition identities and the cocycle are inherited from the leg.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical


private lemma h3c1b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h3c1b_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3c1b_cal hO).1.1
private lemma h3c1b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h3c1b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h3c1b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h3c1b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h3c1b_cY_ne_zero {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3c1b_cal hO).1.2.1.1.2.2 i j i y hy ((h3c1b_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3c1b_cal hO).1.2.1.1.2.1 i y (((h3c1b_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h3c1b_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h3c1b_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
private lemma h3c1b_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
private lemma h3c1b_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) :
    ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h3c1b_symp_contOn {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h3c1b_contOn_p2c (fun q (hq : q ∈ O.OOp i j) => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq))
  have hMaps := (hO.2.2.2.2.2.1 i j).1
  exact h3c1b_cont_c2p.comp_continuousOn (((h3c1b_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps |>.prodMk
    (((((h3c1b_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps).inv₀
      (fun q hq => h3c1b_cY_ne_zero hO i j _ (hMaps hq))).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn))
private lemma h3c1b_atlasMap_open_cont {ι κ : Type}
    {U2 : κ → Set P9Pt} {O1 : ι → ι → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {φ1 : ι → ι → P9Pt → P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V1 : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hV1 : ∀ i, IsOpen (V1 i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V1 f) (i : ι) (j : κ) :
    IsOpen {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord φ2 (f (i, y)) j)
      {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} := by
  have hLoc : ∀ y, y ∈ V1 i → AtlasInChart O2 (f (i, y)) j →
      (∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j) ∧
      ContinuousAt (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
    intro y hy hIn
    rcases hMap.2 (i, y) hy with ⟨j0, hIn0, hDiff⟩
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 j :=
      (h3c1b_same_trans hA2 (h3c1b_same_symm hA2 (h3c1b_in_coord hIn0.self_of_nhds)) (h3c1b_in_coord hIn)).1
    have hEv := Filter.Eventually.and ((hV1 i).mem_nhds hy)
      (hIn0.and (hDiff.continuousAt.preimage_mem_nhds ((hA2.2.1 j0 j).1.mem_nhds hInO)))
    refine ⟨hEv.mono fun y' ⟨hy', h0', hO'⟩ => ⟨hy', (h3c1b_same_trans hA2 (h3c1b_in_coord h0')
      (⟨hO', rfl⟩ : AtlasSame O2 φ2 (j0, atlasCoord φ2 (f (i, y')) j0) (j, φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)))).1⟩, ?_⟩
    have hComp : ContinuousAt (fun y' => φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 j) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA2.2.2.2.1 j0 j).continuousOn.continuousAt ((hA2.2.1 j0 j).1.mem_nhds hInO)) hDiff.continuousAt
    exact hComp.congr (hEv.mono fun y' ⟨_, h0', hO'⟩ => (hA2.2.2.2.2.2.2.1 (f (i, y')).1 j0 j (f (i, y')).2 h0' hO').2)
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (hLoc y hy.1 hy.2).1, fun y hy => (hLoc y hy.1 hy.2).2.continuousWithinAt⟩
private lemma h3c1b_k2_T2_restr {Λ : ℂ} {m n k : ℕ}
    {O_s : IndependentOperatorTuple (Fin m)} {O_t : IndependentOperatorTuple (Fin n)}
    {Q' : IndependentOperatorTuple (Fin k)} {r2 : Fin k → Fin m}
    {h_leg : CalibratedAffineHom (Fin m) (Fin n)} {h2_pb : CalibratedAffineHom (Fin k) (Fin n)}
    {F : MPt → MPt} {kOp : Fin m → Fin n → F1ZSym → F1ZSym} {TOp : Fin m → Fin m → Fin n → Fin n → F1ZSym}
    (hOs : IsIndependentOperatorObjectV2 Λ O_s) (hOt : IsIndependentOperatorObjectV2 Λ O_t)
    (hQ' : IsIndependentOperatorObjectV2 Λ Q')
    (hR2 : IsOpFiniteRefinementV2 O_s Q' r2)
    (hLeg : IsCalibratedAffineComparison (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg)
    (hH2Vto : ∀ b, IsOpen (h2_pb.Vtgt b))
    (hH2Inv : IsAtlasMapOn O_t.OY O_t.phiY Q'.OY Q'.phiY h2_pb.Vtgt h2_pb.fInv)
    (hH2FInvF : ∀ p q, AtlasMapsTo O_t.OY O_t.phiY Q'.OY Q'.phiY h2_pb.Vtgt h2_pb.fInv p q →
      AtlasMapsTo Q'.OY Q'.phiY O_t.OY O_t.phiY h2_pb.Vsrc h2_pb.f q p)
    (hH2VsEq : h2_pb.Vsrc = Q'.UY)
    (hH2FEq : ∀ u y, h2_pb.f (u, y) = h_leg.f (r2 u, y))
    (hUySub : ∀ u, Q'.UY u ⊆ h_leg.Vsrc (r2 u))
    (hVtSub : ∀ b, h2_pb.Vtgt b ⊆ h_leg.Vtgt b)
    (hUeq : ∀ u b, h2_pb.unit u b = h_leg.unit (r2 u) b)
    (hFInv : ∀ b w, w ∈ h2_pb.Vtgt b →
      AtlasSame O_s.OY O_s.phiY (h_leg.fInv (b, w)) (r2 (h2_pb.fInv (b, w)).1, (h2_pb.fInv (b, w)).2))
    (hkLeg : ∀ i j, f1IsSheafLocalOpMap (O_s.UOp i) (opCompDtgt O_s O_t h_leg i j) (kOp i j) (opCompPhaseMap O_s h_leg i j))
    (hTLeg : ∀ i1 i2 j1 j2,
      let Dov := opCompDov O_s O_t h_leg i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ O_s.UOp i2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O_s h_leg i2 j2 (f1ContactSymplect (O_t.phiY j1 j2) (O_t.cY j1 j2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P →
          f1ZEqOn Vt (kOp i1 j1 (O_s.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O_t.phiOp j1 j2 (kOp i2 j2 P))) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    (hCLeg : ∀ i1 i2 i3 j1 j2 j3,
      f1ZEqOn (opCompD3 O_s O_t h_leg i1 i2 i3 j1 j2 j3)
        (f1ZProd 0 0 (f1ZProd 0 0 (TOp i1 i2 j1 j2) (O_t.phiOp j1 j2 (TOp i2 i3 j2 j3))) (O_t.COp j1 j2 j3))
        (f1ZProd 0 0 (kOp i1 j1 (O_s.COp i1 i2 i3)) (TOp i1 i3 j1 j3))) :
    let Q_pb := h4ReindexPointV1 Q' F
    let k2 : Fin k → Fin n → F1ZSym → F1ZSym := fun u b => kOp (r2 u) b
    let T2 : Fin k → Fin k → Fin n → Fin n → F1ZSym := fun u1 u2 b1 b2 => TOp (r2 u1) (r2 u2) b1 b2
    (∀ u b q, q ∈ opCompDtgt Q_pb O_t h2_pb u b →
      q ∈ opCompDtgt O_s O_t h_leg (r2 u) b ∧ opCompPhaseMap Q_pb h2_pb u b q = opCompPhaseMap O_s h_leg (r2 u) b q) ∧
    (∀ u b, f1IsSheafLocalOpMap (Q_pb.UOp u) (opCompDtgt Q_pb O_t h2_pb u b) (k2 u b) (opCompPhaseMap Q_pb h2_pb u b)) ∧
    (∀ u1 u2 b1 b2,
      let Dov := opCompDov Q_pb O_t h2_pb u1 u2 b1 b2
      f1ZIsAnalytic 0 Dov (T2 u1 u2 b1 b2) ∧ f1FirstUnitClass Dov (T2 u1 u2 b1 b2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (T2 u1 u2 b1 b2)) (T2 u1 u2 b1 b2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (T2 u1 u2 b1 b2) (f1ZAdjoint 0 (T2 u1 u2 b1 b2))) f1ZOne ∧
      ∀ Vs Vt, IsOpen Vs → f1IsConic Vs → Vs ⊆ Q_pb.UOp u2 → IsOpen Vt → f1IsConic Vt → Vt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap Q_pb h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P →
          f1ZEqOn Vt (k2 u1 b1 (Q_pb.phiOp u1 u2 P))
            (f1ZProd m 0 (f1ZProd 0 m (T2 u1 u2 b1 b2) (O_t.phiOp b1 b2 (k2 u2 b2 P))) (f1ZAdjoint 0 (T2 u1 u2 b1 b2)))) ∧
    (∀ u1 u2 u3 b1 b2 b3,
      f1ZEqOn (opCompD3 Q_pb O_t h2_pb u1 u2 u3 b1 b2 b3)
        (f1ZProd 0 0 (f1ZProd 0 0 (T2 u1 u2 b1 b2) (O_t.phiOp b1 b2 (T2 u2 u3 b2 b3))) (O_t.COp b1 b2 b3))
        (f1ZProd 0 0 (k2 u1 b1 (Q_pb.COp u1 u2 u3)) (T2 u1 u3 b1 b3))) := by
  have hAs := h3c1b_at hOs; have hAt := h3c1b_at hOt; have hAq := h3c1b_at hQ'
  have hPushIn : ∀ b w u, w ∈ h2_pb.Vtgt b → AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u →
      AtlasInChart O_s.OY (h_leg.fInv (b, w)) (r2 u) ∧
      atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u = atlasCoord O_s.phiY (h_leg.fInv (b, w)) (r2 u) := by
    intro b w u hw hInQ
    have hS := hFInv b w hw
    have hPush : AtlasSame O_s.OY O_s.phiY (r2 (h2_pb.fInv (b, w)).1, (h2_pb.fInv (b, w)).2)
        (r2 u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u) :=
      ⟨(hR2.2.1 _ u).1 hInQ, (hR2.2.2.2.2.2.2.1 _ u _ hInQ).1.symm⟩
    have hT := h3c1b_same_trans hAs hS hPush
    exact ⟨hT.1, hT.2.symm⟩
  have hMapsU : ∀ (u : Fin k) (b : Fin n) (w : P9Pt), w ∈ h2_pb.Vtgt b → AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u →
      atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u ∈ h_leg.Vsrc (r2 u) ∧
      AtlasInChart O_t.OY (h_leg.f (r2 u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u)) b ∧
      atlasCoord O_t.phiY (h_leg.f (r2 u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u)) b = w := by
    intro u b w hw hInQ
    have hInU : atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u ∈ Q'.UY u := (hAq.2.1 u _).2 (hAq.2.2.2.2.1 _ u hInQ)
    have hMp : AtlasMapsTo O_t.OY O_t.phiY Q'.OY Q'.phiY h2_pb.Vtgt h2_pb.fInv (b, w) (u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u) :=
      ⟨(b, w), h3c1b_same_refl hAt ((hLeg.2.2.2.2.1.1 b).2 (hVtSub b hw)), hw, ⟨hInQ, rfl⟩⟩
    rcases hH2FInvF _ _ hMp with ⟨p0, hp0S, hp0V, hp0F⟩
    have hF1 : AtlasSame O_t.OY O_t.phiY (h_leg.f (r2 u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u)) (b, w) := by
      have hPush : AtlasSame O_s.OY O_s.phiY (r2 u, atlasCoord Q'.phiY (h2_pb.fInv (b, w)) u) (r2 p0.1, p0.2) :=
        ⟨(hR2.2.1 u p0.1).1 hp0S.1, (hR2.2.2.2.2.2.2.1 u p0.1 _ hp0S.1).1.symm.trans hp0S.2⟩
      have hp0U : p0.2 ∈ Q'.UY p0.1 := hH2VsEq ▸ hp0V
      have hFl := hLeg.2.2.2.2.2.1.1 (r2 u, _) (r2 p0.1, p0.2) (hUySub u hInU) (hUySub p0.1 hp0U) hPush
      rw [← hH2FEq p0.1 p0.2] at hFl
      exact h3c1b_same_trans hAt hFl hp0F
    exact ⟨hUySub u hInU, hF1.1, hF1.2⟩
  have hDt : ∀ u b q, q ∈ opCompDtgt (h4ReindexPointV1 Q' F) O_t h2_pb u b →
      q ∈ opCompDtgt O_s O_t h_leg (r2 u) b ∧
      opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u b q = opCompPhaseMap O_s h_leg (r2 u) b q := by
    intro u b q ⟨hqU, hqVt, hInQ, hPh⟩
    have hP := hPushIn b (f1PhaseToContact q) u hqVt hInQ
    have hEqP : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u b q = opCompPhaseMap O_s h_leg (r2 u) b q := by
      unfold opCompPhaseMap; dsimp only [h4ReindexPointV1]; rw [hP.2, hUeq]
    exact ⟨⟨hqU, hVtSub b hqVt, hP.1, hEqP ▸ (hR2.1 u).2.2 hPh⟩, hEqP⟩
  have hDov : ∀ u1 u2 b1 b2, opCompDov (h4ReindexPointV1 Q' F) O_t h2_pb u1 u2 b1 b2 ⊆
      opCompDov O_s O_t h_leg (r2 u1) (r2 u2) b1 b2 := fun u1 u2 b1 b2 q hq => by
    have hP1 := hPushIn b1 (f1PhaseToContact q) u1 hq.2.1 hq.2.2.2.1
    have hP2 := hPushIn b2 (O_t.phiY b1 b2 (f1PhaseToContact q)) u2 hq.2.2.1 hq.2.2.2.2.1
    have hEq1 : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q = opCompPhaseMap O_s h_leg (r2 u1) b1 q := by
      unfold opCompPhaseMap; dsimp only [h4ReindexPointV1]; rw [hP1.2, hUeq]
    have hY := (hOt.2.2.2.2.2.1 b1 b2).1 hq.1
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) = O_t.phiY b1 b2 (f1PhaseToContact q) :=
      h3c1b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3c1b_cY_ne_zero hOt b1 b2 _ hY)) ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hq.1)))
    have hEq2 : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) =
        opCompPhaseMap O_s h_leg (r2 u2) b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) := by
      unfold opCompPhaseMap; dsimp only [h4ReindexPointV1]; rw [hP2cS, hP2.2, hUeq]
    exact ⟨hq.1, hVtSub b1 hq.2.1, hVtSub b2 hq.2.2.1, hP1.1, hP2.1,
      hEq1 ▸ (hR2.2.1 u1 u2).2 hq.2.2.2.2.2.1, hEq2 ▸ (hR2.1 u2).2.2 hq.2.2.2.2.2.2⟩
  have hD3 : ∀ u1 u2 u3 b1 b2 b3, opCompD3 (h4ReindexPointV1 Q' F) O_t h2_pb u1 u2 u3 b1 b2 b3 ⊆
      opCompD3 O_s O_t h_leg (r2 u1) (r2 u2) (r2 u3) b1 b2 b3 := fun u1 u2 u3 b1 b2 b3 q hq => by
    have hP1 := hPushIn b1 (f1PhaseToContact q) u1 hq.2.1 hq.2.2.2.2.1
    have hP2 := hPushIn b2 (O_t.phiY b1 b2 (f1PhaseToContact q)) u2 hq.2.2.1 hq.2.2.2.2.2.1
    have hP3 := hPushIn b3 (O_t.phiY b1 b3 (f1PhaseToContact q)) u3 hq.2.2.2.1 hq.2.2.2.2.2.2.1
    have hEq1 : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q = opCompPhaseMap O_s h_leg (r2 u1) b1 q := by
      unfold opCompPhaseMap; dsimp only [h4ReindexPointV1]; rw [hP1.2, hUeq]
    exact ⟨hq.1, hVtSub b1 hq.2.1, hVtSub b2 hq.2.2.1, hVtSub b3 hq.2.2.2.1,
      hP1.1, hP2.1, hP3.1, hEq1 ▸ hR2.2.2.1 u1 u2 u3 hq.2.2.2.2.2.2.2⟩
  have hPhCont : ∀ (u : Fin k) (b : Fin n),
      let D := O_t.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b ∧ AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u}
      IsOpen D ∧ ContinuousOn (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u b) D := by
    intro u b
    have hOC := h3c1b_atlasMap_open_cont hAq hH2Vto hH2Inv b u
    have hP2c := h3c1b_contOn_p2c (fun q (hq : q ∈ O_t.UOp b) => (hOt.2.2.2.2.1 b).1 hq)
    have hDo : IsOpen (O_t.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b ∧ AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u}) :=
      hP2c.isOpen_inter_preimage (hOt.1.1 b).1 hOC.1
    have hCoordC : ContinuousOn (fun q => atlasCoord Q'.phiY (h2_pb.fInv (b, f1PhaseToContact q)) u)
        (O_t.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b ∧ AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u}) :=
      hOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ h => h.2)
    have hUnitC : ContinuousOn (fun q => h2_pb.unit u b (atlasCoord Q'.phiY (h2_pb.fInv (b, f1PhaseToContact q)) u))
        (O_t.UOp b ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b ∧ AtlasInChart Q'.OY (h2_pb.fInv (b, w)) u}) := by
      have hU := (hLeg.2.2.2.2.2.2.2.2.2.1 (r2 u) b).1.continuousOn
      have hUeq' : (fun q => h2_pb.unit u b (atlasCoord Q'.phiY (h2_pb.fInv (b, f1PhaseToContact q)) u)) =
          (h_leg.unit (r2 u) b ∘ fun q => atlasCoord Q'.phiY (h2_pb.fInv (b, f1PhaseToContact q)) u) := by
        funext q; simp only [Function.comp_apply, hUeq]
      rw [hUeq']
      exact hU.comp hCoordC (fun q hq => by
        have hM := hMapsU u b (f1PhaseToContact q) hq.2.1 hq.2.2
        exact ⟨hM.1, hM.2.1⟩)
    exact ⟨hDo, h3c1b_cont_c2p.comp_continuousOn (hCoordC.prodMk (hUnitC.mul ((continuous_apply 0).comp continuous_snd).continuousOn))⟩
  have hk2 : ∀ u b, f1IsSheafLocalOpMap ((h4ReindexPointV1 Q' F).UOp u)
      (opCompDtgt (h4ReindexPointV1 Q' F) O_t h2_pb u b) (fun P => kOp (r2 u) b P)
      (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u b) := by
    intro u b Vs Vt h1 h2 h3 h4 h5 h6 h7
    have hL := hkLeg (r2 u) b Vs Vt h1 h2 (h3.trans (hR2.1 u).2.2) h4 h5
      (fun q hq => (hDt u b q (h6 hq)).1) (fun q hq => by rw [← (hDt u b q (h6 hq)).2]; exact h7 hq)
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by dsimp only; rw [(hDt u b q (h6 hq)).2]; exact (hL.2.2.2.2.1 m P hP).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hDovOC : ∀ u1 u2 b1 b2, IsOpen (opCompDov (h4ReindexPointV1 Q' F) O_t h2_pb u1 u2 b1 b2) ∧
      f1IsConic (opCompDov (h4ReindexPointV1 Q' F) O_t h2_pb u1 u2 b1 b2) := by
    intro u1 u2 b1 b2
    have hP1 := hPhCont u1 b1; have hP2 := hPhCont u2 b2
    have hSC := h3c1b_symp_contOn hOt b1 b2
    let S1 := O_t.OOp b1 b2 ∩ (O_t.UOp b1 ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b1 ∧ AtlasInChart Q'.OY (h2_pb.fInv (b1, w)) u1})
    have hS1o : IsOpen S1 := (hOt.1.2.1 b1 b2).1.inter hP1.1
    have hS2o : IsOpen (S1 ∩ f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) ⁻¹'
        (O_t.UOp b2 ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b2 ∧ AtlasInChart Q'.OY (h2_pb.fInv (b2, w)) u2})) :=
      (hSC.mono Set.inter_subset_left).isOpen_inter_preimage hS1o hP2.1
    have hS3o := (hP1.2.mono (Set.inter_subset_left.trans Set.inter_subset_right)).isOpen_inter_preimage hS2o (hQ'.1.2.1 u1 u2).1
    have hS4o := ((hP2.2.comp (hSC.mono (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      (fun _ h => h.1.2))).isOpen_inter_preimage hS3o (hQ'.1.1 u2).1
    have hEqDov : opCompDov (h4ReindexPointV1 Q' F) O_t h2_pb u1 u2 b1 b2 =
        ((S1 ∩ f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) ⁻¹'
          (O_t.UOp b2 ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b2 ∧ AtlasInChart Q'.OY (h2_pb.fInv (b2, w)) u2})) ∩
          opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 ⁻¹' Q'.OOp u1 u2) ∩
        (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 ∘ f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2)) ⁻¹' Q'.UOp u2 := by
      ext q; constructor
      · intro hq
        have hY := (hOt.2.2.2.2.2.1 b1 b2).1 hq.1
        have hP2cS : f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) = O_t.phiY b1 b2 (f1PhaseToContact q) :=
          h3c1b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3c1b_cY_ne_zero hOt b1 b2 _ hY)) ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hq.1)))
        exact ⟨⟨⟨⟨hq.1, (hOt.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1⟩,
          (hOt.1.2.1 b2 b1).2.2 ((hOt.2.2.2.2.2.1 b1 b2).2 hq.1),
          by rw [hP2cS]; exact hq.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1⟩, hq.2.2.2.2.2.1⟩, hq.2.2.2.2.2.2⟩
      · intro hq
        have hY := (hOt.2.2.2.2.2.1 b1 b2).1 hq.1.1.1.1
        have hP2cS : f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) = O_t.phiY b1 b2 (f1PhaseToContact q) :=
          h3c1b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3c1b_cY_ne_zero hOt b1 b2 _ hY)) ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hq.1.1.1.1)))
        exact ⟨hq.1.1.1.1, hq.1.1.1.2.2.1, by rw [← hP2cS]; exact hq.1.1.2.2.1,
          hq.1.1.1.2.2.2, by rw [← hP2cS]; exact hq.1.1.2.2.2, hq.1.2, hq.2⟩
    refine ⟨hEqDov.symm ▸ hS4o, fun q hq s0 hs0 => ?_⟩
    have hP2cS := h3c1b_p2c_scale q hs0
    have hSympS : f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) (q.1, s0 • q.2) =
        ((f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q).1, s0 • (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q).2) := by
      ext k' <;> (fin_cases k' <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
    have hPh1S : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 (q.1, s0 • q.2) =
        ((opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q).1, s0 • (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q).2) := by
      ext k' <;> (fin_cases k' <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
    have hPh2S : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) (q.1, s0 • q.2)) =
        ((opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q)).1,
          s0 • (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q)).2) := by
      rw [hSympS]
      have hP2cS2 := h3c1b_p2c_scale (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) hs0
      ext k' <;> (fin_cases k' <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS2] <;> ring)
    exact ⟨(hOt.1.2.1 b1 b2).2.1 q hq.1 s0 hs0, by rw [hP2cS]; exact hq.2.1, by rw [hP2cS]; exact hq.2.2.1,
      by rw [hP2cS]; exact hq.2.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1,
      by rw [hPh1S]; exact (hQ'.1.2.1 u1 u2).2.1 _ hq.2.2.2.2.2.1 s0 hs0,
      by rw [hPh2S]; exact (hQ'.1.1 u2).2 _ hq.2.2.2.2.2.2 s0 hs0⟩
  refine ⟨hDt, hk2, fun u1 u2 b1 b2 => ?_, fun u1 u2 u3 b1 b2 b3 => ?_⟩
  · have hT := hTLeg (r2 u1) (r2 u2) b1 b2
    have hSub := hDov u1 u2 b1 b2
    refine ⟨⟨fun d hd q hq => hT.1.1 d hd q (hSub hq), (hDovOC u1 u2 b1 b2).1, (hDovOC u1 u2 b1 b2).2,
        fun r => ⟨(hT.1.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hT.1.2.2.2.1 r).2 q (hSub hq) s hs⟩,
        fun K hK hKsub => hT.1.2.2.2.2 K hK (hKsub.trans hSub)⟩,
      ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩,
      fun d q hq => hT.2.2.1 d q (hSub hq), fun d q hq => hT.2.2.2.1 d q (hSub hq),
      fun Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP => ?_⟩
    have hSub1 : ∀ q ∈ Vt, opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) =
        opCompPhaseMap O_s h_leg (r2 u2) b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) := fun q hq => by
      have hD := h6 hq
      have hY := (hOt.2.2.2.2.2.1 b1 b2).1 hD.1
      have hP2cS : f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) = O_t.phiY b1 b2 (f1PhaseToContact q) :=
        h3c1b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3c1b_cY_ne_zero hOt b1 b2 _ hY)) ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hD.1)))
      exact (hDt u2 b2 _ ⟨(hOt.1.2.1 b2 b1).2.2 ((hOt.2.2.2.2.2.1 b1 b2).2 hD.1),
        by rw [hP2cS]; exact hD.2.2.1, by rw [hP2cS]; exact hD.2.2.2.2.1, hD.2.2.2.2.2.2⟩).2
    have hDesc := hT.2.2.2.2 Vs Vt h1 h2 (h3.trans (hR2.1 u2).2.2) h4 h5 (h6.trans hSub)
      (fun q hq => by dsimp only; rw [← hSub1 q hq]; exact h7 hq) m P hP
    let U12 := Q'.OOp u1 u2 ∩ f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) ⁻¹' Vs
    have hU12o : IsOpen U12 := (h3c1b_symp_contOn hQ' u1 u2).isOpen_inter_preimage (hQ'.1.2.1 u1 u2).1 h1
    have hU12c : f1IsConic U12 := fun q hq s0 hs0 => by
      have hP2cS := h3c1b_p2c_scale q hs0
      have hS : f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) (q.1, s0 • q.2) =
          ((f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) q).1, s0 • (f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) q).2) := by
        ext k' <;> (fin_cases k' <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
      exact ⟨(hQ'.1.2.1 u1 u2).2.1 q hq.1 s0 hs0, by show f1ContactSymplect _ _ _ ∈ Vs; rw [hS]; exact h2 _ hq.2 s0 hs0⟩
    have hPhiEq : f1ZEqOn U12 (Q'.phiOp u1 u2 P) (O_s.phiOp (r2 u1) (r2 u2) P) :=
      hR2.2.2.2.2.2.2.2.2.2.1 u1 u2 Vs U12 m P h1 h2 h3 hU12o hU12c Set.inter_subset_left (fun _ h => h.2) hP
    have hMaps1 : MapsTo (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1) Vt U12 := by
      intro q hq; have hD := h6 hq; refine ⟨hD.2.2.2.2.2.1, ?_⟩
      have hSympComm : f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q) =
          opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u2 b2 (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) := by
        have hY12 := (hOt.2.2.2.2.2.1 b1 b2).1 hD.1
        have hP2c2 : f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q) = O_t.phiY b1 b2 (f1PhaseToContact q) :=
          h3c1b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3c1b_cY_ne_zero hOt b1 b2 _ hY12)) ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hD.1)))
        have hM1 := hMapsU u1 b1 (f1PhaseToContact q) hD.2.1 hD.2.2.2.1
        have hM2 := hMapsU u2 b2 (O_t.phiY b1 b2 (f1PhaseToContact q)) hD.2.2.1 hD.2.2.2.2.1
        have hUnz1 : h2_pb.unit u1 b1 (atlasCoord Q'.phiY (h2_pb.fInv (b1, f1PhaseToContact q)) u1) ≠ 0 := by
          rw [hUeq]; exact (hLeg.2.2.2.2.2.2.2.2.2.2.1 (r2 u1) _ b1 hM1.1 hM1.2.1).1
        have hP2c1 : f1PhaseToContact (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q) =
            atlasCoord Q'.phiY (h2_pb.fInv (b1, f1PhaseToContact q)) u1 :=
          h3c1b_p2c_c2p _ (mul_ne_zero hUnz1 ((hOt.2.2.2.2.1 b1).1 ((hOt.1.2.1 b1 b2).2.2 hD.1)))
        have hSameInv := hH2Inv.1 (b1, f1PhaseToContact q) (b2, O_t.phiY b1 b2 (f1PhaseToContact q)) hD.2.1 hD.2.2.1 ⟨hY12, rfl⟩
        have hS12 := h3c1b_same_trans hAq (h3c1b_same_symm hAq (h3c1b_in_coord hD.2.2.2.1))
          (h3c1b_same_trans hAq hSameInv (h3c1b_in_coord hD.2.2.2.2.1))
        have hCoc := (hLeg.2.2.2.2.2.2.2.2.2.2.2.1 (r2 u1) (r2 u2) b1 b2 _ _ hM1.1 hM2.1
          ⟨(hR2.2.1 u1 u2).1 hS12.1, (hR2.2.2.2.2.2.2.1 u1 u2 _ hS12.1).1.symm.trans hS12.2⟩ hM1.2.1 hM2.2.1).1
        dsimp only [opToCalibratedAffine] at hCoc; rw [hM1.2.2] at hCoc
        have hC1eq := (hR2.2.2.2.2.2.2.1 u1 u2 _ hS12.1).2.1
        have hc1Nz := h3c1b_cY_ne_zero hQ' u1 u2 _ hS12.1
        have hc2Nz := h3c1b_cY_ne_zero hOt b1 b2 _ hY12
        change f1ContactToPhase (Q'.phiY u1 u2 (f1PhaseToContact (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q)))
            ((Q'.cY u1 u2 (f1PhaseToContact (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q)))⁻¹ *
              (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q).2 0) =
          f1ContactToPhase (atlasCoord Q'.phiY (h2_pb.fInv (b2, f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q))) u2)
            (h2_pb.unit u2 b2 (atlasCoord Q'.phiY (h2_pb.fInv (b2, f1PhaseToContact (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q))) u2) *
              (f1ContactSymplect (O_t.phiY b1 b2) (O_t.cY b1 b2) q).2 0)
        rw [hP2c1, hP2c2, hS12.2]
        congr 1
        dsimp only [opCompPhaseMap, f1ContactSymplect, f1ContactToPhase]
        rw [hUeq, hUeq, hC1eq]
        rw [hC1eq] at hc1Nz
        simp only [Matrix.cons_val_zero] at hc1Nz ⊢
        dsimp only [h4ReindexPointV1] at hCoc ⊢
        field_simp [hc1Nz, hc2Nz] at hCoc ⊢; linear_combination -q.2 0 * hCoc
      show f1ContactSymplect (Q'.phiY u1 u2) (Q'.cY u1 u2) (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q) ∈ Vs
      rw [hSympComm]; exact h7 hq
    have hKCong := (hk2 u1 b1 U12 Vt hU12o hU12c (Set.inter_subset_left.trans (hQ'.1.2.1 u1 u2).2.2) h4 h5
      (h6.trans fun q hq => ⟨(hOt.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hQ'.1.2.1 u1 u2).2.2 hq.2.2.2.2.2.1⟩) hMaps1).1
      _ _ hPhiEq
    exact fun d q hq => (hKCong d q hq).trans (hDesc d q hq)
  · intro d q hq
    have hCOpEq : f1ZEqOn (Q'.O3Op u1 u2 u3) (Q'.COp u1 u2 u3) (O_s.COp (r2 u1) (r2 u2) (r2 u3)) :=
      hR2.2.2.2.2.2.2.2.2.2.2.1 u1 u2 u3
    have hP1 := hPhCont u1 b1
    let Vt := (O_t.UOp b1 ∩ f1PhaseToContact ⁻¹' {w | w ∈ h2_pb.Vtgt b1 ∧ AtlasInChart Q'.OY (h2_pb.fInv (b1, w)) u1}) ∩
      opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 ⁻¹' Q'.O3Op u1 u2 u3
    have hVto : IsOpen Vt := hP1.2.isOpen_inter_preimage hP1.1 (hQ'.1.2.2.1 u1 u2 u3).1
    have hVtc : f1IsConic Vt := fun q' hq' s0 hs0 => by
      have hP2cS := h3c1b_p2c_scale q' hs0
      have hPhS : opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 (q'.1, s0 • q'.2) =
          ((opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q').1,
            s0 • (opCompPhaseMap (h4ReindexPointV1 Q' F) h2_pb u1 b1 q').2) := by
        ext k' <;> (fin_cases k' <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
      exact ⟨⟨(hOt.1.1 b1).2 q' hq'.1.1 s0 hs0, by rw [hP2cS]; exact hq'.1.2.1, by rw [hP2cS]; exact hq'.1.2.2⟩,
        Set.mem_preimage.mpr (by rw [hPhS]; exact (hQ'.1.2.2.1 u1 u2 u3).2.1 _ hq'.2 s0 hs0)⟩
    have hK := (hk2 u1 b1 (Q'.O3Op u1 u2 u3) Vt (hQ'.1.2.2.1 u1 u2 u3).1 (hQ'.1.2.2.1 u1 u2 u3).2.1
      ((hQ'.1.2.2.1 u1 u2 u3).2.2.1.trans (hQ'.1.2.1 u1 u2).2.2) hVto hVtc
      (fun q' hq' => ⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2, (hQ'.1.2.1 u1 u2).2.2 ((hQ'.1.2.2.1 u1 u2 u3).2.2.1 hq'.2)⟩)
      (fun _ hq' => hq'.2)).1 _ _ hCOpEq
    have hqVt : q ∈ Vt := ⟨⟨(hOt.1.2.1 b1 b2).2.2 ((hOt.1.2.2.1 b1 b2 b3).2.2.1 hq.1), hq.2.1, hq.2.2.2.2.1⟩, hq.2.2.2.2.2.2.2⟩
    have hEq0 := hCLeg (r2 u1) (r2 u2) (r2 u3) b1 b2 b3 d q (hD3 u1 u2 u3 b1 b2 b3 hq)
    have hProdCong : f1ZProd 0 0 (kOp (r2 u1) b1 (Q'.COp u1 u2 u3)) (TOp (r2 u1) (r2 u3) b1 b3) d q.1 q.2 =
        f1ZProd 0 0 (kOp (r2 u1) b1 (O_s.COp (r2 u1) (r2 u2) (r2 u3))) (TOp (r2 u1) (r2 u3) b1 b3) d q.1 q.2 := by
      unfold f1ZProd f1OfDrop; split_ifs with hd
      · unfold f1DropProd; apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a0 _
        apply Finset.sum_congr rfl; intro a1' _
        dsimp only [f1IterP, f1Piece]
        congr 1; congr 1
        have hIter : ∀ (n0 : ℕ) (i0 : Fin 3) (f g : F1PhasePt → ℂ),
            Set.EqOn f g Vt → Set.EqOn ((f1DP i0)^[n0] f) ((f1DP i0)^[n0] g) Vt := by
          intro n0 i0; induction n0 with
          | zero => intro _ _ h; exact h
          | succ n0 ih =>
            intro f g hEq q0 hq0
            simp only [Function.iterate_succ_apply']
            have hEv : ((f1DP i0)^[n0] f) =ᶠ[𝓝 q0] ((f1DP i0)^[n0] g) :=
              Filter.Eventually.mono (hVto.mem_nhds hq0) (ih f g hEq)
            exact congrArg (fun L => L (0, Pi.single i0 1)) (hEv.fderiv_eq (𝕜 := ℂ))
        have h0 : Set.EqOn (fun p => f1ToDrop 0 (kOp (r2 u1) b1 (Q'.COp u1 u2 u3)) r p.1 p.2)
            (fun p => f1ToDrop 0 (kOp (r2 u1) b1 (O_s.COp (r2 u1) (r2 u2) (r2 u3))) r p.1 p.2) Vt :=
          fun p hp => hK (0 - r) p hp
        exact hIter ((0 + 0 - d).toNat - r - s - a0 - a1') 2 _ _ (hIter a1' 1 _ _ (hIter a0 0 _ _ h0)) hqVt
      · rfl
    exact hEq0.trans hProdCong.symm

theorem S_j_6e_h3c1b2_restricted_leg_op_data_v1_v1 :
    T_j_6e_h3c1b2_restricted_leg_op_data_v1 :=
  @h3c1b_k2_T2_restr

end ProjectiveTwistorEinsteinGerms.Cards

end
