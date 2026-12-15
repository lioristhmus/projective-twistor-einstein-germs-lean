module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma phase_one_continuous : Continuous (fun x : P9Pt => f1ContactToPhase x 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases i
    · exact continuous_const
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 2)
      exact continuous_const.mul (continuous_apply 2)
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 3)
      exact continuous_const.mul (continuous_apply 3)

private lemma h4c2_f1ContactToPhase_phaseToContact_overlap {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])


private lemma h4c2_f1PhaseToContact_smul_overlap (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_overlap (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_continuousOn_f1PhaseToContact_overlap :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private theorem h4c2_f1PhaseToContact_contactToPhase_overlap (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := ar_atlasSame_trans hAt (ar_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

theorem S_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1_v1
    (hRestrict : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hGeom : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1) :
    T_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1 := by
  classical
  intro Lam m n p O I rho E phi psi h g k l C D hO hI hh hg hCalh hCalg hId hId' h0 g0 W Z hW hZ
    Φ Ψ A B X Y hParents Patch hPatch R outer mid lift hR hLabel hTag V
  have hCalI : IsCalibratedAffineObject Lam D := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalO : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalR : IsCalibratedAffineObject Lam (opToCalibratedAffine R) :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtO := hCalO.1.1
  have hAtI := hCalI.1.1
  have hAtR := hCalR.1.1
  have hSkyI := hCalI.1.2.2.2.self_of_nhds
  have hSkyR := hCalR.1.2.2.2.self_of_nhds
  have hFor := (hGeom hO hI hh).1
  have hRead := hWhole O I h g k l hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
  have hReadInv := hWhole I O g h l k hI hO hg hh hCalg hCalh hId' g0 h0 Z W hZ hW
  have hFwd := hCalh.2.2.2.2.2.1
  have hXsec : ∀ a, X (outer a) (mid a) ⊆ f1ConicSector := fun a _ hq =>
    (hO.2.2.2.2.1 (outer a)).1 ((hParents (outer a) (mid a)).2.2.1 hq).1
  have hYsec : ∀ a, Y (outer a) (mid a) ⊆ f1ConicSector := fun a _ hq =>
    (hI.2.2.2.2.1 (mid a)).1 ((hParents (outer a) (mid a)).2.2.2.2.2.1 hq).1
  have hV : ∀ a, IsOpen (V a) ∧ V a ⊆ I.UY (mid a) := by
    intro a
    let Yₐ := Y (outer a) (mid a)
    let Bₐ := (fun y : P9Pt => f1ContactToPhase y 1) ⁻¹' Yₐ
    have hp := hParents (outer a) (mid a)
    have hCont : ContinuousOn (Φ (outer a) (mid a)) Yₐ :=
      (hFor (outer a) (mid a)).2.2.1.mono hp.2.2.2.2.2.1
    have hCont' : ContinuousOn (fun q => f1PhaseToContact (Φ (outer a) (mid a) q)) Yₐ :=
      h4c2_continuousOn_f1PhaseToContact_overlap.comp hCont (fun _ hq => hXsec a (hp.2.2.2.2.2.2.2.1 hq))
    have hc : ContinuousOn (fun y : P9Pt =>
        f1PhaseToContact (Φ (outer a) (mid a) (f1ContactToPhase y 1))) Bₐ :=
      hCont'.comp phase_one_continuous.continuousOn (fun _ hq => hq)
    refine ⟨hc.isOpen_inter_preimage (hp.2.2.2.1.preimage phase_one_continuous) (hAtR.1 a),?_⟩
    intro y hy
    have hy1 : f1ContactToPhase y 1 ∈ Yₐ := hy.1
    have hyI := (hI.2.2.2.2.1 (mid a)).2 (hp.2.2.2.2.2.1 hy1).1
    rwa [h4c2_f1PhaseToContact_contactToPhase_overlap _ one_ne_zero] at hyI
  have hLift : ∀ a q, q ∈ lift (V a) ↔ q ∈ Y (outer a) (mid a) ∧
      (Φ (outer a) (mid a) q) ∈ lift (R.UY a) := by
    intro a q
    have hp := hParents (outer a) (mid a)
    have hRad : ∀ {q : F1PhasePt} {s : ℂ}, q ∈ Y (outer a) (mid a) → s ≠ 0 →
        f1PhaseToContact (Φ (outer a) (mid a) (q.1,s • q.2)) =
          f1PhaseToContact (Φ (outer a) (mid a) q) := by
      intro q s hq hs
      change f1PhaseToContact (opCompPhaseMap O h (outer a) (mid a) (q.1,s • q.2)) = _
      rw [(hFor (outer a) (mid a)).2.2.2.1 q (hp.2.2.2.2.2.1 hq) s hs]
      exact h4c2_f1PhaseToContact_smul_overlap _ hs
    constructor
    · intro hq
      let q1 := f1ContactToPhase (f1PhaseToContact q) 1
      have hq1 : q1 ∈ Y (outer a) (mid a) ∧ f1PhaseToContact (Φ (outer a) (mid a) q1) ∈ R.UY a := hq.2
      have he : (q1.1,q.2 0 • q1.2) = q := by
        dsimp only [q1]
        rw [h4c2_f1ContactToPhase_smul_overlap,mul_one,h4c2_f1ContactToPhase_phaseToContact_overlap hq.1]
      have hqY := hp.2.2.2.2.1 _ hq1.1 (q.2 0) hq.1
      rw [he] at hqY
      have hRsec := hXsec a (hp.2.2.2.2.2.2.2.1 hqY)
      refine ⟨hqY,hRsec,?_⟩
      have h := hRad hq1.1 hq.1
      rw [he] at h
      rw [h]
      exact hq1.2
    · rintro ⟨hq,hr⟩
      have hs := hYsec a hq
      have he : (q.1,(q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 := by
        calc
          _ = ((f1ContactToPhase (f1PhaseToContact q) (q.2 0)).1,
              (q.2 0)⁻¹ • (f1ContactToPhase (f1PhaseToContact q) (q.2 0)).2) := by
            rw [h4c2_f1ContactToPhase_phaseToContact_overlap hs]
          _ = _ := by rw [h4c2_f1ContactToPhase_smul_overlap,inv_mul_cancel₀ hs]
      have hqY := hp.2.2.2.2.1 _ hq (q.2 0)⁻¹ (inv_ne_zero hs)
      have h := hRad hq (inv_ne_zero hs)
      rw [he] at hqY h
      exact ⟨hs,hqY,h ▸ hr.2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSkyBack⟩ := hCalg
  obtain ⟨r1,r2,hImage⟩ := hSkyBack.self_of_nhds
  have hCov : h4c2c_chartsCoverSky I 0 mid V := by
    intro s t z
    let s' := (r1 s z.1).1
    let t' := (r2 t z.2).1
    let z' := ((r1 s z.1).2,(r2 t z.2).2)
    let r := I.Q 0 s t z
    let P := O.Q 0 s' t' z'
    let a := (R.Q 0 s' t' z').1
    let b := outer a
    let j := mid a
    let x := atlasCoord R.phiY (R.Q 0 s' t' z') a
    let y := atlasCoord I.phiY r j
    have hMapG : AtlasMapsTo I.OY I.phiY O.OY O.phiY g.Vsrc g.f r P := by
      have hActual : AtlasMapsTo I.OY I.phiY O.OY O.phiY g.Vsrc g.f r (O.Q (g.base 0) s' t' z') :=
        (hImage s t z).1
      rw [g0] at hActual
      exact hActual
    have hr0 : AtlasInChart I.OY r r.1 :=
      (hSkyI.1 _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    have ha : AtlasInChart R.OY (R.Q 0 s' t' z') a :=
      (hSkyR.1 _ _ _ _ _ _ ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    have hx : x ∈ R.UY a := (hAtR.2.1 a _).2 (hAtR.2.2.2.2.1 _ _ ha)
    have hrel := hLabel s' t' z' a ha
    have hMap := (hReadInv r.1 b s t z s' t' z' hr0 hrel.1 hMapG).1
    let qx := f1ContactToPhase x 1
    have hqx : qx ∈ lift (R.UY a) := ⟨one_ne_zero,by rwa [h4c2_f1PhaseToContact_contactToPhase_overlap _ one_ne_zero]⟩
    have hAx : qx ∈ h4RoundtripPhaseSideV1 O I h g W b j := ((hTag a).1 hqx).1
    simp only [h4RoundtripPhaseSideV1,Set.mem_ofPred_eq,qx,
      h4c2_f1PhaseToContact_contactToPhase_overlap _ one_ne_zero] at hAx
    have hrj : AtlasInChart I.OY r j := by
      obtain ⟨w,hw,hwV,hwMap⟩ := hMap
      have hW := ar_atlasSame_trans hAtO (ar_atlasSame_symm hAtO hrel) hw
      have hI := ar_atlasSame_trans hAtI (hFwd.1 (b,x) w hAx.2.2.1 hwV hW) hwMap
      exact (h4c2_atlasInChart_of_same hAtI hI hAx.2.2.2.2.1).1
    have hRound := hRead b j s' t' z' s t z hrel.1 hrj hMap
    have hq := hRound.2.2.2.2 1 one_ne_zero
    have hxEq : atlasCoord O.phiY P b = x := hrel.2
    rw [hxEq] at hq
    let u := (h.unit b j x)⁻¹ * 1
    have hu : u ≠ 0 := by
      have hn := hRound.2.1
      rw [hxEq] at hn
      exact mul_ne_zero (inv_ne_zero hn) one_ne_zero
    have hΨ : Ψ j b qx = f1ContactToPhase y u := hq.2.2.2
    have hY : Ψ j b qx ∈ Y b j := by rw [hΨ]; exact hq.2.1
    have hReturn : Φ b j (Ψ j b qx) = qx := by rw [hΨ]; exact hq.2.2.1
    have hTarget : Ψ j b qx ∈ lift (V a) := (hLift a _).2 ⟨hY,hReturn.symm ▸ hqx⟩
    have hYc : f1PhaseToContact (Ψ j b qx) = y := by
      rw [hΨ,h4c2_f1PhaseToContact_contactToPhase_overlap _ hu]
    have hVy : y ∈ V a := hYc ▸ hTarget.2
    have hPy : y ∈ Patch j := hYc ▸ (hTag a).2 hqx
    let τ := I.modPatch j
    let zc := p1p1Coord (s,t) τ z
    have hm := ((hPatch j).2 s t z hrj).1 hPy
    have hSame := hSkyI.1 _ _ _ _ _ _ (h4c1_p1p1Same_coord (s,t) τ z hm.1 hm.2)
    have hMove := h4c2_atlasInChart_of_same hAtI hSame hrj
    exact ⟨a,hm.1,hm.2,hMove.1,hMove.2.symm ▸ hVy⟩
  obtain ⟨Q,hOv,hS2,hS3,hS4,hCy,hOp,hAssoc,hAct,hTau⟩ :=
    hRestrict Lam (Fin n) p I mid V hI (fun a => (hV a).1) (fun a => (hV a).2) hCov
  refine ⟨Q,hV,?_,hOv,hS2,hS3,hS4,hCy,hOp,hAssoc,hAct,hTau⟩
  intro a
  rw [Q.chart]
  let hp := hParents (outer a) (mid a)
  have hgT : ∀ q ∈ lift (R.UY a), q ∈ opCompDtgt I O g (mid a) (outer a) :=
    fun _ hq => hp.2.2.1 ((hTag a).1 hq)
  have hhT : ∀ q ∈ lift (V a), q ∈ opCompDtgt O I h (outer a) (mid a) :=
    fun q hq => hp.2.2.2.2.2.1 ((hLift a q).1 hq).1
  have hH : MapsTo (Ψ (mid a) (outer a)) (lift (R.UY a)) (lift (V a)) := by
    intro q hq
    have hX := (hTag a).1 hq
    apply (hLift a _).2
    refine ⟨hp.2.2.2.2.2.2.1 hX,?_⟩
    rw [hp.2.2.2.2.2.2.2.2.1 q hX]
    exact hq
  exact ⟨hgT,hhT,hH,fun q hq => ((hLift a q).1 hq).2,
    fun q hq => hp.2.2.2.2.2.2.2.2.1 q ((hTag a).1 hq),
    fun q hq => hp.2.2.2.2.2.2.2.2.2 q ((hLift a q).1 hq).1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
