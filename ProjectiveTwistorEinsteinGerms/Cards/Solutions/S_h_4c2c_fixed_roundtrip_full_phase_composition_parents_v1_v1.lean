module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_independent_sky_operator_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_marked_arrow_full_phase_guards_v1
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

private lemma phase_of_one_mem {U : Set F1PhasePt} (hU : f1IsConic U)
    (x : P9Pt) {u : ℂ} (hu : u ≠ 0) (hx : f1ContactToPhase x 1 ∈ U) :
    f1ContactToPhase x u ∈ U := by
  have heq : ((f1ContactToPhase x 1).1, u • (f1ContactToPhase x 1).2) =
      f1ContactToPhase x u := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  rw [← heq]
  exact hU _ hx u hu

private lemma same_incident_labels {ι : Type} (O : IndependentOperatorTuple ι)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (P : ι × P9Pt) (i j : ι)
    (hi : AtlasInChart O.OY P i) :
    atlasCoord O.phiY P i ∈ O.OY i j ↔ AtlasInChart O.OY P j := by
  change O.phiY P.1 i P.2 ∈ O.OY i j ↔ P.2 ∈ O.OY P.1 j
  change P.2 ∈ O.OY P.1 i at hi
  have hComp := hAt.2.2.2.2.2.2.1
  constructor
  · intro hij
    exact (hComp _ _ _ _ hi hij).1
  · intro hj
    have hback := hAt.2.2.2.2.1 P.1 i hi
    have hround := hAt.2.2.2.2.2.1 P.1 i P.2 hi
    have hbackj : O.phiY i P.1 (O.phiY P.1 i P.2) ∈ O.OY P.1 j := by
      rw [hround]
      exact hj
    exact (hComp i P.1 j _ hback hbackj).1

private lemma phase_contact_recovers {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma contact_phase_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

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

theorem S_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1_v1
    (hExact : T_h_4c2c_exact_independent_sky_operator_parents_v1)
    (hMarked : T_h_4c2c_marked_arrow_full_phase_guards_v1)
    (hGeom : T_h_4c2c_quantized_arrow_phase_overlap_geometry_v1)
    (hWhole : T_h_4c2c_fixed_roundtrip_whole_sky_phase_points_v1) :
    T_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1 := by
  classical
  intro Lam m n p O I rho E phi psi h g k l C D hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
    Φ Ψ A B X Y hParents outer mid U0 Q J lift hTag Dh Dg Gh Gg
  have hRead := hWhole O I h g k l hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ
  obtain ⟨hGh,hMarkH⟩ := hMarked hO hI hh h0
  obtain ⟨hGg,hMarkG⟩ := hMarked hI hO hg g0
  have hGeomG := (hGeom hI hO hg).1
  have hCalJ : IsCalibratedAffineObject Lam (opToCalibratedAffine J) :=
    Q.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtJ : IsHoloAtlas 5 J.UY J.OY J.phiY := hCalJ.1.1
  have hCalO : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalI : IsCalibratedAffineObject Lam D := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtO := hCalO.1.1
  have hAtI := hCalI.1.1
  have hFwd := hCalh.2.2.2.2.2.1
  obtain ⟨Z0,hZ0,_,hCovI⟩ := hI.2.2.2.2.2.2.2.2.1
  have hInc := Q.finite.2.2.2.2.1.self_of_nhds
  have hOuter : ∀ (s t : Bool) (z : ℂ × ℂ) a, AtlasInChart J.OY (J.Q 0 s t z) a →
      let x := atlasCoord J.phiY (J.Q 0 s t z) a
      AtlasSame O.OY O.phiY (O.Q 0 s t z) (outer a,x) ∧
      x ∈ h.Vsrc (outer a) ∧
      AtlasInChart I.OY (h.f (outer a,x)) (mid a) := by
    intro s t z a ha x
    have hrel := (hInc s t z).2 a ha
    have hxU : x ∈ J.UY a := (hAtJ.2.1 a (J.Q 0 s t z).1).2 (hAtJ.2.2.2.2.1 _ _ ha)
    let q := f1ContactToPhase x 1
    have hq : q ∈ lift (J.UY a) := ⟨one_ne_zero,by rwa [contact_phase_recovers x one_ne_zero]⟩
    have hq0 := (hTag a hq).1
    dsimp only [A,h4RoundtripPhaseSideV1,Set.mem_ofPred_eq] at hq0
    have he : f1PhaseToContact q = x := contact_phase_recovers x one_ne_zero
    rw [he] at hq0
    exact ⟨ar_atlasSame_symm hAtO hrel.1,hq0.2.2.1,hq0.2.2.2.2.1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSkyMap⟩ := hCalh
  obtain ⟨r1,r2,hImage⟩ := hSkyMap.self_of_nhds
  let Guard := fun a b c d e f : Fin p =>
    ((Gg (mid a) (mid b) (mid c) (outer a) (outer b) (outer c) ∩ X (outer a) (mid a)) ∩
      Gg (mid d) (mid e) (mid f) (outer a) (outer b) (outer c)) ∩
      (Ψ (mid a) (outer a) ⁻¹'
        (Gh (outer d) (outer e) (outer f) (mid a) (mid b) (mid c) ∩ I.O4Op (mid a) (mid b) (mid c) (mid d)))
  have hGuard : ∀ a b c d e f, IsOpen (Guard a b c d e f) ∧ f1IsConic (Guard a b c d e f) := by
    intro a b c d e f
    let B := (Gg (mid a) (mid b) (mid c) (outer a) (outer b) (outer c) ∩ X (outer a) (mid a)) ∩
      Gg (mid d) (mid e) (mid f) (outer a) (outer b) (outer c)
    have hB : B ⊆ opCompDtgt I O g (mid a) (outer a) := fun _ hq =>
      (hParents (outer a) (mid a)).2.2.1 hq.1.2
    have hcont : ContinuousOn (Ψ (mid a) (outer a)) B :=
      (hGeomG (mid a) (outer a)).2.2.1.mono hB
    refine ⟨hcont.isOpen_inter_preimage

      (((hGg _ _ _ _ _ _).1.inter (hParents (outer a) (mid a)).1).inter (hGg _ _ _ _ _ _).1)
      ((hGh _ _ _ _ _ _).1.inter (hI.1.2.2.2.1 (mid a) (mid b) (mid c) (mid d)).1),?_⟩
    intro q hq t ht
    refine ⟨⟨⟨(hGg _ _ _ _ _ _).2.1 q hq.1.1.1 t ht,
      (hParents (outer a) (mid a)).2.1 q hq.1.1.2 t ht⟩,
      (hGg _ _ _ _ _ _).2.1 q hq.1.2 t ht⟩,?_⟩
    change opCompPhaseMap I g (mid a) (outer a) (q.1,t • q.2) ∈
      Gh (outer d) (outer e) (outer f) (mid a) (mid b) (mid c) ∩ I.O4Op (mid a) (mid b) (mid c) (mid d)
    rw [(hGeomG (mid a) (outer a)).2.2.2.1 q (hB hq.1) t ht]
    exact ⟨(hGh _ _ _ _ _ _).2.1 _ hq.2.1 t ht,
      (hI.1.2.2.2.1 (mid a) (mid b) (mid c) (mid d)).2.1 _ hq.2.2 t ht⟩
  have hCenter : ∀ (s t : Bool) (z : ℂ × ℂ) a b c d e f,
      AtlasInChart J.OY (J.Q 0 s t z) a → AtlasInChart J.OY (J.Q 0 s t z) b →
      AtlasInChart J.OY (J.Q 0 s t z) c → AtlasInChart J.OY (J.Q 0 s t z) d →
      AtlasInChart J.OY (J.Q 0 s t z) e → AtlasInChart J.OY (J.Q 0 s t z) f →
      f1ContactToPhase (atlasCoord J.phiY (J.Q 0 s t z) a) 1 ∈ Guard a b c d e f := by
    intro s t z a b c d e f ha hb hc hd he hf
    let s' := (r1 s z.1).1
    let t' := (r2 t z.2).1
    let z' := ((r1 s z.1).2,(r2 t z.2).2)
    let P := O.Q 0 s t z
    let T := I.Q 0 s' t' z'
    have hMap : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f P T := by
      have hActual : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f P (I.Q (h.base 0) s' t' z') :=
        (hImage s t z).1
      rw [h0] at hActual
      exact hActual
    have hLabels : ∀ j, AtlasInChart J.OY (J.Q 0 s t z) j →
        AtlasInChart O.OY P (outer j) ∧ AtlasInChart I.OY T (mid j) := by
      intro j hj
      let x := atlasCoord J.phiY (J.Q 0 s t z) j
      obtain ⟨hs,hx,hc⟩ := hOuter s t z j hj
      obtain ⟨w,hw,hwSrc,hwT⟩ := hMap
      have hs1 := ar_atlasSame_trans hAtO (ar_atlasSame_symm hAtO hs) hw
      have hs2 := ar_atlasSame_trans hAtI (hFwd.1 (outer j,x) w hx hwSrc hs1) hwT
      exact ⟨hs.1,(h4c2_atlasInChart_of_same hAtI hs2 hc).1⟩
    have hA := hLabels a ha
    have hB := hLabels b hb
    have hC := hLabels c hc
    have hD := hLabels d hd
    have hE := hLabels e he
    have hF := hLabels f hf
    have heq : atlasCoord O.phiY P (outer a) = atlasCoord J.phiY (J.Q 0 s t z) a :=
      (hOuter s t z a ha).1.2
    rw [← heq]
    have hRound := hRead (outer a) (mid a) s t z s' t' z' hA.1 hA.2 hMap
    have hForward := hMarkH s t z s' t' z' hMap
    have hReturn := hMarkG s' t' z' s t z hRound.1
    let q := f1ContactToPhase (atlasCoord O.phiY P (outer a)) 1
    let u := (h.unit (outer a) (mid a) (atlasCoord O.phiY P (outer a)))⁻¹ * 1
    have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hRound.2.1) one_ne_zero
    have hAtq := hRound.2.2.2.2 1 one_ne_zero
    refine ⟨⟨⟨(hReturn (mid a) (outer a) hA.2 hA.1 1 one_ne_zero).2.2.2
      (mid b) (mid c) (outer b) (outer c) hB.2 hC.2 hB.1 hC.1,hAtq.1⟩,
      (hReturn (mid d) (outer a) hD.2 hA.1 1 one_ne_zero).2.2.2
        (mid e) (mid f) (outer b) (outer c) hE.2 hF.2 hB.1 hC.1⟩,?_⟩
    change opCompPhaseMap I g (mid a) (outer a) q ∈
      Gh (outer d) (outer e) (outer f) (mid a) (mid b) (mid c) ∩ I.O4Op (mid a) (mid b) (mid c) (mid d)
    rw [hAtq.2.2.2]
    refine ⟨(hForward (outer d) (mid a) hD.1 hA.2 u hu).2.2.2
      (outer e) (outer f) (mid b) (mid c) hE.1 hF.1 hB.2 hC.2,?_⟩
    exact (hCovI 0 (mem_of_mem_nhds hZ0) s' t' z' u hu).2.2.2
      (mid a) (mid b) (mid c) (mid d) hA.2 hB.2 hC.2 hD.2
  let V := fun a (x : P9Pt) =>
    let I := {b : Fin p // x ∈ J.OY a b}
    ⋂ b : I, ⋂ c : I, ⋂ d : I, ⋂ e : I, ⋂ f : I,
      (fun y : P9Pt => f1ContactToPhase y 1) ⁻¹' Guard a b.1 c.1 d.1 e.1 f.1
  have hV : ∀ a s t z, AtlasInChart J.OY (J.Q 0 s t z) a →
      let x := atlasCoord J.phiY (J.Q 0 s t z) a
      IsOpen (V a x) ∧ x ∈ V a x := by
    intro a s t z ha x
    refine ⟨isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun c =>
      isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun e =>
      isOpen_iInter_of_finite fun f => (hGuard a b.1 c.1 d.1 e.1 f.1).1.preimage phase_one_continuous,?_⟩
    let good := fun b => (same_incident_labels J hAtJ (J.Q 0 s t z) a b ha).1
    exact mem_iInter.mpr fun b => mem_iInter.mpr fun c =>
      mem_iInter.mpr fun d => mem_iInter.mpr fun e => mem_iInter.mpr fun f =>
      hCenter s t z a b.1 c.1 d.1 e.1 f.1 ha (good b.1 b.2) (good c.1 c.2)
        (good d.1 d.2) (good e.1 e.2) (good f.1 f.2)
  obtain ⟨s,ref,center,rad,R,hBalls,hOY,hU,h2,h3,h4,hC,aOp,cOp,hAct,hTau,hStar⟩ :=
    hExact Lam p J V Q.independent hV
  let S := R.object
  have hSCal : IsCalibratedAffineObject Lam (opToCalibratedAffine S) :=
    R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAtS : IsHoloAtlas 5 S.UY S.OY S.phiY := hSCal.1.1
  have hSelf : ∀ a, (S.OY a a).Nonempty := by
    intro a
    rw [(hAtS.2.2.1 a).1,R.chart]
    exact ⟨center a,Metric.mem_ball_self (hBalls a).1⟩
  have hAll : ∀ a b c d e f, (S.OY a b).Nonempty → (S.OY a c).Nonempty →
      (S.OY a d).Nonempty → (S.OY a e).Nonempty → (S.OY a f).Nonempty →
      lift (Metric.closedBall (center a) (rad a)) ⊆ Guard (ref a) (ref b) (ref c) (ref d) (ref e) (ref f) := by
    intro a b c d e f hb hc hd he hf q hq
    obtain ⟨r,t,z,hNear⟩ := hStar a
    have ha := hNear a (hSelf a)
    let x := atlasCoord J.phiY (J.Q 0 r t z) (ref a)
    have hi : ∀ b, (S.OY a b).Nonempty → x ∈ J.OY (ref a) (ref b) := fun b hb =>
      (same_incident_labels J hAtJ (J.Q 0 r t z) (ref a) (ref b) ha.1).2 (hNear b hb).1
    have hVq := ha.2 hq.2
    have h1 := mem_iInter.mp hVq ⟨ref b, hi b hb⟩
    have h2 := mem_iInter.mp h1 ⟨ref c, hi c hc⟩
    have h3 := mem_iInter.mp h2 ⟨ref d, hi d hd⟩
    have h4 := mem_iInter.mp h3 ⟨ref e, hi e he⟩
    have h5 := mem_iInter.mp h4 ⟨ref f, hi f hf⟩
    have hh := phase_of_one_mem (hGuard (ref a) (ref b) (ref c) (ref d) (ref e) (ref f)).2
      _ hq.1 h5
    rwa [phase_contact_recovers hq.1] at hh
  refine ⟨s,ref,center,rad,R,hBalls,hOY,hU,h2,h3,h4,hC,aOp,cOp,hAct,hTau,?_,?_,?_⟩
  · exact fun a q hq => (hAll a a a a a a (hSelf a) (hSelf a) (hSelf a) (hSelf a) (hSelf a) hq).1.1.2
  · intro a b c d e f hb hc hd he hf
    exact ⟨fun _ hq => (hAll a b c d e f hb hc hd he hf hq).1.1.1,
      fun _ hq => (hAll a b c d e f hb hc hd he hf hq).2.1,
      fun _ hq => (hAll a b c d e f hb hc hd he hf hq).1.2⟩
  · intro a b c d hb hc hd q hq
    exact (hAll a b c d a a hb hc hd (hSelf a) (hSelf a) hq).2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
