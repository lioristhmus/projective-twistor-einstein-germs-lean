module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_comparison_pair_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h2b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b_cal hO).1.1
private lemma h2b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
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

private lemma h3d199_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i; fin_cases i <;> rfl

private theorem h4c2_f1PhaseToContact_contactToPhase_roundtrip (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact_roundtrip {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h3d199_p1 (a b : Bool × Bool) (z : ℂ × ℂ)
    (h1 : a.1 ≠ b.1 → z.1 ≠ 0) (h2 : a.2 ≠ b.2 → z.2 ≠ 0) :
    P1P1Same a.1 a.2 z b.1 b.2 (p1p1Coord a b z) := by
  constructor
  · by_cases h : a.1 = b.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : a.2 = b.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h2a2_p1p1Same_coord {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h2⟩ | ⟨hne, _, h2⟩ <;> simp [p1p1Coord, p1FactorCoord, *]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩ <;> simp [p1p1Coord, p1FactorCoord, *]

private lemma samePoint {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    {s t a b c d : Bool} {z u v : ℂ × ℂ}
    (p : P1P1Same s t z a b u) (q : P1P1Same s t z c d v) :
    P1P1Same a b u c d v := by
  have sky := (h2b_cal hO).1.2.2.2.self_of_nhds
  exact sky.2.1.1 _ _ _ _ _ _ (ar_atlasSame_trans (h2b_at hO)
    (ar_atlasSame_symm (h2b_at hO) (sky.1 _ _ _ _ _ _ p)) (sky.1 _ _ _ _ _ _ q))

private lemma eqPoint (s t : Bool) (u : ℂ × ℂ) : P1P1Same s t u s t u :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private lemma label {ι κ : Type} [Fintype κ] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {r : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsIndependentOperatorObjectV2 Lam R)
    (ref : IsOpFiniteRefinementV2 O R r)
    (i : ι) (a : κ) (u v : ℂ × ℂ) (hu : (u,1) ∈ O.modDom 0 i)
    (hv : (v,1) ∈ R.modDom 0 a)
    (hs : P1P1Same (O.modPatch i).1 (O.modPatch i).2 u
      (O.modPatch (r a)).1 (O.modPatch (r a)).2 v) :
    h912ActualLabelV1 O R r i a u v := by
  let j := r a
  let σ := O.modPatch i
  let τ := O.modPatch j
  let x := h912LegCoordV1 O i u
  let y := h912LegCoordV1 R a v
  have atO := h2b_at hO
  have std := h2b_mod0 hO
  have stdR := h2b_mod0 hR
  have hi := ((std.2.1 i u 1).mp hu).2
  have ha := ((stdR.2.1 a v 1).mp hv).2
  have hMod := ref.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have hj := ((std.2.1 j v 1).mp (hMod.1 a hv)).2
  have rev : AtlasSame O.OY O.phiY (j,y) (O.Q 0 τ.1 τ.2 v) := by
    have e : AtlasSame O.OY O.phiY (j,y)
        (O.Q 0 (R.modPatch a).1 (R.modPatch a).2 v) :=
      ((ref.2.2.2.2.1.self_of_nhds _ _ v).2 a ha).1
    rw [(ref.1 a).1] at e
    exact e
  have hy : h912LegCoordV1 O j v = y := (ar_atlasSame_symm atO rev).2
  have hIQ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 u) (i,x) := ⟨hi,rfl⟩
  have hQQ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 u) (O.Q 0 τ.1 τ.2 v) :=
    (h2b_cal hO).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hs
  have hJ := ar_atlasSame_trans atO hQQ (ar_atlasSame_symm atO rev)
  have hI := ar_atlasSame_trans atO (ar_atlasSame_symm atO hQQ) hIQ
  have hxy := ar_atlasSame_trans atO (ar_atlasSame_symm atO hIQ) hJ
  have hyx := ar_atlasSame_symm atO hxy
  obtain ⟨n₁,n₂,huv⟩ := h2a2_p1p1Same_coord hs
  obtain ⟨m₁,m₂,hvu⟩ := h2a2_p1p1Same_coord (samePoint hO hs (eqPoint _ _ _))
  change p1p1Coord σ τ u = v at huv
  change p1p1Coord τ σ v = u at hvu
  obtain ⟨_,hW,_,cov⟩ := hO.2.2.2.2.2.2.2.2.1
  have sky := cov 0 (mem_of_mem_nhds hW)
  have ov (t : ℂ) (ht : t ≠ 0) :
      (u,t) ∈ opModDomOv O 0 i j ∧ (v,t) ∈ opModDomOv O 0 j i := by
    have hi' := (std.2.1 i u t).mpr ⟨ht,hi⟩
    have hj' := (std.2.1 j v t).mpr ⟨ht,hj⟩
    exact ⟨⟨hi',n₁,n₂,hi,hJ.1,(sky σ.1 σ.2 u t ht).2.1 i j hi hJ.1,huv.symm ▸ hj'⟩,
      ⟨hj',m₁,m₂,hj,hI.1,(sky τ.1 τ.2 v t ht).2.1 j i hj hI.1,hvu.symm ▸ hi'⟩⟩
  refine ⟨(ref.1 a).1,hs,huv,hvu,hxy,hyx,hy,funext (hMod.2.2.2 a),
    ref.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,ref.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_,?_⟩
  · have e := std.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j i (v,1) (ov 1 one_ne_zero).2
    change O.cY j i (h912LegCoordV1 O j v) * O.skyFrame 0 j v =
      O.rootTrans j i 0 τ.1 τ.2 v * O.skyFrame 0 i (p1p1Coord τ σ v) at e
    rw [hy,hvu] at e
    exact e
  · intro t ht
    obtain ⟨e,f⟩ := ov t ht
    have hv' := (stdR.2.1 a v t).mpr ⟨ht,ha⟩
    have hj' : f1ContactToPhase (h912LegCoordV1 O j v) t ∈ O.OOp j i :=
      f.2.2.2.2.2.1
    rw [hy] at hj'
    refine ⟨e,f,hv',stdR.2.2.1 a (v,t) hv',e.2.2.2.2.2.1,hj',?_,?_⟩
    · change f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactToPhase y t) = _
      unfold f1ContactSymplect
      rw [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht,show O.phiY j i y = x from hyx.2]
      rfl
    · change f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase x t) = _
      unfold f1ContactSymplect
      rw [h4c2_f1PhaseToContact_contactToPhase_roundtrip _ ht,show O.phiY i j x = y from hxy.2]
      rfl

private lemma diagonal {ι : Type} {Lam : ℂ} {R : IndependentOperatorTuple ι}
    (hR : IsIndependentOperatorObjectV2 Lam R) (c : OpPhysicalComparison ι ι)
    (U : ι → ι → F1ZSym)
    (he : c.affHom = idCalibratedAffineHom (opToCalibratedAffine R))
    (hiso : OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) c U)
    (a : ι) (u : ℂ × ℂ) (hu : (u,1) ∈ R.modDom 0 a) :
    h912ActualIdentityV1 R c U a u := by
  rcases c with ⟨h,spin,K,T,M⟩
  change h = _ at he
  subst h
  let e := idCalibratedAffineHom (opToCalibratedAffine R)
  have atR := h2b_at hR
  have std := h2b_mod0 hR
  have unit (y : P9Pt) (hy : y ∈ R.UY a) : R.cY a a y = 1 :=
    (h2b_cal hR).1.2.1.1.2.1 a y hy
  obtain ⟨_,V,geom,sky,laws,_⟩ := hiso
  have sub : V a a ⊆ R.UOp a := fun _ h => ((geom a a).2.2.1 h).1.1
  let σ := R.modPatch a
  have test (p : (ℂ × ℂ) × ℂ) (hp : p ∈ R.modDom 0 a) :
      h1SymbolSkyLift R 0 a p ∈ V a a ∧
      p ∈ opCompModDsrcV2 R R e a a ∧ p ∈ opCompModDtgtV2 R R e a a ∧
      AtlasMapsTo R.OY R.phiY R.OY R.phiY e.Vsrc e.f
        (R.Q 0 σ.1 σ.2 p.1) (R.Q 0 σ.1 σ.2 p.1) := by
    obtain ⟨ht,ha⟩ := (std.2.1 a p.1 p.2).mp hp
    let y := h912LegCoordV1 R a p.1
    have hy : y ∈ R.UY a := (atR.2.1 a _).2 (atR.2.2.2.2.1 _ a ha)
    have r : AtlasSame R.OY R.phiY (a,y) (a,y) := ar_atlasSame_refl atR hy
    have r' : AtlasSame R.OY R.phiY (R.Q 0 σ.1 σ.2 p.1) (a,y) := ⟨ha,rfl⟩
    have graph : AtlasMapsTo R.OY R.phiY R.OY R.phiY e.Vsrc e.f
        (R.Q 0 σ.1 σ.2 p.1) (R.Q 0 σ.1 σ.2 p.1) :=
      ⟨(a,y),r',hy,ar_atlasSame_symm atR r'⟩
    have hV : h1SymbolSkyLift R 0 a p ∈ V a a :=
      sky a a σ.1 σ.2 p.1 σ.1 σ.2 p.1 p.2 ht ha ha hy hy hy hy graph graph
    have hd : h1SymbolSkyLift R 0 a p ∈ opCompDtgt R R e a a := ((geom a a).2.2.1 hV).1
    have htgt : p ∈ opCompModDtgt R R e a a := ⟨hp,ha,hd⟩
    have hsrc : p ∈ opCompModDsrc R R e a a := by
      refine ⟨hp,ha,hy,r.1,?_⟩
      change f1ContactToPhase (R.phiY a a y) ((R.cY a a y)⁻¹ * p.2) ∈ opCompDtgt R R e a a
      rw [show R.phiY a a y = y from r.2,unit y hy,inv_one,one_mul]
      exact hd
    exact ⟨hV,⟨hsrc,p.1,htgt,graph⟩,⟨htgt,p.1,hsrc,graph⟩,graph⟩
  obtain ⟨han,hfirst,hl,hr,kOp,fMod⟩ := laws a a
  refine ⟨V a a,(geom a a).1,(geom a a).2.1,sub,?_,⟨han,hfirst,hl,hr⟩,?_,?_⟩
  · intro t ht
    have hut := (std.2.1 a u t).mpr ⟨ht,((std.2.1 a u 1).mp hu).2⟩
    exact ⟨hut,(test _ hut).1⟩
  · intro B ho hc hb m A hA
    have map : MapsTo (opCompPhaseMap R e a a) B B := by
      intro q hq
      have hq' := sub (hb hq)
      have hy := (hR.2.2.2.2.1 a).2 hq'
      change f1ContactToPhase (R.phiY a a (f1PhaseToContact q))
        (R.cY a a (R.phiY a a (f1PhaseToContact q)) * q.2 0) ∈ B
      rw [(atR.2.2.1 a).2 _ hy, unit _ hy, one_mul,
        h4c2_f1ContactToPhase_phaseToContact_roundtrip ((hR.2.2.2.2.1 a).1 hq')]
      exact hq
    exact kOp B B ho hc (hb.trans sub) ho hc hb map map m A hA
  · intro B ho hc hb d w hw
    have pair : OpCompModPair R R e a a B B :=
      ⟨ho,hc,fun _ hp => (test _ (hb hp)).2.1,ho,hc,fun _ hp => (test _ (hb hp)).2.2.1,
        fun p hp => ⟨p.1,hp,(test p (hb hp)).2.2.2⟩⟩
    exact fMod B B pair pair (fun p hp =>
      let t := test p (hb hp)
      ⟨⟨t.2.2.1,t.2.2.1⟩,t.1⟩) d w hw

private lemma chooseLabel {ι κ : Type} [Fintype κ] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {r : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsIndependentOperatorObjectV2 Lam R)
    (ref : IsOpFiniteRefinementV2 O R r) (s t : Bool) (z : ℂ × ℂ) :
    ∃ a u, P1P1Same s t z (O.modPatch (r a)).1 (O.modPatch (r a)).2 u ∧
      (u,1) ∈ O.modDom 0 (r a) ∧ (u,1) ∈ R.modDom 0 a ∧
      h912ActualLabelV1 O R r (r a) a u u := by
  have std := h2b_mod0 hR
  obtain ⟨a,h₁,h₂,ha⟩ := std.2.2.2.1 s t z
  let u := p1p1Coord (s,t) (R.modPatch a) z
  have hu := (std.2.1 a u 1).mpr ⟨one_ne_zero,ha⟩
  have hu' := ref.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 a hu
  refine ⟨a,u,?_,hu',hu,label hO hR ref (r a) a u u hu' hu (eqPoint _ _ _)⟩
  rw [← (ref.1 a).1]
  exact h3d199_p1 (s,t) (R.modPatch a) z h₁ h₂

private lemma rootLabels {ι κ α : Type} [Fintype κ] [Fintype α] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {r : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hR : IsIndependentOperatorObjectV2 Lam R)
    (ref : IsOpFiniteRefinementV2 O R r) (old : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (s t : Bool) (z : ℂ × ℂ) (i : κ) (u : ℂ × ℂ)
    (hu : (u,1) ∈ R.modDom 0 i)
    (hs : P1P1Same s t z (R.modPatch i).1 (R.modPatch i).2 u) :
    (∃ (c : α) (q : H3ModQ), 0 ∈ old.atlas.X c ∧ q ∈ old.atlas.V c ∧
          P1P1Same s t z (O.modPatch (old.atlas.index c)).1
            (O.modPatch (old.atlas.index c)).2 (q 0,q 1) ∧
          h912ActualLabelV1 O R r (old.atlas.index c) i (q 0,q 1) u) ∧
        (∀ (c : α) (q : H3ModQ), 0 ∈ old.atlas.X c → q ∈ old.atlas.V c →
          P1P1Same s t z (O.modPatch (old.atlas.index c)).1
            (O.modPatch (old.atlas.index c)).2 (q 0,q 1) →
          h912ActualLabelV1 O R r (old.atlas.index c) i (q 0,q 1) u) := by
  have graph (c : α) (q : H3ModQ) (hx : 0 ∈ old.atlas.X c) (hv : q ∈ old.atlas.V c)
      (he : P1P1Same s t z (O.modPatch (old.atlas.index c)).1
        (O.modPatch (old.atlas.index c)).2 (q 0,q 1)) :
      h912ActualLabelV1 O R r (old.atlas.index c) i (q 0,q 1) u := by
    obtain ⟨_,lift⟩ := old.atlas.lift c 0 hx
    have hq : ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 (old.atlas.index c) :=
      lift.2.2.2.2.2.1 ⟨by rw [h3d199_eta]; exact hv,one_ne_zero⟩
    apply label hO hR ref _ _ _ _ hq hu
    rw [← (ref.1 i).1]
    exact samePoint hO he hs
  obtain ⟨c,q,hx,hv,he⟩ := old.cover s t z
  exact ⟨⟨c,q,hx,hv,he,graph c q hx hv he⟩,graph⟩

private lemma image {ι κ : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine I) h)
    (i : ι) (u : ℂ × ℂ) :
    ∃ s t z, AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
      (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u) (I.Q 0 s t z) := by
  obtain ⟨r₁,r₂,g⟩ := hh.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  let s := r₁ (O.modPatch i).1 u.1
  let t := r₂ (O.modPatch i).2 u.2
  have e : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
      (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u) (I.Q (h.base 0) s.1 t.1 (s.2,t.2)) :=
    (g (O.modPatch i).1 (O.modPatch i).2 u).1
  rw [hh.2.1] at e
  exact ⟨s.1,t.1,(s.2,t.2),e⟩

/-- Transporting just the base or also its domain predicate gives the same
reading at a fixed mark, including the actual calibration witness. -/
private lemma fixedMark {κ β : Type} [Fintype β] (I : IndependentOperatorTuple κ)
    {x : MPt} (hx : x = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I)
      (fun _ => (0 : MPt)) (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom 0 i))
    (P : ∀ {r : MPt → κ → H3ModQ → Prop},
      H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I) (fun _ => x) r → Prop) :
    P (show H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I) (fun _ => x)
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom x i) from hx.symm ▸ N) ↔
    P (show H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I) (fun _ => x)
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom 0 i) from hx.symm ▸ N) := by
  subst x
  rfl

set_option maxHeartbeats 1000000 in
/-- The old angles enter through the genuine cover and may change patches.
The two diagonal identities use distinct witness indices a and b. -/
theorem S_9_12_actual_leg_windows_v1_v1 (hPair : T_9_12_actual_comparison_pair_v1) :
    T_9_12_actual_leg_windows_v1 := by
  intro Lam ι κ α₀ β₀ _ _ O1 O2 h g oldS oldT L hO1 hO2 hL C D
  have ho := hL.1
  have hi := hL.2.1
  have refO := hL.2.2.1
  have refI := hL.2.2.2.1
  obtain ⟨_,_,an₁,an₂,_,_,hb,gb,hh,hg,_,_,hr,hs,h0,g0,hc,hd,mc,md,
      p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,hRefR,hRefS,hR,hS,hW,hZ,
      units,isoR,isoS,hUR,hUS,hLT,hLT'⟩ := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨by rw [← hb,h0],by rw [← gb,g0],an₁,an₂,h0,g0,hc,hd,mc,md,
    p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,hRefR,hRefS,hR,hS,hW,hZ,
    units,isoR,isoS,hUR,hUS,hLT,hLT',?_⟩
  intro s t z
  obtain ⟨a,u,pu,hu,huR,la⟩ := chooseLabel ho hR hRefR s t z
  let i := outer a
  obtain ⟨s',t',z',m⟩ := image hh i u
  obtain ⟨b,v,pv,hv,hvS,lb⟩ := chooseLabel hi hS hRefS s' t' z'
  let j := mid b
  have hm : AtlasMapsTo L.srcObj.OY L.srcObj.phiY L.tgtObj.OY L.tgtObj.phiY
      L.cTo.affHom.Vsrc L.cTo.affHom.f
      (L.srcObj.Q 0 (L.srcObj.modPatch i).1 (L.srcObj.modPatch i).2 u)
      (L.tgtObj.Q 0 (L.tgtObj.modPatch j).1 (L.tgtObj.modPatch j).2 v) := by
    obtain ⟨q,hq,hq',e⟩ := m
    exact ⟨q,hq,hq',ar_atlasSame_trans (h2b_at hi) e
      ((h2b_cal hi).1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ pv)⟩
  have hc' := (fixedMark L.tgtObj h0 L.N2 (fun {_} N =>
    IsRootedOpPhysicalComparisonV1 L.srcObj L.tgtObj 1 (fun _ => 1) id id L.cTo L.N1 N)).mp hc
  have hd' := (fixedMark L.srcObj g0 L.N1 (fun {_} N =>
    IsRootedOpPhysicalComparisonV1 L.tgtObj L.srcObj 1 (fun _ => 1) id id L.cFrom L.N2 N)).mp hd
  have mc' := (fixedMark L.tgtObj h0 L.N2 (fun {_} N =>
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cTo.affHom) (k := L.cTo.kOp) L.N1 N,
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cTo.FMod)).mp mc
  have md' := (fixedMark L.srcObj g0 L.N1 (fun {_} N =>
    ∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cFrom.affHom) (k := L.cFrom.kOp) L.N2 N,
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cFrom.FMod)).mp md
  obtain ⟨phase,fw,bw⟩ := hPair (c := L.cTo) (d := L.cFrom) L.N1 L.N2 h0 g0 W Z
    ho hi hh hg hr hs hc' hd' mc' md' hW hZ i j u v hu hv hm
  have fw' := (fixedMark L.tgtObj h0 L.N2 (fun {_} N =>
    h912ActualModuleArrowV1 L.srcObj L.tgtObj L.cTo L.N1 N i j u v)).mpr fw
  have bw' := (fixedMark L.srcObj g0 L.N1 (fun {_} N =>
    h912ActualModuleArrowV1 L.tgtObj L.srcObj L.cFrom L.N2 N j i v u)).mpr bw
  have roots := rootLabels hO1 ho refO oldS s t z i u hu pu
  exact ⟨a,b,u,v,pu,la,lb,phase,fw',bw',
    diagonal hR _ _ rfl isoR a u huR,diagonal hS _ _ rfl isoS b v hvS,
    roots.1,roots.2,rootLabels hO2 hi refI oldT _ _ v j v hv (eqPoint _ _ _)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
