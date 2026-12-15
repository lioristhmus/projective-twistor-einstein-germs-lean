module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem flat_const_mul {g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {f : F1ConeCoverIdx → F1QuadricPt → ℂ} (hf : f1IsConeLocalSystemIso g₁ g₂ f)
    {c : ℂ} (hc : c ≠ 0) :
    f1IsConeLocalSystemIso g₁ g₂ (fun I z => c * f I z) := by
  refine ⟨?_,fun I z hz => mul_ne_zero hc (hf.2.1 I z hz),?_⟩
  · intro I z hz
    obtain ⟨r,hr,he⟩ := hf.1 I z hz
    exact ⟨r,hr,fun w hw hd => congrArg (fun t => c*t) (he w hw hd)⟩
  · intro I J z hz
    change (c * f I z) * g₂ I J z = g₁ I J z * (c * f J z)
    rw [mul_assoc,hf.2.2 I J z hz]
    ring

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1,p.1.2] : H3ModQ) ∈ V} := by
  ext p
  rcases p with ⟨⟨u,v⟩,t⟩
  constructor
  · intro h
    exact ⟨hDom _ h.1 t h.2,h.1⟩
  · rintro ⟨h,hq⟩
    exact ⟨hq,((hStd.1 i).2 _ h).1⟩

private lemma h4a_p1p1_dom_isOpen (σ τ : P1P1Chart) :
    IsOpen {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  have h1 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} := by
    by_cases h : σ.1 = τ.1
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → p.1.1 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.1) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} := by
    by_cases h : σ.2 = τ.2
    · convert isOpen_univ; ext p; simp [h]
    · have hEq : {p : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → p.1.2 ≠ 0} =
          (fun p : (ℂ × ℂ) × ℂ => p.1.2) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext p; simp [h]
      rw [hEq]
      exact isOpen_ne.preimage (continuous_snd.comp continuous_fst)
  exact h1.inter h2

private lemma h4a_p1p1_continuousOn (σ τ : P1P1Chart) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2))
      {p : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → p.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → p.1.2 ≠ 0)} := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.1) := continuous_fst.comp continuous_fst
    by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.1 h
  · have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => p.1.2) := continuous_snd.comp continuous_fst
    by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact hc.continuousOn
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact hc.continuousOn.inv₀ fun p hp => hp.2 h

private lemma h4a_opModGen0_isAnalytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun k hk _ _ => by simp [opModGen0, show k ≠ 0 by omega],
    hOW.preimage (Continuous.prodMk
      (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
        ((continuous_apply 1).comp continuous_fst)) continuous_snd),
    fun _ hpt c hc => (hCW _ hpt).2 c hc,
    fun _ hpt => (hCW _ hpt).1,
    fun r => ?_, fun K _ _ => ?_⟩
  · cases r with
    | zero =>
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        have hp : h3ModPiece (opModToH3Form 0 opModGen0) (r + 1) = fun _ => (0 : ℂ) := by
          funext pt; simp [h3ModPiece, opModToH3Form, opModGen0, hne]
        rw [hp]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => ?_⟩
    cases r with
    | zero => simp [opModToH3Form, opModGen0]
    | succ r =>
        have hne : (-1 : ℤ) + -(r : ℤ) ≠ 0 := by omega
        simp [opModToH3Form, opModGen0, hne]

private theorem endpoint_module_overlaps
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hLocal : h4HasLocalSkyModuleDataV1 O x) :
    ∀ i j, OpModOvPair O x i j (opModDomOv O x j i) (opModDomOv O x i j) := by
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  obtain ⟨hSky,hCov,hStd⟩ := hAt x (mem_of_mem_nhds hW)
  have hAtlas : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let χ (i j : ι) (p : (ℂ × ℂ) × ℂ) :=
    (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,p.2)
  let G (i j : ι) := {p : (ℂ × ℂ) × ℂ |
    ((O.modPatch i).1 ≠ (O.modPatch j).1 → p.1.1 ≠ 0) ∧
    ((O.modPatch i).2 ≠ (O.modPatch j).2 → p.1.2 ≠ 0)}
  have hGeom (i j : ι) :
      opModDomOv O x i j = (O.modDom x i ∩ G i j) ∩ χ i j ⁻¹' O.modDom x j := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.2.2.2.2⟩
    · intro hp
      let σ := O.modPatch i
      let τ := O.modPatch j
      have hp₀ := (hStd.2.1 i p.1 p.2).mp hp.1.1
      have hp₁ := (hStd.2.1 j (p1p1Coord σ τ p.1) p.2).mp hp.2
      have hP : P1P1Same σ.1 σ.2 p.1 τ.1 τ.2 (p1p1Coord σ τ p.1) := by
        constructor
        · by_cases he : σ.1 = τ.1
          · exact Or.inl ⟨he,by simp [p1p1Coord,p1FactorCoord,he]⟩
          · exact Or.inr ⟨he,hp.1.2.1 he,by simp [p1p1Coord,p1FactorCoord,he]⟩
        · by_cases he : σ.2 = τ.2
          · exact Or.inl ⟨he,by simp [p1p1Coord,p1FactorCoord,he]⟩
          · exact Or.inr ⟨he,hp.1.2.2 he,by simp [p1p1Coord,p1FactorCoord,he]⟩
      have hSame := hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 (p1p1Coord σ τ p.1) hP
      have hj := (hAtlas.2.2.2.2.2.2.1 _ _ j _ hSame.1
        (by simpa only [AtlasInChart,hSame.2] using hp₁.2)).1
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2,hp₀.2,hj,
        (hCov σ.1 σ.2 p.1 p.2 hp₀.1).2.1 i j hp₀.2 hj,hp.2⟩
  have hOp (i j : ι) : IsOpen (opModDomOv O x i j) := by
    rw [hGeom]
    have hg : IsOpen (G i j) := h4a_p1p1_dom_isOpen _ _
    have hcon : ContinuousOn (χ i j) (G i j) := h4a_p1p1_continuousOn _ _
    exact ((hStd.1 i).1.inter hg).inter
      (hcon.isOpen_inter_preimage hg (hStd.1 j).1) |> fun h => by
        convert h using 1
        ext p; simp only [Set.mem_inter_iff,Set.mem_preimage]; tauto
  have hCon (i j : ι) : ∀ p ∈ opModDomOv O x i j,
      p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ opModDomOv O x i j := by
    rw [hGeom]
    intro p hp
    refine ⟨((hStd.1 i).2 p hp.1.1).1,fun c hc => ?_⟩
    exact ⟨⟨((hStd.1 i).2 p hp.1.1).2 c hc,hp.1.2⟩,
      ((hStd.1 j).2 _ hp.2).2 c hc⟩
  have hReverse (i j : ι) : ∀ p ∈ opModDomOv O x i j, χ i j p ∈ opModDomOv O x j i := by
    rw [hGeom i j,hGeom j i]
    intro p hp
    let σ := O.modPatch i
    let τ := O.modPatch j
    have hinv (a b : Bool) (z : ℂ) :
        p1FactorCoord b a (p1FactorCoord a b z) = z := by
      cases a <;> cases b <;> simp [p1FactorCoord]
    have hInv : χ j i (χ i j p) = p :=
      Prod.ext (Prod.ext (hinv σ.1 τ.1 p.1.1) (hinv σ.2 τ.2 p.1.2)) rfl
    refine ⟨⟨hp.2,?_⟩,?_⟩
    · constructor
      · intro he
        have he' : σ.1 ≠ τ.1 := Ne.symm he
        simpa [χ,σ,τ,p1p1Coord,p1FactorCoord,he'] using inv_ne_zero (hp.1.2.1 he')
      · intro he
        have he' : σ.2 ≠ τ.2 := Ne.symm he
        simpa [χ,σ,τ,p1p1Coord,p1FactorCoord,he'] using inv_ne_zero (hp.1.2.2 he')
    · change χ j i (χ i j p) ∈ O.modDom x i
      rw [hInv]; exact hp.1.1
  intro i j
  exact ⟨hOp j i,hCon j i,Subset.rfl,hOp i j,hCon i j,Subset.rfl,hReverse i j⟩

private theorem root_analytic_from_tau {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {x : MPt} (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLocal : h4HasLocalSkyModuleDataV1 O x) (i j : ι) :
    AnalyticOnNhd ℂ (fun q : H3ModQ => O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1))
      {q | ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x i j} := by
  have hPair := endpoint_module_overlaps hO hLocal i j
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  have hStd := (hAt x (mem_of_mem_nhds hW)).2.2
  have hGen := h4a_opModGen0_isAnalytic hPair.1 hPair.2.1
  have hAnalytic := (hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    i j _ _ hPair).2.2.2 0 _ hGen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPrin,_,_⟩ := hStd
  let a : H3ModPt → ℂ := h3ModPiece (opModToH3Form 0 (O.tauMod x i j opModGen0)) 0
  let z : H3ModQ → H3ModPt := fun q => (q,1)
  let D : Set H3ModQ := {q | ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O x i j}
  have ho : IsOpen D := hPair.2.2.2.1.preimage
    (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  have he (q : H3ModQ) (hq : q ∈ D) :
      a (z q) = O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1) := by
    simpa only [a,z,h3ModPiece,opModToH3Form,Nat.cast_zero,sub_zero,opModPrincipal]
      using hPrin i j (q 0,q 1) 1 hq
  intro q hq
  have hz : AnalyticAt ℂ z q := analyticAt_id.prod analyticAt_const
  have ha : AnalyticAt ℂ a (z q) := (hAnalytic.2.2.2.2.1 0).1 (z q) hq
  exact (ha.comp hz).congr (Filter.Eventually.mono (ho.mem_nhds hq) he)

private theorem canonical_near_zero {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4EndpointCanonicalRootFactorsV1 O x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hMod,_⟩ := hO
  obtain ⟨W,hW,_,_,_,hPair,_,_,_,hBn,_,hB,_⟩ := hMod
  filter_upwards [hW] with x hx
  constructor
  · intro i j q hq
    have h := hPair i j (O.modPatch i).1 (O.modPatch i).2 x hx (q 0,q 1)
      hq.2.2.2.1 hq.2.2.2.2.1
    exact ⟨h.2.2.1,(hBn i j).2 x hx,h.2.2.2⟩
  · intro i j k _q _hq
    exact hB i j k x hx

private theorem canonical_labelled_endpoint
    {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {retained : B → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x retained) (s : B)
    (hCover : ∀ i (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ (O s).modDom (x s) i →
      ∃ u, A.index u = i ∧ s ∈ A.X u ∧ q ∈ A.V u) :
    h4EndpointCanonicalRootFactorsV1 (O s) (x s) := by
  let Q := O s
  let y := x s
  let μ (i j : ι) (q : H3ModQ) : H3ModQ :=
    let p := p1p1Coord (Q.modPatch i) (Q.modPatch j) (q 0,q 1)
    ![p.1,p.2]
  let edge (i j : ι) (q : H3ModQ) := ((q 0,q 1),(1 : ℂ)) ∈ opModDomOv Q y i j
  have eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
    funext i
    fin_cases i <;> rfl
  have μcomp (i j k : ι) (q : H3ModQ) : μ j k (μ i j q) = μ i k q := by
    have hc (a b c : Bool) (z : ℂ) :
        p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z := by
      cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
    ext r; fin_cases r
    · exact hc _ _ _ _
    · exact hc _ _ _ _
  have hUse {i j : ι} {q : H3ModQ} (h : edge i j q) {u v : α}
      (hi : A.index u = i) (hj : A.index v = j)
      (hu : s ∈ A.X u) (hv : s ∈ A.X v) (hq : q ∈ A.V u) (hw : μ i j q ∈ A.V v) :
      let r := Q.rootTrans i j y (Q.modPatch i).1 (Q.modPatch i).2 (q 0,q 1)
      let r₂ := Q.rootSquareId i j y (Q.modPatch i).1 (Q.modPatch i).2 (q 0,q 1)
      let b := Q.baseCanonFactor i j y
      r ^ 2 = r₂ ∧ b * (A.line u).frame.baseFrame s = (A.line v).frame.baseFrame s ∧
        Q.totalCanonCocycle i j y (Q.modPatch i).1 (Q.modPatch i).2 (q 0,q 1) = r₂ * b := by
    subst i
    subst j
    have hh := A.square u v s ⟨hu,hv⟩ ((q 0,q 1),(1 : ℂ)) h
    obtain ⟨hSq,_,hBase,hTot⟩ := hh (by simpa only [eta] using hq) hw
    exact ⟨hSq,hBase,hTot⟩
  constructor
  · intro i j q hq
    obtain ⟨u,hi,hu,hqu⟩ := hCover i q hq.1
    obtain ⟨v,hj,hv,hqv⟩ := hCover j (μ i j q) hq.2.2.2.2.2.2
    obtain ⟨hSr,hBr,hT⟩ := hUse hq hi hj hu hv hqu hqv
    refine ⟨hSr,?_,hT⟩
    intro hB
    exact (A.line v).frame.baseFrame_ne s hv (by rw [← hBr,hB,zero_mul])
  · intro i j k q hq
    have hij : edge i j q := hq.1.1
    have hik : edge i k q := hq.1.2
    have hjk : edge j k (μ i j q) := hq.2.2.2.2.2.2.2
    obtain ⟨u,hi,hu,hqu⟩ := hCover i q hij.1
    obtain ⟨v,hj,hv,hqv⟩ := hCover j (μ i j q) hij.2.2.2.2.2.2
    obtain ⟨w,hk,hw,hqw⟩ := hCover k (μ i k q) hik.2.2.2.2.2.2
    have hB₁ := (hUse hij hi hj hu hv hqu hqv).2.1
    have hB₂ := (hUse hjk hj hk hv hw hqv (by rwa [μcomp])).2.1
    have hB₃ := (hUse hik hi hk hu hw hqu hqw).2.1
    apply mul_right_cancel₀ ((A.line u).frame.baseFrame_ne s hu)
    change (Q.baseCanonFactor i j y * Q.baseCanonFactor j k y) *
      (A.line u).frame.baseFrame s = Q.baseCanonFactor i k y * (A.line u).frame.baseFrame s
    rw [mul_comm (Q.baseCanonFactor i j y),mul_assoc,hB₁,hB₂,hB₃]

theorem S_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1_v1
    (hSlice : T_h_1_slit_moving_point_pullback_v1) :
    T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1 := by
  refine ⟨canonical_near_zero,?_⟩
  intro k ι V E U C α β fι fV fE fU fC fα fβ a Tin R D L O sites B s hs Q x hLocal hInput
  have hCanon : h4EndpointCanonicalRootFactorsV1 Q x := by
    rcases hInput with h | h
    · exact h
    · exact canonical_labelled_endpoint B.rootAtlas s h
  let I₀ : F1ConeCoverIdx := ((false,false),false)
  have href : f1CalibratedConePt ∈ f1SkyConeSlitDom I₀ := by
    norm_num [I₀,f1SkyConeSlitDom,f1SkyConeSet,f1CalibratedConePt,f1SkyConeSlot,f1SlitPlane]
  have hCov (l m : Bool) (z : ℂ × ℂ) :
      ∃ (a : α) (q : H3ModQ), s ∈ B.rootAtlas.X a ∧ q ∈ B.rootAtlas.V a ∧
        P1P1Same l m z (Q.modPatch (B.rootAtlas.index a)).1 (Q.modPatch (B.rootAtlas.index a)).2 (q 0,q 1) := by
    obtain ⟨i,q,hP,hq⟩ := B.whole_sky s hs l m z
    obtain ⟨b,hi,hb⟩ := B.rootCore_covers i (s,q) hq
    obtain ⟨_,hX,hV⟩ := B.rootCore_actual b hb
    exact ⟨b,q,hX,hV,hi.symm ▸ hP⟩
  have hAct : ∃ a, s ∈ B.rootAtlas.X a := by
    obtain ⟨a,_,h,_,_⟩ := hCov false false (0,0)
    exact ⟨a,h⟩
  have hFlat := B.rootAtlas.flat_iso s hAct
  have hRef := hFlat.2.1 I₀ f1CalibratedConePt href
  obtain ⟨lo,_hi,hlo,_,bounds⟩ := B.coneVector_margins
  have hE : Q.coneFrame x ≠ 0 := by
    intro he
    have h := (bounds s hs).1
    change lo ≤ ‖Q.coneFrame x‖ at h
    rw [he,norm_zero] at h
    exact (not_le_of_gt hlo) h
  let c := Q.coneFrame x / B.rootAtlas.flat s I₀ f1CalibratedConePt
  have hc : c ≠ 0 := div_ne_zero hE hRef
  obtain ⟨C₀,hi,hX,hV,hStd,hf,hline,hSq,hBase,hModel⟩ :=
    hSlice B.rootAtlas (Set.univ : Set MPt) (fun _ => s) isOpen_univ analyticOnNhd_const
  let C₁ := { C₀ with
    flat := fun _ I z => c * B.rootAtlas.flat s I z
    flat_iso := fun _ _ => flat_const_mul hFlat hc }
  have hX' (a : α) (t : MPt) : t ∈ C₀.X a ↔ s ∈ B.rootAtlas.X a := by
    rw [hX]
    exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  let K : H4OriginalRootAtEndpointV1 (α := α) Q x :=
    { keep := fun t i q => t ∈ (Set.univ : Set MPt) ∧ (s,q) ∈ B.labelledCore i
      atlas := C₁
      cover := by
        intro l m z
        obtain ⟨a,q,ha,hq,he⟩ := hCov l m z
        refine ⟨a,q,(hX' a 0).mpr ha,(hV a).symm ▸ hq,?_⟩
        change P1P1Same l m z (Q.modPatch (C₀.index a)).1 (Q.modPatch (C₀.index a)).2 (q 0,q 1)
        rw [hi]
        exact he
      standard := by
        intro a ha W hWo hW
        obtain ⟨q,r,z,phase,st,inv,hChosen⟩ := B.atlas_standard a s ((hX' a 0).mp ha)
        have hW' : W ⊆ B.rootAtlas.V a := (hV a ▸ hW)
        have hCone := chosen_cone_module_eq (B.locally_standard s (B.pointCore_subset hs))
          (fun q hq => hChosen.2.2.2.2.2.1 q (hW' hq))
        have hLaws := hChosen.2.2.2.2.2.2.2.2.2.2.2.2 W hWo hW'
        dsimp only at hLaws
        rw [← hCone] at hLaws
        change (∀ v, _ → opModIsAnalytic 0 (h1SymbolCone W) (C₀.standard a 0 v)) ∧ _
        rw [hStd]
        exact ⟨fun v hv => (hLaws.2.2.2.1 0 v hv).1,
          fun c v hv => (hLaws.2.2.1 0 c v hv).1,
          fun v w hv hw he => (hLaws.1 0 v w hv hw he).1⟩
      rootAnalytic := root_analytic_from_tau (B.fibre s.1 (B.pointParent_subset (B.pointCore_subset hs)).1) hLocal
      canonical := hCanon.1
      canonicalBase := hCanon.2
      reference := by
        change c * B.rootAtlas.flat s I₀ f1CalibratedConePt = Q.coneFrame x
        exact div_mul_cancel₀ _ hRef }
  refine ⟨K,hi,hX',hV,fun a t => congrFun (congrFun hStd a) t,hline,hSq,hBase,?_,?_⟩
  · intro t I z
    unfold h1ProjectiveFlatReadV1
    change c * B.rootAtlas.flat s I z / (c * B.rootAtlas.flat s I₀ f1CalibratedConePt) =
      B.rootAtlas.flat s I z / B.rootAtlas.flat s I₀ f1CalibratedConePt
    field_simp [hc,hRef]
  · intro a t ht p hp
    exact hModel a t ht p hp

end ProjectiveTwistorEinsteinGerms.Cards

end
