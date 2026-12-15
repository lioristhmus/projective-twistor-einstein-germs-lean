module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_root_match_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

section Endpoint
variable {ι α γ : Type} [Fintype α] [Fintype γ]
  {Λ : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}

private lemma calAt (ho : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  ho.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma skyAtZero (ho : IsIndependentOperatorObjectV2 Λ O) :
    h4HasLocalSkyModuleDataV1 O 0 := by
  have hm : OpIsLocallyStandardModuleV2 O := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨D,hd,od,cov⟩ := ho.2.2.2.2.2.2.2.2.1
  obtain ⟨A,ha,hol⟩ := (calAt ho).1.2.2.1
  obtain ⟨M,hm,om,loc,_⟩ := hm
  obtain ⟨U,sub,op,hu⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem ha (calAt ho).1.2.2.2)
  exact ⟨D ∩ M ∩ U, inter_mem (inter_mem hd hm) (op.mem_nhds hu),
    (od.inter om).inter op, fun a b y hy => hol a b y ⟨(sub hy.1.2).1,hy.2⟩,
    fun y hy => ⟨(sub hy.2).2,cov y hy.1.1,loc y hy.1.2⟩⟩

private lemma localAt (hs : h4HasLocalSkyModuleDataV1 O x) :
    OpIsLocallyStandardModuleAtV2 O x := by
  obtain ⟨W,hw,_,_,loc⟩ := hs
  exact (loc x (mem_of_mem_nhds hw)).2.2

private lemma sameCoord (i : Bool × Bool) (z : ℂ × ℂ) : p1p1Coord i i z = z := by
  ext <;> simp [p1p1Coord,p1FactorCoord]

private lemma selfOverlap (hs : h4HasLocalSkyModuleDataV1 O x) {i : ι}
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ O.modDom x i) : p ∈ opModDomOv O x i i := by
  have hi := ((localAt hs).2.1 i p.1 p.2).mp hp
  obtain ⟨W,hw,_,_,loc⟩ := hs
  have ray := (loc x (mem_of_mem_nhds hw)).2.1
  exact ⟨hp,fun h => (h rfl).elim, fun h => (h rfl).elim,hi.2,hi.2,
    (ray _ _ p.1 p.2 hi.1).2.1 i i hi.2 hi.2,by rw [sameCoord]; exact hp⟩

private lemma diagonalRoot (ho : IsIndependentOperatorObjectV2 Λ O)
    (hs : h4HasLocalSkyModuleDataV1 O x) {i : ι} {p : (ℂ × ℂ) × ℂ}
    (hp : p ∈ O.modDom x i) :
    O.rootTrans i i x (O.modPatch i).1 (O.modPatch i).2 p.1 = 1 := by
  have m := localAt hs
  have h := m.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i i p (selfOverlap hs hp)
  have hn := (m.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i p hp).2
  have hat : IsHoloAtlas 5 O.UY O.OY O.phiY := (calAt ho).1.1
  have hi := ((m.2.1 i p.1 p.2).mp hp).2
  let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i
  have hy : y ∈ O.UY i := ((hat.2.1 i _).2 (hat.2.2.2.2.1 _ i hi))
  have hc : O.cY i i y = 1 := (calAt ho).1.2.1.1.2.1 i _ hy
  dsimp only at h
  rw [sameCoord,hc,one_mul] at h
  exact mul_right_cancel₀ hn (by simpa using h.symm)

-- Only equality on the actual conic test is used here.
private lemma diagonalTau (hs : h4HasLocalSkyModuleDataV1 O x) {i : ι}
    {W : Set ((ℂ × ℂ) × ℂ)} {U : Set F1PhasePt}
    (L : OpModDomLiftsInto O x i U W) {v : OpModSec} (hv : opModIsAnalytic 0 W v) :
    opModIsAnalytic 0 W (O.tauMod x i i v) ∧ opModEqOn W (O.tauMod x i i v) v := by
  have h : W ⊆ opModDomOv O x i i := fun _ hp => selfOverlap hs (L.2.2.2.2.2.1 hp)
  have pair : OpModOvPair O x i i W W :=
    ⟨L.2.2.2.1,L.2.2.2.2.1,h,L.2.2.2.1,L.2.2.2.2.1,h,fun p hp => by rwa [sameCoord]⟩
  have m := localAt hs
  exact ⟨(m.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i W W pair).2.2.2 0 v hv,
    m.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i W 0 v pair hv⟩

private abbrev fullInc (O : IndependentOperatorTuple ι) (x : MPt) :
    MPt → ι → H3ModQ → Prop :=
  fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x i

private abbrev Slice (O : IndependentOperatorTuple ι) (x : MPt) (γ : Type) [Fintype γ] :=
  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ => x) (fullInc O x)

private def Matching (A : H4OriginalRootAtEndpointV1 (α := α) O x) (B : Slice O x γ) : Prop :=
  B.flat x = A.atlas.flat x ∧
  ∀ a, x ∈ A.atlas.X a → (A.atlas.V a).Nonempty →
    ∃ b, B.index b = A.atlas.index a ∧ x ∈ B.X b ∧ B.V b = A.atlas.V a ∧
      (∀ q ∈ A.atlas.V a, (B.line b).frame.line (x,q) 1 = (A.atlas.line a).frame.line (x,q) 1) ∧
      ∀ (V : Set H3ModQ) (U : Set F1PhasePt), IsOpen V → V ⊆ A.atlas.V a →
        OpModDomLiftsInto O x (A.atlas.index a) U (h1SymbolCone V) →
        ∀ v : H1SymbolSection (h1SymbolCone V),
          opModEqOn (h1SymbolCone V) (B.standard b x v.val) (A.atlas.standard a x v.val)

-- The operator chart has not changed. Both intersections in the
-- definition of the inverse on representatives therefore do nothing.
private lemma sameGerm {i j : ι} (hij : i = j) {p : (ℂ × ℂ) × ℂ}
    (A : H1RootGermV1 O x i p ≃ ℂ) (B : H1RootGermV1 O x j p ≃ ℂ) (hm : HEq A B) :
    ∃ e : H1RootGermV1 O x i p ≃ H1RootGermV1 O x j p,
      (∀ v, A v = B (e v)) ∧
      (∀ v : H1RootGermRepV1 O x i p,
        ∃ L : OpModDomLiftsInto O x j v.U v.W,
          e (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,L,v.at_point,v.rep⟩) ∧
      ∀ v : H1RootGermRepV1 O x j p,
        let U := v.U ∩ O.UOp i
        let W := v.W ∩ O.modDom x i
        ∃ (L : OpModDomLiftsInto O x i U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
          e.symm (Quot.mk _ v) = Quot.mk _ ⟨U,W,L,hW,⟨v.rep.val,hv⟩⟩ := by
  subst j
  have h := eq_of_heq hm
  subst B
  refine ⟨Equiv.refl _,fun _ => rfl,fun v => ⟨v.lift,rfl⟩,?_⟩
  intro v
  dsimp only
  rw [inter_eq_self_of_subset_left v.lift.2.2.1,inter_eq_self_of_subset_left v.lift.2.2.2.2.2.1]
  exact ⟨v.lift,v.at_point,v.rep.property,rfl⟩

-- Keep every active incidence label, so that the old diagonal labels
-- remain available without choosing new angular domains.
private lemma activeSlice (pull : T_h_1_slit_moving_point_pullback_v1)
    {r : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) r)
    (hfull : ∀ i q, fullInc O x 0 i q → r 0 i q) :
    ∃ (δ : Type) (fd : Fintype δ), let _ := fd
    ∃ (N : Slice O x δ) (old : δ → α),
      (∀ b, C.index (old b) = N.index b) ∧
      (∀ s, N.flat s = C.flat 0) ∧ h4SameOriginalRootSliceV1 C N old ∧
      ∀ a, (0 : MPt) ∈ C.X a → ∃ b, old b = a ∧ x ∈ N.X b ∧ N.V b = C.V a ∧
        ∀ q, (N.line b).frame.line (x,q) = (C.line a).frame.line (0,q) := by
  obtain ⟨B,hi,hX,hV,hstd,hflat,hl,hsq,hbf,hM⟩ :=
    pull C (univ : Set MPt) (fun _ => (0 : MPt)) isOpen_univ
      (fun _ _ => analyticAt_const)
  let δ := {a : α // (0 : MPt) ∈ C.X a}
  let fd : Fintype δ := Fintype.ofFinite δ
  let N : Slice O x δ := {
    index := fun b => B.index b.val
    X := fun b => B.X b.val
    V := fun b => B.V b.val
    open_base := fun b => B.open_base b.val
    open_angle := fun b => B.open_angle b.val
    standard := fun b => B.standard b.val
    line := fun b => B.line b.val
    lift := fun b => B.lift b.val
    cover := by
      intro s i q hq
      obtain ⟨a,hidx,hx,hv⟩ := B.cover s i q ⟨mem_univ _,hfull i q hq⟩
      have ha : (0 : MPt) ∈ C.X a := by
        rw [hX a] at hx
        exact hx.2
      exact ⟨⟨a,ha⟩,hidx,hx,hv⟩
    flat := B.flat
    flat_iso := by
      rintro s ⟨a,ha⟩
      exact B.flat_iso s ⟨a.val,ha⟩
    square := fun a b => B.square a.val b.val
    angular := fun a b => B.angular a.val b.val }
  have he (b : δ) (s : MPt) : N.standard b s = C.standard b.val 0 := by
    change B.standard b.val s = C.standard b.val 0
    rw [hstd]
  refine ⟨δ,fd,N,Subtype.val,fun b => (hi b.val).symm,?_,?_,?_⟩
  · intro s
    change B.flat s = C.flat 0
    rw [hflat]
    rfl
  · refine ⟨fun b => ⟨b.property,(hV b.val).subset⟩,he,
      fun b s q => hsq b.val s q,fun b s => hbf b.val s,?_⟩
    intro b s hb p hp
    have hp₀ : p ∈ h1SymbolCone (C.V b.val) := (hV b.val) ▸ (show p ∈ h1SymbolCone (B.V b.val) from hp)
    obtain ⟨e,hm,hf,hr⟩ := sameGerm (O := O) (x := x) (p := p) (hi b.val)
      ((N.line b).model s hb p hp) ((C.line b.val).model 0 b.property p hp₀)
      (hM b.val s hb p hp)
    refine ⟨b.property,hp₀,e,?_,hf,hr⟩
    intro v
    have hline : (N.line b).frame.line (s,h1ProjectiveAngleV1 p) =
        (C.line b.val).frame.line (0,h1ProjectiveAngleV1 p) := hl b.val s _
    unfold h1GermAngularReadV1
    rw [hline,hm v]
  · intro a ha
    refine ⟨⟨a,ha⟩,rfl,?_,hV a,fun q => hl a x q⟩
    change x ∈ B.X a
    rw [hX]
    exact ⟨mem_univ _,ha⟩

private lemma anglePair (q : H3ModQ) : h1ProjectiveAngleV1 ((q 0,q 1),1) = q := by
  ext i
  fin_cases i <;> rfl

private lemma endpoint [Fintype ι] (pull : T_h_1_slit_moving_point_pullback_v1)
    (inc : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (A : H4OriginalRootAtEndpointV1 (α := α) O x)
    (hx : x = 0) (ho : IsIndependentOperatorObjectV2 Λ O) (hs : h4HasLocalSkyModuleDataV1 O x) :
    ∃ (δ : Type) (fd : Fintype δ), let _ := fd
    ∃ N : Slice O x δ, j6eRootSliceAnchoredTo A N ∧ Matching A N := by
  subst x
  obtain ⟨C,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ :=
    inc (x := 0) (id : ι → ι) (fun _ => 0) A.atlas rfl ho hs
      A.standard A.rootAnalytic A.canonical A.canonicalBase
      (fun i q _ => A.cover (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1))
  have anchor : h4AnchoredEndpointRootV1 (C := A) id C := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨δ,fd,N,old,hi,hflat,hsame,hactive⟩ :=
    activeSlice pull C (fun i _ h => ⟨⟨i,rfl⟩,h⟩)
  let _ := fd
  refine ⟨δ,fd,N,⟨fun _ _ h => h,C,old,anchor,hi,hflat,hsame⟩,
    (hflat 0).trans (h₄ 0),?_⟩
  intro a ha hv
  let j := A.atlas.index a
  have dom (q : H3ModQ) (hq : q ∈ A.atlas.V a) : ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 j := by
    obtain ⟨_,L⟩ := A.atlas.lift a 0 ha
    exact L.2.2.2.2.2.1 ⟨(anglePair q).symm ▸ hq,one_ne_zero⟩
  have vEq : C.V (j,a) = A.atlas.V a := by
    rw [h₂]
    ext q
    change (((q 0,q 1),(1 : ℂ)) ∈ opModDomOv O 0 j j ∧
      h1ProjectiveAngleV1 (p1p1Coord (O.modPatch j) (O.modPatch j) (q 0,q 1),1) ∈ A.atlas.V a)
        ↔ q ∈ A.atlas.V a
    rw [sameCoord,anglePair]
    exact ⟨And.right, fun h => ⟨selfOverlap hs (dom q h),h⟩⟩
  have act : (0 : MPt) ∈ C.X (j,a) := (h₃ j a 0).mpr ⟨ha,vEq.symm ▸ hv⟩
  obtain ⟨b,hb,hx,hV,hl⟩ := hactive (j,a) act
  have hj : N.index b = j := (hi b).symm.trans (by rw [hb]; exact h₁ j a)
  refine ⟨b,hj,hx,hV.trans vEq,?_,?_⟩
  · intro q hq
    rw [hl]
    have hf := (h₅ j a 0 act q (vEq.symm ▸ hq)).1
    change (C.line (j,a)).frame.line (0,q) 1 =
      O.rootTrans j j 0 (O.modPatch j).1 (O.modPatch j).2 (q 0,q 1) *
        (A.atlas.line a).frame.line (0,h1ProjectiveAngleV1
          (p1p1Coord (O.modPatch j) (O.modPatch j) (q 0,q 1),1)) 1 at hf
    rwa [sameCoord,anglePair,diagonalRoot ho hs (dom q hq),one_mul] at hf
  · intro V U hVo sub L v d p hp
    obtain ⟨ht,he⟩ := diagonalTau hs L v.property
    have std := (A.standard a ha V hVo sub).2.2 _ _ ht v.property he
    rw [hsame.2.1 b 0,hb,h₆ j a 0 v.val d p.1 p.2]
    change A.atlas.standard a 0 (O.tauMod 0 j j v.val) d
      (p1p1Coord (O.modPatch j) (O.modPatch j) p.1) p.2 = _
    rw [sameCoord]
    exact std d p hp

end Endpoint

section Windows
variable {ι κ α γ σ τ : Type} [Fintype α] [Fintype γ] [Fintype σ] [Fintype τ]
  {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ} {x : MPt}

private lemma slitFormula {keep : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) keep)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    (flat : F1ConeCoverIdx → F1QuadricPt → ℂ)
    (I : F1ConeCoverIdx) (z : F1QuadricPt)
    {V : Set H3ModQ} {U : Set F1PhasePt}
    (L : OpModDomLiftsInto O x i U (h1SymbolCone V))
    (sub : V ⊆ A.V a) (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone V)
    (v : H1SymbolSection (h1SymbolCone V)) :
    let p := h1RootOpMarkV1 I z
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 A hx hi) x (mem_singleton _) flat I z
      ⟨sub hp.1,hp.2⟩ (Quot.mk _ ⟨U,_,L,hp,v⟩) =
      (A.line a).frame.line (x,h1ProjectiveAngleV1 p)
        (opModPrincipal 0 (A.standard a x v.val) p.1 p.2) *
          h1ProjectiveFlatReadV1 flat I z := by
  subst i
  let p := h1RootOpMarkV1 I z
  let w : H1RootGermRepV1 O x (A.index a) p := ⟨U,_,L,hp,v⟩
  have hsub : w.W ⊆ h1SymbolCone (A.V a) := fun _ h => ⟨sub h.1,h.2⟩
  change (A.line a).frame.line (x,h1ProjectiveAngleV1 p)
    ((A.line a).model x hx p ⟨sub hp.1,hp.2⟩ (Quot.mk _ w)) *
      h1ProjectiveFlatReadV1 flat I z = _
  rw [(A.line a).model_reads x hx p ⟨sub hp.1,hp.2⟩ w hsub]

private lemma sameRead (A : H4OriginalRootAtEndpointV1 (α := α) O x) (B : Slice O x γ)
    {a : α} {b : γ} {i : ι}
    (hx : x ∈ A.atlas.X a) (hy : x ∈ B.X b) (hi : A.atlas.index a = i) (hj : B.index b = i)
    (flat : F1ConeCoverIdx → F1QuadricPt → ℂ)
    (I : F1ConeCoverIdx) (z : F1QuadricPt)
    {V : Set H3ModQ} {U : Set F1PhasePt}
    (L : OpModDomLiftsInto O x i U (h1SymbolCone V))
    (sub : V ⊆ A.atlas.V a) (sub' : V ⊆ B.V b)
    (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone V)
    (v : H1SymbolSection (h1SymbolCone V))
    (hl : ∀ q ∈ A.atlas.V a, (B.line b).frame.line (x,q) 1 = (A.atlas.line a).frame.line (x,q) 1)
    (he : opModEqOn (h1SymbolCone V) (B.standard b x v.val) (A.atlas.standard a x v.val)) :
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 B hy hj) x (mem_singleton _) flat I z
       ⟨sub' hp.1,hp.2⟩ (Quot.mk _ ⟨U,_,L,hp,v⟩) =
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 A.atlas hx hi) x (mem_singleton _) flat I z
       ⟨sub hp.1,hp.2⟩ (Quot.mk _ ⟨U,_,L,hp,v⟩) := by
  let p := h1RootOpMarkV1 I z
  let q := h1ProjectiveAngleV1 p
  have hline (c : ℂ) : (B.line b).frame.line (x,q) c = (A.atlas.line a).frame.line (x,q) c := by
    have h := congrArg (fun t : ℂ => c • t) (hl q (sub hp.1))
    rw [← map_smul,← map_smul] at h
    simpa using h
  have hstd : opModPrincipal 0 (B.standard b x v.val) p.1 p.2 =
      opModPrincipal 0 (A.atlas.standard a x v.val) p.1 p.2 := he 0 p hp
  rw [slitFormula B hy hj flat I z L sub' hp v,slitFormula A.atlas hx hi flat I z L sub hp v]
  rw [hstd,hline]

private lemma retag {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {F : ι → κ → OpModSec → OpModSec}
    (A : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (B : H4OriginalRootAtEndpointV1 (α := γ) Q (h.base 0))
    {M : Slice O 0 σ} {N : Slice Q (h.base 0) τ}
    (hm : Matching A M) (hn : Matching B N)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) A.atlas B.atlas)
    (hr : h4GluedSliceWindowSlitMarkComparisonV1 R F) :
    ∃ S : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) M N,
      S.P = R.P ∧ S.window = R.window ∧ h4GluedSliceWindowSlitMarkComparisonV1 S F := by
  have hc : R.center ∈ R.window := Metric.mem_ball_self R.positive_radius
  obtain ⟨a,ha,hxs,hs,ls,es⟩ := hm.2 R.s R.source_base ⟨_,R.in_source hc⟩
  obtain ⟨b,hb,hxt,ht,lt,et⟩ := hn.2 R.t R.target_base ⟨_,R.in_target hc⟩
  let S : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) M N :=
    { P := R.P
      s := a
      t := b
      source_index := ha.trans R.source_index
      target_index := hb.trans R.target_index
      source_base := hxs
      target_base := hxt
      center := R.center
      radius := R.radius
      positive_radius := R.positive_radius
      in_parent := R.in_parent
      in_target := by rw [ht]; exact R.in_target
      in_source := by rw [hs]; exact R.in_source }
  refine ⟨S,rfl,rfl,?_,?_⟩
  · intro q hq
    obtain ⟨Vs,Vt,Us,Ut,os,ot,hqs,hqt,sub,rest,mt,ms,Ls,Lt⟩ := hr.1 q hq
    refine ⟨Vs,Vt,Us,Ut,os,ot,hqs,hqt,?_,rest,mt,ms,Ls,Lt⟩
    change Vs ⊆ R.P.source ∩ M.V a
    rwa [hs]
  · intro q hq Vs Vt os sub ot rest mt ms Us Ut Ls Lt Is It zs zt is' it' ps pt hps hpt h₁ h₂ v
    have subS : Vs ⊆ R.P.source ∩ A.atlas.V R.s := by rw [← hs]; exact sub
    have subT : Vt ⊆ B.atlas.V R.t := fun _ hy => R.in_target (rest hy)
    obtain ⟨hf,eqs⟩ :=
      hr.2 q hq Vs Vt os subS ot rest mt ms Us Ut Ls Lt Is It zs zt is' it' hps hpt h₁ h₂ v
    refine ⟨hf,?_⟩
    let w : H1SymbolSection (h1SymbolCone Vt) := ⟨F R.P.i R.P.j v.val,hf⟩
    have rs := sameRead A M R.source_base S.source_base R.source_index S.source_index
      (A.atlas.flat 0) Is zs Ls (fun _ hy => (subS hy).2) (fun _ hy => (sub hy).2)
      h₁ v ls (es Vs Us os (fun _ hy => (subS hy).2) (R.source_index ▸ Ls) v)
    have rt := sameRead B N R.target_base S.target_base R.target_index S.target_index
      (B.atlas.flat (h.base 0)) It zt Lt subT (fun _ hy => S.in_target (rest hy))
      h₂ w lt (et Vt Ut ot subT (R.target_index ▸ Lt) w)
    dsimp only
    rw [hm.1,hn.1,rs,rt]
    exact eqs

end Windows

/-- Use the original slit comparison on each of its windows. The extra
incidence labels extend coverage to every module chart, while the
diagonal labels read exactly the supplied semilinear map. -/
theorem S_9_12_moving_root_match_v1_v1
    (pull : T_h_1_slit_moving_point_pullback_v1)
    (inc : T_h_4c2c_moving_retained_incidence_root_atlas_v1) :
    T_9_12_moving_root_match_v1 := by
  intro Λ ι κ α γ _ _ _ _ O₁ O₂ ρ E φ ψ f oldS oldT hz h₁ h₂ hs h
  obtain ⟨σ,fs,Cs,as',ms⟩ := endpoint pull inc oldS rfl h₁ (skyAtZero h₁)
  obtain ⟨τ,ft,Ct,at',mt⟩ := endpoint pull inc oldT hz h₂ hs
  let _ := fs
  let _ := ft
  obtain ⟨aff,loc,src,tgt,op,unit,assoc,modu,ov,cone,cover,cov,marks⟩ := h
  refine ⟨σ,τ,fs,ft,Cs,Ct,as',at',aff,loc,src,tgt,op,unit,assoc,modu,ov,cone,?_⟩
  have tag (R : ↥cover) := retag oldS oldT ms mt R.val (marks R.val R.property)
  choose S hp hw hh using tag
  refine ⟨Finset.univ.image S,?_,?_⟩
  · intro a b z
    obtain ⟨r,hr,w,hsame,hwin⟩ := cov a b z
    let i : ↥cover := ⟨r,hr⟩
    refine ⟨S i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,w,?_,?_⟩
    · rw [hp i]
      exact hsame
    · rw [hw i]
      exact hwin
  · intro R hR
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
    exact hh i

end ProjectiveTwistorEinsteinGerms.Cards
end
