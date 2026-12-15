module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_standards_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_zero_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_overlaps_v1_projective_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

-- Fibrewise equality on an open cone transfers all parts of the
-- definition, including analyticity of the new representative itself.
private lemma fibre_congr {V : Set H3ModQ} {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) w v) :
    opModIsAnalytic d (h1SymbolCone V) w := by
  have h := hv.2
  rw [cone_eq] at h
  have eq (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      h3ModPiece (opModToH3Form d w) r p = h3ModPiece (opModToH3Form d v) r p :=
    he _ _ (conePt hp.1 hp.2)
  refine ⟨fun a ha p hp => (he a p hp).trans (hv.1 a ha p hp),?_⟩
  rw [cone_eq]
  refine ⟨h.1,h.2.1,h.2.2.1,fun r => ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((h.2.2.2.1 r).1 p hp).congr
      (Filter.eventually_of_mem (h.1.mem_nhds hp) fun x hx => (eq r x hx).symm)
  · intro p hp c hc
    rw [eq r _ (h.2.1 p hp c hc),eq r _ hp]
    exact (h.2.2.2.1 r).2 p hp c hc
  · intro K hK hs
    obtain ⟨M,A,hM,hA,hf⟩ := h.2.2.2.2 K hK hs
    refine ⟨M,A,hM,hA,fun r p hp => ?_⟩
    change ‖h3ModPiece (opModToH3Form d w) r p‖ ≤ _
    rw [eq r p (hs hp)]
    exact hf r p hp

private theorem composeMap {X Y Z : Set H3ModQ} {A B : OpModSec → OpModSec}
    (a : h912JoinedMapV1 X Y A) (b : h912JoinedMapV1 Y Z B) :
    h912JoinedMapV1 X Z (A ∘ B) :=
  ⟨fun d v h => a.1 d _ (b.1 d v h),
    fun d v w hv hw e => a.2 d _ _ (b.1 _ v hv) (b.1 _ w hw) (b.2 _ v w hv hw e)⟩

private theorem oldMap {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    (h : OpIsLocallyStandardModuleAtV2 O 0)
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X)) :
    h912JoinedMapV1 X Y (O.tauMod 0 i j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := h
  have t := hF _ _ _ _ hxy
  exact ⟨t.2.2.2,t.1⟩

-- A right inverse on representatives respects equality because the old
-- transition already has a sheaf-local left inverse.
private theorem invMap {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    {R : OpModSec → OpModSec}
    (h : OpIsLocallyStandardModuleAtV2 O 0)
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X))
    (hyx : OpModOvPair O 0 j i (h1SymbolCone X) (h1SymbolCone Y))
    (hR : ∀ l w, opModIsAnalytic l (h1SymbolCone X) w →
      opModIsAnalytic l (h1SymbolCone Y) (R w) ∧ opModEqOn (h1SymbolCone X) (O.tauMod 0 i j (R w)) w) :
    h912JoinedMapV1 Y X R := by
  have t := oldMap h hxy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi,_⟩ := h
  obtain ⟨G,hg⟩ := hi i j
  obtain ⟨congr,_,_,_,left,_⟩ := hg _ _ hxy hyx
  refine ⟨fun d v hv => (hR d v hv).1,?_⟩
  intro d v w hv hw eq
  obtain ⟨av,ev⟩ := hR d v hv
  obtain ⟨aw,ew⟩ := hR d w hw
  have e := congr d _ _ (t.1 d _ av) (t.1 d _ aw)
    (fun a x hx => (ev a x hx).trans ((eq a x hx).trans (ew a x hx).symm))
  exact fun a x hx => (left d _ av a x hx).symm.trans ((e a x hx).trans (left d _ aw a x hx))

private theorem mapAngle {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X)) :
    MapsTo (h912OldAngleV1 (O.modPatch i) (O.modPatch j)) X Y := by
  intro q hq
  exact (hxy.2.2.2.2.2.2 _ (conePt hq one_ne_zero)).1

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}

private theorem chartMap (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    h912JoinedMapV1 V1 V1 (I.iso p) ∧ h912JoinedMapV1 V1 V1 (I.isoInv p) ∧
    h912JoinedInverseV1 V1 (I.iso p) (I.isoInv p) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  obtain ⟨eq,_,_,an,inv,_⟩ := hl
  exact ⟨⟨fun d v hv => (an d v hv).1,fun d v w hv hw e => (eq d v w hv hw e).1⟩,
    ⟨fun d v hv => (an d v hv).2,fun d v w hv hw e => (eq d v w hv hw e).2⟩,
    fun d v hv => (inv d v hv).1⟩
end

set_option maxHeartbeats 1200000 in
private theorem oldWindow (zero : T_9_12_joined_zero_v1_projective_v1) (ang : T_9_12_old_module_angles_v1_projective_v1) :
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι},
    Thm912QuantizedBetaCoverV1Projective Can β F N W →
    ∀ {c d : α} {si sj : H1PassivePointV1 k} {qi rj : H3ModQ}
      {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
      (I : Thm912MovingModuleChartV1Projective F c si qi Bi Ui)
      (J : Thm912MovingModuleChartV1Projective F d sj rj Bj Uj)
      (p₀ : H1PassiveParameterV1 k) (q r : H3ModQ),
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let z := fun p : P => (p,(0 : MPt))
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := (Q p₀).modPatch i
    let τ := (Q p₀).modPatch j
    let ρ := h912OldAngleV1 σ τ
    let ρ' := h912OldAngleV1 τ σ
    let tr := fun p => (Q p).tauMod 0 i j
    let A := fun p v => I.iso (z p) (tr p (J.isoInv (z p) v))
    (z p₀,q) ∈ F.base.rootCore c → (z p₀,r) ∈ F.base.rootCore d →
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    z p₀ ∈ I.Ω → z p₀ ∈ J.Ω → q ∈ Metric.ball qi I.rV → r ∈ Metric.ball rj J.rV →
    ∃ (Ω : Set P) (U V : Set H3ModQ),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ MapsTo z Ω I.Ω ∧ MapsTo z Ω J.Ω ∧
      IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball qi I.rV ∧
      IsOpen V ∧ r ∈ V ∧ V ⊆ Metric.ball rj J.rV ∧
      (∀ Δ X Y, IsOpen Δ → Δ ⊆ Ω → IsOpen X → X ⊆ U → IsOpen Y → Y ⊆ V →
        (∀ p ∈ Δ, OpModOvPair (Q p) 0 i j (h1SymbolCone Y) (h1SymbolCone X)) →
        OpModOvPair (Q p₀) 0 i j (h1SymbolCone Y) (h1SymbolCone X) →
        h912JoinedOldV1 Δ X Y A) ∧
      ∀ Di ∈ 𝓝 q, ∀ Dj ∈ 𝓝 r,
      ∃ (X Y : Set H3ModQ) (R : P → OpModSec → OpModSec),
        let A' := fun p v => J.iso (z p) (R p (I.isoInv (z p) v))
        IsOpen X ∧ q ∈ X ∧ X ⊆ Di ∧ X ⊆ U ∧ IsOpen Y ∧ r ∈ Y ∧ Y ⊆ Dj ∧ Y ⊆ V ∧
        ρ '' X = Y ∧ MapsTo ρ' Y X ∧
        (∀ p ∈ Ω, OpModOvPair (Q p) 0 i j (h1SymbolCone Y) (h1SymbolCone X) ∧
          OpModOvPair (Q p) 0 j i (h1SymbolCone X) (h1SymbolCone Y) ∧
          h912JoinedInverseV1 Y (tr p) (R p) ∧ h912JoinedInverseV1 X (R p) (tr p) ∧
          h912JoinedInverseV1 Y (A p) (A' p) ∧ h912JoinedInverseV1 X (A' p) (A p)) ∧
        h912JoinedOldV1 Ω Y X A' := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover c d si sj qi rj
    Bi Bj Ui Uj I J p₀ q r P Q z i j σ τ ρ ρ' tr A hc hd same pi pj qi' rj'
  obtain ⟨er,Ω,U,V,Rv,o,pΩ,mi,mj,ou,qu,su,ov,rv,sv,⟨b,Ω₀,mo,over⟩,inv,_,_,reg⟩ :=
    zero cover I J p₀ q r hc hd same pi pj qi' rj'
  have localLaw (p) (hp : p ∈ Ω) : OpIsLocallyStandardModuleAtV2 (Q p) 0 :=
    F.base.locally_standard (z p) (F.base.rootParent_inside c (I.root (mi hp)))
  refine ⟨Ω,U,V,o,pΩ,mi,mj,ou,qu,su,ov,rv,sv,?_,?_⟩
  · intro Δ X Y _ sd ox sx oy sy pair at0
    refine ⟨fun p hp => composeMap (chartMap I (mi (sd hp)) ox (sx.trans su)).1
      (composeMap (oldMap (localLaw p (sd hp)) (pair p hp))
        (chartMap J (mj (sd hp)) oy (sy.trans sv)).2.1),?_⟩
    exact fun B ob sb => ((reg X Y ox sx oy sy (mapAngle at0)).2 B ob (sb.trans sd)).1
  · intro Di di Dj dj
    have h := ang F c d b σ τ Ω₀ U V over (z p₀) (mo pΩ) q qu
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,small⟩ := h
    obtain ⟨X,Y,ox,_,qx,sx,xi,e,oy,_,ry,sy,yj,m,n,old⟩ :=
      small Di di Dj (by rw [er]; exact dj)
    have law := reg X Y ox sx oy sy m
    refine ⟨X,Y,Rv,ox,qx,xi,sx,oy,er ▸ ry,yj,sy,e.symm,n,?_,?_,?_⟩
    · intro p hp
      have f := old.forward (z p) (mo hp)
      have g := old.backward (z p) (mo hp)
      have h := inv p hp _ _ f g
      have l := law.1 n p hp
      exact ⟨f,g,fun d v hv => (h.1 d v hv).2,fun d v hv => (h.2 d v hv).2,
        fun d v hv => (l.1 d v hv).2,fun d v hv => (l.2 d v hv).2⟩
    · intro p hp
      have f := old.forward (z p) (mo hp)
      have g := old.backward (z p) (mo hp)
      exact composeMap (chartMap J (mj hp) oy (sy.trans sv)).1
        (composeMap (invMap (localLaw p hp) f g (inv p hp _ _ f g).2)
          (chartMap I (mi hp) ox (sx.trans su)).2.1)
    · exact fun Δ od sd => (law.2 Δ od sd).2 n

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
/-- Use the auxiliary cover only to read the old transitions. Intersect
those products with the three actual mixed operator charts, restrict to
the marked section and cancel in the middle chart. Both readings of the
associator act on the same original direct transition. -/
theorem S_9_12_joined_standards_v1_projective_v1_v1
    (calcW : T_9_12_joined_calculus_v1)
    (zero : T_9_12_joined_zero_v1_projective_v1)
    (angles : T_9_12_old_module_angles_v1_projective_v1)
    (mix : T_9_12_mixed_overlaps_v1_projective_v1) :
    T_9_12_joined_standards_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D₀ L O sites Can β F N W cover c d si sj qi rj
    Bi Bj Ui Uj I J p₀ q r P Q z i j σ τ ρ ρ' tr A old ray hc hd same pi pj qi' rj'
    Ωi Ωj Ti Si Tj Sj χi χj Fi Gi Fj Gj hi hj pΩi pΩj qs rs f
  have mx := mix F p₀ c q hc
  obtain ⟨B,U,V,o,pB,mi,mj,ou,qu,su,ov,rv,sv,reg,pair⟩ :=
    oldWindow zero angles cover I J p₀ q r hc hd ((mx.1 d r).mp same) pi pj qi' rj'
  constructor
  · intro Di di Dj dj
    obtain ⟨X,Y,Rv,ox,qx,dx,xu,oy,ry,dy,yv,ex,back,laws,rev⟩ :=
      pair (Di ∩ Si) (inter_mem di (hi.source.mem_nhds qs))
        (Dj ∩ Sj) (inter_mem dj (hj.source.mem_nhds rs))
    let Ω := B ∩ (Ωi ∩ Ωj)
    have oΩ : IsOpen Ω := o.inter (hi.base.inter hj.base)
    have pΩ : p₀ ∈ Ω := ⟨pB,pΩi,pΩj⟩
    have iΩ : Ω ⊆ Ωi := fun _ hp => hp.2.1
    have jΩ : Ω ⊆ Ωj := fun _ hp => hp.2.2
    have xs : X ⊆ Si := fun _ h => (dx h).2
    have ys : Y ⊆ Sj := fun _ h => (dy h).2
    let A' := fun p v => J.iso (z p) (Rv p (I.isoInv (z p) v))
    have ar : h912JoinedOldV1 Ω Y X A' :=
      ⟨fun p hp => rev.1 p hp.1,fun Δ od sd => rev.2 Δ od (sd.trans inter_subset_left)⟩
    have af := reg Ω X Y oΩ inter_subset_left ox xu oy yv
      (fun p hp => (laws p hp.1).1) (laws p₀ pB).1
    have fw := (calcW (E := P)).2 hi hj oΩ iΩ jΩ ox xs oy ys af
    have bw := (calcW (E := P)).2 hj hi oΩ jΩ iΩ oy ys ox xs ar
    refine ⟨Ω,X,Y,Rv,oΩ,pΩ,iΩ,jΩ,fun _ hp => mi hp.1,fun _ hp => mj hp.1,
      ox,qx,fun _ h => (dx h).1,xs,oy,ry,fun _ h => (dy h).1,ys,ex,back,?_,
      fw.1,fw.2.1,fw.2.2.1,bw.2.2.1,fw.2.2.2.1 A' ar ?_,bw.2.2.2.1 A af ?_⟩
    · intro p hp
      obtain ⟨b,c,d,e,_⟩ := laws p hp.1
      exact ⟨b,c,d,e⟩
    · exact fun p hp => (laws p hp.1).2.2.2.2.1
    · exact fun p hp => (laws p hp.1).2.2.2.2.2
  intro e sl rl Bl Ul K u l D m H he same' pk ul' Ωl Tl Sl χl Fl Gl hl pΩl us
    Bi' Bj' Bl' Si' Ui' Vi Wi Sj' Uj' Vj Wj Sl' Ul' Vl Wl gi ψi gj ψj gl ψl Ai ki Aj kj Al kl
    ei bi wi ej bj wj el bl wl par t ht x Φ φ C₀ C' left right g
  have eqjk := ((mix F p₀ d r hd).1 e u).mp (same.symm.trans same')
  obtain ⟨B',U',V',o',pB',mj',mk,ou',ru',_,ov',uv',sv',reg',_⟩ :=
    oldWindow zero angles cover J K p₀ r u hd he eqjk pj pk rj' ul'
  obtain ⟨B'',U'',V'',o'',pB'',_,_,ou'',qu'',_,ov'',uv'',_,reg'',_⟩ :=
    oldWindow zero angles cover I K p₀ q u hc he ((mx.1 e u).mp same') pi pk qi' ul'
  have first := mx.2 ei bi wi d r ⟨hd,same⟩
  have second := first.2.2.2.2 ej bj wj t ht
  have third := second.2.2.2 par e u ⟨he,same'⟩ el bl wl
  obtain ⟨_,_,_,Λ,Dw,M,_,_,_,Z,_,T,oΛ,pΛ,_,_,_,_,_,_,xd,dm,_,_,_,_,_,_,_,maps,
    _,_,_,_,_,_,_,_,_,_,triangle,orig,cones⟩ := third.2.1
  refine ⟨Λ,M,Z,T,oΛ,pΛ,dm xd,(maps p₀ pΛ x xd).1,orig,triangle,?_⟩
  intro Di di Dj dj Dl dl
  obtain ⟨Δ,X,Y,Vₗ,N₀,_,_,oΔ,pΔ,_,sΛ,ox,qx,dx,oy,ry,dy,ol,ul,dv,nd,_,_,xn,_,_,fib⟩ :=
    cones (Di ∩ Si ∩ U ∩ U'') (inter_mem (inter_mem (inter_mem di (hi.source.mem_nhds qs))
      (ou.mem_nhds qu)) (ou''.mem_nhds qu''))
      (Dj ∩ Sj ∩ V ∩ U') (inter_mem (inter_mem (inter_mem dj (hj.source.mem_nhds rs))
        (ov.mem_nhds rv)) (ou'.mem_nhds ru'))
      (Dl ∩ Sl ∩ V' ∩ V'') (inter_mem (inter_mem (inter_mem dl (hl.source.mem_nhds us))
        (ov'.mem_nhds uv')) (ov''.mem_nhds uv''))
  let Ω := z ⁻¹' Δ ∩ (B ∩ B' ∩ B'') ∩ (Ωi ∩ Ωj ∩ Ωl)
  have oΩ : IsOpen Ω :=
    ((oΔ.preimage (continuous_id.prodMk continuous_const)).inter ((o.inter o').inter o'')).inter
      ((hi.base.inter hj.base).inter hl.base)
  have pΩ : p₀ ∈ Ω := ⟨⟨pΔ,⟨pB,pB'⟩,pB''⟩,⟨pΩi,pΩj⟩,pΩl⟩
  have iΩ : Ω ⊆ Ωi := fun _ hp => hp.2.1.1
  have jΩ : Ω ⊆ Ωj := fun _ hp => hp.2.1.2
  have lΩ : Ω ⊆ Ωl := fun _ hp => hp.2.2
  have xs : X ⊆ Si := fun _ h => (dx h).1.1.2
  have ys : Y ⊆ Sj := fun _ h => (dy h).1.1.2
  have vs : Vₗ ⊆ Sl := fun _ h => (dv h).1.1.2
  have xu : X ⊆ U := fun _ h => (dx h).1.2
  have yv : Y ⊆ V := fun _ h => (dy h).1.2
  have lv : Vₗ ⊆ V' := fun _ h => (dv h).1.2
  have law (p) (hp : p ∈ Ω) := fib (z p) hp.1.1
  have ij := reg Ω X Y oΩ (fun _ hp => hp.1.2.1.1) ox xu oy yv
    (fun p hp => (law p hp).1) (law p₀ pΩ).1
  have jl := reg' Ω Y Vₗ oΩ (fun _ hp => hp.1.2.1.2) oy (fun _ h => (dy h).2) ol lv
    (fun p hp => (law p hp).2.1) (law p₀ pΩ).2.1
  have il := reg'' Ω X Vₗ oΩ (fun _ hp => hp.1.2.2) ox (fun _ h => (dx h).2) ol
    (fun _ h => (dv h).2) (fun p hp => (law p hp).2.2.1) (law p₀ pΩ).2.2.1
  have fst := (calcW (E := P)).2 hi hj oΩ iΩ jΩ ox xs oy ys ij
  have snd := (calcW (E := P)).2 hj hl oΩ jΩ lΩ oy ys ol vs jl
  have dir := (calcW (E := P)).2 hi hl oΩ iΩ lΩ ox xs ol vs il
  have chain := fst.2.2.2.2 hl lΩ ol vs jl
  refine ⟨Ω,X,Y,Vₗ,N₀,oΩ,pΩ,fun _ hp => sΛ hp.1.1,iΩ,jΩ,lΩ,fun _ hp => mi hp.1.2.1.1,
    fun _ hp => mj hp.1.2.1.1,fun _ hp => mk hp.1.2.1.2,
    ox,qx,fun _ h => (dx h).1.1.1,xs,oy,ry,fun _ h => (dy h).1.1.1,ys,
    ol,ul,fun _ h => (dv h).1.1.1,vs,xn,nd.trans dm,?_,fst.1,fst.2.1,snd.2.1,
    fst.2.2.1,snd.2.2.1,dir.2.2.1,chain left ?_,chain right ?_⟩
  · intro p hp
    obtain ⟨a,b,c,d,e,_,_,h,u,_⟩ := law p hp
    exact ⟨a,b,c,d,e,h,u⟩
  all_goals
    intro p hp d v hv
    have ii := chartMap I (mi hp.1.2.1.1) ox (xu.trans su)
    have jj := chartMap J (mj hp.1.2.1.1) oy (yv.trans sv)
    have kk := chartMap K (mk hp.1.2.1.2) ol (lv.trans sv')
    have localJ := F.base.locally_standard (z p) (F.base.rootParent_inside c (I.root (mi hp.1.2.1.1)))
    obtain ⟨a,b,_,_,_,_,_,_,_,act⟩ := law p hp
    have an := kk.2.1.1 d v hv
    have mid := (oldMap localJ b).1 d _ an
    have ax := oldMap localJ a
    have via := jj.2.1.1 d _ (jj.1.1 d _ mid)
    have h := ax.2 d _ _ via mid (jj.2.2 d _ mid)
    have e₁ := ii.1.2 d _ _ (ax.1 d _ via) (ax.1 d _ mid) h
    obtain ⟨_,hn,ho,_,hr⟩ := act d _ an
    first
    | exact fun k x hx => (e₁ k x hx).trans
        (ii.1.2 d _ _ hn (fibre_congr hn (fun k x hx => (ho k x hx).symm)) ho k x hx)
    | exact fun k x hx => (e₁ k x hx).trans
        (ii.1.2 d _ _ hn (fibre_congr hn (fun k x hx => (hr k x hx).symm)) hr k x hx)

end ProjectiveTwistorEinsteinGerms.Cards
end
