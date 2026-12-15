module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_star_descent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_standards_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_overlaps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

-- Scale calculation of the original standard module chart. In particular
-- the specified momentum need not be one on any of the three charts.
private lemma allScales {A : Set F1PhasePt} (hc : f1IsConic A)
    {y : P9Pt} {t : ℂ} (ht : t ≠ 0) (ha : f1ContactToPhase y t ∈ A)
    (u : ℂ) (hu : u ≠ 0) : f1ContactToPhase y u ∈ A := by
  have he : ((f1ContactToPhase y t).1, (u / t) • (f1ContactToPhase y t).2) =
      f1ContactToPhase y u := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l
    · change (u / t) * t = u
      exact div_mul_cancel₀ u ht
    · change (u / t) * (t * y 2) = u * y 2
      rw [← mul_assoc, div_mul_cancel₀ u ht]
    · change (u / t) * (t * y 3) = u * y 3
      rw [← mul_assoc, div_mul_cancel₀ u ht]
  rw [← he]
  exact hc _ ha _ (div_ne_zero hu ht)

-- The parameter and sky vary together. An actual diagonal overlap supplies
-- the open patch, its locally constant index and the analytic old lift.
private lemma localRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (actual : T_9_12_actual_module_pair_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {x : H1PassiveParameterV1 k × SkySpinPoint} {q : H3ModQ}
    (hr : ((x.1,0),q) ∈ F.base.rootCore c) :
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let i := F.base.rootAtlas.index c
    let old := fun p (r : H3ModQ) =>
      let σ := (Q p).modPatch i
      (p,skySpinChart σ.1 σ.2 (r 0,r 1))
    old x.1 q = x →
    (∀ (A : P → H3ModQ → Prop), (∀ᶠ z in 𝓝 (x.1,q), A z.1 z.2) →
      ∀ᶠ y in 𝓝 x, ∃ u, old y.1 u = y ∧ A y.1 u) ∧
    ContinuousAt (fun z : P × H3ModQ =>
      f1ContactToPhase (h912LegCoordV1 (Q z.1) i (z.2 0,z.2 1)) 1) (x.1,q) := by
  intro P Q i old hx
  let s : H1PassivePointV1 k := (x.1,0)
  let σ := (Q x.1).modPatch i
  have eq : h912OldAngleV1 σ σ q = q := by
    funext l
    fin_cases l <;> simp [h912OldAngleV1,p1p1Coord,p1FactorCoord]
  obtain ⟨_,Ω,W,_,H,hs,_,hq,_,_,_,_,_,_,_,_,_,an,_⟩ :=
    actual F c c s q hr (eq.symm ▸ hr) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      univ univ_mem univ univ_mem univ univ_mem
  have hc : Continuous (fun p : P => (p,(0 : MPt))) := continuous_id.prodMk continuous_const
  constructor
  · intro A hA
    obtain ⟨B,hB,Y,hY,hBY⟩ := mem_nhds_prod_iff.mp hA
    have h₁ : ∀ᶠ y in 𝓝 x, (y.1, (0 : MPt)) ∈ Ω :=
      (hc.comp continuous_fst).continuousAt.eventually (H.open_base.mem_nhds hs)
    have h₂ : ∀ᶠ y in 𝓝 x, y.1 ∈ B := continuous_fst.continuousAt.eventually hB
    let chart := fun r : H3ModQ => skySpinChart σ.1 σ.2 (r 0,r 1)
    have h₃ : ∀ᶠ y in 𝓝 x, y.2 ∈ chart '' interior Y :=
      continuous_snd.continuousAt.eventually ((openRead charts conv _ _ _ isOpen_interior).mem_nhds
        ⟨q,mem_interior_iff_mem_nhds.mpr hY,congrArg Prod.snd hx⟩)
    filter_upwards [h₁,h₂,h₃] with y hy hb hv
    obtain ⟨u,hu,he⟩ := hv
    refine ⟨u,?_,hBY (show (y.1,u) ∈ B ×ˢ Y from ⟨hb,interior_subset hu⟩)⟩
    have hp : (Q y.1).modPatch i = σ := H.patch_i _ hy
    unfold old
    rw [hp]
    exact Prod.ext rfl he
  have hlift : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      fin_cases j <;> exact continuous_apply _
    · apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply _)
      · exact continuous_const.mul (continuous_apply _)
  have ct : Continuous (fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have ht := (an (s,q) ⟨hs,hq⟩).continuousAt.comp
    (f := fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) (x := (x.1,q)) ct.continuousAt
  exact hlift.continuousAt.comp ht

private lemma shrink {X : Type} [TopologicalSpace X] {x : X} {A : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, A y) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, A y :=
  ⟨interior {y | A y},isOpen_interior,mem_interior_iff_mem_nhds.mpr h,fun _ hy => interior_subset hy⟩

private lemma gather {X I : Type} [TopologicalSpace X] [Finite I] (x : X)
    (A : I → Set X → Prop) (h : ∀ i, ∃ U, IsOpen U ∧ x ∈ U ∧ A i U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ i, ∃ U, IsOpen U ∧ V ⊆ U ∧ A i U := by
  choose U ho hx ha using h
  exact ⟨⋂ i, U i,isOpen_iInter_of_finite ho,mem_iInter.mpr hx,
    fun i => ⟨U i,ho i,iInter_subset U i,ha i⟩⟩

-- The maps in each word are fixed before picking the neighbourhoods.
-- Only the tests and the genuine inverse of the old transition are local.
theorem S_9_12_star_descent_v1_projective_v1_v1
    (joined : T_9_12_joined_standards_v1_projective_v1)
    (mixed : T_9_12_mixed_overlaps_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (actual : T_9_12_actual_module_pair_v1_projective_v1)
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_star_descent_v1_projective_v1 := by
  classical
  intro k ι V E U C α γ Tag _ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    P Q z X Sky label core parent read s r B M I Ω T S χ f g Δ D₀ D₁ D₂ D₃ G H A K
    idx old ray active chart edge reads valid stars Φ φ op phase assoc tr std word dom angle cone
    arm pair triple four U₀ h₀
  have localTests (x : ↥Sky) :
      ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ U ⊆ U₀ x ∧
        (∀ i j : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ pair i.val j.val V) ∧
        (∀ i j l : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ triple i.val j.val l.val V) ∧
        ∀ i j l n : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ four i.val j.val l.val n.val V := by
    let p := x.val.1
    choose q hq using fun i : active x => reads x i.val i.property
    have root (i : active x) := (hq i).1
    have here (i : active x) := (hq i).2.1
    have same (i j : active x) := (here i).trans (here j).symm
    have ip (i : active x) := (hq i).2.2.1
    have iq (i : active x) := (hq i).2.2.2.1
    have jp (i : active x) := (hq i).2.2.2.2.1
    have jq (i : active x) := (hq i).2.2.2.2.2.1
    have ep (i : active x) := (hq i).2.2.2.2.2.2.1
    have eq (i : active x) := (hq i).2.2.2.2.2.2.2
    have tests (i : active x) := localRead charts conv actual (F := F) (c := label i.val)
      (x := x.val) (q := q i) (root i) (here i)
    have base (B : Set P) (ho : IsOpen B) (hp : p ∈ B) :
        ∀ᶠ y in 𝓝 x.val, y.1 ∈ B := continuous_fst.continuousAt.eventually (ho.mem_nhds hp)
    have angles (i : active x) (Λ : Set P) (Y : Set H3ModQ)
        (oΛ : IsOpen Λ) (hp : p ∈ Λ) (oy : IsOpen Y) (hy : q i ∈ Y)
        (h : h912JoinedOpenV1 Λ (T i.val) (χ i.val) Y) :
        ∀ᶠ y in 𝓝 x.val, angle i.val Y y := by
      have hY := (tests i).1 (fun _ u => u ∈ Y)
        (continuous_snd.continuousAt.eventually (oy.mem_nhds hy))
      filter_upwards [base Λ oΛ hp,hY] with y hy' hu
      obtain ⟨u,e,hu⟩ := hu
      have him := (h.2 y.1 hy').2.1
      exact ⟨u,hu,e,him.symm.subset hu⟩
    have cones (i : active x) (D : Set F1PhasePt) (o : IsOpen D) (c : f1IsConic D)
        (hd : ray i.val p (q i) 1 ∈ D) : ∀ᶠ y in 𝓝 x.val, cone i.val D y := by
      have h := (tests i).1 (fun b v => ray i.val b v 1 ∈ D)
        ((tests i).2.eventually (o.mem_nhds hd))
      filter_upwards [h] with y hy
      obtain ⟨u,e,hu⟩ := hy
      exact ⟨u,e,allScales c one_ne_zero hu⟩
    have standard (i j : active x) :=
      joined cover (I i.val) (I j.val) p (q i) (q j)
        (root i) (root j) (same i j) (ip i) (ip j) (iq i) (iq j)
        (chart i.val) (chart j.val) (jp i) (jp j) (jq i) (jq j)
    have oldPair (i j : active x) :=
      (mixed F p (label i.val) (q i) (root i)).2 (edge i.val) (ep i) (eq i)
        (label j.val) (q j) ⟨root j,same i j⟩
    have both (i j : active x) :=
      (oldPair i j).2.2.2.2 (edge j.val) (ep j) (eq j) 1 one_ne_zero
    have pairs (i j : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ pair i.val j.val V := by
      obtain ⟨Λ,Y,Z,R',oΛ,pΛ,_,_,_,_,oY,qY,_,_,oZ,qZ,_,_,_,_,hinv,hY,hZ,hf,hg,hgf,hfg⟩ :=
        (standard i j).1 univ univ_mem univ univ_mem
      obtain ⟨B,hB,⟨_,S₀,T₀,V₀,W₀,ψ,hw,hv,_,he⟩,
        B₁,D,J,M,Z₁,N₁,X₁,o₁,p₁,_,_,_,oD,cD,d,dM,_,_,_,_,hm,ha⟩ := (both i j).2.2.1
      have e := he B hB.1 (Subset.rfl)
      let u := ray i.val p (q i) 1
      let v := Φ i.val j.val p u
      have hv' : Φ j.val i.val p v ∈ D₃ i.val := by
        have h : Φ j.val i.val p v = u := e.left p hB.2.1 u (e.innerSub hw)
        rw [h]
        exact eq i
      obtain ⟨B₂,D',J',M',Z₂,N₂,o₂,p₂,_,_,_,oD',cD',d',dm',_,_,_,_,_,hm',ha'⟩ :=
        rechart e.rev (edge j.val) (edge i.val) p hB.2.1 (ep j) (ep i) v hv (both i j).2.1 hv'
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scale⟩ := (oldPair i j).2.2.2.1
      obtain ⟨ht,et,_,_⟩ := scale 1 one_ne_zero
      have hvl : ray j.val p (q j) 1 ∈ D' ∩ V₀ :=
        allScales (A := D' ∩ V₀) (fun w hw c hc => ⟨cD' w hw.1 c hc,e.rev.tgtConic w hw.2 c hc⟩)
          ht (et ▸ (show v ∈ D' ∩ V₀ from ⟨d',hv⟩)) 1 one_ne_zero
      have hh := cones i (D ∩ W₀) (oD.inter e.innerOpen)
        (fun w hw c hc => ⟨cD w hw.1 c hc,e.innerConic w hw.2 c hc⟩) ⟨d,hw⟩
      have hh' := cones j (D' ∩ V₀) (oD'.inter e.rev.tgtOpen)
        (fun w hw c hc => ⟨cD' w hw.1 c hc,e.rev.tgtConic w hw.2 c hc⟩) hvl
      obtain ⟨U,ho,hx,hu⟩ := shrink (((base Λ oΛ pΛ).and
        ((angles i Λ Y oΛ pΛ oY qY hY).and (angles j Λ Z oΛ pΛ oZ qZ hZ))).and
          ((base B hB.1 hB.2.1).and ((base B₁ o₁ p₁).and ((base B₂ o₂ p₂).and (hh.and hh')))))
      exact ⟨U,ho,hx,Λ,Y,Z,R',oΛ,oY,oZ,fun y h => (hu y h).1,fun b hb => (hinv b hb).2.2,
        hY,hZ,hf,hg,hgf,hfg,B,B₁,B₂,S₀,T₀,V₀,W₀,D,D',ψ,e,⟨J,M,Z₁,N₁,X₁,oD,cD,dM,hm,ha⟩,
        ⟨J',M',Z₂,N₂,T₀ ∩ D₁ i.val,oD',cD',dm',hm',ha'⟩,fun y h => (hu y h).2⟩
    have triples (i j l : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ triple i.val j.val l.val V := by
      obtain ⟨B,M,Z',T',oB,_,_,gz,ha,ht,h⟩ :=
        (standard i j).2 (I l.val) (q l) (root l) (same i l) (ip l) (iq l)
          (chart l.val) (jp l) (jq l) (edge i.val) (ep i) (eq i)
          (edge j.val) (ep j) (eq j) (edge l.val) (ep l) (eq l) (valid x) 1 one_ne_zero
      obtain ⟨Λ,Y,Z,W,N',oΛ,pΛ,sub,_,_,_,_,_,_,oY,qY,_,_,oZ,qZ,_,_,oW,qW,_,_,hN,nm,hact,
        hY,hZ,hW,hf,hg,hh,hl,hr⟩ := h univ univ_mem univ univ_mem univ univ_mem
      have act (b : P) (hb : b ∈ Λ) := (hact b hb).2.2.2.2.1
      have lift := (act p pΛ).lift
      have hcone := cones i N' lift.1 lift.2.1 hN
      have hG : ∀ᶠ y in 𝓝 x.val, ∃ u, old i.val y.1 u = y ∧
          ∀ t : ℂ, t ≠ 0 → G i.val y.1 (ray i.val y.1 u t) ∈ Z' := by
        have a := (edge i.val).fwd
        have hz := (edge i.val).innerSub (eq i)
        have ctx : ContinuousAt (fun w : P × F1PhasePt => G i.val w.1 w.2) (p,ray i.val p (q i) 1) :=
          a.cont.continuousAt ((a.paramOpen.prod a.tgtOpen).mem_nhds ⟨ep i,hz⟩)
        have h₁ : ContinuousAt (fun w : P × H3ModQ => (w.1,ray i.val w.1 w.2 1)) (p,q i) :=
          continuous_fst.continuousAt.prodMk (tests i).2
        have h₂ := (tests i).1 (fun b u => b ∈ Δ i.val ∧ ray i.val b u 1 ∈ D₁ i.val ∧
          G i.val b (ray i.val b u 1) ∈ Z')
          ((h₁.eventually ((a.paramOpen.prod a.tgtOpen).mem_nhds ⟨ep i,hz⟩)).and
            ((ctx.comp (f := fun w : P × H3ModQ => (w.1,ray i.val w.1 w.2 1))
              (x := (p,q i)) h₁).eventually ((act p pΛ).newOpen.mem_nhds gz)) |>.mono
            fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
        filter_upwards [h₂] with y hy
        obtain ⟨u,e,hb,hu,hw⟩ := hy
        refine ⟨u,e,?_⟩
        intro t ht
        have scale : ray i.val y.1 u t =
            ((ray i.val y.1 u 1).1,t • (ray i.val y.1 u 1).2) := by
          refine Prod.ext rfl (funext ?_)
          intro m
          fin_cases m <;> simp [ray,f1ContactToPhase]
        rw [scale,a.homog _ hb _ hu _ ht]
        exact (act p pΛ).newConic _ hw t ht
      obtain ⟨U,ho,hx,hu⟩ := shrink ((base Λ oΛ pΛ).and
        ((angles i Λ Y oΛ pΛ oY qY hY).and ((angles j Λ Z oΛ pΛ oZ qZ hZ).and
          ((angles l Λ W oΛ pΛ oW qW hW).and (hcone.and hG)))))
      exact ⟨U,ho,hx,Λ,B,Y,Z,W,M,N',T',Z',oΛ,sub,oB,oY,oZ,oW,hu,nm,ha,ht,act,hY,hZ,hW,hf,hg,hh,hl,hr⟩
    have quads (i j l n : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ four i.val j.val l.val n.val V := by
      have h := (both i j).2.2.2 (valid x) (label l.val) (q l) ⟨root l,same i l⟩
        (edge l.val) (ep l) (eq l)
      obtain ⟨_,_,_,B,_,_,_,_,_,_,_,_,_,_,_,_,h₄,_,_,_,_,
        Λ,D,M,_,_,Z,N',oΛ,pΛ,sub,_,_,oD,cD,hd,dm,mh,_,_,_,_,_,hm,_,ha⟩ :=
        h.2.2 (label n.val) (q n) ⟨root n,same i n⟩ (edge n.val) (ep n) (eq n)
      obtain ⟨U,ho,hx,hu⟩ := shrink ((base Λ oΛ pΛ).and (cones i D oD cD hd))
      refine ⟨U,ho,hx,Λ,D,Z,N',oΛ,oD,cD,hu,?_,ha⟩
      intro b hb
      refine ⟨dm.trans (mh.trans (h₄ b (sub hb))),?_⟩
      intro u hu
      exact ⟨(hm b hb u hu).1,(hm b hb u hu).2.2⟩
    obtain ⟨V₂,o₂,h₂,t₂⟩ := gather x.val (fun t : active x × active x => pair t.1.val t.2.val)
      (fun t => pairs t.1 t.2)
    obtain ⟨V₃,o₃,h₃,t₃⟩ := gather x.val
      (fun t : active x × active x × active x => triple t.1.val t.2.1.val t.2.2.val)
      (fun t => triples t.1 t.2.1 t.2.2)
    obtain ⟨V₄,o₄,h₄,t₄⟩ := gather x.val
      (fun t : active x × active x × active x × active x => four t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val)
      (fun t => quads t.1 t.2.1 t.2.2.1 t.2.2.2)
    refine ⟨interior (U₀ x) ∩ V₂ ∩ V₃ ∩ V₄,((isOpen_interior.inter o₂).inter o₃).inter o₄,
      ⟨⟨⟨mem_interior_iff_mem_nhds.mpr (h₀ x),h₂⟩,h₃⟩,h₄⟩,
      fun _ h => interior_subset h.1.1.1,?_,?_,?_⟩
    · intro i j
      obtain ⟨V,o,s,h⟩ := t₂ (i,j)
      exact ⟨V,o,fun _ h => s h.1.1.2,h⟩
    · intro i j l
      obtain ⟨V,o,s,h⟩ := t₃ (i,j,l)
      exact ⟨V,o,fun _ h => s h.1.2,h⟩
    · intro i j l n
      obtain ⟨V,o,s,h⟩ := t₄ (i,j,l,n)
      exact ⟨V,o,fun _ h => s h.2,h⟩
  choose U hU using localTests
  obtain ⟨l,W₀,tag,pt,center,hc,hw⟩ :=
    stars (fun x _ _ => U x) (fun x _ _ _ => (hU x).1.mem_nhds (hU x).2.1)
  refine ⟨U,hU,l,W₀,tag,pt,center,hc,?_⟩
  intro b
  obtain ⟨ho,hpt,hs,ht,hd,hp,h⟩ := hw b
  exact ⟨ho,hpt,hs,ht,hd,hp,h 0 Fin.elim0 (fun j => Fin.elim0 j)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
