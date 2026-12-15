module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_joint_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_literal_roundtrip_unit_joint_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem project_phase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem classical_triangle {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : H3OriginAlgebraV4 Λ O) (i j l : ι) (q : F1PhasePt)
    (hq : q ∈ O.O3Op i j l) :
    f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i l) (O.cY i l) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  let y := f1PhaseToContact q
  let t := (O.cY i j y)⁻¹ * q.2 0
  have hy : y ∈ O.OY i j := (h.2.2.2.2.2.1 i j).1 ((h.1.2.2.1 i j l).2.2.1 hq)
  have hq' := h.2.2.2.2.2.2.1 i j l hq
  have ht : t ≠ 0 := (h.2.2.2.2.1 j).1 ((h.1.2.1 j l).2.2 hq')
  have hz : O.phiY i j y ∈ O.OY j l := by
    have hz' : f1PhaseToContact (f1ContactToPhase (O.phiY i j y) t) ∈ O.OY j l :=
      (h.2.2.2.2.2.1 j l).1 hq'
    rwa [project_phase _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,project_phase _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

private theorem constant_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private theorem cone_inter {X Y : Set F1PhasePt} (hx : f1IsConic X) (hy : f1IsConic Y) :
    f1IsConic (X ∩ Y) :=
  fun z hz c hc => ⟨hx z hz.1 c hc, hy z hz.2 c hc⟩

-- An ordinary open rectangle need not have conic second factor. Saturate
-- the second factor alone, using the actual conicity in every fibre.
private theorem conic_box {D : Type} [TopologicalSpace D]
    (Ω : Set D) (U : D → Set F1PhasePt)
    (ho : IsOpen {x : D × F1PhasePt | x.1 ∈ Ω ∧ x.2 ∈ U x.1})
    (hc : ∀ b ∈ Ω, f1IsConic (U b)) (p : D) (hp : p ∈ Ω)
    (z : F1PhasePt) (hz : z ∈ U p) :
    ∃ (B : Set D) (W : Set F1PhasePt),
      IsOpen B ∧ p ∈ B ∧ IsOpen W ∧ f1IsConic W ∧ z ∈ W ∧
      ∀ b ∈ B, W ⊆ U b := by
  obtain ⟨B,V,hB,hV,hpB,hzV,hsub⟩ := isOpen_prod_iff.mp ho p z ⟨hp,hz⟩
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c q => (q.1,c • q.2)
  let W : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c ⁻¹' V
  refine ⟨B,W,hB,hpB,?_,?_,?_,?_⟩
  · refine isOpen_iUnion (fun c => hV.preimage ?_)
    have hs : Continuous (fun _ : F1PhasePt => (c : ℂ)) := continuous_const
    exact continuous_fst.prodMk (hs.smul continuous_snd)
  · intro q hq b hb
    obtain ⟨⟨c,hc'⟩,hcz⟩ := mem_iUnion.mp hq
    refine mem_iUnion.mpr ⟨⟨c * b⁻¹,mul_ne_zero hc' (inv_ne_zero hb)⟩,?_⟩
    change (q.1,(c * b⁻¹) • b • q.2) ∈ V
    rw [smul_smul,mul_assoc,inv_mul_cancel₀ hb,mul_one]
    exact hcz
  · refine mem_iUnion.mpr ⟨⟨1,one_ne_zero⟩,?_⟩
    change (z.1,(1 : ℂ) • z.2) ∈ V
    rwa [one_smul,Prod.eta]
  · intro b hb q hq
    obtain ⟨⟨c,hc'⟩,hcz⟩ := mem_iUnion.mp hq
    have hx := hsub (show (b,scale c q) ∈ B ×ˢ V from ⟨hb,hcz⟩)
    have hy := hc b hx.1 (scale c q) hx.2 c⁻¹ (inv_ne_zero hc')
    simpa only [scale,smul_smul,inv_mul_cancel₀ hc',one_smul,Prod.eta] using hy

private theorem sheaf_cut {X Y U V : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap X Y A f)
    (hU : U ⊆ X) (hV : V ⊆ Y) : f1IsSheafLocalOpMap U V A f :=
  fun x y hxo hxc hx hyo hyc hy => h x y hxo hxc (hx.trans hU) hyo hyc (hy.trans hV)

private theorem fibre_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Set E} {X : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    (h : AnalyticOnNhd ℂ (fun z : E × F1PhasePt => f z.1 z.2) (A ×ˢ X))
    {p : E} (hp : p ∈ A) : ContinuousOn (f p) X :=
  h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

-- For the old conjugation law the test symbol must be defined on a
-- genuine open source in chart k. Pull back the chosen target by the
-- reverse phase. Both inclusions needed for cancellation now hold.
private theorem fibre_fold (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {p : D} {Λ : ℂ}
    (alg : H3OriginAlgebraV4 Λ (O p)) (i j k : ι)
    {Δ : Set D} {X Y W : Set F1PhasePt} {R : D → F1ZSym → F1ZSym}
    (hp : p ∈ Δ)
    (pair : H3ConicPairV5 Δ X Y
      (fun b => f1ContactSymplect ((O b).phiY i k) ((O b).cY i k))
      (fun b => f1ContactSymplect ((O b).phiY k i) ((O b).cY k i))
      (fun b => (O b).phiOp i k) R)
    (hY : Y ⊆ (O p).OOp k i)
    (oW : IsOpen W) (cW : f1IsConic W) (sW : W ⊆ X)
    (s3 : W ⊆ (O p).O3Op i j k)
    (map : MapsTo (f1ContactSymplect ((O p).phiY i k) ((O p).cY i k)) W Y)
    (l : Fin 3) :
    let C := (O p).COp i j k
    let Q := f1ZCoordY l
    f1ZEqOn W ((O p).phiOp i j ((O p).phiOp j k (R p Q)))
      (f1ZProd 0 0 (f1ZProd 0 0 C Q) (f1ZAdjoint 0 C)) := by
  intro C Q
  let h := f1ContactSymplect ((O p).phiY i k) ((O p).cY i k)
  let r := f1ContactSymplect ((O p).phiY k i) ((O p).cY k i)
  let Z := Y ∩ r ⁻¹' W
  have cont : ContinuousOn r Y := fibre_cont (f := fun b => f1ContactSymplect ((O b).phiY k i) ((O b).cY k i))
    pair.analytic' hp
  have oZ : IsOpen Z := cont.isOpen_inter_preimage pair.second oW
  have cZ : f1IsConic Z := by
    intro q hq c hc
    refine ⟨pair.cone' q hq.1 c hc,?_⟩
    change r (q.1,c • q.2) ∈ W
    have e : r (q.1,c • q.2) = ((r q).1,c • (r q).2) := pair.scales' p hp q hq.1 c hc
    rw [e]
    exact cW _ hq.2 c hc
  have hz : Z ⊆ Y := inter_subset_left
  have hr : MapsTo r Z W := fun _ hq => hq.2
  have hh : MapsTo h W Z := by
    intro q hq
    refine ⟨map hq,?_⟩
    change r (h q) ∈ W
    have e : r (h q) = q := (pair.regular p hp q (sW hq) (map hq)).1
    rwa [e]
  have hQ : f1ZIsAnalytic 0 W Q :=
    (base.2.2.2.2.2.2.2.2.2.2.2.2.1 W oW cW).2.1 l
  have hR := ((pair.localize' p hp W Z oW cW sW oZ cZ hz hr).2.2.2.2.1 0 Q hQ).1
  have cancel := (pair.cancel p hp Z W oZ cZ hz oW cW sW hh hr).2 0 Q hQ
  have law := alg.2.2.1 i j k Z W oZ cZ
    (hz.trans (hY.trans (alg.1.2.1 k i).2.2)) oW cW s3 hh 0 _ hR
  have prod := base.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W 0 0
  have inner := prod C C _ _ oW (fun _ _ _ => rfl) cancel
  have outer := prod _ _ (f1ZAdjoint 0 C) (f1ZAdjoint 0 C) oW inner (fun _ _ _ => rfl)
  exact fun d q hq => (law d q hq).trans (outer d q hq)

/-- Follow the two old arrows and the inverse of the direct one. The
classical cocycle closes this word at every point of a single product.
The position estimates give joint transport of its coordinates. The
old fibre law identifies the normalized unit in F.8 with the given C. -/
theorem S_h_4_origin_joint_associator_v6_v1
    (pos : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (joint : T_h_4c2d_literal_roundtrip_unit_joint_v1) :
    T_h_4_origin_joint_associator_v6 := by
  intro D ι _ _ _ O Λ Ω back oΩ alg edges i j k o3 p hp z hz
  let phase := fun a b (q : D) => f1ContactSymplect ((O q).phiY a b) ((O q).cY a b)
  let f := phase i j
  let g := phase j k
  let h := phase i k
  let r := phase k i
  let L := fun q => (O q).phiOp i j
  let M := fun q => (O q).phiOp j k
  let R := fun q => back q i k
  let ψ := fun q P => L q (M q (R q P))
  let C := fun q => (O q).COp i j k
  have triple := (alg p hp).1.2.2.1 i j k
  obtain ⟨Δ₁,X₁,Y₁,hp₁,_,hz₁,hf₁,_,a⟩ :=
    edges p hp i j z (triple.2.2.1 hz)
  obtain ⟨Δ₂,X₂,Y₂,hp₂,_,hf₂,hg₂,_,b⟩ :=
    edges p hp j k (f p z) ((alg p hp).2.2.2.2.2.2.1 i j k hz)
  obtain ⟨Δ₃,X₃,Y₃,hp₃,_,hz₃,hh₃,sub₃,c⟩ :=
    edges p hp i k z (triple.2.2.2 hz)
  have hh₂ : h p z ∈ Y₂ := by
    have e : g p (f p z) = h p z := classical_triangle (alg p hp) i j k z hz
    rw [← e]
    exact hg₂
  let I := Y₁ ∩ X₂
  let K := Y₂ ∩ Y₃
  have oI : IsOpen I := a.second.inter b.first
  have cI : f1IsConic I := cone_inter a.cone' b.cone
  have oK : IsOpen K := b.second.inter c.second
  have cK : f1IsConic K := cone_inter b.cone' c.cone'
  obtain ⟨A,T,oA,hpA,oT,cT,hzT,t3⟩ :=
    conic_box Ω (fun q => (O q).O3Op i j k) o3
      (fun q hq => ((alg q hq).1.2.2.1 i j k).2.1) p hp z hz
  obtain ⟨B₁,P₁,oB₁,p₁,s₁,oP₁,cP₁,z₁,d₁,m₁⟩ :=
    rect Δ₁ X₁ I f a.base a.first a.cone oI cI a.analytic.continuousOn a.scales
      p hp₁ z hz₁ ⟨hf₁,hf₂⟩
  obtain ⟨B₃,P₃,oB₃,p₃,s₃,oP₃,cP₃,z₃,d₃,m₃⟩ :=
    rect Δ₃ X₃ K h c.base c.first c.cone oK cK c.analytic.continuousOn c.scales
      p hp₃ z hz₃ ⟨hh₂,hh₃⟩
  let B := Ω ∩ A ∩ B₁ ∩ Δ₂ ∩ B₃
  let P := T ∩ P₁ ∩ P₃
  have oB : IsOpen B := (((oΩ.inter oA).inter oB₁).inter b.base).inter oB₃
  have oP : IsOpen P := (oT.inter oP₁).inter oP₃
  have cP : f1IsConic P := cone_inter (cone_inter cT cP₁) cP₃
  have sB : B ⊆ Ω := fun _ x => x.1.1.1.1
  have sB₁ : B ⊆ Δ₁ := fun _ x => s₁ x.1.1.2
  have sB₂ : B ⊆ Δ₂ := fun _ x => x.1.2
  have sB₃ : B ⊆ Δ₃ := fun _ x => s₃ x.2
  have tP (q) (hq : q ∈ B) : P ⊆ (O q).O3Op i j k :=
    fun _ x => t3 q hq.1.1.1.2 x.1.1
  have sP₁ : P ⊆ X₁ := fun _ x => d₁ x.1.2
  have sP₃ : P ⊆ X₃ := fun _ x => d₃ x.2
  have mf (q) (hq : q ∈ B) : MapsTo (f q) P I := fun _ x => m₁ q hq.1.1.2 x.1.2
  have mh (q) (hq : q ∈ B) : MapsTo (h q) P K := fun _ x => m₃ q hq.2 x.2
  have tri (q) (hq : q ∈ B) (w) (hw : w ∈ P) : g q (f q w) = h q w :=
    classical_triangle (alg q (sB hq)) i j k w (tP q hq hw)
  have loop (q) (hq : q ∈ B) (w) (hw : w ∈ P) : r q (h q w) = w :=
    (c.regular q (sB₃ hq) w (sP₃ hw) (mh q hq hw).2).1
  have hpB : p ∈ B := ⟨⟨⟨⟨hp,hpA⟩,p₁⟩,hp₂⟩,p₃⟩
  have sector : P ⊆ f1ConicSector :=
    ((tP p hpB).trans (triple.2.2.1.trans ((alg p hp).1.2.1 i j).2.2)).trans
      ((alg p hp).2.2.2.2.1 i).1
  refine ⟨B,P,hpB,⟨⟨hzT,z₁⟩,z₃⟩,sB,tP,joint D B P ψ C oB oP cP sector ?_ ?_ ?_⟩
  · intro q hq V sV oV cV
    have hg : ContinuousOn (g q) X₂ := fibre_cont (f := g) b.analytic (sB₂ hq)
    have hr : ContinuousOn (r q) Y₃ := fibre_cont (f := r) c.analytic' (sB₃ hq)
    have two : f1IsSheafLocalOpMap K P (fun Q => L q (M q Q)) (h q) :=
      word K I P (M q) (L q) (g q) (f q) (h q) oI cI (hg.mono inter_subset_right)
        (fun u hu => b.scales q (sB₂ hq) u hu.2) (mf q hq)
        (fun _ hw => tri q hq _ hw)
        (sheaf_cut (b.localize q (sB₂ hq)) inter_subset_left inter_subset_right)
        (sheaf_cut (a.localize q (sB₁ hq)) inter_subset_left sP₁)
    have all : f1IsSheafLocalOpMap P P (ψ q) id :=
      word P K P (R q) (fun Q => L q (M q Q)) (r q) (h q) id oK cK (hr.mono inter_subset_right)
        (fun u hu => c.scales' q (sB₃ hq) u hu.2) (mh q hq)
        (fun _ hw => loop q hq _ hw)
        (sheaf_cut (c.localize' q (sB₃ hq)) sP₃ inter_subset_right) two
    exact all V V oV cV sV oV cV sV (fun _ hx => hx)
  · intro l
    have cy := (base.2.2.2.2.2.2.2.2.2.2.2.2.1 P oP cP).2.1 l
    refine chain D B P P 0 (fun _ => f1ZCoordY l) R M L oP cP ?_ (constant_family oB cy)
    refine pos id B P P (fun _ => id) R M L (fun _ _ => analyticAt_id) ?_
      B oB Subset.rfl P P 0 oP cP Subset.rfl oP cP Subset.rfl (fun _ _ _ hw => hw)
    intro q hq w hw _
    have mid : g q (f q w) ∈ Y₂ := by
      rw [tri q hq w hw]
      exact (mh q hq hw).1
    have first := (a.regular q (sB₁ hq) w (sP₁ hw) (mf q hq hw).1).2.1
    have second : H3LocalOperatorGermV5 q (f q w) (g q (f q w)) M :=
      (b.regular q (sB₂ hq) (f q w) (mf q hq hw).2 mid).2.1
    have rev : r q (h q w) ∈ X₃ := by
      rw [loop q hq w hw]
      exact sP₃ hw
    have third : H3LocalOperatorGermV5 q (h q w) (r q (h q w)) R :=
      (c.regular' q (sB₃ hq) (h q w) (mh q hq hw).2 rev).2.1
    rw [tri q hq w hw] at second
    rw [loop q hq w hw] at third
    exact ⟨f q w,h q w,first,second,third⟩
  · intro q hq
    have hO := alg q (sB hq)
    have u := hO.1.2.2.2.2.2.2.2.1 i j k
    have hC := base.2.2.2.2.2.2.2.2.2.2.1 0 _ P (C q) oP cP (tP q hq) u.1
    refine ⟨hC,⟨fun d hd w hw => u.2.1.1 d hd w (tP q hq hw),
      fun w hw => u.2.1.2 w (tP q hq hw)⟩,
      fun d w hw => u.2.2.1 d w (tP q hq hw),?_⟩
    exact fibre_fold base (O := O) hO i j k (sB₃ hq) c (sub₃ q (sB₃ hq)).2 oP cP
      sP₃ (tP q hq) (fun _ hw => (mh q hq hw).2)

end ProjectiveTwistorEinsteinGerms.Cards
end
