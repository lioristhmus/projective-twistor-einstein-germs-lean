module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_root_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_origin_return_square_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

set_option maxRecDepth 5000
set_option maxHeartbeats 4300000

private lemma atMark {κ γ : Type} [Fintype γ] {Y Z : IndependentOperatorTuple κ}
    {x : MPt} (hx : x = 0) (R : H4OriginalRootAtEndpointV1 (α := γ) Z 0)
    (S : H4OriginalRootAtEndpointV1 (α := γ) Y 0) :
    let R' : H4OriginalRootAtEndpointV1 (α := γ) Z x := hx.symm ▸ R
    S.keep = R'.keep → j6eTransportedRootAt R'.atlas S.atlas →
    S.keep = R.keep ∧ j6eTransportedRootAt R.atlas S.atlas := by
  subst x
  exact fun a b => ⟨a,b⟩

-- The old point is F(0). Promote the transported slice to an endpoint root
-- without extending its retention predicate or making a new frame choice.
private lemma returnRoot (readRoot : T_j_6e_h4e_source_reindex_root_read_v1)
    {κ γ : Type} [Fintype γ] (Z : IndependentOperatorTuple κ)
    (R : H4OriginalRootAtEndpointV1 (α := γ) Z 0) (F : MPt → MPt) (hF : F 0 = 0) :
    ∃ S : H4OriginalRootAtEndpointV1 (α := γ) (h4ReindexPointV1 Z F) 0,
      S.keep = R.keep ∧ j6eTransportedRootAt R.atlas S.atlas := by
  let R' : H4OriginalRootAtEndpointV1 (α := γ) Z (F 0) := hF.symm ▸ R
  obtain ⟨T, ht, _, _, _⟩ := readRoot F hF R'.atlas
  have hx (a : γ) : (0 : MPt) ∈ T.X a ↔ (0 : MPt) ∈ R'.atlas.X a := by
    have e := (ht.1 a).2.2
    exact e.trans (Iff.of_eq (congrArg (fun x => x ∈ R'.atlas.X a) hF))
  have hs (a : γ) : T.standard a 0 = R'.atlas.standard a 0 := by
    have e := ht.2.1 a
    exact e.trans (congrArg (R'.atlas.standard a) hF)
  let S : H4OriginalRootAtEndpointV1 (α := γ) (h4ReindexPointV1 Z F) 0 :=
    { keep := R'.keep
      atlas := T
      cover := fun l m z => by
        obtain ⟨a, q, ha, hq, hp⟩ := R'.cover l m z
        refine ⟨a,q,(hx a).mpr ha,?_,?_⟩
        · rwa [(ht.1 a).2.1]
        · rw [(ht.1 a).1]
          exact hp
      standard := fun a ha V ho hv => by
        rw [(ht.1 a).2.1] at hv
        rw [hs a]
        exact R'.standard a ((hx a).mp ha) V ho hv
      rootAnalytic := R'.rootAnalytic
      canonical := R'.canonical
      canonicalBase := R'.canonicalBase
      reference := by
        have e := ht.2.2.1.trans (congrArg R'.atlas.flat hF)
        rw [e]
        exact R'.reference }
  exact ⟨S, atMark hF R S rfl ht⟩

private lemma return_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma return_germ (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    {f g : CalibratedAffineHom ι κ}
    (hf : IsCalibratedAffineComparison C D f) (hg : IsCalibratedAffineComparison C D g)
    (he : f.base =ᶠ[𝓝 (0 : MPt)] g.base) : CalibratedAffineComparisonGermEq C D f g := by
  obtain ⟨u, _, _, _, _, _, _, _, _, hu, _⟩ := hCal.1.2.1 Λ ι C hC
  obtain ⟨v, _, _, _, _, _, _, _, _, hv, _⟩ := hCal.1.2.1 Λ κ D hD
  exact (hRec.2.2.1 Λ ι κ C D hC hD u v hu hv).2.2 f g hf hg he

private lemma return_beta_data {Λ : ℂ} {ι α : Type} [Fintype α]
    {Can : J6eCanonicalModelAssignment} {O : IndependentOperatorTuple ι}
    {r : H4OriginalRootAtEndpointV1 (α := α) O 0}
    (B : J6eObjectBetaEntry Λ O r Can) (hB : IsValidJ6eObjectBetaEntry Λ O r Can B) :
    let M := Can Λ B.gE B.hgE
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine M.Q_can
    IsCalibratedAffineComparison C D B.data.h_beta ∧ B.data.h_beta.base = id ∧
    IsCalibratedAffineComparison D C B.data.h_betaInv ∧ B.data.h_betaInv.base = id ∧
    ∃ h0 : (0 : MPt) ∈ M.W_can, IsValidJ6eFixedMarkLegData Λ O M.Q_can
      B.data.h_beta B.data.h_betaInv r (M.oldQ_can 0 h0) B.data.betaLeg := by
  have e := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h0, _, hLeg, _⟩ := e.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, h0, hLeg⟩

-- Compare any pair of vertical readings based over id against the very
-- same lower arrow. This also works on a chart with only origin data.
private lemma returnFace (recog : T_5_7_affine_recognition_v1)
    (cal : T_5_7_calibrated_affine_equivalence_v1)
    (comp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι κ μ ν : Type} {A : CalibratedAffineTuple ι} {E : CalibratedAffineTuple κ}
    {P : CalibratedAffineTuple μ} {Q : CalibratedAffineTuple ν}
    (ha : IsCalibratedAffineObject Λ A) (he : IsCalibratedAffineObject Λ E)
    (hp : IsCalibratedAffineObject Λ P) (hq : IsCalibratedAffineObject Λ Q)
    {f : CalibratedAffineHom ι κ} {v : CalibratedAffineHom μ ν}
    {l : CalibratedAffineHom ι μ} {r : CalibratedAffineHom κ ν}
    (hf : IsCalibratedAffineComparison A E f) (hv : IsCalibratedAffineComparison P Q v)
    (hl : IsCalibratedAffineComparison A P l) (hr : IsCalibratedAffineComparison E Q r)
    (hb : f.base = v.base) (lb : l.base = id) (rb : r.base = id) :
    CalibratedAffineComparisonGermEq A Q (h4CompAffHom E f r) (h4CompAffHom P l v) := by
  refine return_germ recog cal ha hq (comp Λ _ _ _ A E Q f r ha he hq hf hr)
    (comp Λ _ _ _ A P Q l v ha hp hq hl hv) (Eventually.of_forall fun x => ?_)
  change r.base (f.base x) = v.base (l.base x)
  simp only [lb, rb, hb, id_eq]

private lemma returnIdentity (g : MetricField) : ActualNonlinearMetricPullback.pullback id g = g := by
  have hJ : ∀ x : Point, ActualNonlinearMetricPullback.jacobian id x = 1 := fun x => by
    ext a b
    simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  funext x
  simp [ActualNonlinearMetricPullback.pullback, hJ x]

/-- Use the marked affine comparisons on the prescribed origin refinements.
Lift their composites between the two independent presentations once, then
use the two preassigned beta legs for both directions of the square. -/
theorem S_j_6e_origin_return_square_v6_v1
    (recog : T_5_7_affine_recognition_v1)
    (cal : T_5_7_calibrated_affine_equivalence_v1)
    (comp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (leg : T_j_6e_h2a2_fixed_mark_leg_v1)
    (square : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    (readRoot : T_j_6e_h4e_source_reindex_root_read_v1) :
    T_j_6e_origin_return_square_v6 := by
  intro Can β hCan hβ Λ κ γ _ Z R hZ F hF Y hY
  obtain ⟨S, hk, ht⟩ := returnRoot readRoot Z R F hF
  refine ⟨S,hk,ht,?_⟩
  intro B D M N A E P Q ι O h g C i j hc hh hg hi hj gh hg'
  have hb : IsValidJ6eObjectBetaEntry Λ Y S Can B := hβ Λ Y S hY
  have hd : IsValidJ6eObjectBetaEntry Λ Z R Can D := hβ Λ Z R hZ
  have ha : IsCalibratedAffineObject Λ A := return_cal hY
  have he : IsCalibratedAffineObject Λ E := return_cal hZ
  constructor
  · intro a ra
    have iso := (recog.2.2.1 Λ ι κ C A hc ha a B.gE ra hb.1).1 i hi
    have pb := iso.2.2.2
    change ActualNonlinearMetricPullback.pullback id B.gE =ᶠ[𝓝 (0 : MPt)] a at pb
    rw [returnIdentity] at pb
    exact pb.symm
  intro m n r s U V R₁ R₂ p q C₁ C₂ pb qb hp hq f u v w a a₁ a₂
  have hm : IsIndependentOperatorObjectV2 Λ M.Q_can := (hCan Λ B.gE B.hgE).2.2.1.2.2.2.2.2.2.1
  have hn : IsIndependentOperatorObjectV2 Λ N.Q_can := (hCan Λ D.gE D.hgE).2.2.1.2.2.2.2.2.2.1
  have hP : IsCalibratedAffineObject Λ P := return_cal hm
  have hQ : IsCalibratedAffineObject Λ Q := return_cal hn
  have h₁ : IsCalibratedAffineObject Λ C₁ := R₁.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₂ : IsCalibratedAffineObject Λ C₂ := R₂.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨bl,blb,bli,blib,hM,LL⟩ := return_beta_data B hb
  obtain ⟨dr,drb,dri,drib,hN,LR⟩ := return_beta_data D hd
  have hf : IsCalibratedAffineComparison A E f :=
    comp Λ _ _ _ A C₂ E _ _ ha h₂ he
      (comp Λ _ _ _ A C₁ C₂ _ _ ha h₁ h₂
        (comp Λ _ _ _ A C C₁ j R₁.toHom ha hc h₁ hj R₁.forward) hp) R₂.backward
  have hu : IsCalibratedAffineComparison E A u :=
    comp Λ _ _ _ E C A _ _ he hc ha
      (comp Λ _ _ _ E C₁ C _ _ he h₁ hc
        (comp Λ _ _ _ E C₂ C₁ R₂.toHom q he h₂ h₁ R₂.forward hq) R₁.backward) hi
  have fb : f.base = h.base := by
    funext x
    change R₂.fromHom.base (p.base (R₁.toHom.base x)) = h.base x
    simp only [R₂.fromBase,R₁.toBase,pb,id_eq]
  have ub : u.base = g.base := by
    funext x
    change R₁.fromHom.base (q.base (R₂.toHom.base x)) = g.base x
    simp only [R₁.fromBase,R₂.toBase,qb,id_eq]
  have hv : IsCalibratedAffineComparison P Q v :=
    comp Λ _ _ _ P E Q _ _ hP he hQ
      (comp Λ _ _ _ P A E _ _ hP ha he bli hf) dr
  have hw : IsCalibratedAffineComparison Q P w :=
    comp Λ _ _ _ Q A P _ _ hQ ha hP
      (comp Λ _ _ _ Q E A _ _ hQ he ha dri hu) bl
  have vb : v.base = h.base := by
    funext x
    change D.data.h_beta.base (f.base (B.data.h_betaInv.base x)) = h.base x
    simp only [drb,fb,blib,id_eq]
  have wb : w.base = g.base := by
    funext x
    change B.data.h_beta.base (u.base (D.data.h_betaInv.base x)) = g.base x
    simp only [blb,ub,drib,id_eq]
  have aa : IsCalibratedAffineComparison C P a := comp Λ _ _ _ C A P i _ hc ha hP hi bl
  have aa₁ : IsCalibratedAffineComparison C₁ P a₁ := comp Λ _ _ _ C₁ C P _ _ h₁ hc hP R₁.backward aa
  have aa₂ : IsCalibratedAffineComparison C₂ Q a₂ := comp Λ _ _ _ C₂ E Q _ _ h₂ he hQ R₂.backward dr
  have ab : a.base = id := blb
  have ab₁ : a₁.base = id := by
    funext x
    change a.base (R₁.fromHom.base x) = x
    simp only [ab,R₁.fromBase,id_eq]
  have ab₂ : a₂.base = id := by
    funext x
    change D.data.h_beta.base (R₂.fromHom.base x) = x
    simp only [drb,R₂.fromBase,id_eq]
  have vw : (w.base ∘ v.base) =ᶠ[𝓝 (0 : MPt)] id := by rw [wb,vb]; exact gh
  have wv : (v.base ∘ w.base) =ᶠ[𝓝 (0 : MPt)] id := by rw [wb,vb]; exact hg'
  let S' := M.oldQ_can 0 hM
  let R' := N.oldQ_can 0 hN
  obtain ⟨L,hL,_⟩ := leg.1 Λ Y Z f u S R hY hZ hf hu
    (by rw [fb,ub]; exact gh) (by rw [fb,ub]; exact hg')
  obtain ⟨K,hK,_⟩ := leg.1 Λ M.Q_can N.Q_can v w S' R' hm hn hv hw vw wv
  have fe := returnFace recog cal comp ha he hP hQ hf hv bl dr (fb.trans vb.symm) blb drb
  have ue := returnFace recog cal comp he ha hQ hP hu hw dr bl (ub.trans wb.symm) drb blb
  refine ⟨hf,hu,fb,ub,?_,?_,?_,?_,hv,hw,vb,wb,?_,?_,?_,?_,?_,?_,fe,ue,
    hM,hN,L,K,hL,hK,LL,LR,?_,?_⟩
  · exact return_germ recog cal ha he hf (comp Λ _ _ _ A C E j h ha hc he hj hh)
      (Eventually.of_forall (congrFun fb))
  · exact return_germ recog cal he ha hu (comp Λ _ _ _ E C A g i he hc ha hg hi)
      (Eventually.of_forall (congrFun ub))
  · exact (recog.2.2.1 Λ κ κ A E ha he B.gE D.gE hb.1 hd.1).1 f hf
  · exact (recog.2.2.1 Λ κ κ E A he ha D.gE B.gE hd.1 hb.1).1 u hu
  · exact return_germ recog cal hP hP (comp Λ _ _ _ P Q P v w hP hQ hP hv hw)
      (recog.2.1.1 Λ _ P hP) vw
  · exact return_germ recog cal hQ hQ (comp Λ _ _ _ Q P Q w v hQ hP hQ hw hv)
      (recog.2.1.1 Λ _ Q hQ) wv
  · exact returnFace recog cal comp hc he hP hQ hh hv aa dr vb.symm ab drb
  · exact returnFace recog cal comp he hc hQ hP hg hw dr aa wb.symm drb ab
  · exact returnFace recog cal comp h₁ h₂ hP hQ hp hv aa₁ aa₂ (pb.trans vb.symm) ab₁ ab₂
  · exact returnFace recog cal comp h₂ h₁ hQ hP hq hw aa₂ aa₁ (qb.trans wb.symm) ab₂ ab₁
  · exact square.2 Λ Y Z M.Q_can N.Q_can f u v w
      B.data.h_beta B.data.h_betaInv D.data.h_beta D.data.h_betaInv S R S' R'
      L K B.data.betaLeg D.data.betaLeg hY hZ hm hn hf hu hv hw bl bli dr dri fe.1 hL hK LL LR
  · exact square.2 Λ Z Y N.Q_can M.Q_can u f w v
      D.data.h_beta D.data.h_betaInv B.data.h_beta B.data.h_betaInv R S R' S'
      L.symm K.symm D.data.betaLeg B.data.betaLeg hZ hY hn hm hu hf hw hv dr dri bl bli ue.1
      (leg.2 Λ Y Z f u S R L hL) (leg.2 Λ M.Q_can N.Q_can v w S' R' K hK) LR LL

end ProjectiveTwistorEinsteinGerms.Cards
end
