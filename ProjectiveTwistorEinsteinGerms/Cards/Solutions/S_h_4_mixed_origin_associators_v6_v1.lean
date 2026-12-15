module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_associators_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
-- Local restrictions as in the original H.4 triangle. Uniqueness on
-- a smaller source uses the intersection with each local test domain.
private theorem gt912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma gt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩
private lemma gt912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩
private theorem tw912_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private theorem tw912_classical {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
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
    rwa [tw912_project _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,tw912_project _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

private lemma edgeNarrow
    {Ω Δ : Set E} {I W I' W' : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {a : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω I W f a)
    (op : IsOpen Δ) (sp : Δ ⊆ Ω) (oi : IsOpen I') (ci : f1IsConic I') (si : I' ⊆ I)
    (ow : IsOpen W') (cw : f1IsConic W') (sw : W' ⊆ W)
    (m : ∀ p ∈ Δ, MapsTo (f p) W' I') : h912ForwardEdgeV1 Δ I' W' f a :=
  ⟨op,oi,ci,ow,cw,h.cont.mono (prod_mono sp sw),
   fun p hp z hz => h.homog p (sp hp) z (sw hz),m,
   fun p hp X Y ox cx sx oy cy sy => h.sheaf p (sp hp) X Y ox cx (sx.trans si)
     oy cy (sy.trans sw),
   fun B X Y ob sb ox cx sx oy cy sy => h.transport B X Y ob (sb.trans sp) ox cx
     (sx.trans si) oy cy (sy.trans sw)⟩

private lemma gaugeNarrow (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Ω Δ : Set E} {I W I' W' : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A a : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (h : H4OriginGaugeV6 Ω I W f A a U)
    (op : IsOpen Δ) (sp : Δ ⊆ Ω) (oi : IsOpen I') (ci : f1IsConic I') (si : I' ⊆ I)
    (ow : IsOpen W') (cw : f1IsConic W') (sw : W' ⊆ W)
    (m : ∀ p ∈ Δ, MapsTo (f p) W' I') : H4OriginGaugeV6 Δ I' W' f A a U := by
  refine ⟨edgeNarrow h.old op sp oi ci si ow cw sw m,
    edgeNarrow h.new op sp oi ci si ow cw sw m,
    fun p hp => tools.1.1 _ _ _ ow cw sw (h.unit p (sp hp)),
    gt912_narrow h.joint op sp ow cw sw,gt912_narrow h.adjoint op sp ow cw sw,⟨?_,?_⟩,?_⟩
  · intro p hp X Y ox cx sx oy cy sy
    exact h.gauge.sections p (sp hp) X Y ox cx (sx.trans si) oy cy (sy.trans sw)
  · intro B X Y ob sb ox cx sx oy cy sy
    exact h.gauge.families B X Y ob (sb.trans sp) ox cx (sx.trans si) oy cy (sy.trans sw)
  intro p hp Y oy cy sy Q hQ e
  apply h.unique p (sp hp) Y oy cy (sy.trans sw) Q hQ
  intro X ox cx _ fx Z hZ
  exact e (X ∩ I') (ox.inter oi) (gt912_inter cx ci) inter_subset_right
    (fun _ hy => ⟨fx hy,m p hp (sy hy)⟩) Z
    (gt912_analytic_mono (ox.inter oi) (gt912_inter cx ci) inter_subset_left hZ)

-- The joint family, jet, and rectangle arguments of the recharted
-- associators apply to each literal edge, without its inverse.
private lemma rt912_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩


private lemma rt912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma rt912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma rt912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rt912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma rt912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma rt912_cut (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {X Y : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B X Y f A)
    {p : E} (hp : p ∈ B) {q : F1PhasePt} (hq : q ∈ Y)
    {I J : Set F1PhasePt} (hi : IsOpen I) (hic : f1IsConic I) (hqi : q ∈ I)
    (hj : IsOpen J) (hjc : f1IsConic J) (hqj : f p q ∈ J) :
    ∃ (Δ : Set E) (D : Set F1PhasePt), IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ B ∧
      IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ Y ∧ D ⊆ I ∧
      ∀ a ∈ Δ, MapsTo (f a) D J := by
  obtain ⟨Δ,D,ho,hm,hs,hDo,hDc,hDq,hDY,hMap⟩ :=
    rect B Y J f h.paramOpen h.tgtOpen h.tgtConic hj hjc h.cont h.homog p hp q hq hqj
  exact ⟨Δ,D ∩ I,ho,hm,hs,hDo.inter hi,gt912_inter hDc hic,⟨hDq,hqi⟩,
    fun _ hz => hDY hz.1,inter_subset_right,fun a ha _ hz => hMap a ha hz.1⟩

private lemma rt912_joint {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) : H4JointAnalyticOpTransportV1 Ω S U A :=
  h.transport Ω S U h.paramOpen Subset.rfl h.srcOpen h.srcConic Subset.rfl
    h.tgtOpen h.tgtConic Subset.rfl h.maps

private lemma rt912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma rt912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(rt912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

-- Local symbol calculations as in the H.4 direct triangle.
private lemma gt912_same {W : Set F1PhasePt} (X : F1ZSym) : f1ZEqOn W X X :=
  fun _ _ _ => rfl

private lemma reverseEq {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm


private lemma chain {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)


private lemma edgeCancel_adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ


private lemma edgeCancel_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)


private lemma edgeCancel_g5Ad_comp (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {P Q A : F1ZSym} {m : ℤ}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad P m (g5Ad Q m A)) (g5Ad (f1ZProd 0 0 P Q) m A) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hPr := hF1_7.1 U hP.2.1
  have hAssoc := hF1_7.2.2.1 U
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP
  have hQa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 Q hQ
  have hQA : f1ZIsAnalytic m U (f1ZProd 0 m Q A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m Q A hQ hA
  have hPQ : f1ZIsAnalytic 0 U (f1ZProd 0 0 P Q) := by
    simpa only [add_zero] using hF1_6.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ
  have hPQA : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 P Q) A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m _ A hPQ hA
  have h1 : f1ZEqOn U (f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q)))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q)) := by
    have ha1 := hAssoc 0 m 0 P (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q) hP hQA hQa
    have ha2 := hAssoc 0 0 m P Q A hP hQ hA
    simp only [zero_add, add_zero] at ha1 ha2
    exact chain (reverseEq ha1) (hPr m 0 _ _ _ _ (reverseEq ha2) (fun _ _ _ => rfl))
  have h2 := hAssoc m 0 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hPQA hQa hPa
  simp only [add_zero] at h2
  have hAdj := edgeCancel_adj_prod hF1 hP hQ
  exact chain (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl))
    (chain h2 (hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (reverseEq hAdj)))


private lemma edgeCancel_g5Ad_unit_congr (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) {m : ℤ} {P Q A : F1ZSym}
    (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (g5Ad P m A) (g5Ad Q m A) := by
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 P Q hPQ
  exact hPr m 0 _ _ _ _ (hPr 0 m _ _ _ _ hPQ (fun _ _ _ => rfl)) hAdj


private lemma edgeCancel_g5Ad_inv_cancel (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUc : f1IsConic U) {m : ℤ} {P A : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad (f1ZAdjoint 0 P) m (g5Ad P m A)) A := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hUo : IsOpen U := hA.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hTD : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have hOneAdj : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q _
    show f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 f1ZOne)) d q.1 q.2 = f1OfDrop 0 f1DropOne d q.1 q.2
    rw [hTD]; simp only [f1OfDrop]
    split_ifs
    · exact hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2 _ q
    · rfl
  have hPr := hF1_7.1 U hUo
  have hOneL := hF1_7.2.2.2.1 U m A hA
  have hOneR := hF1_7.2.2.2.2.1 U m A hA
  exact chain (edgeCancel_g5Ad_comp hF1 hPa hP.1 hA)
    (chain (edgeCancel_g5Ad_unit_congr hF1 hUo hUc hP.2.2.1)
      (chain (hPr m 0 _ _ _ _ hOneL hOneAdj) hOneR))
private lemma s34c1_g5Ad_map (hF1 : T_f_1_local_model_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hTo : IsOpen V_tgt) (hL : f1IsLocalOpMap V_src V_tgt φ E)
    {P A : F1ZSym} {m : ℤ} (hP : f1ZIsAnalytic 0 V_src P) (hA : f1ZIsAnalytic m V_src A) :
    f1ZEqOn V_tgt (φ (g5Ad P m A)) (g5Ad (φ P) m (φ A)) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 V_src 0 P hP
  have hPA : f1ZIsAnalytic m V_src (f1ZProd 0 m P A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 V_src 0 m P A hP hA
  refine chain (hL.2.2.2.2.2.1 m 0 _ _ hPA hPa) ?_
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hTo m 0 _ _ _ _ (hL.2.2.2.2.2.1 0 m P A hP hA) (hL.2.2.2.2.2.2 0 P hP)

private lemma gt912_cancel (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P)
    (e : f1ZEqOn W (f1ZProd 0 0 X Y) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 X (f1ZProd 0 0 Y P)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have a := laws.2.2.1 W 0 0 0 X Y P hx hy hp
  exact chain (reverseEq a) (chain
    (laws.1 W hx.2.1 0 0 _ _ _ _ e (gt912_same P)) (laws.2.2.2.1 W 0 P hp))

-- A test on a smaller source may vary with all parameters. The direct
-- word supplies joint analyticity. Equality then transfers the same
-- compact-product bounds to the other word.
private lemma mixedFamily (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {S W : Set F1PhasePt}
    {t : E → F1PhasePt → F1PhasePt} {a c : E → F1ZSym → F1ZSym} {X : E → F1ZSym}
    (edge : h912ForwardEdgeV1 Ω S W t c) (hx : f4FamilyIsAnalytic 0 Ω W X)
    (act : ∀ p ∈ Ω, ∀ J F, IsOpen J → f1IsConic J → J ⊆ S →
      IsOpen F → f1IsConic F → F ⊆ W → MapsTo (t p) F J →
      ∀ m P, f1ZIsAnalytic m J P → f1ZEqOn F (a p P) (g5Ad (X p) m (c p P))) :
    h912GaugeLawV1 Ω S W t a c X := by
  refine ⟨act,?_⟩
  intro B J F ob sb oj cj sj of' cf sf mf m P hP
  have x := gt912_narrow hx ob sb of' cf sf
  have C := edge.transport B J F ob sb oj cj sj of' cf sf mf m P hP
  have l : f4FamilyIsAnalytic m B F (fun p => f1ZProd 0 m (X p) (c p (P p))) := by
    simpa only [zero_add] using mul.2.2.2.1 0 m B F _ _ x C
  have r : f4FamilyIsAnalytic m B F (fun p => g5Ad (X p) m (c p (P p))) := by
    simpa only [g5Ad,add_zero] using mul.2.2.2.1 m 0 B F _ _ l (adj _ _ _ x)
  have e := fun p hp => act p (sb hp) J F oj cj sj of' cf sf (mf p hp) m (P p) (rt912_fibre hP hp)
  exact rt912_eq jets (rt912_family_congr r (fun p hp => reverseEq (e p hp))) r e

-- Equating the two conjugations determines a normalized competitor
-- K* X for the direct unit R, where K is the image of the Z associator.
private lemma mixedUnique (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Ω : Set E} {H A : Set F1PhasePt}
    {t : E → F1PhasePt → F1PhasePt} {a c : E → F1ZSym → F1ZSym} {R : E → F1ZSym}
    (hr : H4OriginGaugeV6 Ω H A t a c R)
    {p : E} (hp : p ∈ Ω) {K X : F1ZSym}
    (hk : g5IsNormalizedUnitary A K) (hx : g5IsNormalizedUnitary A X)
    (act : ∀ J, IsOpen J → f1IsConic J → J ⊆ H → MapsTo (t p) A J →
      ∀ P, f1ZIsAnalytic 0 J P → f1ZEqOn A (g5Ad K 0 (a p P)) (g5Ad X 0 (c p P))) :
    f1ZEqOn A X (f1ZProd 0 0 K (R p)) := by
  have oa := hr.old.tgtOpen
  have ca := hr.old.tgtConic
  have hd := tools.1.2.1 _ _ hk
  have uq := tools.1.2.2.1 _ _ _ hd hx
  have eq : f1ZEqOn A (f1ZProd 0 0 (f1ZAdjoint 0 K) X) (R p) := by
    apply hr.unique p hp A oa ca Subset.rfl _ uq
    intro J oj cj sj m P hP
    have h₁ := ((hr.old.sheaf p hp J A oj cj sj oa ca Subset.rfl m).2.2.2.2.1 0 P hP).1
    have h₂ := ((hr.new.sheaf p hp J A oj cj sj oa ca Subset.rfl m).2.2.2.2.1 0 P hP).1
    exact chain (reverseEq (edgeCancel_g5Ad_inv_cancel alg ca hk h₁)) (chain
      (edgeCancel_g5Ad_congr alg oa (P := f1ZAdjoint 0 K) (m := 0) (act J oj cj sj m P hP))
      (edgeCancel_g5Ad_comp alg hd.1 hx.1 h₂))
  exact chain (reverseEq (gt912_cancel alg hk.1 hd.1 hx.1 hk.2.2.2))
    (alg.2.2.2.2.2.2.2.2.2.2.2.1 A oa 0 0 _ _ _ _ (gt912_same K) eq)

-- All the edges in this calculation are on one six-vertex diagram.
-- Latin letters are the O operators, Greek letters the Z operators.
private lemma mixedOnWindow (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {A M N S L H : Set F1PhasePt}
    {gi gj gk f h F G J : E → F1PhasePt → F1PhasePt}
    {ki kj kk a b c α β γ : E → F1ZSym → F1ZSym}
    {U V R Co Cz : E → F1ZSym}
    (ei : h912ForwardEdgeV1 Ω M A gi ki)
    (ek : h912ForwardEdgeV1 Ω H L gk kk)
    (eo : h912ForwardEdgeV1 Ω N A f a)
    (ez : h912ForwardEdgeV1 Ω H S G β)
    (ez' : h912ForwardEdgeV1 Ω H M J γ)
    (hu : H4OriginGaugeV6 Ω S A (fun p x => F p (gi p x))
      (fun p P => ki p (α p P)) (fun p P => a p (kj p P)) U)
    (hv : H4OriginGaugeV6 Ω H N (fun p x => G p (gj p x))
      (fun p P => kj p (β p P)) (fun p P => b p (kk p P)) V)
    (hr : H4OriginGaugeV6 Ω H A (fun p x => J p (gi p x))
      (fun p P => ki p (γ p P)) (fun p P => c p (kk p P)) R)
    (ij : ∀ p ∈ Ω, ∀ x ∈ A, F p (gi p x) = gj p (f p x))
    (ik : ∀ p ∈ Ω, ∀ x ∈ A, J p (gi p x) = gk p (h p x))
    (oh : ∀ p ∈ Ω, MapsTo (h p) A L)
    (zh : ∀ p ∈ Ω, ∀ x ∈ M, G p (F p x) = J p x)
    (co : f4FamilyIsAnalytic 0 Ω A Co) (cz : f4FamilyIsAnalytic 0 Ω M Cz)
    (uo : ∀ p ∈ Ω, g5IsNormalizedUnitary A (Co p))
    (uz : ∀ p ∈ Ω, g5IsNormalizedUnitary M (Cz p))
    (to' : ∀ p ∈ Ω, ∀ D, IsOpen D → f1IsConic D → D ⊆ L → MapsTo (h p) A D →
      ∀ P, f1ZIsAnalytic 0 D P → f1ZEqOn A (a p (b p P)) (g5Ad (Co p) 0 (c p P)))
    (tz : ∀ p ∈ Ω, ∀ D W, IsOpen D → f1IsConic D → D ⊆ H →
      IsOpen W → f1IsConic W → W ⊆ M → MapsTo (J p) W D →
      ∀ m P, f1ZIsAnalytic m D P → f1ZEqOn W (α p (β p P)) (g5Ad (Cz p) m (γ p P))) :
    let X := fun p => f1ZProd 0 0 (f1ZProd 0 0 (U p) (a p (V p))) (Co p)
    let Y := fun p => f1ZProd 0 0 (ki p (Cz p)) (R p)
    f4FamilyIsAnalytic 0 Ω A (fun p => ki p (Cz p)) ∧
    (∀ p ∈ Ω, g5IsNormalizedUnitary A (Co p) ∧ g5IsNormalizedUnitary M (Cz p) ∧
      g5IsNormalizedUnitary A (ki p (Cz p)) ∧ g5IsNormalizedUnitary A (X p) ∧
      g5IsNormalizedUnitary A (Y p)) ∧
    h912SymbolEquationV1 0 Ω A X Y ∧
    h912SymbolEquationV1 0 Ω A (fun p => f1ZAdjoint 0 (X p)) (fun p => f1ZAdjoint 0 (Y p)) ∧
    let law := fun T => h912GaugeLawV1 Ω H A (fun p x => J p (gi p x))
      (fun p P => ki p (α p (β p P))) (fun p P => c p (kk p P)) T
    law X ∧ law Y := by
  intro X Y
  let K := fun p => ki p (Cz p)
  let B := fun p => f1ZProd 0 0 (U p) (a p (V p))
  have oa := ei.tgtOpen
  have ca := ei.tgtConic
  have ka : f4FamilyIsAnalytic 0 Ω A K := rt912_joint ei 0 _ cz
  have xa : f4FamilyIsAnalytic 0 Ω A X :=
    rt912_prod mul (rt912_prod mul hu.joint (rt912_joint eo 0 _ hv.joint)) co
  have ya : f4FamilyIsAnalytic 0 Ω A Y := rt912_prod mul ka hr.joint
  have ku (p : E) (hp : p ∈ Ω) : g5IsNormalizedUnitary A (K p) :=
    tools.1.2.2.2.1 _ _ M A _ _ _ (ei.sheaf p hp) ei.srcOpen ei.srcConic Subset.rfl
      oa ca Subset.rfl (ei.maps p hp) (uz p hp)
  have bu (p : E) (hp : p ∈ Ω) : g5IsNormalizedUnitary A (B p) :=
    tools.1.2.2.1 _ _ _ (hu.unit p hp) (tools.1.2.2.2.1 _ _ N A _ _ _ (eo.sheaf p hp)
      eo.srcOpen eo.srcConic Subset.rfl oa ca Subset.rfl (eo.maps p hp) (hv.unit p hp))
  have xu (p : E) (hp : p ∈ Ω) : g5IsNormalizedUnitary A (X p) :=
    tools.1.2.2.1 _ _ _ (bu p hp) (uo p hp)
  have direct (p : E) (hp : p ∈ Ω) (D W : Set F1PhasePt)
      (od : IsOpen D) (cd : f1IsConic D) (sd : D ⊆ H)
      (ow : IsOpen W) (cw : f1IsConic W) (sw : W ⊆ A)
      (mw : MapsTo (fun x => J p (gi p x)) W D)
      (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m D P) :
      f1ZEqOn W (ki p (α p (β p P))) (g5Ad (K p) m (ki p (γ p P))) := by
    let I := M ∩ J p ⁻¹' D
    obtain ⟨oi,ci⟩ := rt912_pre ez' hp od cd
    have si : I ⊆ M := inter_subset_left
    have mi : MapsTo (J p) I D := fun _ e => e.2
    have wi : MapsTo (gi p) W I := fun _ e => ⟨ei.maps p hp (sw e),mw e⟩
    have li := ei.sheaf p hp I W oi ci si ow cw sw wi
    have lc := ez'.sheaf p hp D I od cd sd oi ci si mi
    exact chain (li.1 _ _ (tz p hp D I od cd sd oi ci si mi m P hP))
      (s34c1_g5Ad_map alg ow li (gt912_analytic_mono oi ci si (uz p hp).1)
        (lc.2.2.2.2.1 m P hP).1)
  have xy (p : E) (hp : p ∈ Ω) : f1ZEqOn A (X p) (Y p) := by
    apply mixedUnique alg tools hr hp (ku p hp) (xu p hp)
    intro D od cd sd m P hP
    let I := S ∩ G p ⁻¹' D
    let W := N ∩ (fun x => G p (gj p x)) ⁻¹' D
    let T := L ∩ gk p ⁻¹' D
    obtain ⟨oi,ci⟩ := rt912_pre ez hp od cd
    obtain ⟨ow,cw⟩ := rt912_pre hv.old hp od cd
    obtain ⟨ot,ct⟩ := rt912_pre ek hp od cd
    have si : I ⊆ S := inter_subset_left
    have sw : W ⊆ N := inter_subset_left
    have st : T ⊆ L := inter_subset_left
    have ai : MapsTo (fun x => F p (gi p x)) A I := by
      intro x e
      refine ⟨hu.old.maps p hp e,show G p (F p (gi p x)) ∈ D from ?_⟩
      rw [zh p hp _ (ei.maps p hp e)]
      exact m e
    have aw : MapsTo (f p) A W := by
      intro x e
      refine ⟨eo.maps p hp e,show G p (gj p (f p x)) ∈ D from ?_⟩
      rw [← ij p hp x e]
      exact (ai e).2
    have at' : MapsTo (h p) A T := by
      intro x e
      refine ⟨oh p hp e,show gk p (h p x) ∈ D from ?_⟩
      rw [← ik p hp x e]
      exact m e
    have id' : MapsTo (G p) I D := fun _ e => e.2
    have wd : MapsTo (fun x => G p (gj p x)) W D := fun _ e => e.2
    have td : MapsTo (gk p) T D := fun _ e => e.2
    have test := ((ez.sheaf p hp D I od cd sd oi ci si id').2.2.2.2.1 0 P hP).1
    have endTest := ((ek.sheaf p hp D T od cd sd ot ct st td).2.2.2.2.1 0 P hP).1
    have mid := ((hv.new.sheaf p hp D W od cd sd ow cw sw wd).2.2.2.2.1 0 P hP).1
    have last := ((hr.new.sheaf p hp D A od cd sd oa ca Subset.rfl m).2.2.2.2.1 0 P hP).1
    have localA := eo.sheaf p hp W A ow cw sw oa ca Subset.rfl aw
    have l₁ := hu.gauge.sections p hp I A oi ci si oa ca Subset.rfl ai 0 (β p P) test
    have l₂ := hv.gauge.sections p hp D W od cd sd ow cw sw wd 0 P hP
    have l₃ := to' p hp T ot ct st at' (kk p P) endTest
    have vu := gt912_analytic_mono ow cw sw (hv.unit p hp).1
    have e₁ := chain (localA.1 _ _ l₂) (s34c1_g5Ad_map alg oa localA vu mid)
    have e₂ := edgeCancel_g5Ad_comp alg (hu.unit p hp).1 (localA.2.2.2.2.1 0 _ vu).1
      (localA.2.2.2.2.1 0 _ mid).1
    have e₃ := edgeCancel_g5Ad_comp alg (bu p hp).1 (uo p hp).1 last
    exact chain (reverseEq (direct p hp D A od cd sd oa ca Subset.rfl m 0 P hP))
      (chain l₁ (chain (edgeCancel_g5Ad_congr alg oa (P := U p) (m := 0) e₁)
        (chain e₂ (chain (edgeCancel_g5Ad_congr alg oa (P := B p) (m := 0) l₃) e₃))))
  have lawY : h912GaugeLawV1 Ω H A (fun p x => J p (gi p x))
      (fun p P => ki p (α p (β p P))) (fun p P => c p (kk p P)) Y := by
    apply mixedFamily mul adj jets hr.new ya
    intro p hp D W od cd sd ow cw sw m d P hP
    have r := hr.gauge.sections p hp D W od cd sd ow cw sw m d P hP
    have an := ((hr.new.sheaf p hp D W od cd sd ow cw sw m).2.2.2.2.1 d P hP).1
    exact chain (direct p hp D W od cd sd ow cw sw m d P hP)
      (chain (edgeCancel_g5Ad_congr alg ow (P := K p) (m := d) r)
        (edgeCancel_g5Ad_comp alg (gt912_analytic_mono ow cw sw (ku p hp).1)
          (gt912_analytic_mono ow cw sw (hr.unit p hp).1) an))
  refine ⟨ka,fun p hp => ⟨uo p hp,uz p hp,ku p hp,xu p hp,
    tools.1.2.2.1 _ _ _ (ku p hp) (hr.unit p hp)⟩,
    rt912_eq jets xa ya xy,rt912_eq jets (adj _ _ _ xa) (adj _ _ _ ya) (fun p hp =>
      alg.2.2.2.2.2.2.2.2.2.2.2.2.1 A oa ca 0 _ _ (xy p hp)),?_,lawY⟩
  apply mixedFamily mul adj jets hr.new xa
  intro p hp D W od cd sd ow cw sw m d P hP
  have yx : f1ZEqOn W (Y p) (X p) := fun n z hz => (xy p hp n z (sw hz)).symm
  exact chain (lawY.sections p hp D W od cd sd ow cw sw m d P hP)
    (edgeCancel_g5Ad_unit_congr alg ow cw yx)

-- Start at the final Z vertex. Pull back a rectangle for each incoming
-- edge. The literal phase cocycles put the direct edges in those same
-- rectangles. Intersect all parameter domains only after fixing the cones.
theorem S_h_4_mixed_origin_associators_v6_v1
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) :
    T_h_4_mixed_origin_associators_v6 := by
  intro D ι κ _ _ O Z i j k u v w Λo Λz Bo Bz Δ₁ Δ₂ Δ₃
    Po Pz A₁ M₁ N₁ S₁ A₂ M₂ N₂ S₂ A₃ M₃ N₃ S₃
    gi gj gk ki kj kk U V R fo fz φo φz square Co Cz
    old src ho ao hz az t₁ t₂ t₃ to' tz b bo bz b₁ b₂ b₃ z zo zz z₁ z₂ z₃ X Y
  obtain ⟨i₁,s₁,o₁,j₁,c₁,r₁⟩ := t₁
  obtain ⟨j₂,s₂,o₂,k₂,c₂,r₂⟩ := t₂
  obtain ⟨i₃,s₃,o₃,k₃,c₃,r₃⟩ := t₃
  have eqo : fo j k b (fo i j b z) = fo i k b z :=
    tw912_classical (old b bo) i j k z (ho b bo zo)
  have eqz : fz v w b (fz u v b (gi b z)) = fz u w b (gi b z) :=
    tw912_classical (src b bz) u v w _ (hz b bz zz)
  let H := S₂ ∩ S₃
  have oh := s₂.srcOpen.inter s₃.srcOpen
  have ch := gt912_inter s₂.srcConic s₃.srcConic
  have zn := o₁.maps b b₁ z₁
  have zl : fo i k b z ∈ N₂ := eqo ▸ o₂.maps b b₂ z₂
  have zs : fz u v b (gi b z) ∈ M₂ := by
    rw [c₁ b b₁ z z₁]
    exact j₂.maps b b₂ z₂
  have zh : fz u w b (gi b z) ∈ H :=
    ⟨eqz ▸ s₂.maps b b₂ zs,r₃.old.maps b b₃ z₃⟩
  have zk : gk b (fo i k b z) ∈ H := by rw [← c₃ b b₃ z z₃]; exact zh
  obtain ⟨B₁,L,ob₁,p₁,d₁,ol,cl,pl,l₂,l₃,mk⟩ :=
    rt912_cut rect k₂ b₂ zl o₃.srcOpen o₃.srcConic (o₃.maps b b₃ z₃) oh ch zk
  obtain ⟨B₂,S,ob₂,p₂,_,os,cs,ps,s₂',s₁',ms⟩ :=
    rt912_cut rect s₂ b₂ zs s₁.srcOpen s₁.srcConic (r₁.old.maps b b₁ z₁)
      oh ch (by rw [eqz]; exact zh)
  obtain ⟨B₃,N',ob₃,p₃,_,on',cn',pn',n₂,n₁,mo⟩ :=
    rt912_cut rect o₂ b₂ z₂ o₁.srcOpen o₁.srcConic zn ol cl (by rw [eqo]; exact pl)
  obtain ⟨B₄,N,ob₄,p₄,_,on₀,cn,pn,_,nn,mj⟩ :=
    rt912_cut rect j₂ b₂ z₂ on' cn' pn' os cs (by rw [← c₁ b b₁ z z₁]; exact ps)
  obtain ⟨B₅,M,ob₅,p₅,_,om,cm,pm,m₁,mm,mz⟩ :=
    rt912_cut rect s₁ b₁ (i₁.maps b b₁ z₁) (az.1.2.1.inter i₃.srcOpen)
      (gt912_inter az.1.2.2.1 i₃.srcConic) ⟨zz,i₃.maps b b₃ z₃⟩ os cs ps
  obtain ⟨B₆,A',ob₆,p₆,_,oa',ca',pa',a₁,aa,mf⟩ :=
    rt912_cut rect o₁ b₁ z₁ (ao.1.2.1.inter o₃.tgtOpen)
      (gt912_inter ao.1.2.2.1 o₃.tgtConic) ⟨zo,z₃⟩ on₀ cn pn
  obtain ⟨B₇,A,ob₇,p₇,d₇,oa,ca,pa,_,an,mi⟩ :=
    rt912_cut rect i₁ b₁ z₁ oa' ca' pa' om cm pm
  let Δ := ((Bo ∩ Bz) ∩ Δ₃) ∩ (((B₁ ∩ B₂) ∩ (B₃ ∩ B₄)) ∩ ((B₅ ∩ B₆) ∩ B₇))
  have od : IsOpen Δ := ((ao.1.1.inter az.1.1).inter r₃.old.paramOpen).inter
    (((ob₁.inter ob₂).inter (ob₃.inter ob₄)).inter ((ob₅.inter ob₆).inter ob₇))
  have pd : b ∈ Δ := ⟨⟨⟨bo,bz⟩,b₃⟩,⟨⟨⟨p₁,p₂⟩,⟨p₃,p₄⟩⟩,⟨⟨p₅,p₆⟩,p₇⟩⟩⟩
  have do' : Δ ⊆ Bo := fun _ q => q.1.1.1
  have dz : Δ ⊆ Bz := fun _ q => q.1.1.2
  have e₁ : Δ ⊆ Δ₁ := fun _ q => d₇ q.2.2.2
  have e₂ : Δ ⊆ Δ₂ := fun _ q => d₁ q.2.1.1.1
  have e₃ : Δ ⊆ Δ₃ := fun _ q => q.1.2
  have sa : A ⊆ Po := fun _ q => (aa (an q)).1
  have sm : M ⊆ Pz := fun _ q => (mm q).1
  have so (p : D) (q : p ∈ Δ) : A ⊆ (O p).O3Op i j k := sa.trans (ho p (do' q))
  have sz (p : D) (q : p ∈ Δ) : M ⊆ (Z p).O3Op u v w := sm.trans (hz p (dz q))
  have po (p : D) (q : p ∈ Δ) (x : F1PhasePt) (y : x ∈ A) :
      fo j k p (fo i j p x) = fo i k p x :=
    tw912_classical (old p (do' q)) i j k x (so p q y)
  have pz (p : D) (q : p ∈ Δ) (x : F1PhasePt) (y : x ∈ M) :
      fz v w p (fz u v p x) = fz u w p x :=
    tw912_classical (src p (dz q)) u v w x (sz p q y)
  have ei := edgeNarrow i₁ od e₁ om cm m₁ oa ca (an.trans a₁) (fun p q => mi p q.2.2.2)
  have ej := edgeNarrow j₂ od e₂ os cs s₂' on₀ cn (nn.trans n₂) (fun p q => mj p q.2.1.2.2)
  have ek := edgeNarrow k₂ od e₂ oh ch inter_subset_left ol cl l₂ (fun p q => mk p q.2.1.1.1)
  have f := edgeNarrow o₁ od e₁ on₀ cn (nn.trans n₁) oa ca (an.trans a₁)
    (fun p q _ y => mf p q.2.2.1.2 (an y))
  have g := edgeNarrow o₂ od e₂ ol cl l₂ on₀ cn (nn.trans n₂)
    (fun p q _ y => mo p q.2.1.2.1 (nn y))
  have h := edgeNarrow o₃ od e₃ ol cl l₃ oa ca (fun _ q => (aa (an q)).2)
    (fun p q x y => by rw [← po p q x y]; exact g.maps p q (f.maps p q y))
  have F := edgeNarrow s₁ od e₁ os cs s₁' om cm m₁ (fun p q => mz p q.2.2.1.1)
  have G := edgeNarrow s₂ od e₂ oh ch inter_subset_left os cs s₂' (fun p q => ms p q.2.1.1.2)
  have J := edgeNarrow s₃ od e₃ oh ch inter_subset_right om cm (fun _ y => (mm y).2)
    (fun p q x y => by rw [← pz p q x y]; exact G.maps p q (F.maps p q y))
  have a := gaugeNarrow tools r₁ od e₁ os cs s₁' oa ca (an.trans a₁)
    (fun p q _ y => F.maps p q (ei.maps p q y))
  have d := gaugeNarrow tools r₂ od e₂ oh ch inter_subset_left on₀ cn (nn.trans n₂)
    (fun p q _ y => G.maps p q (ej.maps p q y))
  have r := gaugeNarrow tools r₃ od e₃ oh ch inter_subset_right oa ca (fun _ y => (aa (an y)).2)
    (fun p q _ y => J.maps p q (ei.maps p q y))
  have ij := fun p (q : p ∈ Δ) x (y : x ∈ A) => c₁ p (e₁ q) x (a₁ (an y))
  have jk := fun p (q : p ∈ Δ) x (y : x ∈ N) => c₂ p (e₂ q) x (n₂ (nn y))
  have ik := fun p (q : p ∈ Δ) x (y : x ∈ A) => c₃ p (e₃ q) x (aa (an y)).2
  have co := gt912_narrow ao od do' oa ca sa
  have cz := gt912_narrow az od dz om cm sm
  refine ⟨Δ,A,M,N,S,L,H,pd,pa,pm,pn,ps,pl,zh,
    fun _ q => ⟨⟨⟨⟨do' q,dz q⟩,e₁ q⟩,e₂ q⟩,e₃ q⟩,
    fun _ y => ⟨⟨sa y,a₁ (an y)⟩,(aa (an y)).2⟩,
    fun _ y => ⟨⟨sm y,m₁ y⟩,(mm y).2⟩,
    fun _ y => ⟨n₁ (nn y),n₂ (nn y)⟩,fun _ y => ⟨s₁' y,s₂' y⟩,
    fun _ y => ⟨l₂ y,l₃ y⟩,Subset.rfl,
    ⟨ei,F,f,ej,ij,a⟩,⟨ej,G,g,ek,jk,d⟩,⟨ei,J,h,ek,ik,r⟩,
    fun p q => ⟨po p q,pz p q⟩,co,cz,?_⟩
  refine mixedOnWindow alg tools mul adj jets ei ek f G J a d r ij ik h.maps pz co cz
    (fun p q => tools.1.1 _ _ _ oa ca (so p q) ((old p (do' q)).1.2.2.2.2.2.2.2.1 i j k))
    (fun p q => tools.1.1 _ _ _ om cm (sz p q) ((src p (dz q)).1.2.2.2.2.2.2.2.1 u v w)) ?_ ?_
  · intro p q T ot ct st at' P hP
    exact (old p (do' q)).2.2.1 i j k T A ot ct (st.trans (l₃.trans (to' p (e₃ q))))
      oa ca (so p q) at' 0 P hP
  intro p q T W ot ct st ow cw sw mw m P hP
  exact (src p (dz q)).2.2.1 u v w T W ot ct
    (st.trans (inter_subset_right.trans (tz p (e₃ q)))) ow cw (sw.trans (sz p q)) mw m P hP

end ProjectiveTwistorEinsteinGerms.Cards
end
