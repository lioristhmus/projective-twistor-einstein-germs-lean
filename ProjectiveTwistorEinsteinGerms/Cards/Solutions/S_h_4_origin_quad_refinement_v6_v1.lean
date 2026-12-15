module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_quad_refinement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_refinement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Local restrictions and the phase identity from the H.4 triangle.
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

private lemma gt912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma gt912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (gt912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩
private lemma gt912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma gt912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma gt912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(gt912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

-- Only order zero is needed for the uniqueness test. The algebra in
-- H.4c2c is used here with the local F.1 laws on the actual open set.
private lemma gt912_same {W : Set F1PhasePt} (X : F1ZSym) : f1ZEqOn W X X :=
  fun _ _ _ => rfl

private lemma gt912_sym {W : Set F1PhasePt} {X Y : F1ZSym} (e : f1ZEqOn W X Y) :
    f1ZEqOn W Y X := fun d z hz => (e d z hz).symm

private lemma gt912_trans {W : Set F1PhasePt} {X Y Z : F1ZSym}
    (e : f1ZEqOn W X Y) (f : f1ZEqOn W Y Z) : f1ZEqOn W X Z :=
  fun d z hz => (e d z hz).trans (f d z hz)

private lemma gt912_mul (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y : F1ZSym} (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) :
    f1ZIsAnalytic 0 W (f1ZProd 0 0 X Y) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy

private lemma gt912_adj (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X : F1ZSym} (hx : f1ZIsAnalytic 0 W X) :
    f1ZIsAnalytic 0 W (f1ZAdjoint 0 X) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 W 0 X hx

private lemma gt912_cancel (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P)
    (e : f1ZEqOn W (f1ZProd 0 0 X Y) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 X (f1ZProd 0 0 Y P)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have a := laws.2.2.1 W 0 0 0 X Y P hx hy hp
  exact gt912_trans (gt912_sym a) (gt912_trans
    (laws.1 W hx.2.1 0 0 _ _ _ _ e (gt912_same P)) (laws.2.2.2.1 W 0 P hp))

private lemma gt912_ad_congr (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P Q : F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (e : f1ZEqOn W X Y) (f : f1ZEqOn W P Q) :
    f1ZEqOn W (g5Ad X 0 P) (g5Ad Y 0 Q) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have prod := laws.1 W ho 0 0
  exact prod _ _ _ _ (prod _ _ _ _ e f) (laws.2.1 W ho hc 0 _ _ e)

private lemma gt912_ad_pair (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P) :
    f1ZEqOn W (g5Ad X 0 (g5Ad Y 0 P)) (g5Ad (f1ZProd 0 0 X Y) 0 P) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have assoc := laws.2.2.1 W 0 0 0
  have prod := laws.1 W hx.2.1 0 0
  have a := gt912_sym (assoc _ _ _ hx (gt912_mul alg hy hp) (gt912_adj alg hy))
  have b := prod _ _ _ _ (gt912_sym (assoc _ _ _ hx hy hp)) (gt912_same (f1ZAdjoint 0 Y))
  have c := prod _ _ _ _ (gt912_trans a b) (gt912_same (f1ZAdjoint 0 X))
  have d := assoc _ _ _ (gt912_mul alg (gt912_mul alg hx hy) hp) (gt912_adj alg hy) (gt912_adj alg hx)
  have e := laws.2.2.2.2.2.2.2.2.2.2.2.1 W 0 0 X Y hx hy
  exact gt912_trans c (gt912_trans d
    (prod _ _ _ _ (gt912_same (f1ZProd 0 0 (f1ZProd 0 0 X Y) P)) (gt912_sym e)))

private lemma gt912_ad_map (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U P : F1ZSym} (ha : f1IsLocalOpMap I W a F)
    (ho : IsOpen W) (hu : f1ZIsAnalytic 0 I U) (hp : f1ZIsAnalytic 0 I P) :
    f1ZEqOn W (a (g5Ad U 0 P)) (g5Ad (a U) 0 (a P)) := by
  have m := ha.2.2.2.2.2.1 0 0
  exact gt912_trans (m _ _ (gt912_mul alg hu hp) (gt912_adj alg hu))
    (alg.2.2.2.2.2.2.2.2.2.2.2.1 W ho 0 0 _ _ _ _ (m _ _ hu hp) (ha.2.2.2.2.2.2 0 _ hu))

-- If X and Y give the same inner action on the image of a, compare
-- (U X*) X and (U X*) Y as gauges for the original arrow, then cancel.
private lemma normalizedEq (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {B : Set E} {L W F : Set F1PhasePt}
    {φ : E → F1PhasePt → F1PhasePt} {A a : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (g : H4OriginGaugeV6 B L W φ A a U) {p : E} (hp : p ∈ B)
    (of' : IsOpen F) (cf : f1IsConic F) (sf : F ⊆ W)
    {X Y : F1ZSym} (hx : g5IsNormalizedUnitary F X) (hy : g5IsNormalizedUnitary F Y)
    (same : ∀ Z, IsOpen Z → f1IsConic Z → Z ⊆ L → MapsTo (φ p) F Z →
      ∀ P, f1ZIsAnalytic 0 Z P →
        f1ZEqOn F (g5Ad X 0 (a p P)) (g5Ad Y 0 (a p P))) : f1ZEqOn F X Y := by
  let R := f1ZProd 0 0 (U p) (f1ZAdjoint 0 X)
  have hu := tools.1.1 _ _ _ of' cf sf (g.unit p hp)
  have hr : g5IsNormalizedUnitary F R :=
    tools.1.2.2.1 F _ _ hu (tools.1.2.1 _ _ hx)
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have mult := laws.1 F of' 0 0
  have ex : f1ZEqOn F (f1ZProd 0 0 R X) (U p) :=
    gt912_trans (laws.2.2.1 F 0 0 0 _ _ _ hu.1 (gt912_adj alg hx.1) hx.1)
      (gt912_trans (mult _ _ _ _ (gt912_same (U p)) hx.2.2.1) (laws.2.2.2.2.1 F 0 _ hu.1))
  have ey : f1ZEqOn F (f1ZProd 0 0 R Y) (U p) := by
    apply g.unique p hp F of' cf sf _ (tools.1.2.2.1 _ _ _ hr hy)
    intro Z oz cz sz mz P hP
    have h := ((g.new.sheaf p hp Z F oz cz sz of' cf sf mz).2.2.2.2.1 0 _ hP).1
    exact gt912_trans (g.gauge.sections p hp Z F oz cz sz of' cf sf mz 0 P hP)
      (gt912_trans (gt912_ad_congr alg of' cf (gt912_sym ex) (gt912_same (a p P)))
      (gt912_trans (gt912_sym (gt912_ad_pair alg hr.1 hx.1 h))
      (gt912_trans (gt912_ad_congr alg of' cf (gt912_same R) (same Z oz cz sz mz P hP))
        (gt912_ad_pair alg hr.1 hy.1 h))))
  have h := gt912_adj alg hr.1
  exact gt912_trans (gt912_sym (gt912_cancel alg h hr.1 hx.1 hr.2.2.1))
    (gt912_trans (mult _ _ _ _ (gt912_same (f1ZAdjoint 0 R)) (gt912_trans ex (gt912_sym ey)))
      (gt912_cancel alg h hr.1 hy.1 hr.2.2.1))

/-- Apply the original associator construction to the two new presentations.
For the quadruple compare the two expansions on each local order-zero test
of the direct edge, restricting both intermediate sources to preimages. -/
theorem S_h_4_origin_quad_refinement_v6_v1
    (edge : T_h_4_origin_refinement_v6)
    (assoc : T_h_4_origin_associator_v6)
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (prod : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_h_4_origin_quad_refinement_v6 := by
  intro D ι _ _ O Λ Ω old φ mul adj
  constructor
  · intro i j k B B' W I L W' I' L' a b c a' b' c' U V R C U' V' R' C'
      A A' Δ X Y Z oΔ sΩ sΔ ox cx sx oy cy sy oz cz sz xy yz r s t M H
    have p₁ : Δ ⊆ B := sΔ.trans inter_subset_left
    have p₂ : Δ ⊆ B' := sΔ.trans inter_subset_right
    have x₁ : X ⊆ W := sx.trans inter_subset_left
    have x₂ : X ⊆ W' := sx.trans inter_subset_right
    have z₁ : Z ⊆ L := sz.trans inter_subset_left
    have z₂ : Z ⊆ L' := sz.trans inter_subset_right
    have comp (p : D) (hp : p ∈ Δ) (q : F1PhasePt) (hq : q ∈ X) :
        φ j k p (φ i j p q) = φ i k p q :=
      tw912_classical (old p (sΩ hp)) i j k q ((A.source p (p₁ hp)).1 (x₁ hq))
    have xz (p : D) (hp : p ∈ Δ) : MapsTo (φ i k p) X Z := by
      intro q hq
      rw [← comp p hp q hq]
      exact yz p hp (xy p hp hq)
    have gr : H4OriginGaugeV6 Δ Y X (φ i j) a a' r :=
      (edge A.ij A'.ij Δ Y X oΔ sΔ oy cy sy ox cx sx xy).1
    have gs : H4OriginGaugeV6 Δ Z Y (φ j k) b b' s :=
      (edge A.jk A'.jk Δ Z Y oΔ sΔ oz cz sz oy cy sy yz).1
    have gt : H4OriginGaugeV6 Δ Z X (φ i k) c c' t :=
      (edge A.ik A'.ik Δ Z X oΔ sΔ oz cz sz ox cx sx xz).1
    have an := gt912_narrow A.new oΔ p₁ ox cx x₁
    have an' := gt912_narrow A'.new oΔ p₂ ox cx x₂
    have un (p : D) (hp : p ∈ Δ) :=
      tools.1.1 _ _ _ ox cx x₁ (A.units p (p₁ hp)).2.1
    have un' (p : D) (hp : p ∈ Δ) :=
      tools.1.1 _ _ _ ox cx x₂ (A'.units p (p₂ hp)).2.1
    have as := assoc gr.new gs.new gt.new comp a b c r s t C gr.gauge gs.gauge gt.gauge
      gr.joint gs.joint gt.joint an (fun p hp =>
        ⟨gr.unit p hp,gs.unit p hp,gt.unit p hp,un p hp,
          fun S F os cs ss of' cf sf =>
          (A.law p (p₁ hp)).2.1 S F os cs (ss.trans z₁) of' cf (sf.trans x₁)⟩)
    have test (p : D) (hp : p ∈ Δ) :=
      as.2.2.2.2.2 p hp (gt.unique p hp X ox cx Subset.rfl)
    have eq (p : D) (hp : p ∈ Δ) := test p hp (C' p) (un' p hp)
      (fun S F os cs ss of' cf sf =>
        (A'.law p (p₂ hp)).2.1 S F os cs (ss.trans z₂) of' cf (sf.trans x₂))
    have ma : f4FamilyIsAnalytic 0 Δ X M := gt912_prod prod gr.joint
      (gr.new.transport Δ Y X oΔ Subset.rfl oy cy Subset.rfl ox cx Subset.rfl xy 0 s gs.joint)
    refine ⟨gr,gs,gt,
      gt912_eq jets (gt912_prod prod ma an') (gt912_prod prod an gt.joint)
        (fun p hp => (eq p hp).1),
      gt912_eq jets an' as.2.1 (fun p hp => (eq p hp).2),?_,?_⟩
    · intro p hp Q hQ h
      exact gt912_trans (test p hp Q hQ h).2 (gt912_sym (eq p hp).2)
    intro ea eb ec
    subst a'
    subst b'
    subst c'
    apply gt912_eq jets an an'
    intro p hp
    exact gt912_trans (test p hp (C p) (un p hp)
      (fun S F os cs ss of' cf sf =>
        (A.law p (p₁ hp)).2.1 S F os cs (ss.trans z₁) of' cf (sf.trans x₁))).2
        (gt912_sym (eq p hp).2)
  intro i j k l B₁ B₂ B₃ B₄ W₁ I₁ L₁ W₂ I₂ L₂ W₃ I₃ L₃ W₄ I₄ L₄
    a b c d e f U₁ V₁ R₁ C₁ U₂ V₂ R₂ C₂ U₃ V₃ R₃ C₃ U₄ V₄ R₄ C₄
    A B C G Δ X Y oΔ sΩ sΔ ox cx sx oy cy sy xy H K
  have p₁ : Δ ⊆ B₁ := fun _ m => (sΔ m).1.1.1
  have p₂ : Δ ⊆ B₂ := fun _ m => (sΔ m).1.1.2
  have p₃ : Δ ⊆ B₃ := fun _ m => (sΔ m).1.2
  have p₄ : Δ ⊆ B₄ := fun _ m => (sΔ m).2
  have x₁ : X ⊆ W₁ := fun _ m => (sx m).1.1
  have x₂ : X ⊆ W₂ := fun _ m => (sx m).1.2
  have x₃ : X ⊆ W₃ := fun _ m => (sx m).2
  have y₁ : Y ⊆ I₁ := sy.trans inter_subset_left
  have y₄ : Y ⊆ W₄ := sy.trans inter_subset_right
  have u₁ (p : D) (hp : p ∈ Δ) := tools.1.1 _ _ _ ox cx x₁ (A.units p (p₁ hp)).2.1
  have u₂ (p : D) (hp : p ∈ Δ) := tools.1.1 _ _ _ ox cx x₂ (B.units p (p₂ hp)).2.1
  have u₃ (p : D) (hp : p ∈ Δ) := tools.1.1 _ _ _ ox cx x₃ (C.units p (p₃ hp)).2.1
  have u₄ (p : D) (hp : p ∈ Δ) := tools.1.1 _ _ _ oy cy y₄ (G.units p (p₄ hp)).2.1
  have au (p : D) (hp : p ∈ Δ) := tools.1.2.2.2.1 _ _ Y X _ _ _
    (A.ij.new.sheaf p (p₁ hp)) oy cy y₁ ox cx x₁ (xy p hp) (u₄ p hp)
  have norms (p : D) (hp : p ∈ Δ) : g5IsNormalizedUnitary X (H p) ∧
      g5IsNormalizedUnitary X (K p) :=
    ⟨tools.1.2.2.1 _ _ _ (u₁ p hp) (u₂ p hp),tools.1.2.2.1 _ _ _ (au p hp) (u₃ p hp)⟩
  have ha : f4FamilyIsAnalytic 0 Δ X H := gt912_prod prod
    (gt912_narrow A.new oΔ p₁ ox cx x₁) (gt912_narrow B.new oΔ p₂ ox cx x₂)
  have ka : f4FamilyIsAnalytic 0 Δ X K := gt912_prod prod
    (A.ij.new.transport Δ Y X oΔ p₁ oy cy y₁ ox cx x₁ xy 0 C₄
      (gt912_narrow G.new oΔ p₄ oy cy y₄)) (gt912_narrow C.new oΔ p₃ ox cx x₃)
  refine ⟨norms,gt912_eq jets ha ka ?_⟩
  intro p hp
  apply normalizedEq alg tools B.ik (p₂ hp) ox cx x₂ (norms p hp).1 (norms p hp).2
  intro Z oz cz sz mz P hP
  have jl (q : F1PhasePt) (hq : q ∈ X) : φ j l p (φ i j p q) = φ i l p q :=
    tw912_classical (old p (sΩ hp)) i j l q ((C.source p (p₃ hp)).1 (x₃ hq))
  have kl (q : F1PhasePt) (hq : q ∈ X) : φ k l p (φ i k p q) = φ i l p q :=
    tw912_classical (old p (sΩ hp)) i k l q ((B.source p (p₂ hp)).1 (x₂ hq))
  -- Restrict the k-source of the first triangle to the domain of d(P).
  let N := L₁ ∩ (I₂ ∩ φ k l p ⁻¹' Z)
  obtain ⟨on',cn⟩ := gt912_pre B.jk.new (p₂ hp) oz cz
  have no : IsOpen N := A.ik.new.srcOpen.inter on'
  have nc : f1IsConic N := gt912_inter A.ik.new.srcConic cn
  have ni : N ⊆ I₂ := fun _ m => m.2.1
  have xn : MapsTo (φ i k p) X N := by
    intro q hq
    refine ⟨A.ik.new.maps p (p₁ hp) (x₁ hq),B.ij.new.maps p (p₂ hp) (x₂ hq),
      show φ k l p (φ i k p q) ∈ Z from ?_⟩
    rw [kl q hq]
    exact mz hq
  have hd := ((B.jk.new.sheaf p (p₂ hp) Z N oz cz sz no nc ni (fun _ m => m.2.2)).2.2.2.2.1
    0 P hP).1
  have hf := ((B.ik.new.sheaf p (p₂ hp) Z X oz cz sz ox cx x₂ mz).2.2.2.2.1 0 P hP).1
  have first := (A.law p (p₁ hp)).2.1 N X no nc inter_subset_left ox cx x₁ xn 0 (d p P) hd
  have second := (B.law p (p₂ hp)).2.1 Z X oz cz sz ox cx x₂ mz 0 P hP
  have left : f1ZEqOn X (a p (b p (d p P))) (g5Ad (H p) 0 (f p P)) :=
    gt912_trans first (gt912_trans (gt912_ad_congr alg ox cx (gt912_same (C₁ p)) second)
      (gt912_ad_pair alg (u₁ p hp).1 (u₂ p hp).1 hf))
  -- The other expansion uses the j-source over this same test.
  let J := Y ∩ (W₄ ∩ φ j l p ⁻¹' Z)
  obtain ⟨oj',cj'⟩ := gt912_pre G.ik.new (p₄ hp) oz cz
  have jo : IsOpen J := oy.inter oj'
  have jc : f1IsConic J := gt912_inter cy cj'
  have jw : J ⊆ W₄ := fun _ m => m.2.1
  have jz : MapsTo (φ j l p) J Z := fun _ m => m.2.2
  have xj : MapsTo (φ i j p) X J := by
    intro q hq
    refine ⟨xy p hp hq,y₄ (xy p hp hq),show φ j l p (φ i j p q) ∈ Z from ?_⟩
    rw [jl q hq]
    exact mz hq
  have o₄ := oz.inter G.ik.new.srcOpen
  have c₄ := gt912_inter cz G.ik.new.srcConic
  have m₄ : MapsTo (φ j l p) J (Z ∩ L₄) :=
    fun _ m => ⟨jz m,G.ik.new.maps p (p₄ hp) (jw m)⟩
  have h₄ := gt912_analytic_mono o₄ c₄ inter_subset_left hP
  have fourth := (G.law p (p₄ hp)).2.1 (Z ∩ L₄) J o₄ c₄ inter_subset_right jo jc jw m₄ 0 P h₄
  have he := ((G.ik.new.sheaf p (p₄ hp) (Z ∩ L₄) J o₄ c₄ inter_subset_right jo jc jw m₄).2.2.2.2.1
    0 P h₄).1
  have o₃ := oz.inter C.ik.new.srcOpen
  have c₃ := gt912_inter cz C.ik.new.srcConic
  have third := (C.law p (p₃ hp)).2.1 (Z ∩ L₃) X o₃ c₃ inter_subset_right ox cx x₃
    (fun _ m => ⟨mz m,C.ik.new.maps p (p₃ hp) (x₃ m)⟩) 0 P
    (gt912_analytic_mono o₃ c₃ inter_subset_left hP)
  have loc := A.ij.new.sheaf p (p₁ hp) J X jo jc (inter_subset_left.trans y₁) ox cx x₁ xj
  have hc := tools.1.1 _ _ _ jo jc jw (G.units p (p₄ hp)).2.1
  have right : f1ZEqOn X (a p (b p (d p P))) (g5Ad (K p) 0 (f p P)) :=
    gt912_trans (loc.1 _ _ fourth)
      (gt912_trans (gt912_ad_map alg loc ox hc.1 he)
      (gt912_trans (gt912_ad_congr alg ox cx (gt912_same (a p (C₄ p))) third)
        (gt912_ad_pair alg (au p hp).1 (u₃ p hp).1 hf)))
  exact gt912_trans (gt912_sym left) right

end ProjectiveTwistorEinsteinGerms.Cards
end
