module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

-- Compare Kij Kjl with each implementer over c. Then remove the left
-- factor K = ki(Cs) by its adjoint. No regularity of Ct in p is used.
private lemma gt912_test (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a Kij : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U V R K C B P J H : F1ZSym}
    (ha : f1IsLocalOpMap I W a F)
    (hu : g5IsNormalizedUnitary W U) (hv : g5IsNormalizedUnitary I V)
    (hr : g5IsNormalizedUnitary W R) (hk : g5IsNormalizedUnitary W K)
    (hc : g5IsNormalizedUnitary W C)
    (hb : f1ZIsAnalytic 0 I B) (hp : f1ZIsAnalytic 0 W P)
    (hij : ∀ Q, f1ZIsAnalytic 0 I Q → f1ZEqOn W (Kij Q) (g5Ad U 0 (a Q)))
    (hjl : f1ZEqOn I J (g5Ad V 0 B)) (hil : f1ZEqOn W H (g5Ad R 0 P))
    (hs : f1ZEqOn W (Kij J) (g5Ad K 0 H))
    (ht : f1ZEqOn W (a B) (g5Ad C 0 P)) :
    f1ZEqOn W H (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 K)
      (f1ZProd 0 0 (f1ZProd 0 0 U (a V)) C)) 0 P) := by
  have ho := hp.2.1
  have hw := hp.2.2.1
  have hJ := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 I 0 _ _
    (gt912_mul alg (gt912_mul alg hv.1 hb) (gt912_adj alg hv.1)) (gt912_sym hjl)
  have hV := (ha.2.2.2.2.1 0 _ hv.1).1
  have hM := gt912_mul alg hu.1 hV
  have a₁ := gt912_trans (ha.1 _ _ hjl) (gt912_ad_map alg ha ho hv.1 hb)
  have a₂ := gt912_ad_congr alg ho hw (gt912_same U) a₁
  have a₃ := gt912_ad_pair alg hu.1 hV (ha.2.2.2.2.1 0 _ hb).1
  have a₄ := gt912_ad_congr alg ho hw (gt912_same (f1ZProd 0 0 U (a V))) ht
  have left := gt912_trans (hij J hJ) (gt912_trans a₂
    (gt912_trans a₃ (gt912_trans a₄ (gt912_ad_pair alg hM hc.1 hp))))
  have right := gt912_trans hs (gt912_trans (gt912_ad_congr alg ho hw (gt912_same K) hil)
    (gt912_ad_pair alg hk.1 hr.1 hp))
  have k := gt912_adj alg hk.1
  have middle := gt912_ad_congr alg ho hw (gt912_same (f1ZAdjoint 0 K))
    (gt912_trans (gt912_sym right) left)
  have start := gt912_ad_congr alg ho hw (gt912_sym (gt912_cancel alg k hk.1 hr.1 hk.2.2.1))
    (gt912_same P)
  exact gt912_trans hil (gt912_trans start (gt912_trans
    (gt912_sym (gt912_ad_pair alg k (gt912_mul alg hk.1 hr.1) hp))
    (gt912_trans middle (gt912_ad_pair alg k (gt912_mul alg hM hc.1) hp))))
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
private lemma edgeCancel_g5Ad_analytic (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {m : ℤ} {P A : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hA : f1ZIsAnalytic m U A) :
    f1ZIsAnalytic m U (g5Ad P m A) := by
  have h6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hp := h6.2.2.2.2.2.2.2.1 U 0 m P A hP hA
  have hp' : f1ZIsAnalytic m U (f1ZProd 0 m P A) := by simpa only [zero_add] using hp
  have hs := h6.2.2.2.2.2.2.2.2.1 U 0 P hP
  simpa only [g5Ad, add_zero] using h6.2.2.2.2.2.2.2.1 U m 0 _ _ hp' hs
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

private lemma derive (alg : T_f_1_local_model_v1)
    {I W : Set F1PhasePt} {a A : F1ZSym → F1ZSym} {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {U V R K B P J H : F1ZSym} {m : ℤ}
    (ha : f1IsLocalOpMap I W a F)
    (hu : g5IsNormalizedUnitary W U) (hv : g5IsNormalizedUnitary I V)
    (hr : g5IsNormalizedUnitary W R) (hk : g5IsNormalizedUnitary W K)
    (hm : g5IsNormalizedUnitary W (f1ZProd 0 0 U (a V)))
    (hb : f1ZIsAnalytic m I B) (hp : f1ZIsAnalytic m W P)
    (hij : ∀ Q, f1ZIsAnalytic m I Q → f1ZEqOn W (A Q) (g5Ad U m (a Q)))
    (hjl : f1ZEqOn I J (g5Ad V m B)) (hil : f1ZEqOn W H (g5Ad R m P))
    (hs : f1ZEqOn W (A J) (g5Ad K m H)) :
    f1ZEqOn W (a B) (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 U (a V)))
      (f1ZProd 0 0 K R)) m P) := by
  have ho := hp.2.1
  have cw := hp.2.2.1
  have hJ := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 I m _ _
    (edgeCancel_g5Ad_analytic alg hv.1 hb) (reverseEq hjl)
  have hV := (ha.2.2.2.2.1 0 _ hv.1).1
  have hB := (ha.2.2.2.2.1 m _ hb).1
  have a₁ := chain (ha.1 _ _ hjl) (s34c1_g5Ad_map alg ho ha hv.1 hb)
  have a₂ := edgeCancel_g5Ad_congr alg ho (P := U) (m := m) a₁
  have a₃ := edgeCancel_g5Ad_comp alg hu.1 hV hB
  have left := chain (hij J hJ) (chain a₂ a₃)
  have right := chain hs (chain (edgeCancel_g5Ad_congr alg ho (P := K) (m := m) hil)
    (edgeCancel_g5Ad_comp alg hk.1 hr.1 hp))
  exact chain (reverseEq (edgeCancel_g5Ad_inv_cancel alg cw hm hB))
    (chain (edgeCancel_g5Ad_congr alg ho (P := f1ZAdjoint 0 (f1ZProd 0 0 U (a V))) (m := m) (chain (reverseEq left) right))
      (edgeCancel_g5Ad_comp alg (gt912_adj alg hm.1) (gt912_mul alg hk.1 hr.1) hp))

theorem S_h_4_origin_associator_v6_v1
    (alg : T_f_1_local_model_v1) (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adj : T_f_8_joint_order_zero_adjoint_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_origin_associator_v6 := by
  intro E _ _ Ω W I L f g h a b c ha hb hc eq A B C U V R K prod M Y Ct X triangle
    ab bc ac au av ar ak old
  have ow := ha.tgtOpen
  have cw := ha.tgtConic
  have oi := ha.srcOpen
  have ci := ha.srcConic
  have narrow (p : E) (hp : p ∈ Ω) {Z F : Set F1PhasePt}
      (oz : IsOpen Z) (cz : f1IsConic Z) (zl : Z ⊆ L)
      (of' : IsOpen F) (cf : f1IsConic F) (fw : F ⊆ W) (toZ : MapsTo (h p) F Z) :
      let J := I ∩ g p ⁻¹' Z
      IsOpen J ∧ f1IsConic J ∧ J ⊆ I ∧ MapsTo (f p) F J ∧ MapsTo (g p) J Z ∧
      f1IsLocalOpMap J F (a p) (fun P x => P (f p x)) ∧
      (∀ m P, f1ZIsAnalytic m Z P →
        f1ZIsAnalytic m J (b p P) ∧ f1ZIsAnalytic m F (c p P)) := by
    intro J
    obtain ⟨oj,cj⟩ := gt912_pre hb hp oz cz
    have ji : J ⊆ I := inter_subset_left
    have fj : MapsTo (f p) F J := by
      intro x hx
      refine ⟨ha.maps p hp (fw hx),show g p (f p x) ∈ Z from ?_⟩
      rw [eq p hp x (fw hx)]
      exact toZ hx
    have jz : MapsTo (g p) J Z := fun _ hx => hx.2
    exact ⟨oj,cj,ji,fj,jz,ha.sheaf p hp J F oj cj ji of' cf fw fj,fun m P hP =>
      ⟨((hb.sheaf p hp Z J oz cz zl oj cj ji jz).2.2.2.2.1 m P hP).1,
       ((hc.sheaf p hp Z F oz cz zl of' cf fw toZ).2.2.2.2.1 m P hP).1⟩⟩
  have unit (p : E) (hp : p ∈ Ω) : g5IsNormalizedUnitary W (M p) ∧
      g5IsNormalizedUnitary W (Y p) ∧ g5IsNormalizedUnitary W (Ct p) ∧
      g5IsNormalizedUnitary W (X p) ∧ f1ZEqOn W (X p) (Y p) := by
    obtain ⟨hu,hv,hr,hk,_⟩ := old p hp
    have hM : g5IsNormalizedUnitary W (M p) := tools.1.2.2.1 _ _ _ hu
      (tools.1.2.2.2.1 _ _ I W _ _ _ (ha.sheaf p hp) oi ci Subset.rfl ow cw Subset.rfl
        (ha.maps p hp) hv)
    have hY : g5IsNormalizedUnitary W (Y p) := tools.1.2.2.1 _ _ _ hk hr
    have hC : g5IsNormalizedUnitary W (Ct p) :=
      tools.1.2.2.1 _ _ _ (tools.1.2.1 _ _ hM) hY
    exact ⟨hM,hY,hC,tools.1.2.2.1 _ _ _ hM hC,
      gt912_cancel alg hM.1 (gt912_adj alg hM.1) hY.1 hM.2.2.2⟩
  have hY : f4FamilyIsAnalytic 0 Ω W Y := gt912_prod mul ak ar
  have hM : f4FamilyIsAnalytic 0 Ω W M := gt912_prod mul au
    (ha.transport Ω I W ha.paramOpen Subset.rfl oi ci Subset.rfl ow cw Subset.rfl ha.maps 0 _ av)
  have hC : f4FamilyIsAnalytic 0 Ω W Ct := gt912_prod mul (adj _ _ _ hM) hY
  have hX : f4FamilyIsAnalytic 0 Ω W X := gt912_prod mul hM hC
  refine ⟨?_,hC,adj _ _ _ hC,
    gt912_eq jets hX hY (fun p hp => (unit p hp).2.2.2.2),
    gt912_eq jets (adj _ _ _ hX) (adj _ _ _ hY) (fun p hp =>
      alg.2.2.2.2.2.2.2.2.2.2.2.2.1 W ow cw 0 _ _ (unit p hp).2.2.2.2),?_⟩
  · intro p hp
    obtain ⟨hm,hy,ht,hx,_⟩ := unit p hp
    refine ⟨hm,ht,hx,hy,?_⟩
    intro Z F oz cz zl of' cf fw toZ m P hP
    obtain ⟨hu,hv,hr,hk,hs⟩ := old p hp
    let J := I ∩ g p ⁻¹' Z
    obtain ⟨oj,cj,ji,fj,jz,aa,an⟩ := narrow p hp oz cz zl of' cf fw toZ
    have sub := fun Q => tools.1.1 W F Q of' cf fw
    exact derive alg aa (sub _ hu) (tools.1.1 _ _ _ oj cj ji hv) (sub _ hr) (sub _ hk)
      (sub _ hm) (an m P hP).1 (an m P hP).2
      (ab.sections p hp J F oj cj ji of' cf fw fj m)
      (bc.sections p hp Z J oz cz zl oj cj ji jz m P hP)
      (ac.sections p hp Z F oz cz zl of' cf fw toZ m P hP)
      (hs Z F oz cz zl of' cf fw toZ m P hP)
  · intro p hp unique J hj new
    obtain ⟨hu,hv,hr,hk,hs⟩ := old p hp
    have hm := (unit p hp).1
    let X' := prod (M p) J
    have hx : g5IsNormalizedUnitary W X' := tools.1.2.2.1 W _ _ hm hj
    have hq := tools.1.2.2.1 W _ _ (tools.1.2.1 W _ hk) hx
    have eu : f1ZEqOn W (prod (f1ZAdjoint 0 (K p)) X') (R p) := by
      apply unique _ hq
      intro Z oz cz zl wz P hP
      let N := I ∩ g p ⁻¹' Z
      obtain ⟨on',cn,ni,fn',nz,aa,an⟩ := narrow p hp oz cz zl ow cw Subset.rfl wz
      exact gt912_test alg aa hu (tools.1.1 _ _ _ on' cn ni hv) hr hk hj
        (an 0 P hP).1 (an 0 P hP).2
        (ab.sections p hp N W on' cn ni ow cw Subset.rfl fn' 0)
        (bc.sections p hp Z N oz cz zl on' cn ni nz 0 P hP)
        (ac.sections p hp Z W oz cz zl ow cw Subset.rfl wz 0 P hP)
        (hs Z W oz cz zl ow cw Subset.rfl wz 0 P hP)
        (new Z W oz cz zl ow cw Subset.rfl wz 0 P hP)
    have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W ow 0 0
    have exy : f1ZEqOn W X' (Y p) :=
      chain (reverseEq (gt912_cancel alg hk.1 (gt912_adj alg hk.1) hx.1 hk.2.2.2))
        (mult _ _ _ _ (gt912_same (K p)) eu)
    exact ⟨exy,chain (reverseEq (gt912_cancel alg (gt912_adj alg hm.1) hm.1 hj.1 hm.2.2.1))
      (mult _ _ _ _ (gt912_same (f1ZAdjoint 0 (M p))) exy)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
