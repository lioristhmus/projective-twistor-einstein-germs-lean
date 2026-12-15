module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_refinement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_2_first_unit_torsor_and_moyal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

-- The family and restriction arguments of the H.4 gauge construction.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma refine_family_congr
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


private lemma refine_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma refine_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma refine_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (refine_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma refine_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma refine_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

private lemma refine_from_left (jets : T_h_5_finite_analytic_jets_v1)
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  refine_eq jets hx (refine_family_congr hx he) he

private lemma refine_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

private lemma refine_law (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {S G : Set F1PhasePt} {t : E → F1PhasePt → F1PhasePt}
    {L B : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (tr : ∀ Δ V W, IsOpen Δ → Δ ⊆ Ω → IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → (∀ p ∈ Δ, MapsTo (t p) W V) →
      H4JointAnalyticOpTransportV1 Δ V W L)
    (act : ∀ p ∈ Ω, ∀ V W, IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → MapsTo (t p) W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (L p P) (g5Ad (U p) m (B p P))) :
    h912GaugeLawV1 Ω S G t L B U := by
  refine ⟨act,?_⟩
  intro Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP
  exact refine_from_left jets (tr Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP)
    (fun p hp => act p (hd hp) V W hv hc hs hw hwc hg (hm p hp) m (P p) (refine_fibre hP hp))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
private lemma gauge6Restrict {L Ω : Set D} {B G S U : Set F1PhasePt}
    {f : D → F1PhasePt → F1PhasePt} {φ : D → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω S U f φ)
    (ol : IsOpen L) (sl : L ⊆ Ω) (ob : IsOpen B) (cb : f1IsConic B) (sb : B ⊆ S)
    (og : IsOpen G) (cg : f1IsConic G) (sg : G ⊆ U) (mg : ∀ t ∈ L, MapsTo (f t) G B) :
    h912ForwardEdgeV1 L B G f φ := by
  refine ⟨ol,ob,cb,og,cg,a.cont.mono (Set.prod_mono sl sg),
    fun t ht z hz => a.homog t (sl ht) z (sg hz),mg,?_,?_⟩
  · intro t ht X Y ox cx sx oy cy sy
    exact a.sheaf t (sl ht) X Y ox cx (sx.trans sb) oy cy (sy.trans sg)
  · intro M X Y om sm ox cx sx oy cy sy
    exact a.transport M X Y om (sm.trans sl) ox cx (sx.trans sb) oy cy (sy.trans sg)

private lemma cutSymbol {I J : Set F1PhasePt} {P : F1ZSym}
    (oj : IsOpen J) (cj : f1IsConic J) (sj : J ⊆ I) (h : f1ZIsAnalytic 0 I P) :
    f1ZIsAnalytic 0 J P :=
  ⟨fun d hd q hq => h.1 d hd q (sj hq),oj,cj,
    fun r => ⟨(h.2.2.2.1 r).1.mono sj,fun q hq => (h.2.2.2.1 r).2 q (sj hq)⟩,
    fun K ck sk => h.2.2.2.2 K ck (sk.trans sj)⟩

-- Associativity and cancellation, as for the original H.4 associator.
private lemma selfEq {W : Set F1PhasePt} (X : F1ZSym) : f1ZEqOn W X X :=
  fun _ _ _ => rfl

private lemma reverseEq {W : Set F1PhasePt} {X Y : F1ZSym} (e : f1ZEqOn W X Y) :
    f1ZEqOn W Y X := fun d z hz => (e d z hz).symm

private lemma chain {W : Set F1PhasePt} {X Y Z : F1ZSym}
    (e : f1ZEqOn W X Y) (f : f1ZEqOn W Y Z) : f1ZEqOn W X Z :=
  fun d z hz => (e d z hz).trans (f d z hz)

private lemma analyticAdj (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X : F1ZSym} (hx : f1ZIsAnalytic 0 W X) :
    f1ZIsAnalytic 0 W (f1ZAdjoint 0 X) :=
  alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 W 0 X hx

private lemma cancelLeft (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {X Y P : F1ZSym}
    (hx : f1ZIsAnalytic 0 W X) (hy : f1ZIsAnalytic 0 W Y) (hp : f1ZIsAnalytic 0 W P)
    (e : f1ZEqOn W (f1ZProd 0 0 X Y) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 X (f1ZProd 0 0 Y P)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have a := laws.2.2.1 W 0 0 0 X Y P hx hy hp
  exact chain (reverseEq a) (chain
    (laws.1 W hx.2.1 0 0 _ _ _ _ e (selfEq P)) (laws.2.2.2.1 W 0 P hp))

private lemma adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ


private lemma g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)


private lemma g5Ad_comp (hF1 : T_f_1_local_model_v1)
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
  have hAdj := adj_prod hF1 hP hQ
  exact chain (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl))
    (chain h2 (hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (reverseEq hAdj)))


private lemma g5Ad_unit_congr (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) {m : ℤ} {P Q A : F1ZSym}
    (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (g5Ad P m A) (g5Ad Q m A) := by
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 P Q hPQ
  exact hPr m 0 _ _ _ _ (hPr 0 m _ _ _ _ hPQ (fun _ _ _ => rfl)) hAdj


private lemma g5Ad_inv_cancel (hF1 : T_f_1_local_model_v1)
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
  exact chain (g5Ad_comp hF1 hPa hP.1 hA)
    (chain (g5Ad_unit_congr hF1 hUo hUc hP.2.2.1)
      (chain (hPr m 0 _ _ _ _ hOneL hOneAdj) hOneR))

private lemma cancelRight (alg : T_f_1_local_model_v1)
    {W : Set F1PhasePt} {P V : F1ZSym}
    (hp : f1ZIsAnalytic 0 W P) (hv : g5IsNormalizedUnitary W V) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 P V) (f1ZAdjoint 0 V)) P := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  exact chain (laws.2.2.1 W 0 0 0 P V _ hp hv.1 (analyticAdj alg hv.1))
    (chain (laws.1 W hp.2.1 0 0 _ _ _ _ (selfEq P) hv.2.2.2)
      (laws.2.2.2.2.1 W 0 P hp))

-- Degree minus one. Reindex the Gevrey bound as in F.6 before applying
-- the principal-symbol law to P - 1.
private theorem unitFamily_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem unitFamily_of_filtration {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m m' : ℤ} (hm : m' ≤ m) {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hFil : ∀ x ∈ Ω, f1InFiltration m' U (F x)) :
    f4FamilyIsAnalytic m' Ω U F := by
  set shift : ℕ := (m - m').toNat
  have hshift : m - (shift : ℤ) = m' := by omega
  have hfac : ∀ r : ℕ, ((r + shift).factorial : ℝ) ≤ (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ) := by
    intro r
    have h1 : (r + shift).choose r ≤ 2 ^ (r + shift) := Nat.choose_le_two_pow (r + shift) r
    have h2 : (r + shift).choose r * r.factorial * shift.factorial = (r + shift).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r shift)
      simpa [Nat.add_sub_cancel_left] using this
    calc ((r + shift).factorial : ℝ)
        = ((r + shift).choose r : ℝ) * (r.factorial : ℝ) * (shift.factorial : ℝ) := by exact_mod_cast h2.symm
      _ ≤ (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)) (by positivity)
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1, hFil, fun r => ?_⟩, fun S K hS hSsub hK hKsub => ?_⟩
  · have hEq : m' - (r : ℤ) = m - ((r + shift : ℕ) : ℤ) := by omega
    rw [hEq]; exact hF.1.2.2.2.2 (r + shift)
  · obtain ⟨M, A, h1⟩ := hF.2 S K hS hSsub hK hKsub
    have hM := h1.1; have hA := h1.2.1
    refine ⟨M * (2 * A) ^ shift * (shift.factorial : ℝ), 2 * A, by positivity, by positivity, fun x hx =>
      ⟨by positivity, by positivity, fun r q hq => ?_⟩⟩
    have hEq : m' - (r : ℤ) = m - ((r + shift : ℕ) : ℤ) := by omega
    change ‖F x (m' - (r : ℤ)) q.1 q.2‖ ≤ _
    rw [hEq]
    calc ‖F x (m - ((r + shift : ℕ) : ℤ)) q.1 q.2‖
        ≤ M * A ^ (r + shift) * ((r + shift).factorial : ℝ) := (h1.2.2 x hx).2.2 (r + shift) q hq
      _ ≤ M * A ^ (r + shift) * ((2 : ℝ) ^ (r + shift) * (r.factorial : ℝ) * (shift.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hfac r) (by positivity)
      _ = M * (2 * A) ^ shift * (shift.factorial : ℝ) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_add, pow_add, mul_pow, mul_pow]; ring

private lemma firstUnitPullback (alg : T_f_1_local_model_v1)
    {I Z : Set F1PhasePt} {f : F1PhasePt → F1PhasePt} {a : F1ZSym → F1ZSym}
    {P : F1ZSym} (hm : MapsTo f Z I)
    (ha : f1IsLocalOpMap I Z a (fun g q => g (f q)))
    (hp : f1ZIsAnalytic 0 I P) (hc : f1FirstUnitClass I P) :
    f1FirstUnitClass Z (a P) ∧ ∀ q ∈ Z, f1UnitLog (a P) q = f1UnitLog P (f q) := by
  have z := alg.2.2.2.2.2.2.2.2.2.2.1
  let B := f1ZSub P f1ZOne
  have b : f1ZIsAnalytic 0 I B :=
    z.2.2.2.2.2.1 I 0 _ _ hp (z.2.1 I hp.2.1 hp.2.2.1)
  have hfil : f1InFiltration (-1) I B := by
    intro d hd q hq
    by_cases h : d = 0
    · subst d
      unfold B f1ZSub
      rw [hc.2 q hq]
      simp [f1ZOne, f1OfDrop, f1DropOne]
    exact b.1 d (by omega) q hq
  have hn : f1ZIsAnalytic (-1) I B :=
    refine_fibre (p := (0 : ℂ)) (unitFamily_of_filtration (by omega : (-1 : ℤ) ≤ 0)
      (unitFamily_const isOpen_univ b) (fun _ _ => hfil)) trivial
  have split : P = f1ZAdd f1ZOne B := by
    funext d x y
    unfold f1ZAdd B f1ZSub
    ring
  have h := ha.2.2.2.2.1 0 P hp
  refine ⟨⟨h.1.1,fun q hq => (h.2 q hq).trans (hc.2 _ (hm hq))⟩,?_⟩
  intro q hq
  have ab : f1UnitLog (a B) q = f1UnitLog P (f q) := by
    have pr := (ha.2.2.2.2.1 (-1) B hn).2 q hq
    change f1UnitLog (a B) q = f1UnitLog B (f q) at pr
    exact pr.trans (by simp [f1UnitLog, f1Principal, B, f1ZSub, f1ZOne, f1OfDrop, f1DropOne])
  refine Eq.trans ?_ ab
  change a P (-1) q.1 q.2 = a B (-1) q.1 q.2
  rw [split,ha.2.2.1 f1ZOne B (-1) q hq]
  unfold f1ZAdd
  rw [ha.2.1 (-1) q hq]
  simp [f1ZOne, f1OfDrop, f1DropOne]

private lemma firstUnitAd (torsor : T_f_2_first_unit_torsor_and_moyal_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {W : Set F1PhasePt} {V Q : F1ZSym}
    (hv : g5IsNormalizedUnitary W V) (hq : f1FirstUnitClass W Q) :
    f1ModFNeg2 W (g5Ad V 0 Q) Q :=
  (torsor.2.2.2.1 W V (f1ZAdjoint 0 V) Q hv.1.2.1 hv.2.1
    (tools.1.2.1 W V hv).2.1 hq ⟨hv.2.2.2 0,hv.2.2.2 (-1)⟩).2

-- The mixed-jet argument from the moving side applies to the original
-- module action on the intersection with the physical chart.
private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl
private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩
private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

private lemma actJoint {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {i : H3JointVertexV5 (D × MPt)} {V : Set H3ModQ} {r : ℝ}
    {W : Set F1PhasePt} {Ω : Set D} {N : Set (D × MPt)}
    (h : H3OriginActionLawsV6 i) (oj : IsOpen i.old) (cj : f1IsConic i.old)
    (oN : IsOpen N) (proj : ∀ p ∈ N, p.1 ∈ Ω)
    (hi : N ⊆ i.W) (ov : IsOpen V) (pr : 0 < r)
    (sv : h3Tube V r r ⊆ h3Tube i.V i.z i.θ)
    (m : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) W)
    (inc : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) i.old)
    {P : D → F1ZSym} (hp : f4FamilyIsAnalytic 0 Ω W P)
    {d : ℤ} {v : D × MPt → OpModSec} (hv : h4JointModuleFamilyV1 N V d v) :
    h4JointModuleFamilyV1 N V d (fun p => h3OriginActionV6 i p (P p.1) (v p)) := by
  have ox : IsOpen (W ∩ i.old) := hp.1.2.1.inter oj
  have cx : f1IsConic (W ∩ i.old) :=
    fun x hx c hc => ⟨hp.1.2.2.1 x hx.1 c hc,cj x hx.2 c hc⟩
  have hP : h2FamilyIsAnalytic 0 N (W ∩ i.old) (fun p => P p.1) := by
    refine ⟨⟨oN,ox,cx,fun p hpn n hn q hq => hp.1.2.2.2.1 p.1 (proj p hpn) n hn q hq.1,
      fun l => ⟨?_,fun p hpn q hq => (hp.1.2.2.2.2 l).2 _ (proj p hpn) _ hq.1⟩⟩,?_⟩
    · intro x hx
      let J := fun x : (D × MPt) × F1PhasePt => (x.1.1,x.2)
      have hj : AnalyticAt ℂ J x := (analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
      exact ((hp.1.2.2.2.2 l).1 (J x) ⟨proj _ hx.1,hx.2.1⟩).comp hj
    intro K M ck sk cm sm
    obtain ⟨c,a,pc,pa,bd⟩ := hp.2 (Prod.fst '' K) M (ck.image continuous_fst)
      (by rintro _ ⟨p,hp,rfl⟩; exact proj p (sk hp)) cm (sm.trans inter_subset_left)
    exact ⟨c,a,pc,pa,fun p q => bd _ ⟨p,q,rfl⟩⟩
  have maps (p : D × MPt) (q : p ∈ N) : MapsTo (i.f p) (h3Tube V r r) (W ∩ i.old) :=
    fun _ x => ⟨m p q x,inc p q x⟩
  simpa only [zero_add] using
    ((h V r r (W ∩ i.old) ov pr pr sv ox cx inter_subset_right).2
      N oN hi maps 0 d _ _ hP hv).2.1

-- On the small phase cone there is no need to extend a test symbol
-- to either parent. To test uniqueness back on the second parent,
-- intersect its test source with the common source and restrict there.
private lemma compareGauges (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    {Ω Δ : Set D} {S W S' W' : Set F1PhasePt} {f : D → F1PhasePt → F1PhasePt}
    {A a b : D → F1ZSym → F1ZSym} {U V : D → F1ZSym}
    (u : H4OriginGaugeV6 Ω S W f A a U) (v : H4OriginGaugeV6 Δ S' W' f A b V)
    {L : Set D} {X Y : Set F1PhasePt}
    (sl : L ⊆ Ω ∩ Δ) (sx : X ⊆ S ∩ S') (sy : Y ⊆ W ∩ W')
    (ha : h912ForwardEdgeV1 L X Y f a) (hb : h912ForwardEdgeV1 L X Y f b)
    (joint : f4FamilyIsAnalytic 0 L Y (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (V p)))
    (adj : f4FamilyIsAnalytic 0 L Y (fun p =>
      f1ZAdjoint 0 (f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (V p)))) :
    H4OriginGaugeV6 L X Y f a b (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (V p)) := by
  have units (p : D) (hp : p ∈ L) (Z : Set F1PhasePt)
      (oz : IsOpen Z) (cz : f1IsConic Z) (sz : Z ⊆ Y) :
      g5IsNormalizedUnitary Z (U p) ∧ g5IsNormalizedUnitary Z (V p) :=
    ⟨tools.1.1 W Z _ oz cz (fun _ h => (sy (sz h)).1) (u.unit p (sl hp).1),
      tools.1.1 W' Z _ oz cz (fun _ h => (sy (sz h)).2) (v.unit p (sl hp).2)⟩
  refine ⟨ha,hb,?_,joint,adj,refine_law jets ha.transport ?_,?_⟩
  · intro p hp
    obtain ⟨hu,hv⟩ := units p hp Y ha.tgtOpen ha.tgtConic Subset.rfl
    exact tools.1.2.2.1 _ _ _ (tools.1.2.1 _ _ hu) hv
  · intro p hp I Z oi ci si oz cz sz hm m P hP
    obtain ⟨hu,hv⟩ := units p hp Z oz cz sz
    have left := u.gauge.sections p (sl hp).1 I Z oi ci (fun _ h => (sx (si h)).1)
      oz cz (fun _ h => (sy (sz h)).1) hm m P hP
    have right := v.gauge.sections p (sl hp).2 I Z oi ci (fun _ h => (sx (si h)).2)
      oz cz (fun _ h => (sy (sz h)).2) hm m P hP
    have an := ((ha.sheaf p hp I Z oi ci si oz cz sz hm).2.2.2.2.1 m P hP).1
    have bn := ((hb.sheaf p hp I Z oi ci si oz cz sz hm).2.2.2.2.1 m P hP).1
    exact chain (reverseEq (g5Ad_inv_cancel alg cz hu an))
      (chain (g5Ad_congr alg oz (P := f1ZAdjoint 0 (U p)) (m := m)
        (chain (reverseEq left) right)) (g5Ad_comp alg (analyticAdj alg hu.1) hv.1 bn))
  intro p hp Z oz cz sz Q hQ test
  have hu := (units p hp Z oz cz sz).1
  have e : f1ZEqOn Z (f1ZProd 0 0 (U p) Q) (V p) := by
    refine v.unique p (sl hp).2 Z oz cz (fun _ h => (sy (sz h)).2) _
      (tools.1.2.2.1 _ _ _ hu hQ) ?_
    intro I oi ci _ mi P hP
    have o := oi.inter ha.srcOpen
    have c := refine_inter ci ha.srcConic
    have m : MapsTo (f p) Z (I ∩ X) := fun _ h => ⟨mi h,ha.maps p hp (sz h)⟩
    have cut := cutSymbol o c inter_subset_left hP
    have old := u.gauge.sections p (sl hp).1 (I ∩ X) Z o c (fun _ h => (sx h.2).1)
      oz cz (fun _ h => (sy (sz h)).1) m 0 P cut
    have alt := test (I ∩ X) o c inter_subset_right m P cut
    have bn := ((hb.sheaf p hp (I ∩ X) Z o c inter_subset_right oz cz sz m).2.2.2.2.1 0 P cut).1
    exact chain old (chain (g5Ad_congr alg oz (P := U p) (m := 0) alt)
      (g5Ad_comp alg hu.1 hQ.1 bn))
  exact chain (reverseEq (cancelLeft alg (analyticAdj alg hu.1) hu.1 hQ.1 hu.2.2.1))
    (alg.2.2.2.2.2.2.2.2.2.2.2.1 Z oz 0 0 _ _ _ _ (selfEq _) e)

/-- Compare the actual restricted lifts by the adjoint quotient. The
middle unit cancels in triple products, as it does on the same moving
section by the native action laws. -/
theorem S_h_4_origin_refinement_v6_v1
    (alg : T_f_1_local_model_v1)
    (torsor : T_f_2_first_unit_torsor_and_moyal_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (prod : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (adjoint : T_f_8_joint_order_zero_adjoint_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_origin_refinement_v6 := by
  intro D _ _ Ω Δ S W S' W' f A a b U V u v L X Y ol sl ox cx sx oy cy sy hm mul adj R
  have l₁ := sl.trans (inter_subset_left : Ω ∩ Δ ⊆ Ω)
  have l₂ := sl.trans (inter_subset_right : Ω ∩ Δ ⊆ Δ)
  have x₁ := sx.trans (inter_subset_left : S ∩ S' ⊆ S)
  have x₂ := sx.trans (inter_subset_right : S ∩ S' ⊆ S')
  have y₁ := sy.trans (inter_subset_left : W ∩ W' ⊆ W)
  have y₂ := sy.trans (inter_subset_right : W ∩ W' ⊆ W')
  have ha := gauge6Restrict u.new ol l₁ ox cx x₁ oy cy y₁ hm
  have hb := gauge6Restrict v.new ol l₂ ox cx x₂ oy cy y₂ hm
  have hU := refine_narrow u.joint ol l₁ oy cy y₁
  have hV := refine_narrow v.joint ol l₂ oy cy y₂
  have au := refine_narrow u.adjoint ol l₁ oy cy y₁
  have av := refine_narrow v.adjoint ol l₂ oy cy y₂
  have hR : f4FamilyIsAnalytic 0 L Y R := refine_prod prod au hV
  have r : H4OriginGaugeV6 L X Y f a b R :=
    compareGauges alg tools jets u v sl sx sy ha hb hR (adjoint L Y R hR)
  have hv (p : D) (hp : p ∈ L) := tools.1.1 W' Y _ oy cy y₂ (v.unit p (l₂ hp))
  have hu (p : D) (hp : p ∈ L) := tools.1.1 W Y _ oy cy y₁ (u.unit p (l₁ hp))
  have rr (p : D) (hp : p ∈ L) : f1ZEqOn Y (mul (R p) (adj (V p))) (adj (U p)) :=
    cancelRight alg (refine_fibre au hp) (hv p hp)
  refine ⟨r,refine_eq jets (refine_prod prod hU hR) hV ?_,?_,?_,?_⟩
  · intro p hp
    exact cancelLeft alg (hu p hp).1 (refine_fibre au hp) (hv p hp).1 (hu p hp).2.2.2
  · intro H hH
    refine refine_eq jets (refine_prod prod hR (refine_prod prod av hH)) (refine_prod prod au hH) ?_
    intro p hp
    have laws := alg.2.2.2.2.2.2.2.2.2.2.2
    exact chain (reverseEq (laws.2.2.1 Y 0 0 0 _ _ _
      (r.unit p hp).1 (refine_fibre av hp) (refine_fibre hH hp)))
      (laws.1 Y oy 0 0 _ _ _ _ (rr p hp) (selfEq _))
  · intro p hp Z oz cz sz
    constructor
    · intro Q hQ
      exact ⟨firstUnitAd torsor tools (tools.1.1 _ _ _ oz cz sz (hu p hp)) hQ,
        firstUnitAd torsor tools (tools.1.1 _ _ _ oz cz sz (hv p hp)) hQ,
        firstUnitAd torsor tools (tools.1.1 _ _ _ oz cz sz (r.unit p hp)) hQ⟩
    intro I oi ci si mi P hP hc
    have e := firstUnitPullback alg mi
      (u.old.sheaf p (l₁ hp) I Z oi ci (si.trans x₁) oz cz (sz.trans y₁) mi) hP hc
    have ea := firstUnitPullback alg mi (ha.sheaf p hp I Z oi ci si oz cz sz mi) hP hc
    have eb := firstUnitPullback alg mi (hb.sheaf p hp I Z oi ci si oz cz sz mi) hP hc
    exact ⟨e.1,ea.1,eb.1,fun q hq => ⟨e.2 q hq,(ea.2 q hq).trans (e.2 q hq).symm,
      (eb.2 q hq).trans (e.2 q hq).symm⟩⟩
  intro i N B t T laws oi ci on' proj ni ob pt tb mp d w hw
  have my : ∀ p ∈ N, MapsTo (i.f p) (h3Tube B t t) Y := fun p hp _ h => (mp p hp h).1
  have mi : ∀ p ∈ N, MapsTo (i.f p) (h3Tube B t t) i.old := fun p hp _ h => (mp p hp h).2
  have left := actJoint laws oi ci on' proj ni ob pt tb my mi au hw
  have right := actJoint laws oi ci on' proj ni ob pt tb my mi hR
    (actJoint laws oi ci on' proj ni ob pt tb my mi av hw)
  suffices eq : ∀ p ∈ N, opModEqOn (h1SymbolCone B)
      (h4OriginTwistV6 i U T p (w p))
      (h3OriginActionV6 i p (R p.1) (h4OriginTwistV6 i V T p (w p))) from
    ⟨left,right,eq,eqJets jets on' ob left eq⟩
  intro p hp
  have op := oy.inter oi
  have cp := refine_inter cy ci
  have act := (laws B t t (Y ∩ i.old) ob pt pt tb op cp inter_subset_right).1
    p (ni hp) (mp p hp)
  have cut (P) (h : g5IsNormalizedUnitary Y P) :=
    tools.1.1 _ _ P op cp inter_subset_left h
  have p₀ := proj p hp
  have adjU := cut _ (tools.1.2.1 _ _ (hu _ p₀))
  have adjV := cut _ (tools.1.2.1 _ _ (hv _ p₀))
  have rp := cut _ (r.unit _ p₀)
  have ab := act.1 0 d _ _ _ _ adjU.1 (tools.1.2.2.1 _ _ _ rp adjV).1
    (hw.1 p hp) (hw.1 p hp) (fun l q hq => (rr _ p₀ l q hq.1).symm) (fun _ _ _ => rfl)
  have bc := act.2.2.2.1 0 0 d _ _ _ rp.1 adjV.1 (hw.1 p hp)
  exact fun l q hq => (ab l q hq).trans (bc l q hq)

end ProjectiveTwistorEinsteinGerms.Cards
end
