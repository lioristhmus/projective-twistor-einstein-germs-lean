module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_operator_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

-- Local restrictions, compositions and coefficient estimates as in the
-- proofs of H.4's two path and literal return lemmas.
private lemma sq912_family_congr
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


private theorem sq912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma sq912_f4_at_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma sq912_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 Φ12 : F1PhasePt → F1PhasePt}
    (hMap2 : Set.MapsTo Φ2 V3 V2) (hComp : ∀ q ∈ V3, Φ1 (Φ2 q) = Φ12 q)
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q))) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ12 q)) :=
  ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
   fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
   fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
   fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
   fun m P hP =>
     let a1 := h1.2.2.2.2.1 m P hP
     let a2 := h2.2.2.2.2.1 m _ a1.1
     ⟨a2.1, fun q hq => by dsimp only; rw [a2.2 q hq]; dsimp only; rw [a1.2 _ (hMap2 hq)]; dsimp only; rw [hComp q hq]⟩,
   fun m n P Q hP hQ d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
       (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma sq912_family_piece_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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


private lemma sq912_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {S V : Set F1PhasePt} {m : ℤ} {X : E → F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hVS : V ⊆ S) (hX : f4FamilyIsAnalytic m Ω S X) :
    f4FamilyIsAnalytic m Ω V X :=
  ⟨⟨hX.1.1,hV,hVc,fun p hp d hd q hq => hX.1.2.2.2.1 p hp d hd q (hVS hq),
     fun r => ⟨(hX.1.2.2.2.2 r).1.mono (Set.prod_mono Set.Subset.rfl hVS),
       fun p hp q hq => (hX.1.2.2.2.2 r).2 p hp q (hVS hq)⟩⟩,
    fun K G hK hKΩ hG hGV => hX.2 K G hK hKΩ hG (hGV.trans hVS)⟩

/-- Form the right quotient on the inner target. Apply the normalized
F.8 gluing clause to this endomorphism, then test with the actual
inverse coordinate sections to identify every other implementer. -/
theorem S_9_12_joint_operator_square_v1_v1
    (hH2 : T_h_4a_sheaf_contact_quant_v1)
    (hF1 : T_f_1_local_model_v1)
    (hJet : T_h_5_finite_analytic_jets_v1) :
    T_9_12_joint_operator_square_v1 := by
  intro E _ _ _ Ω S T V U M N φs φt ki kj kjInv φtInv Φ Ψ L B R
    hΩ hV hVc hVS hU hUc hUT hUs hGeom hLeft hRight hY hInv hS hI
  let ψ := fun p X => L p (R p X)
  have hRY (i : Fin 3) : f4FamilyIsAnalytic 0 Ω V (fun p => R p (f1ZCoordY i)) :=
    hInv 0 _ (hY i)
  have hCoord (i : Fin 3) : f4FamilyIsAnalytic 0 Ω U (fun p => ψ p (f1ZCoordY i)) :=
    hI 0 _ (hS 0 _ (hRY i))
  have hAuto : ∀ p ∈ Ω, ∀ W : Set F1PhasePt, W ⊆ U → IsOpen W → f1IsConic W →
      f1IsLocalOpMap W W (ψ p) id := by
    intro p hp W hWU hW hWc
    obtain ⟨hL,hR,hMap,hLoop,hCont,hHom⟩ := hGeom p hp
    let D : Set F1PhasePt := {q ∈ V | Ψ p q ∈ W}
    have hD : IsOpen D := hCont.isOpen_inter_preimage hV hW
    have hDc : f1IsConic D := fun q hq c hc =>
      ⟨hVc q hq.1 c hc, by rw [hHom q hq.1 c hc]; exact hWc _ hq.2 c hc⟩
    have hM : MapsTo (Φ p) W D := fun q hq =>
      ⟨hMap (hWU hq), by rw [hLoop q (hWU hq)]; exact hq⟩
    exact sq912_localOpMap_comp (φ1 := R p) (φ2 := L p) (Φ1 := Ψ p) (Φ2 := Φ p)
      (Φ12 := id) hM (fun q hq => hLoop q (hWU hq))
      (hR W D hW hWc (hWU.trans hUT) hD hDc (fun _ hz => hz.1) (fun _ hz => hz.2))
      (hL D W hD hDc (fun _ hz => hz.1) hW hWc hWU hM)
  have hId : f1IsSheafLocalOpMap U U id id := by
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMaps
    have hSub : Vt ⊆ Vs := fun _ hz => hMaps hz
    refine ⟨fun P Q hEq d q hq => hEq d q (hSub hq),
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun m P hA => ⟨sq912_analytic_mono hVto hVtc hSub hA,fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have hLocal : ∀ p ∈ Ω, f1IsSheafLocalOpMap U U (ψ p) id := by
    intro p hp Vs Vt hVso hVsc _ hVto hVtc hVt hMaps
    have hSub : Vt ⊆ Vs := fun _ hz => hMaps hz
    have hL := hAuto p hp Vt hVt hVto hVtc
    have lift (m : ℤ) (A : F1ZSym) := sq912_analytic_mono
      (m := m) (A := A) hVto hVtc hSub
    exact ⟨fun P Q hEq => hL.1 P Q (fun d q hq => hEq d q (hSub hq)),
      hL.2.1, hL.2.2.1,hL.2.2.2.1,
      fun m A hA => hL.2.2.2.2.1 m A (lift m A hA),
      fun m n P Q hP hQ => hL.2.2.2.2.2.1 m n P Q (lift m P hP) (lift n Q hQ),
      fun m P hP => hL.2.2.2.2.2.2 m P (lift m P hP)⟩
  obtain ⟨P,hAn,hAnAdj,hUnique⟩ :=
    hH2.2 E Ω U U (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id) ψ
      hΩ hU hUc hUs hU hUc hUs
      (fun _ _ => ⟨continuous_id.continuousOn,continuous_id.continuousOn,
        fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ hz => hz,fun _ hz => hz,fun _ _ => rfl,fun _ _ => rfl⟩)
      (fun _ _ => hId) (fun _ _ => hId) hLocal
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hCoord
  have hEq (p : E) (hp : p ∈ Ω) (m : ℤ) (X : F1ZSym) (hX : f1ZIsAnalytic m S X) :
      f1ZEqOn U (L p X) (f1ZProd m 0 (f1ZProd 0 m (P p) (B p X)) (f1ZAdjoint 0 (P p))) := by
    obtain ⟨hB,hBX⟩ := hLeft p hp m X hX
    have hL := (hGeom p hp).1 V U hV hVc Subset.rfl hU hUc Subset.rfl (hGeom p hp).2.2.1
    have hAct := (hUnique p hp).2.2.2.1 U U hU hUc Subset.rfl hU hUc Subset.rfl
      (fun _ hz => hz) m (B p X) hB
    exact fun d q hq => (hL.1 _ _ hBX d q hq).symm.trans (hAct d q hq)
  refine ⟨P,hAn,hAnAdj,?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2,h3,_,hUniqueP⟩ := hUnique p hp
    refine ⟨h1,h2,h3,hEq p hp,?_⟩
    intro J hJ hJ1 hJStar hJA
    apply hUniqueP J hJ hJ1 hJStar
    intro i
    have hRX := sq912_f4_at_param (hRY i) hp
    have hAction := hJA _ hRX
    have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hU
    have hIn := hPr 0 0 J J _ _ (fun _ _ _ => rfl) (hRight p hp i)
    have hOut := hPr 0 0 _ _ (f1ZAdjoint 0 J) (f1ZAdjoint 0 J) hIn (fun _ _ _ => rfl)
    exact fun d q hq => (hAction d q hq).trans (hOut d q hq)
  · intro m X hX Y Z
    have hY₁ : f4FamilyIsAnalytic m Ω U Y := hI m _ (hS m _ (sq912_restrict hV hVc hVS hX))
    have hYZ : ∀ p ∈ Ω, f1ZEqOn U (Y p) (Z p) :=
      fun p hp => hEq p hp m (X p) (sq912_f4_at_param hX hp)
    refine ⟨hY₁, sq912_family_congr hY₁ hYZ, ?_⟩
    intro d n z hz
    exact (hJet (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
      (sq912_family_piece_analyticOnNhd hY₁.1 d z hz)
      (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hz)
        fun x hx => hYZ x.1 hx.1 d x.2 hx.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
