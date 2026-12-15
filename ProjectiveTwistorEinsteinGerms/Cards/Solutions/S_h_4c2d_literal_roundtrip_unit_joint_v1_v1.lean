module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_literal_roundtrip_unit_joint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

-- Same pointwise-to-joint transfer as the existing supplied-parent proof.
private lemma literalRoundtrip_family_congr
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


private theorem literalRoundtrip_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

theorem S_h_4c2d_literal_roundtrip_unit_joint_v1_v1
    (hH2 : T_h_4a_sheaf_contact_quant_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_4c2d_literal_roundtrip_unit_joint_v1 := by
  intro E iE iℂ iFin Ω U ψ Ctot hΩ hU hUc hUs hAuto hCoord hFold
  have hId : f1IsSheafLocalOpMap U U id id := by
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMaps
    have hSub : Vt ⊆ Vs := fun _ hz => hMaps hz
    refine ⟨fun P Q hEq d q hq => hEq d q (hSub hq),
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun m P hA => ⟨literalRoundtrip_analytic_mono hVto hVtc hSub hA,fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have hLocal : ∀ p ∈ Ω, f1IsSheafLocalOpMap U U (ψ p) id := by
    intro p hp Vs Vt hVso hVsc _ hVto hVtc hVt hMaps
    have hSub : Vt ⊆ Vs := fun _ hz => hMaps hz
    have hL := hAuto p hp Vt hVt hVto hVtc
    have lift (m : ℤ) (A : F1ZSym) := literalRoundtrip_analytic_mono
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
  have hEq : ∀ p ∈ Ω, f1ZEqOn U (P p) (Ctot p) := by
    intro p hp d q hq
    obtain ⟨hAn0,hUnit,hStar,hAction⟩ := hFold p hp
    exact ((hUnique p hp).2.2.2.2 (Ctot p) hAn0 hUnit hStar hAction d q hq).symm
  have hEqAdj : ∀ p ∈ Ω, f1ZEqOn U (f1ZAdjoint 0 (P p)) (f1ZAdjoint 0 (Ctot p)) :=
    fun p hp => hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hU hUc 0 (P p) (Ctot p) (hEq p hp)
  exact ⟨literalRoundtrip_family_congr hAn hEq,literalRoundtrip_family_congr hAnAdj hEqAdj⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
