module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_parent_physical_windows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private theorem angle_reassemble (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

theorem S_h_4c2c_rooted_parent_physical_windows_v1_v1 :
    T_h_4c2c_rooted_parent_physical_windows_v1 := by
  intro ι κ α β _ _ O1 O2 h k rs rt Cs Ct P Vs Vt Us Ut Ws Wt i j g
    hVs hVt hAngle hInv Ls Lt
  obtain ⟨_,_,_,hS,hT,hA,_,hGraph,hGraphInv,_⟩ := P.P.spec
  have hVtp := hVt.trans P.in_parent
  have hs (z : (ℂ × ℂ) × ℂ) (hz : z ∈ Ws) :
      ∃ q, (q,z.2) ∈ Wt ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z.1)
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q) := by
    let p : H3ModQ := ![z.1.1,z.1.2]
    let q := P.P.angleInv p
    have hp : p ∈ P.P.source := (hVs hz.1).1
    have hq : q ∈ Vt := hInv hz.1
    have he : P.P.angle q = p := (hGraphInv p hp).2
    have ha := (hGraph q (hVtp hq)).2.2
    rw [he] at ha
    exact ⟨(q 0,q 1),⟨by simpa only [angle_reassemble] using hq,hz.2⟩,ha⟩
  have ht (z : (ℂ × ℂ) × ℂ) (hz : z ∈ Wt) :
      (g z.1,z.2) ∈ Ws ∧ AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (g z.1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 z.1) := by
    refine ⟨⟨?_,hz.2⟩,(hGraph _ (hVtp hz.1)).2.2⟩
    exact (angle_reassemble _).symm ▸ hAngle hz.1
  have hParentS : Ws ⊆ opCompModDsrcV2 O1 O2 h i j :=
    fun _ hz => hS ⟨(hVs hz.1).1,hz.2⟩
  have hParentT : Wt ⊆ opCompModDtgtV2 O1 O2 h i j :=
    fun _ hz => hT ⟨hVtp hz.1,hz.2⟩
  have hAng : ContinuousOn (fun z : (ℂ × ℂ) × ℂ =>
      P.P.angle ![z.1.1,z.1.2]) Wt := by
    have hc : Continuous (fun z : (ℂ × ℂ) × ℂ => (![z.1.1,z.1.2] : H3ModQ)) := by
      refine continuous_pi fun n => ?_
      fin_cases n
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
    exact hA.continuousOn.comp hc.continuousOn (fun _ hz => hVtp hz.1)
  have hEval (n : Fin 2) : ContinuousOn
      (fun z : (ℂ × ℂ) × ℂ => P.P.angle ![z.1.1,z.1.2] n) Wt :=
    (continuous_apply n).comp_continuousOn hAng
  refine ⟨⟨⟨Ls.2.2.2.1,Ls.2.2.2.2.1,hParentS,Lt.2.2.2.1,Lt.2.2.2.2.1,
    hParentT,fun z hz => ⟨g z.1,ht z hz⟩⟩,hs⟩, ?_, ?_, ?_, fun z hz => (ht z hz).2⟩
  · exact fun _ hz => ⟨(hVs hz.1).2,hz.2⟩
  · exact fun _ hz => ⟨P.in_target (hVt hz.1),hz.2⟩
  · exact ((hEval 0).prodMk (hEval 1)).prodMk continuous_snd.continuousOn

end ProjectiveTwistorEinsteinGerms.Cards

end
