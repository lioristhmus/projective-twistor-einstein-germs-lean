module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_germ_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_pair_patch_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_initial_overlap_ratio_v5

import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

private lemma smaller_h3_tube {V W : Set H3ModQ} {r s : ℝ}
    (hv : V ⊆ W) (hl : r ≤ s) : h3Tube V r r ⊆ h3Tube W s s :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hl,hp.2.2.2.1.trans_le hl,
    hp.2.2.2.2.trans_le hl⟩

theorem S_h_3_fibre_germ_comparison_v5_v1 (pair : T_h_3_pair_patch_v5)
    (ratio : T_h_3_initial_overlap_ratio_v5) : T_h_3_fibre_germ_comparison_v5 := by
  intro D ι _ _ O p i j a b A B q Q J Y hat hy hd hph hstd hφ
    hfit hfit' hq hs edge
  obtain ⟨ha,pa,ava,az,at₀,hA⟩ := hfit
  obtain ⟨hb,pb,bvb,bz,bt₀,hB⟩ := hfit'
  obtain ⟨Vt,Vs,rt,rs,Φ,L,ot,ht,os,ht',hs',move,cont,an,hom,path,axis,sem,hnz,hP⟩ := edge
  let χ := h3FibreMoveV5 Y i j
  let c := h3FibreRatioV5 Y p.2 i j A B J
  have main (T S : Set H3ModQ) (tO : IsOpen T) (tq : q ∈ T) (sO : IsOpen S) (sq : χ q ∈ S) :
      ∃ (X Z : Set H3ModQ), IsOpen X ∧ q ∈ X ∧ X ⊆ T ∩ A.V ∧
        IsOpen Z ∧ χ q ∈ Z ∧ Z ⊆ S ∩ B.V ∧
        let Wi := h1SymbolCone X
        let Wj := h1SymbolCone Z
        OpModOvPair Y p.2 i j Wj Wi ∧ OpModOvPair Y p.2 j i Wi Wj ∧
        (∀ d v, opModIsAnalytic d Wj v → opModIsAnalytic d Wi (Q v)) ∧
        (∀ d v, opModIsAnalytic d Wj v →
          opModEqOn Wi (A.read (Y.tauMod p.2 i j (B.back v))) (opModSmul (c q) (Q v))) ∧
        (∀ d a v, opModIsAnalytic d Wj v → opModEqOn Wi (Q (opModSmul a v)) (opModSmul a (Q v))) ∧
        c q ≠ 0 ∧ ∀ u ∈ X, c u = c q := by
    obtain ⟨X,Z,xo,xc,xq,xs,zo,zc,zq,zs,_,map,_,_,_,_,_,ov,vo⟩ :=
      pair Y p.2 i j ((T ∩ A.V) ∩ Vt) ((S ∩ B.V) ∩ Vs) q hat hy hd hph
        ((tO.inter hA.1).inter ot) ((sO.inter hB.1).inter os)
        ⟨⟨tq,hq⟩,ht⟩ ⟨⟨sq,hs⟩,move ht⟩ (fun v hv => (axis v hv.2).1)
    have xt := xs.trans inter_subset_right
    have xu := xs.trans inter_subset_left
    have zv := zs.trans inter_subset_right
    have zu := zs.trans inter_subset_left
    let r := min A.r rt
    let s := min B.r rs
    have ar : r ≤ A.r := min_le_left _ _
    have bs : s ≤ B.r := min_le_left _ _
    have hrt : r ≤ rt := min_le_right _ _
    have hrs : s ≤ rs := min_le_right _ _
    have hr : 0 < r := lt_min hA.2.2.2.1 ht'
    have hss : 0 < s := lt_min hB.2.2.2.1 hs'
    have sub := smaller_h3_tube xt hrt
    obtain ⟨_,_,hQ,d,dd,hv,hd₀⟩ :=
      ratio O i j a b ha hb p pa pb hstd hφ A.V B.V A.r B.r _ _ A.read A.back
        B.read B.back Q hA hB X Z r s q (χ q)
        xo xc xq (xu.trans inter_subset_right) ((xu.trans inter_subset_right).trans ava)
        zo zc zq (zu.trans inter_subset_right) ((zu.trans inter_subset_right).trans bvb)
        hr ar (ar.trans az) (ar.trans at₀) hss bs (bs.trans bz) (bs.trans bt₀)
        ov vo Φ χ L J map (an.mono sub) (fun w hw => hom _ (sub hw))
        (fun w hw => path _ (sub hw)) (fun u hu => (axis u (xt hu)).2)
        (fun D' γ ho hsub hγ hp hχ hΦ => sem D' Z γ s ho (hsub.trans xt) zo zv
          hγ (hp.trans hrt) hss hrs hχ hΦ)
        (fun u hu => hnz u (xt hu))
        (fun w hw => hP w ⟨xt hw.1, hw.2⟩)
    have read (u : H3ModQ) (hu : u ∈ X) : c u = d := by
      have eq : (![u 0,u 1] : H3ModQ) = u := by
        funext k; fin_cases k <;> rfl
      have r₀ := hd₀ ((u 0,u 1),1) ⟨eq.symm ▸ hu,one_ne_zero⟩
      change opModPrincipal 0 _ (u 0,u 1) 1 = d * J ![u 0,u 1] at r₀
      rw [eq] at r₀
      exact (div_eq_iff (hnz _ (xt hu))).mpr r₀
    refine ⟨X,Z,xo,xq,xu,zo,zq,zu,ov,vo,hQ.2.2.2.1,?_,hQ.2.2.1,?_,fun u hu =>
      (read u hu).trans (read q xq).symm⟩
    · rw [read q xq]; exact hv
    · rw [read q xq]; exact dd
  obtain ⟨X,_,xo,xq,_,_,_,_,_,_,_,_,_,nz,f⟩ := main univ univ isOpen_univ (mem_univ q)
    isOpen_univ (mem_univ _)
  have eq : (![q 0,q 1] : H3ModQ) = q := by funext k; fin_cases k <;> rfl
  have ej := hP ((q 0,q 1),1) ⟨eq.symm ▸ ht,one_ne_zero⟩
  change opModPrincipal 0 _ (q 0,q 1) 1 = J ![q 0,q 1] at ej
  rw [eq] at ej
  refine ⟨nz,Filter.eventually_of_mem (xo.mem_nhds xq) f,ej,hnz _ ht,?_⟩
  intro T S tO tq sO sq
  obtain ⟨U,W,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,_⟩ := main T S tO tq sO sq
  exact ⟨U,W,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
