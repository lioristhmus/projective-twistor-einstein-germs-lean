module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_actual_cones_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix


set_option maxHeartbeats 1500000

private theorem bcd_inv {t : ℂ} (ht : t ≠ 0) (y : P9Pt) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext j
  fin_cases j <;> simp [f1PhaseToContact, f1ContactToPhase, ht, mul_div_cancel_left₀]

private theorem bcd_at (z : F1PhasePt) (hz : z.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact z := by
  have hy (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
  have hp (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hz
  · exact (hp 2).div (hp 0) hz
  · exact hy 2

private theorem bcd_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem bcd_ap {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F × F1PhasePt) (h : u.2 ∈ f1ConicSector) :
    AnalyticAt ℂ (fun v : F × F1PhasePt => (v.1,f1PhaseToContact v.2)) u :=
  analyticAt_fst.prod ((bcd_at u.2 h).comp (f := Prod.snd) analyticAt_snd)


private theorem cone_compose {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : F} {g : F → P9Pt} {t : F → ℂ}
    (hg : AnalyticAt ℂ g u) (ht : AnalyticAt ℂ t u) :
    AnalyticAt ℂ (fun z => f1ContactToPhase (g z) (t z)) u := by
  have h := analyticAt_pi_iff.mp hg
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 4
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact ht
    · exact ht.mul (h 2)
    · exact ht.mul (h 3)

theorem S_h_1_relative_actual_cones_v1_v1 : T_h_1_relative_actual_cones_v1 := by
  intro k ι A O F X H J P h ho hg hc
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have cNe (s : F) (ha : s ∈ A) (i j : ι) (y : P9Pt) (hy : y ∈ (X s).OY i j) :
      (X s).cY i j y ≠ 0 := by
    obtain ⟨ha,hc,_⟩ := h s ha
    have he := hc.1.2.2 i j i y hy (ha.2.2.2.2.1 i j hy)
    rw [hc.1.2.1 i y ((ha.2.1 i j).2 hy)] at he
    intro hz
    rw [hz,mul_zero] at he
    exact zero_ne_one he
  let π : F × F1PhasePt → F × P9Pt := fun z => (z.1,f1PhaseToContact z.2)
  have mem (z : F × F1PhasePt) (i j : ι) :
      z ∈ J i j ↔ z.2 ∈ f1ConicSector ∧ π z ∈ H i j := by
    constructor
    · rintro ⟨ha,hq⟩
      rw [(h z.1 ha).2.2.1 i j] at hq
      exact ⟨hq.1,ha,hq.2⟩
    · rintro ⟨hq,ha,hy⟩
      refine ⟨ha,?_⟩
      rw [(h z.1 ha).2.2.1 i j]
      exact ⟨hq,hy⟩
  have hj (i j : ι) : IsOpen (J i j) ∧ AnalyticOnNhd ℂ (P i j) (J i j) := by
    constructor
    · have cp : ContinuousOn π (univ ×ˢ f1ConicSector) :=
        fun z hz => (bcd_ap z hz.2).continuousAt.continuousWithinAt
      have eq : J i j = (univ ×ˢ f1ConicSector) ∩ π ⁻¹' H i j := by
        ext z
        exact (mem z i j).trans (Iff.intro (fun a => ⟨⟨mem_univ _,a.1⟩,a.2⟩) (fun a => ⟨a.1.2,a.2⟩))
      rw [eq]
      exact cp.isOpen_inter_preimage (isOpen_univ.prod hs) (ho i j)
    · intro z hz
      obtain ⟨hsec,hz'⟩ := (mem z i j).mp hz
      have ap : AnalyticAt ℂ π z := bcd_ap z hsec
      have a := (hg i j (π z) hz').comp (f := π) ap
      have b := (hc i j (π z) hz').comp (f := π) ap
      have t : AnalyticAt ℂ (fun z : F × F1PhasePt => z.2.2 0) z :=
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
          ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
           (ContinuousLinearMap.snd ℂ F F1PhasePt))).analyticAt _
      exact cone_compose a ((b.inv (cNe z.1 hz.1 i j _ hz'.2)).mul t)
  have tri (s : F) (ha : s ∈ A) (i j l : ι) (q : F1PhasePt) :
      q ∈ (X s).O3Op i j l ↔ q ∈ (X s).OOp i j ∧ q ∈ (X s).OOp i l := by
    obtain ⟨at₁,_,oe,te,_⟩ := h s ha
    rw [te, oe, oe]
    constructor
    · exact fun u => ⟨⟨u.1,u.2.1⟩,u.1,u.2.2.2⟩
    · rintro ⟨⟨hq,hij⟩,_,hil⟩
      refine ⟨hq,hij,?_,hil⟩
      exact (at₁.2.2.2.2.2.2.1 j i l _ (at₁.2.2.2.2.1 i j hij)
        (by rw [at₁.2.2.2.2.2.1 i j _ hij]; exact hil)).1

  have triEq (i j l : ι) : {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).O3Op i j l} =
      J i j ∩ J i l := by
    ext z
    constructor
    · rintro ⟨ha,hq⟩
      obtain ⟨h₁,h₂⟩ := (tri z.1 ha i j l z.2).mp hq
      exact ⟨⟨ha,h₁⟩,ha,h₂⟩
    · rintro ⟨⟨ha,h₁⟩,_,h₂⟩
      exact ⟨ha,(tri z.1 ha i j l z.2).mpr ⟨h₁,h₂⟩⟩
  have four (i j l m : ι) : {z : F × F1PhasePt | z.1 ∈ A ∧ z.2 ∈ (X z.1).O4Op i j l m} =
      J i j ∩ J i l ∩ J i m := by
    ext ⟨s,q⟩
    constructor
    · rintro ⟨ha,hq⟩
      change q ∈ (X s).O4Op i j l m at hq
      rw [(h s ha).2.2.2.2 i j l m] at hq
      obtain ⟨h₁,h₂⟩ := (tri s ha i j l q).mp hq.1
      exact ⟨⟨⟨ha,h₁⟩,ha,h₂⟩,ha,((tri s ha i l m q).mp hq.2.1).2⟩
    · rintro ⟨⟨⟨ha,h₁⟩,_,h₂⟩,_,h₃⟩
      have e := h s ha
      change s ∈ A at ha
      refine ⟨ha,?_⟩
      change q ∈ (X s).O4Op i j l m
      rw [e.2.2.2.2]
      have h₁₂ := (tri s ha i j l q).mpr ⟨h₁,h₂⟩
      have h₁₃ := (tri s ha i j m q).mpr ⟨h₁,h₃⟩
      refine ⟨h₁₂,(tri s ha i l m q).mpr ⟨h₂,h₃⟩,h₁₃,?_⟩
      rw [e.2.2.2.1] at h₁₂ h₁₃
      have hn := cNe s ha i j _ h₁₂.2.1
      have hu := mul_ne_zero (inv_ne_zero hn) (show q.2 0 ≠ 0 from h₁₂.1)
      rw [tri s ha,e.2.2.1,e.2.2.1,f1ContactSymplect]
      exact ⟨⟨hu,by rw [bcd_inv hu]; exact h₁₂.2.2.1⟩,
        hu,by rw [bcd_inv hu]; exact h₁₃.2.2.1⟩
  refine ⟨hj,triEq,four,fun i j l m => ?_,?_⟩
  · rw [four]
    exact ((hj i j).1.inter (hj i l).1).inter (hj i m).1
  intro i j s q hsq
  obtain ⟨hsec,ht⟩ := (mem (s,q) i j).mp hsq
  obtain ⟨W,hw,V,hv,hsub⟩ := mem_nhds_prod_iff.mp
    (show H i j ∈ 𝓝 (s,f1PhaseToContact q) from (ho i j).mem_nhds ht)
  let U := {z ∈ f1ConicSector | f1PhaseToContact z ∈ interior V}
  have cp : ContinuousOn f1PhaseToContact f1ConicSector :=
    fun z hz => (bcd_at z hz).continuousAt.continuousWithinAt
  have hwA : interior W ⊆ A := fun t ht =>
    (show (t,f1PhaseToContact q) ∈ H i j from hsub ⟨interior_subset ht,mem_of_mem_nhds hv⟩).1
  have htU (s' : F) (t : s' ∈ interior W) : U ⊆ (X s').OOp i j := by
    intro u hu
    exact ((mem (s',u) i j).mpr ⟨hu.1,hsub ⟨interior_subset t,interior_subset hu.2⟩⟩).2
  refine ⟨interior W,U,isOpen_interior,hwA,mem_interior_iff_mem_nhds.mpr hw,
    cp.isOpen_inter_preimage hs isOpen_interior,?_,⟨hsec,mem_interior_iff_mem_nhds.mpr hv⟩,
    ?_,(hj i j).2.mono (fun z hz => ⟨hwA hz.1,htU z.1 hz.1 hz.2⟩)⟩
  · intro z hz c hc
    exact ⟨mul_ne_zero hc hz.1,by rw [bcd_scale z c hc]; exact hz.2⟩
  intro s' t
  have ha := hwA t
  have e := h s' ha
  have hself : U ⊆ (X s').OOp i i := by
    intro u hu
    have hu' := htU s' t hu
    rw [e.2.2.1] at hu' ⊢
    rw [(e.1.2.2.1 i).1]
    exact ⟨hu'.1,(e.1.2.1 i j).2 hu'.2⟩
  exact ⟨htU s' t,fun z hz => (tri s' ha i j i z).mpr ⟨htU s' t hz,hself hz⟩,
    fun z hz => (tri s' ha i i i z).mpr ⟨hself hz,hself hz⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
