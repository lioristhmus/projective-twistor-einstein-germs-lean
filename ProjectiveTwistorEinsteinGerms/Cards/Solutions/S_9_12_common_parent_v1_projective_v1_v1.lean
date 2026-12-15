module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_common_parent_v1_projective_v1
import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma commonHeight {U : Set F1PhasePt} (hU : f1IsConic U)
    (y : P9Pt) (hy : f1ContactToPhase y 1 ∈ U) (t : ℂ) (ht : t ≠ 0) :
    f1ContactToPhase y t ∈ U := by
  have he : ((f1ContactToPhase y 1).1, t • (f1ContactToPhase y 1).2) =
      f1ContactToPhase y t := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  exact he ▸ hU _ hy t ht

private lemma commonDiagonal {z : ℂ} (hz : z ≠ 0) (h : z * z = z) : z = 1 :=
  mul_left_cancel₀ hz (h.trans (mul_one z).symm)

/-- First intersect the given parents in the total space. Restrict joint
holomorphic functions to a slice and use conicity and repeated indices
for the lower intersections. Only then take a uniform core buffer. -/
theorem S_9_12_common_parent_v1_projective_v1_v1 : T_9_12_common_parent_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F P₄ Pfr Pr Pb
    Q active parent hp₄ hpfr hpr hpb h₄ hfr hr hc ha hm hb P good
  have hP : IsOpen P :=
    (((F.skyParent_open.inter hp₄.1).inter hpfr.1).inter hpr.1).inter hpb.1
  have hK : F.base.pointCore ⊆ P := fun _ hs =>
    ⟨⟨⟨⟨F.skyParent_core hs, hp₄.2 hs⟩, hpfr.2 hs⟩, hpr.2 hs⟩, hpb.2 hs⟩
  have slices (p : H1PassiveParameterV1 k) :
      Thm912OperatorParentV1 (O p.1 p.2) {x | (p,x) ∈ P} := by
    have hpair (x : MPt) (z : ℂ × ℂ) :
        AnalyticAt ℂ (fun u : MPt × (ℂ × ℂ) => ((p,u.1),u.2)) (x,z) :=
      (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    refine ⟨hP.preimage (continuous_const.prodMk continuous_id), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx b c z t ht
      have hp := (F.skyParent_subset hx.1.1.1.1).2.1
      have hq := (F.base.fibre p (F.param_subset hp)).1
      have four (i j l m : ι) (hi : active (p,x) b c z i) (hj : active (p,x) b c z j)
          (hl : active (p,x) b c z l) (hn : active (p,x) b c z m) :=
        commonHeight (hq.2.2.2.1 i j l m).2.1 _
          (h₄ (p,x) hx.1.1.1.2 b c z i j l m hi hj hl hn) t ht
      have three (i j l : ι) (hi : active (p,x) b c z i) (hj : active (p,x) b c z j)
          (hl : active (p,x) b c z l) :=
        (hq.2.2.2.1 i j l l).2.2.1 (four i j l l hi hj hl hl)
      have two (i j : ι) (hi : active (p,x) b c z i) (hj : active (p,x) b c z j) :=
        (hq.2.2.1 i j j).2.2.1 (three i j j hi hj hj)
      exact ⟨fun i hi => (hq.2.1 i i).2.2 (two i i hi hi), two, three, four⟩
    · intro i x hx pt hpt
      have hstd := F.base.locally_standard (p,x) (F.skyParent_subset hx.1.1.1.1).1
      have h1 := (hstd.2.1 i pt.1 1).mpr
        ⟨one_ne_zero, ((hstd.2.1 i pt.1 pt.2).mp hpt).2⟩
      exact AnalyticAt.comp
        (g := fun u : H1PassivePointV1 k × (ℂ × ℂ) => (Q u.1).skyFrame u.1.2 i u.2)
        (f := fun u : MPt × (ℂ × ℂ) => ((p,u.1),u.2))
        (hfr (p,x) hx.1.1.2 i pt.1 h1) (hpair x pt.1)
    · intro i j b c x hx z hi hj
      have h := hr (p,x) hx.1.2 b c z i j hi hj
      exact ⟨AnalyticAt.comp
        (g := fun u : H1PassivePointV1 k × (ℂ × ℂ) => (Q u.1).rootTrans i j u.1.2 b c u.2)
        (f := fun u : MPt × (ℂ × ℂ) => ((p,u.1),u.2)) h.1 (hpair x z), h.2⟩
    · intro i b c x hx z hi
      have h := hr (p,x) hx.1.2 b c z i i hi hi
      have he := commonDiagonal h.2.1 (hc (p,x) hx.1.2 b c z i i i hi hi hi)
      exact ⟨he, h.2.2.1.symm.trans (by rw [he, one_pow])⟩
    · intro i j l b c x hx z hi hj hl
      have ht := hc (p,x) hx.1.2 b c z i j l hi hj hl
      refine ⟨ht, ?_⟩
      exact ((congrArg₂ (· * ·) (hr (p,x) hx.1.2 b c z i j hi hj).2.2.1.symm
        (hr (p,x) hx.1.2 b c z j l hj hl).2.2.1.symm).trans
          (mul_pow _ _ 2).symm).trans ((congrArg (fun w : ℂ => w ^ 2) ht).trans
            (hr (p,x) hx.1.2 b c z i l hi hl).2.2.1)
    · exact fun i j x σ τ z hx => ha (p,x) hx.1.2 i j σ τ z
    · intro i j
      refine ⟨?_, fun x hx => (hb (p,x) hx.2 i j).2.1⟩
      intro x hx
      have h : AnalyticAt ℂ (fun y => (p,y)) x := analyticAt_const.prod analyticAt_id
      exact (hb (p,x) hx.2 i j).1.comp h
    · intro i x hx
      have h := hb (p,x) hx.2 i i
      exact commonDiagonal h.2.1 (h.2.2 i)
    · exact fun i j l x hx => (hb (p,x) hx.2 i j).2.2 l
    · obtain ⟨lo,hi,hlo,hhi,hbound⟩ := hm
      exact ⟨lo,hi,hlo,hhi,fun i j b c x hx z => hbound (p,x) hx.1.2 b c z i j⟩
  have hg : ∀ s ∈ P, good s := by
    intro s hs
    filter_upwards [hP.mem_nhds hs] with u hu
    exact ⟨{x | (u.1,x) ∈ P},hu,slices u.1⟩
  have hcore : ∀ s ∈ F.base.pointCore, good s := fun s hs => hg s (hK hs)
  obtain ⟨δ,hδ,hsub⟩ := F.base.pointCore_compact.exists_thickening_subset_open hP hK
  refine ⟨hP,hK,slices,hg,⟨δ,hδ,?_⟩,hcore,fun s hs => hcore s (F.base.pointCore_sites hs),
    fun p hp => hcore _ (F.base.pointCore_center p hp),?_⟩
  · exact fun s hs _ hu => hsub (Metric.mem_thickening_iff.mpr ⟨s,hs,Metric.mem_ball.mp hu⟩)
  · intro c s q hq
    exact hcore s (F.base.labelledCore_actual _ (s,q) (F.base.rootCore_actual c hq).1).1

end ProjectiveTwistorEinsteinGerms.Cards
end
