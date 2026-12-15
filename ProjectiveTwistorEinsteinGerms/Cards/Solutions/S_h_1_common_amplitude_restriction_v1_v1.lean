module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_1_conditioned_diagram_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_common_amplitude_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Metric Set


private theorem h1_cech_restrict {k : ℕ} {U V : Set (Fin k → ℂ)}
    {F : (Fin k → ℂ) → CechPt → ℂ} {d r : ℝ} (ho : IsOpen U)
    (h : U ⊆ V) (hf : IsCechBoundedFamily k V d r F) : IsCechBoundedFamily k U d r F := by
  obtain ⟨_,hd,hr,ha,c,hc⟩ := hf
  exact ⟨ho,hd,hr,ha.mono (prod_mono_left h),c,fun _ ht => hc _ (h ht)⟩

theorem S_h_1_common_amplitude_restriction_v1_v1 (os : T_holo_osgood) :
    T_h_1_common_amplitude_restriction_v1 := by
  constructor
  · intro k a r hr
    let d : ConditionedDiagramData k Empty Empty Empty Empty := {
      dim := Empty.elim
      parent := fun v => v.elim
      core := fun v => v.elim
      conicParent := fun v => v.elim
      conicCore := fun v => v.elim
      coordBuf := Empty.elim
      conicBuf := Empty.elim
      src := Empty.elim
      tgt := Empty.elim
      edgeMap := fun e => e.elim
      edgeInv := fun e => e.elim
      mapBound := Empty.elim
      unitKind := Empty.elim
      unitVertex := Empty.elim
      unitVal := fun u => u.elim
      unitLower := Empty.elim
      unitUpper := Empty.elim
      compStart := Empty.elim
      compEnd := Empty.elim
      compPath := fun c => c.elim
      compDomain := fun c => c.elim
      compBuf := Empty.elim }
    exact ⟨d,hr,fun v => v.elim,fun e => e.elim,fun u => u.elim,fun c => c.elim⟩
  intro k V E U C _ _ _ _ a r D A ha hd hA hK
  obtain ⟨hr,hV,hE,hU,hC⟩ := hd
  have hl : AnalyticOnNhd ℂ a.label a.base := by
    rcases ha.2.2.2.2.2 with h | ⟨_,_,_,_,_,_,h,_,_⟩
    · subst k
      have e : a.label = fun _ => a.label 0 :=
        funext fun p => congrArg a.label (Subsingleton.elim p 0)
      rw [e]
      exact fun _ _ => analyticAt_const
    · exact os _ a.base a.label ha.1 h
  obtain ⟨W,B,hw,hb,hkw,hkb,hwB⟩ :=
    generalized_tube_lemma ha.2.1 (isCompact_closedBall (0 : ℂ) 1) hA hK
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hb hkb
  rw [thickening_closedBall hδ zero_le_one] at hsub
  let t := min (δ + 1) r
  let N := W ∩ a.base
  have hn : N ⊆ a.base := inter_subset_right
  have hon : IsOpen N := hw.inter ha.1
  have hkn : a.retained ⊆ N := subset_inter hkw ha.2.2.2.1
  have ht : 1 < t := lt_min (lt_add_of_pos_left _ hδ) hr
  have htr : t ≤ r := min_le_right _ _
  have htB : ball (0 : ℂ) t ⊆ B := (ball_subset_ball (min_le_left _ _)).trans hsub
  have hpr : N ×ˢ ball (0 : ℂ) t ⊆ a.base ×ˢ ball (0 : ℂ) r := prod_mono hn (ball_subset_ball htr)
  refine ⟨N,t,ht,htr,hn,?_,?_,(prod_mono (show N ⊆ W from inter_subset_left) htB).trans hwB,
    prod_mono hkn (closedBall_subset_ball ht),?_⟩
  · refine ⟨hon,ha.2.1,ha.2.2.1,hkn,fun _ hp => ha.2.2.2.2.1 _ (hn hp),?_⟩
    rcases ha.2.2.2.2.2 with h | ⟨d,ρ,M,h₀,hp,hm,hℓ,hsp,hbnd⟩
    · exact Or.inl h
    exact Or.inr ⟨d,ρ,M,fun _ h => h₀ _ (hn h),h1_cech_restrict hon hn hp,
      h1_cech_restrict hon hn hm,hℓ.mono hn,fun b i j =>
        ⟨(hsp b i j).1.mono hn,(hsp b i j).2.mono hn⟩,fun _ h => hbnd _ (hn h)⟩
  · refine ⟨ht,hV,?_,?_,?_⟩
    · intro e
      obtain ⟨h1,h2,h3,h4⟩ := hE e
      exact ⟨h1,h2.mono (prod_mono_left hpr),h3.mono (prod_mono_left hpr),
        fun _ h _ h' => h4 _ (hn h) _ (ball_subset_ball htr h')⟩
    · intro u
      obtain ⟨h1,h2,h3,h4⟩ := hU u
      exact ⟨h1,h2,h3.mono (prod_mono_left hpr),
        fun _ h _ h' => h4 _ (hn h) _ (ball_subset_ball htr h')⟩
    · exact fun c => ⟨(hC c).1,(hC c).2.1,fun _ h _ h' =>
        (hC c).2.2 _ (hn h) _ (ball_subset_ball htr h')⟩
  intro z hz
  exact analyticAt_snd.mul ((hl _ (hn hz.1)).comp (f := Prod.fst) analyticAt_fst)

end ProjectiveTwistorEinsteinGerms.Cards
end
