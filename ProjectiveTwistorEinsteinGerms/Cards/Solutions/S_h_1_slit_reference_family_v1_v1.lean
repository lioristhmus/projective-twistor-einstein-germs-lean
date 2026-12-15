module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1

import Mathlib.Analysis.Convex.Basic

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

private lemma sg3SlitPlane_isPreconnected (s : Bool) : IsPreconnected (f1SlitPlane s) := by
  let Hp : Set ℂ := {z | 0 < z.im}
  let Hm : Set ℂ := {z | z.im < 0}
  have hHp : IsPreconnected Hp :=
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  have hHm : IsPreconnected Hm :=
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  cases s
  · let Rp : Set ℂ := {z | 0 < z.re}
    have hRp : IsPreconnected Rp :=
      (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
    have h1 : IsPreconnected (Hp ∪ Rp) :=
      hHp.union' ⟨1 + Complex.I, by simp [Hp], by simp [Rp]⟩ hRp
    have h2 : IsPreconnected ((Hp ∪ Rp) ∪ Hm) :=
      h1.union' ⟨1 - Complex.I, Or.inr (by simp [Rp]), by simp [Hm]⟩ hHm
    have heq : f1SlitPlane false = (Hp ∪ Rp) ∪ Hm := by
      ext z; simp only [f1SlitPlane, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_union, Hp, Rp, Hm]
      constructor
      · intro h
        by_cases hi : z.im = 0
        · exact Or.inl (Or.inr (lt_of_not_ge fun hle => h ⟨hi, hle⟩))
        · rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl (Or.inl hgt)
      · rintro ((h | h) | h) ⟨hi, hr⟩ <;> linarith
    rw [heq]; exact h2
  · let Rm : Set ℂ := {z | z.re < 0}
    have hRm : IsPreconnected Rm :=
      (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear (0 : ℝ)).isPreconnected
    have h1 : IsPreconnected (Hp ∪ Rm) :=
      hHp.union' ⟨-1 + Complex.I, by simp [Hp], by simp [Rm]⟩ hRm
    have h2 : IsPreconnected ((Hp ∪ Rm) ∪ Hm) :=
      h1.union' ⟨-1 - Complex.I, Or.inr (by simp [Rm]), by simp [Hm]⟩ hHm
    have heq : f1SlitPlane true = (Hp ∪ Rm) ∪ Hm := by
      ext z; simp only [f1SlitPlane, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_union, Hp, Rm, Hm]
      constructor
      · intro h
        by_cases hi : z.im = 0
        · exact Or.inl (Or.inr (lt_of_not_ge fun hge => h ⟨hi, hge⟩))
        · rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl (Or.inl hgt)
      · rintro ((h | h) | h) ⟨hi, hr⟩ <;> linarith
    rw [heq]; exact h2

private lemma sg3Const_of_locallyConst {X Y : Type} [PseudoMetricSpace X]
    {U : Set X} (hU : IsPreconnected U) {f : X → Y} (hloc : f1LocallyConstantOn U f)
    {x0 : X} (hx0 : x0 ∈ U) : ∀ x ∈ U, f x = f x0 := by
  intro x hx
  by_contra hne
  let A : Set X := ⋃ (y : X) (hy : y ∈ {y ∈ U | f y = f x0}), Metric.ball y (Classical.choose (hloc y hy.1))
  let B : Set X := ⋃ (y : X) (hy : y ∈ {y ∈ U | f y ≠ f x0}), Metric.ball y (Classical.choose (hloc y hy.1))
  have hA_open : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hB_open : IsOpen B := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hsub : U ⊆ A ∪ B := by
    intro y hy
    by_cases hy0 : f y = f x0
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨y, ⟨hy, hy0⟩, Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy, hy0⟩, Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
  have hA_ne : (U ∩ A).Nonempty :=
    ⟨x0, hx0, Set.mem_iUnion₂.mpr ⟨x0, ⟨hx0, rfl⟩, Metric.mem_ball_self (Classical.choose_spec (hloc x0 hx0)).1⟩⟩
  have hB_ne : (U ∩ B).Nonempty :=
    ⟨x, hx, Set.mem_iUnion₂.mpr ⟨x, ⟨hx, hne⟩, Metric.mem_ball_self (Classical.choose_spec (hloc x hx)).1⟩⟩
  obtain ⟨z, hzU, hzA, hzB⟩ := hU A B hA_open hB_open hsub hA_ne hB_ne
  rw [Set.mem_iUnion₂] at hzA hzB
  obtain ⟨yA, hyA, hzyA⟩ := hzA
  obtain ⟨yB, hyB, hzyB⟩ := hzB
  have heqA : f z = f yA := (Classical.choose_spec (hloc yA hyA.1)).2 z hzU hzyA
  have heqB : f z = f yB := (Classical.choose_spec (hloc yB hyB.1)).2 z hzU hzyB
  exact hyB.2 (heqB.symm.trans (heqA.trans hyA.2))

private lemma sg3ConeBridge_mem (I : F1ConeCoverIdx) :
    g4ConeBridgePt I ∈ f1SkyConeSlitDom ((false, false), false) ∩ f1SkyConeSlitDom I := by
  rcases I with ⟨⟨a, b⟩, s⟩
  cases a <;> cases b <;> cases s <;>
    refine ⟨⟨⟨by norm_num [g4ConeBridgePt], by norm_num [g4ConeBridgePt]⟩, ?_⟩,
            ⟨⟨by norm_num [g4ConeBridgePt], by norm_num [g4ConeBridgePt]⟩, ?_⟩⟩ <;>
    simp [g4ConeBridgePt, f1SkyConeSlot, f1SlitPlane]

private lemma sg3ConeSlitDom_isPreconnected
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) (I : F1ConeCoverIdx) :
    IsPreconnected (f1SkyConeSlitDom I) := by
  have hCont : Continuous (f1SkyConeChartInv I.1) := by
    rcases I with ⟨⟨a, b⟩, _⟩
    cases a <;> cases b
    · exact continuous_snd.snd.prodMk ((continuous_snd.fst.mul continuous_snd.snd).prodMk
        ((continuous_fst.mul continuous_snd.snd).prodMk ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd)))
    · exact (continuous_snd.fst.mul continuous_snd.snd).prodMk (continuous_snd.snd.prodMk
        (((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk (continuous_fst.mul continuous_snd.snd)))
    · exact (continuous_fst.mul continuous_snd.snd).prodMk (((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk
        (continuous_snd.snd.prodMk (continuous_snd.fst.mul continuous_snd.snd)))
    · exact ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd).prodMk ((continuous_fst.mul continuous_snd.snd).prodMk
        ((continuous_snd.fst.mul continuous_snd.snd).prodMk continuous_snd.snd))
  have hSlit_ne0 : ∀ (s : Bool) (z : ℂ), z ∈ f1SlitPlane s → z ≠ 0 := by
    intro s z hz rfl; cases s <;> exact hz ⟨rfl, le_rfl⟩
  have hSlot_inv : ∀ (σ : P1P1Chart) (w : ℂ × ℂ × ℂ), f1SkyConeSlot σ (f1SkyConeChartInv σ w) = w.2.2 := by
    rintro ⟨a, b⟩ w; cases a <;> cases b <;> rfl
  have hSlot_coord : ∀ (σ : P1P1Chart) (x : F1QuadricPt), (f1SkyConeChartCoord σ x).2.2 = f1SkyConeSlot σ x := by
    rintro ⟨a, b⟩ x; cases a <;> cases b <;> rfl
  have hEq : f1SkyConeSlitDom I = f1SkyConeChartInv I.1 '' ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ) ×ˢ f1SlitPlane I.2) := by
    ext x; constructor
    · intro ⟨hxCone, hxSlit⟩
      have hxDom : x ∈ f1SkyConeChartDom I.1 := ⟨hxCone, hSlit_ne0 I.2 _ hxSlit⟩
      refine ⟨f1SkyConeChartCoord I.1 x, ⟨trivial, trivial, ?_⟩, (hF3.2.2.2.2.2.1.2.1 I.1 x hxDom).2⟩
      rwa [hSlot_coord]
    · rintro ⟨w, ⟨_, _, hwSlit⟩, rfl⟩
      have hw0 : w.2.2 ≠ 0 := hSlit_ne0 I.2 w.2.2 hwSlit
      refine ⟨(hF3.2.2.2.2.2.1.2.2.1 I.1 w hw0).1.1, ?_⟩
      rwa [hSlot_inv]
  rw [hEq]
  have hProd : IsPreconnected ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set ℂ) ×ˢ f1SlitPlane I.2) :=
    isPreconnected_univ.prod (isPreconnected_univ.prod (sg3SlitPlane_isPreconnected I.2))
  exact hProd.image (f1SkyConeChartInv I.1) hCont.continuousOn

theorem S_h_1_slit_reference_family_v1_v1 (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) :
    T_h_1_slit_reference_family_v1 := by
  intro B ι _ _ P O x flat hSys hIso I z hz
  let I₀ : F1ConeCoverIdx := ((false,false),false)
  have he (s : B) (hs : s ∈ P) :
      h1ProjectiveFlatReadV1 (flat s) I (z s) =
        (O s).coneLocSys (x s) I I₀ (g4ConeBridgePt I) := by
    have h := hIso s hs
    have hb := sg3ConeBridge_mem I
    have href : f1CalibratedConePt ∈ f1SkyConeSlitDom I₀ := by
      norm_num [I₀, f1SkyConeSlitDom, f1SkyConeSet, f1CalibratedConePt, f1SkyConeSlot, f1SlitPlane]
    have hl := sg3Const_of_locallyConst (sg3ConeSlitDom_isPreconnected hF3 I) (h.1 I) hb.2 (z s) (hz s hs)
    have hr := sg3Const_of_locallyConst (sg3ConeSlitDom_isPreconnected hF3 I₀) (h.1 I₀) href _ hb.1
    have hg := h.2.2 I I₀ (g4ConeBridgePt I) ⟨hb.2,hb.1⟩
    change flat s I (z s) / flat s I₀ f1CalibratedConePt = _
    apply (div_eq_iff (h.2.1 I₀ _ href)).mpr
    simpa only [f1TrivialConeLocalSystem, mul_one, hl, hr] using hg
  refine ⟨AnalyticOnNhd.congr hSys.1
    (hSys.2.2 I I₀ (g4ConeBridgePt I) ⟨(sg3ConeBridge_mem I).2,(sg3ConeBridge_mem I).1⟩) ?_, ?_⟩
  · intro s hs
    exact (he s hs).symm
  · intro s hs
    exact ⟨(he s hs).symm ▸ (hSys.2.1 s hs).2.1 I I₀ (g4ConeBridgePt I)
      ⟨(sg3ConeBridge_mem I).2,(sg3ConeBridge_mem I).1⟩, he s hs⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
