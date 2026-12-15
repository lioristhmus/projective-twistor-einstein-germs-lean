module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_bridge_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

private lemma slit_isPreconnected (s : Bool) : IsPreconnected (f1SlitPlane s) := by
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

private lemma const_on_slit {X Y : Type} [PseudoMetricSpace X]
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

private lemma coneSlit_isPreconnected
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
    isPreconnected_univ.prod (isPreconnected_univ.prod (slit_isPreconnected I.2))
  exact hProd.image (f1SkyConeChartInv I.1) hCont.continuousOn

theorem S_h_4c2b_hom_bridge_family_v1_v1
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) : T_h_4c2b_hom_bridge_family_v1 := by
  intro E _ _ S c markIndex imageAtMark targetMark I₀ xStar hLS hCAn hImageAn hMarkAn hImageNe hMarkNe b a scale
  have hxCone : xStar ∈ f1SkyConeSet :=
    ⟨fun h => Complex.I_ne_zero (congrArg Prod.fst h), rfl⟩
  have hStar : ∀ I : F1ConeCoverIdx, xStar ∈ f1SkyConeSlitDom I := by
    rintro ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;>
      simp [xStar, f1SkyConeSlitDom, hxCone, f1SkyConeSlot, f1SlitPlane]
  have hCNe (s : E) (hs : s ∈ S) (I : F1ConeCoverIdx) : c s I I₀ xStar ≠ 0 :=
    (hLS s hs).2.1 I I₀ xStar ⟨hStar I, hStar I₀⟩
  have hBAn (I : F1ConeCoverIdx) : AnalyticOnNhd ℂ (b I) S :=
    fun s hs => (hCAn I s hs).inv (hCNe s hs I)
  have hBNe (s : E) (hs : s ∈ S) (I : F1ConeCoverIdx) : b I s ≠ 0 :=
    inv_ne_zero (hCNe s hs I)
  have hAAn : AnalyticOnNhd ℂ a S :=
    fun s hs => (hMarkAn s hs).div ((hBAn markIndex s hs).mul (hImageAn s hs))
      (mul_ne_zero (hBNe s hs markIndex) (hImageNe s hs))
  have hANe (s : E) (hs : s ∈ S) : a s ≠ 0 :=
    div_ne_zero (hMarkNe s hs) (mul_ne_zero (hBNe s hs markIndex) (hImageNe s hs))
  have hBRel (s : E) (hs : s ∈ S) (I J : F1ConeCoverIdx) (z : F1QuadricPt)
      (hz : z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J) :
      b I s * c s I J z = b J s := by
    let hF3_6 := hF3.2.2.2.2.2.2.2.1
    obtain ⟨f, hf⟩ := hF3_6.2.2.2.1 (c s) (hLS s hs)
    have he (L : F1ConeCoverIdx) (w : F1QuadricPt) (hw : w ∈ f1SkyConeSlitDom L) :
        f L w = f L xStar :=
      const_on_slit (coneSlit_isPreconnected hF3 L) (hf.1 L) (hStar L) w hw
    have hzEq : f I z = c s I J z * f J z := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using hf.2.2 I J z hz
    have hStarEq : f I xStar = c s I J xStar * f J xStar := by
      simpa only [f1TrivialConeLocalSystem, mul_one] using hf.2.2 I J xStar ⟨hStar I, hStar J⟩
    rw [he I z hz.1, he J z hz.2] at hzEq
    have hc := mul_right_cancel₀ (hf.2.1 J xStar (hStar J)) (hzEq.symm.trans hStarEq)
    have hcomp := (hLS s hs).2.2.2 I J I₀ xStar ⟨⟨hStar I, hStar J⟩, hStar I₀⟩
    apply mul_right_cancel₀ (hCNe s hs J)
    change (c s I I₀ xStar)⁻¹ * c s I J z * c s J I₀ xStar = (c s J I₀ xStar)⁻¹ * c s J I₀ xStar
    rw [hc, mul_assoc, hcomp, inv_mul_cancel₀ (hCNe s hs I), inv_mul_cancel₀ (hCNe s hs J)]
  refine ⟨hBAn, hAAn, fun I s hs => (hAAn s hs).mul (hBAn I s hs), fun s hs I => ⟨hBNe s hs I, mul_ne_zero (hANe s hs) (hBNe s hs I)⟩, ?_, ?_⟩
  · intro s hs I J z hz
    refine ⟨hBRel s hs I J z hz, ?_⟩
    change (a s * b I s) * c s I J z = a s * b J s
    rw [mul_assoc, hBRel s hs I J z hz]
  · intro s hs
    change a s * b markIndex s * imageAtMark s = targetMark s
    rw [mul_assoc]
    exact div_mul_cancel₀ (targetMark s) (mul_ne_zero (hBNe s hs markIndex) (hImageNe s hs))

end ProjectiveTwistorEinsteinGerms.Cards

end
