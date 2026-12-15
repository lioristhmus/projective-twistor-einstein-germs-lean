module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_angular_remarking_v4
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology Set Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev P := Fin 3 → ℂ
private abbrev G := P × P
private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ

/-- Entries of the matrix in the affine coordinate of the selected chart. -/
private def aa (p : P) (a : Bool) : ℂ := if a then 1 else 1 + p 1
private def bb (p : P) (a : Bool) : ℂ := if a then p 2 else p 0
private def cc (p : P) (a : Bool) : ℂ := bb p (!a)
private def dd (p : P) (a : Bool) : ℂ := aa p (!a)

private def act (p : P) (a : Bool) (z : ℂ) : ℂ :=
  (aa p a * z + bb p a) / (cc p a * z + dd p a)
private def revAct (p : P) (a : Bool) (z : ℂ) : ℂ :=
  (dd p a * z - bb p a) / (aa p a - cc p a * z)

private theorem actZero (a : Bool) (z : ℂ) : act 0 a z = z := by
  cases a <;> simp [act,aa,bb,cc,dd]
private theorem revZero (a : Bool) (z : ℂ) : revAct 0 a z = z := by
  cases a <;> simp [revAct,aa,bb,cc,dd]

private theorem actHol (a : Bool) (z : ℂ) :
    AnalyticAt ℂ (fun p : P × ℂ => act p.1 a p.2) (0,z) ∧
    AnalyticAt ℂ (fun p : P × ℂ => revAct p.1 a p.2) (0,z) := by
  have proj (k : Fin 3) : AnalyticAt ℂ (fun p : P × ℂ => p.1 k) (0,z) :=
    ((ContinuousLinearMap.proj k : P →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
  have plus : AnalyticAt ℂ (fun p : P × ℂ => 1 + p.1 1) (0,z) :=
    analyticAt_const.add (proj 1)
  have ha : AnalyticAt ℂ (fun p : P × ℂ => aa p.1 a) (0,z) := by
    cases a
    · exact plus
    · exact analyticAt_const
  have hb : AnalyticAt ℂ (fun p : P × ℂ => bb p.1 a) (0,z) := by
    cases a
    · exact proj 0
    · exact proj 2
  have hc : AnalyticAt ℂ (fun p : P × ℂ => cc p.1 a) (0,z) := by
    cases a
    · exact proj 2
    · exact proj 0
  have hd : AnalyticAt ℂ (fun p : P × ℂ => dd p.1 a) (0,z) := by
    cases a
    · exact analyticAt_const
    · exact plus
  constructor
  · exact ((ha.mul analyticAt_snd).add hb).div ((hc.mul analyticAt_snd).add hd)
      (by cases a <;> simp [cc,dd,aa,bb])
  · exact ((hd.mul analyticAt_snd).sub hb).div (ha.sub (hc.mul analyticAt_snd))
      (by cases a <;> simp [aa,cc,bb])

private theorem actSwap (a : Bool) (z : ℂ) (nz : z ≠ 0) :
    ∀ᶠ p in 𝓝 (0 : P), P1Same a (act p a z) (!a) (act p (!a) z⁻¹) := by
  have hn : ∀ᶠ p in 𝓝 (0 : P), aa p a * z + bb p a ≠ 0 := by
    have h : Continuous (fun p : P => aa p a * z + bb p a) := by
      cases a <;> simp [aa,bb] <;> fun_prop
    exact h.continuousAt.eventually (eventually_ne_nhds (by cases a <;> simp [aa,bb,nz]))
  have hd : ∀ᶠ p in 𝓝 (0 : P), cc p a * z + dd p a ≠ 0 := by
    have h : Continuous (fun p : P => cc p a * z + dd p a) := by
      cases a <;> simp [aa,bb,cc,dd] <;> fun_prop
    exact h.continuousAt.eventually (eventually_ne_nhds (by cases a <;> simp [aa,bb,cc,dd]))
  filter_upwards [hn,hd] with p hp hq
  refine Or.inr ⟨by cases a <;> decide,div_ne_zero hp hq,?_⟩
  have u : aa p (!a) * z⁻¹ + bb p (!a) = (cc p a * z + dd p a) / z := by
    unfold cc dd
    field_simp
    ring
  have v : cc p (!a) * z⁻¹ + dd p (!a) = (aa p a * z + bb p a) / z := by
    simp only [cc,dd,Bool.not_not]
    field_simp
    ring
  rw [act,u,v,act,inv_div,div_div_div_cancel_right₀ nz]

private theorem actCompat {a b : Bool} {z w : ℂ} (he : P1Same a z b w) :
    ∀ᶠ p in 𝓝 (0 : P), P1Same a (act p a z) b (act p b w) := by
  rcases he with ⟨rfl,rfl⟩ | ⟨h,hn,rfl⟩
  · exact Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩
  have e : b = !a := by cases a <;> cases b <;> simp_all
  subst b
  exact actSwap a z hn

private theorem reverseGerm (a : Bool) (z : ℂ) :
    ∀ᶠ p in 𝓝 ((0 : P),z), act p.1 a (revAct p.1 a p.2) = p.2 := by
  have hn : ∀ᶠ p in 𝓝 ((0 : P),z), aa p.1 a - cc p.1 a * p.2 ≠ 0 := by
    have h : Continuous (fun p : P × ℂ => aa p.1 a - cc p.1 a * p.2) := by
      cases a <;> simp [aa,cc,bb] <;> fun_prop
    exact h.continuousAt.eventually (eventually_ne_nhds (by cases a <;> simp [aa,cc,bb]))
  have hd : ∀ᶠ p in 𝓝 ((0 : P),z),
      cc p.1 a * revAct p.1 a p.2 + dd p.1 a ≠ 0 := by
    have c : Continuous (fun p : P × ℂ => cc p.1 a) := by
      cases a <;> simp [cc,bb] <;> fun_prop
    have d : Continuous (fun p : P × ℂ => dd p.1 a) := by
      cases a <;> simp [dd,aa] <;> fun_prop
    exact ((c.continuousAt.mul (actHol a z).2.continuousAt).add d.continuousAt).eventually
      (eventually_ne_nhds (by cases a <;> simp [cc,dd,aa,bb]))
  filter_upwards [hn,hd] with p hp hq
  rw [act,div_eq_iff hq]
  have hh : revAct p.1 a p.2 * (aa p.1 a - cc p.1 a * p.2) =
      dd p.1 a * p.2 - bb p.1 a := div_mul_cancel₀ _ hp
  linear_combination hh

private def move (g : G) (a b : Bool) (z : Z) := (act g.1 a z.1,act g.2 b z.2)
private def back (g : G) (a b : Bool) (z : Z) := (revAct g.1 a z.1,revAct g.2 b z.2)

private theorem moveZero (a b : Bool) (z : Z) : move 0 a b z = z :=
  Prod.ext (actZero _ _) (actZero _ _)

private theorem moveHol (a b : Bool) (z : Z) :
    AnalyticAt ℂ (fun p : G × Z => move p.1 a b p.2) (0,z) ∧
    AnalyticAt ℂ (fun p : G × Z => back p.1 a b p.2) (0,z) := by
  have hl : AnalyticAt ℂ (fun p : G × Z => (p.1.1,p.2.1)) (0,z) :=
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
  have hr : AnalyticAt ℂ (fun p : G × Z => (p.1.2,p.2.2)) (0,z) :=
    (analyticAt_snd.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
  exact ⟨((actHol a z.1).1.comp (f := fun p : G × Z => (p.1.1,p.2.1)) hl).prod ((actHol b z.2).1.comp (f := fun p : G × Z => (p.1.2,p.2.2)) hr),
    ((actHol a z.1).2.comp (f := fun p : G × Z => (p.1.1,p.2.1)) hl).prod ((actHol b z.2).2.comp (f := fun p : G × Z => (p.1.2,p.2.2)) hr)⟩

private theorem moveCompat (a b : Bool) (z : Z) (c d : Bool) (w : Z)
    (he : P1P1Same a b z c d w) :
    ∀ᶠ g in 𝓝 (0 : G), P1P1Same a b (move g a b z) c d (move g c d w) :=
  ((continuous_fst.tendsto (0 : G)).eventually (actCompat he.1)).and
    ((continuous_snd.tendsto (0 : G)).eventually (actCompat he.2))

private theorem moveBack (a b : Bool) (z : Z) :
    ∀ᶠ p in 𝓝 ((0 : G),z), move p.1 a b (back p.1 a b p.2) = p.2 := by
  have hl : ContinuousAt (fun p : G × Z => (p.1.1,p.2.1)) (0,z) :=
    continuousAt_fst.fst.prodMk continuousAt_snd.fst
  have hr : ContinuousAt (fun p : G × Z => (p.1.2,p.2.2)) (0,z) :=
    continuousAt_fst.snd.prodMk continuousAt_snd.snd
  filter_upwards [hl.tendsto.eventually (reverseGerm a z.1),
    hr.tendsto.eventually (reverseGerm b z.2)] with p h k
  exact Prod.ext h k

/-- A first variation on one affine factor is a quadratic vector field. -/
private def quad (p : P) (z : ℂ) := p 1 * z + p 0 - z * (p 2 * z)

private theorem quadDiff (p : P) (z : ℂ) :
    HasDerivAt (fun t : ℂ => act (t • p) false z) (quad p z) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun t : ℂ => t * p i) (p i) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (p i)
  have n := (((h 1).const_add 1).mul_const z).fun_add (h 0)
  have d := ((h 2).mul_const z).add_const 1
  simpa [act,aa,bb,cc,dd,quad] using n.fun_div d (by simp)

private theorem moveDiff (v : G) (z : Z) :
    fderiv ℂ (fun g => move g false false z) 0 v = (quad v.1 z.1,quad v.2 z.2) := by
  let f := fun g => move g false false z
  have hf : AnalyticAt ℂ f 0 := (moveHol false false z).1.comp (f := fun g : G => (g,z)) (analyticAt_id.prod analyticAt_const)
  have h : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have c := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h (zero_smul ℂ v).symm
  have d := ((quadDiff v.1 z.1).hasFDerivAt.prodMk (quadDiff v.2 z.2).hasFDerivAt).hasDerivAt
  have e := c.unique d
  simpa [ContinuousLinearMap.prod_apply] using e

private theorem quadInj (p : P) (h : ∀ z, quad p z = 0) : p = 0 := by
  have u : p 0 = 0 := by simpa [quad] using h 0
  have v : p 1 - p 2 = 0 := by simpa [quad,u] using h 1
  have w : -(p 1) - p 2 = 0 := by simpa [quad,u] using h (-1)
  funext i
  change p i = 0
  fin_cases i
  · exact u
  · change p 1 = 0
    linear_combination (1 / 2 : ℂ) * v - (1 / 2 : ℂ) * w
  · change p 2 = 0
    linear_combination -(1 / 2 : ℂ) * v - (1 / 2 : ℂ) * w

private theorem moveInj (v : G)
    (h : ∀ z, fderiv ℂ (fun g => move g false false z) 0 v = 0) : v = 0 := by
  have k (z : ℂ) := (moveDiff v (z,z)).symm.trans (h (z,z))
  exact Prod.ext (quadInj v.1 fun z => congrArg Prod.fst (k z))
    (quadInj v.2 fun z => congrArg Prod.snd (k z))

variable {R ι : Type} [TopologicalSpace R] [Zero R]

private def K : Set Z := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1

private theorem bounded (a b : Bool) (z : Z) :
    ∃ c d w, w ∈ K ∧ P1P1Same a b z c d w := by
  have one (i : Bool) (u : ℂ) : ∃ j v, P1Same i u j v ∧ ‖v‖ ≤ 1 := by
    by_cases h : ‖u‖ ≤ 1
    · exact ⟨i,u,Or.inl ⟨rfl,rfl⟩,h⟩
    · refine ⟨!i,u⁻¹,Or.inr ⟨by cases i <;> decide,fun hz => h (by simp [hz]),rfl⟩,?_⟩
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
  obtain ⟨c,v,hv,mv⟩ := one a z.1
  obtain ⟨d,w,hw,mw⟩ := one b z.2
  refine ⟨c,d,(v,w),⟨?_,?_⟩,hv,hw⟩
  · simpa only [mem_closedBall,dist_zero_right] using mv
  · simpa only [mem_closedBall,dist_zero_right] using mw

private theorem tube {C : R → Z → Prop} (near : ∀ z, ∀ᶠ u in 𝓝 ((0 : R),z), C u.1 u.2) :
    ∀ᶠ t in 𝓝 (0 : R), ∀ z ∈ K, C t z := by
  have c : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let A := {p : R × Z | C p.1 p.2}
  have hyp : ({0} : Set R) ×ˢ K ⊆ interior A := by
    rintro ⟨p,z⟩ ⟨hp,_⟩
    obtain rfl : p = 0 := mem_singleton_iff.mp hp
    exact mem_interior_iff_mem_nhds.mpr (near z)
  obtain ⟨V,D,op,_,cover,covered,inside⟩ :=
    generalized_tube_lemma isCompact_singleton c isOpen_interior hyp
  filter_upwards [op.mem_nhds (cover (Set.mem_singleton 0))] with p hp
  intro z hz
  exact interior_subset (s := A) (inside (show (p,z) ∈ V ×ˢ D from ⟨hp,covered hz⟩))

private theorem reverseNear (k : R → G) (hk : Tendsto k (𝓝 0) (𝓝 0))
    (a b : Bool) (z : Z) (D : R → Z → Z → Prop)
    (h : ∀ᶠ p in 𝓝 ((0 : R),z), D p.1 p.2 (move (k p.1) a b p.2)) :
    ∀ᶠ p in 𝓝 ((0 : R),z), D p.1 (back (k p.1) a b p.2) p.2 := by
  have h₁ : Tendsto (@Prod.fst R Z) (𝓝 (0,z)) (𝓝 0) := continuousAt_fst.tendsto
  have h₂ : Tendsto (@Prod.snd R Z) (𝓝 (0,z)) (𝓝 z) := continuousAt_snd.tendsto
  have t := (hk.comp h₁).prodMk_nhds h₂
  have ht : Tendsto (fun p : R × Z => back (k p.1) a b p.2) (𝓝 (0,z)) (𝓝 z) := by
    have e : back 0 a b z = z := Prod.ext (revZero _ _) (revZero _ _)
    have q := (moveHol a b z).2.continuousAt.tendsto.comp t
    change Tendsto _ _ (𝓝 (back 0 a b z)) at q
    rw [e] at q
    exact q
  filter_upwards [(h₁.prodMk_nhds ht).eventually h,t.eventually (moveBack a b z)] with p u v
  change D p.1 (back (k p.1) a b p.2) (move (k p.1) a b (back (k p.1) a b p.2)) at u
  change move (k p.1) a b (back (k p.1) a b p.2) = p.2 at v
  rwa [v] at u

private theorem trans {U : ι → Set Y} {O : ι → ι → Set Y} {φ : ι → ι → Y → Y}
    (s : IsHoloAtlas 5 U O φ) {p q r : ι × Y}
    (h : AtlasSame O φ p q) (j : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have n : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h.2]; exact j.1
  obtain ⟨m,e⟩ := s.2.2.2.2.2.2.1 _ _ _ _ h.1 n
  rw [h.2,j.2] at e
  exact ⟨m,e.symm⟩

private theorem symm {U : ι → Set Y} {O : ι → ι → Set Y} {φ : ι → ι → Y → Y}
    (s : IsHoloAtlas 5 U O φ) {p q : ι × Y}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  have n := s.2.2.2.2.1 _ _ h.1
  have e := s.2.2.2.2.2.1 _ _ _ h.1
  rw [h.2] at n e
  exact ⟨n,e⟩

/-- Both inclusions of images use the same germ. In particular no choice
of a parameter-dependent uniform set of affine representatives is needed. -/
theorem S_h_3_angular_remarking_v4_v1 : T_h_3_angular_remarking_v4 := by
  unfold T_h_3_angular_remarking_v4
  refine ⟨move,moveZero,fun a b z => (moveHol a b z).1,moveCompat,moveInj,?_⟩
  intro R ι _ _ k U O φ F Q hk good eq
  have forw : ∀ᶠ r in 𝓝 0, ∀ a b, ∀ z ∈ K,
      AtlasSame (O r) (φ r) (F r a b z) (Q r a b (move (k r) a b z)) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      tube (C := fun r z => AtlasSame (O r) (φ r) (F r a b z)
        (Q r a b (move (k r) a b z))) (eq a b)
  have rev : ∀ᶠ r in 𝓝 0, ∀ a b, ∀ z ∈ K,
      AtlasSame (O r) (φ r) (F r a b (back (k r) a b z)) (Q r a b z) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      tube (C := fun r z => AtlasSame (O r) (φ r) (F r a b (back (k r) a b z))
        (Q r a b z)) (fun z => reverseNear k hk a b z
          (fun r u w => AtlasSame (O r) (φ r) (F r a b u) (Q r a b w)) (eq a b z))
  filter_upwards [good,forw,rev] with r hg h j
  constructor
  · intro a b z
    obtain ⟨c,d,w,hw,e⟩ := bounded a b z
    exact ⟨c,d,_,trans hg.1 (hg.2.1 _ _ _ _ _ _ e) (h c d w hw)⟩
  · intro a b z
    obtain ⟨c,d,w,hw,e⟩ := bounded a b z
    exact ⟨c,d,_,trans hg.1 (hg.2.2 _ _ _ _ _ _ e) (symm hg.1 (j c d w hw))⟩

end ProjectiveTwistorEinsteinGerms.Cards
