module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_holomorphic_image_angle_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_kodaira_inverse_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {k : ℕ}
private abbrev J := FixedTangent.Index
private abbrev Kod (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) (v : MPt) :=
  skyKod (r4Phi s) (r4Alpha s) (r4Q s) x v a b z i

private def K (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) : MPt →L[ℂ] ℂ :=
  (r4Alpha s i (r4Coord s x a b z i)).comp
    (fderiv ℂ (fun y : MPt => r4Coord s y a b z i) x)

private theorem linearSum (B : MPt →L[ℂ] ℂ) (v : MPt) :
    (∑ j, B (Pi.single j 1) * v j) = B v := by
  have e : ∑ j, v j • Pi.single j (1 : ℂ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = B (∑ j, v j • Pi.single j (1 : ℂ)) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg B e

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx


private def ratio (a : Bool) (u : SpinIndex → ℂ) := u (p1Other a) / u (p1Hat a)

private theorem ratio_congr (a b : Bool) (u : SpinIndex → ℂ) (w m : ℂ)
    (h : ∀ j, u j = m * p1Spinor b w j) (hn : u (p1Hat a) ≠ 0) :
    P1Same a (ratio a u) b w := by
  unfold ratio
  rw [h,h]
  rw [h] at hn
  by_cases e : a = b
  · subst b
    have ha : p1Spinor a w (p1Hat a) = 1 := by simp [p1Spinor]
    have hb : p1Spinor a w (p1Other a) = w := by cases a <;> simp [p1Spinor,p1Hat,p1Other]
    rw [ha,mul_one] at hn
    rw [ha,hb,mul_one,mul_div_cancel_left₀ _ hn]
    exact Or.inl ⟨rfl,rfl⟩
  · have ha : p1Spinor b w (p1Hat a) = w := by
      cases a <;> cases b <;> first | contradiction | rfl
    have hb : p1Spinor b w (p1Other a) = 1 := by
      cases a <;> cases b <;> first | contradiction | rfl
    rw [ha] at hn
    have hm := left_ne_zero_of_mul hn
    have hw := right_ne_zero_of_mul hn
    rw [ha,hb,mul_one,show m / (m * w) = w⁻¹ by field_simp]
    exact Or.inr ⟨e,by simp [hw],by simp⟩

private def rat (c d : Bool) (v : J → ℂ) : R4Z :=
  (ratio c (fun s => v (s,p1Hat d)),ratio d (fun s => v (p1Hat c,s)))

private theorem angle (c d c' d' : Bool) (w : R4Z) (v : J → ℂ)
    (hn : v (p1Hat c,p1Hat d) ≠ 0)
    (m : ℂ) (he : ∀ j, v j = m * nullDir (c',d') w j) :
    P1P1Same c d (rat c d v) c' d' w := by
  refine ⟨ratio_congr c c' (fun s => v (s,p1Hat d)) w.1 (m * p1Spinor d' w.2 (p1Hat d)) (fun j => ?_) hn,
    ratio_congr d d' (fun s => v (p1Hat c,s)) w.2 (m * p1Spinor c' w.1 (p1Hat c)) (fun j => ?_) hn⟩
  · rw [he]
    simp only [nullDir]
    ring
  · rw [he]
    simp only [nullDir]
    ring

private theorem pull {κ : Type} {s : RayTuple ι} {t : RayTuple κ} {x x' : MPt}
    {a b c d : Bool} {z w : R4Z} {i : ι} {j : κ}
    {A B : MPt →L[ℂ] MPt} {R : J → MPt} (h : ∀ v, A (B v) = v)
    (hs : ∃ l : ℂ, l ≠ 0 ∧ ∀ n, Kod t x' c d w j (R n) = l * nullDir (c,d) w n)
    (m : ℂ) (hm : m ≠ 0)
    (hk : ∀ u, Kod t x' c d w j (A u) = m * Kod s x a b z i u) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ n, K s x a b z i (B (R n)) = u * nullDir (c,d) w n := by
  obtain ⟨l,hl,he⟩ := hs
  refine ⟨m⁻¹ * l,mul_ne_zero (inv_ne_zero hm) hl,fun n => ?_⟩
  have e := hk (B (R n))
  rw [h,he] at e
  change Kod s x a b z i _ = _
  rw [mul_assoc,e,inv_mul_cancel_left₀ hm]

private abbrev EndPt := MPt →L[ℂ] MPt

private theorem linear (os : T_holo_osgood) (p : GenerationParam k)
    (f : R4Base k → MPt) (hf : AnalyticAt ℂ f (p,0))
    (hdf : HasFDerivAt (fun x => f (p,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (R : R4Base k → J → MPt) (hR : AnalyticAt ℂ R (p,0)) (hf0 : f (p,0) = 0) :
    ∃ B : R4Base k → EndPt,
      (∀ᶠ u : R4Base k in 𝓝 (p,0), ∀ v, fderiv ℂ (fun x => f (u.1,x)) u.2 (B u v) = v) ∧
      ∀ j, AnalyticAt ℂ (fun t : R4Base k => B t (R (t.1,f t) j)) (p,0) := by
  let o : R4Base k := (p,0)
  let A (t : R4Base k) : EndPt := (fderiv ℂ f t).comp (ContinuousLinearMap.inr ℂ _ _)
  have eq : ∀ᶠ t in 𝓝 o, fderiv ℂ (fun x => f (t.1,x)) t.2 = A t :=
    hf.eventually_analyticAt.mono fun t h =>
      (h.differentiableAt.hasFDerivAt.comp t.2 (hasFDerivAt_prodMk_right t.1 t.2)).fderiv
  have a0 : A o = 1 := eq.self_of_nhds.symm.trans hdf.fderiv
  have ha : ∀ᶠ t in 𝓝 o, DifferentiableAt ℂ A t :=
    hf.fderiv.eventually_analyticAt.mono fun t h => h.differentiableAt.clm_comp
      (differentiableAt_const _)
  have hu : ∀ᶠ t in 𝓝 o, IsUnit (A t) :=
    ha.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [a0]; exact isUnit_one))
  have hn : AnalyticAt ℂ (fun t : R4Base k => R (t.1,f t)) o := by
    have hh : AnalyticAt ℂ R (o.1,f o) := by change AnalyticAt ℂ R (p,f (p,0)); rw [hf0]; exact hR
    exact hh.comp (f := fun t : R4Base k => (t.1,f t)) (x := o) (analyticAt_fst.prod hf)
  refine ⟨fun t => Ring.inverse (A t),?_,?_⟩
  · filter_upwards [eq,hu] with t he hit
    intro v
    rw [he]
    exact congrArg (fun T : EndPt => T v) (Ring.mul_inverse_cancel (A t) hit)
  · intro j
    apply analyticAt_pi_iff.mpr
    intro i
    apply osa os
    filter_upwards [ha,hu,hn.eventually_analyticAt] with t ht hunit ht'
    have hi : AnalyticAt ℂ Ring.inverse (A t) := analyticAt_inverse hunit.unit
    exact differentiableAt_pi.mp
      ((hi.differentiableAt.comp t ht).clm_apply (differentiableAt_pi.mp ht'.differentiableAt j)) i

private theorem ana (os : T_holo_osgood) {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (p : P) (B : P → MPt →L[ℂ] ℂ) (u : P → MPt)
    (h : ∀ j, AnalyticAt ℂ (fun x => B x (Pi.single j 1)) p) (hu : AnalyticAt ℂ u p) :
    AnalyticAt ℂ (fun x => B x (u x)) p := by
  have e : (fun x => B x (u x)) = fun x => ∑ j, B x (Pi.single j 1) * u x j :=
    funext fun x => (linearSum _ _).symm
  rw [e]
  apply osa os
  filter_upwards [eventually_all.mpr fun j => (h j).eventually_analyticAt,
    hu.eventually_analyticAt] with x hx hv
  exact DifferentiableAt.fun_sum fun j _ =>
    (hx j).differentiableAt.mul (differentiableAt_pi.mp hv.differentiableAt j)

theorem S_8_1_holomorphic_image_angle_v4_v1
    (ki : T_8_1_joint_kodaira_inverse_v4) (os : T_holo_osgood) :
    T_8_1_holomorphic_image_angle_v4 := by
  intro ι κ k Ω L S T hS hT p hp ha hb f hf hj a b z i hi c d w j hj' hm
  obtain ⟨m,hm,hk⟩ := hm
  obtain ⟨hr,_⟩ := ki S hS p hp ha
  obtain ⟨_,R,hR,hE⟩ := ki T hT p hp hb
  let o : R4Base k := (p,0)
  have hf0 := hj.self_of_nhds.1
  obtain ⟨B,hB,hB'⟩ := linear os p f hf hj.self_of_nhds.2 R hR hf0
  let v (y : R4Base k × R4Z) (n : J) :=
    K (S y.1.1) y.1.2 a b y.2 i (B y.1 (R (y.1.1,f y.1) n))
  have hana (n : J) : AnalyticAt ℂ (fun y => v y n) (o,z) :=
    ana os (o,z) (fun y : R4Base k × R4Z => K (S y.1.1) y.1.2 a b y.2 i)
      (fun y : R4Base k × R4Z => B y.1 (R (y.1.1,f y.1) n)) (hr _ _ _ _ hi)
      ((hB' n).comp (f := fun y : R4Base k × R4Z => y.1) (x := (o,z)) analyticAt_fst)
  have e : ∃ l : ℂ, l ≠ 0 ∧ ∀ n, v (o,z) n = l * nullDir (c,d) w n := by
    simp only [v,o,hf0]
    exact pull (s := S p) (t := T p) (R := R (p,0)) (a := a) (b := b)
      (i := i) (z := z) (x := 0) (x' := 0) (j := j)
      hB.self_of_nhds (hE.self_of_nhds.self_of_nhds c d w j hj') m hm
        (by intro u; rw [hj.self_of_nhds.2.fderiv]; exact hk u)
  obtain ⟨l,hl,he⟩ := e
  have hn : v (o,z) (p1Hat c,p1Hat d) ≠ 0 := by simp [he,nullDir,p1Spinor,hl]
  let F (y : R4Base k × R4Z) := rat c d (v y)
  have F0 : F (o,z) = w := by
    have e₁ := angle c d c d w _ hn l he
    apply Prod.ext
    · exact e₁.1.elim And.right (fun h => (h.1 rfl).elim)
    · exact e₁.2.elim And.right (fun h => (h.1 rfl).elim)
  have hF : AnalyticAt ℂ F (o,z) :=
    ((hana (p1Other c,p1Hat d)).div (hana _) hn).prod
      ((hana (p1Hat c,p1Other d)).div (hana _) hn)
  let g (y : R4Base k × R4Z) := ((y.1.1,f y.1),F y)
  have hg : AnalyticAt ℂ g (o,z) :=
    (analyticAt_fst.prod hf |>.comp (f := fun y : R4Base k × R4Z => y.1)
      (x := (o,z)) analyticAt_fst).prod hF
  have e0 : g (o,z) = (o,w) := by simp only [g,F0,o,hf0]
  have gg := (hT.2.2.2 p hp).2 _ _ _ _ hj'
  have hc : AnalyticAt ℂ (r4Chart T c d j) (g (o,z)) := by rw [e0]; exact gg.2.1
  refine ⟨F,hF,F0,hc.comp hg,?_⟩
  have hlm : ∀ᶠ y : R4Base k × R4Z in 𝓝 (o,z),
      r4Sees (T y.1.1) (f y.1) c d (F y) j ∧ v y (p1Hat c,p1Hat d) ≠ 0 ∧
      ∀ u, fderiv ℂ (fun x => f (y.1.1,x)) y.1.2 (B y.1 u) = u := by
    have ht : Tendsto g (𝓝 (o,z)) (𝓝 (o,w)) := by rw [← e0]; exact hg.continuousAt
    have ht' : Tendsto Prod.fst (𝓝 (o,z)) (𝓝 o) := continuousAt_fst
    exact (ht.eventually gg.1).and
      (((hana _).continuousAt.eventually_ne hn).and (ht'.eventually hB))
  have tie : Tendsto (fun y : GenerationParam k × (MPt × R4Z) =>
      ((y.1,y.2.1),y.2.2)) (𝓝 (p,(0,z))) (𝓝 (o,z)) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp (tie.eventually hlm)
  have hcq : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ f (q,0) :=
    (show Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) from
        continuousAt_id.prodMk continuousAt_const).eventually hf.eventually_analyticAt
  filter_upwards [hu,hE,hj,hcq] with q hq hq' h0 hfa
  have cs : ContinuousAt (fun x : MPt => f (q,x)) 0 :=
    hfa.continuousAt.comp (x := 0) (continuousAt_const.prodMk continuousAt_id)
  have ht : Tendsto (fun y : MPt × R4Z => f (q,y.1)) (𝓝 (0,z)) (𝓝 0) := by
    conv_rhs => rw [← h0.1]
    exact cs.tendsto.comp (show Tendsto Prod.fst (𝓝 ((0 : MPt),z)) (𝓝 0) from continuousAt_fst)
  filter_upwards [hv,ht.eventually hq'] with y hy he'
  obtain ⟨sees,hn',inv⟩ := sub (show (q,y) ∈ U ×ˢ V from ⟨hq,hy⟩)
  refine ⟨sees,?_⟩
  intro c' d' w' j' hj'' μ hμ hμ'
  obtain ⟨u,_,eq⟩ := pull (s := S q) (t := T q) (A := fderiv ℂ (fun x => f (q,x)) y.1)
    (R := R (q,f (q,y.1))) (a := a) (b := b) (z := y.2) (x := y.1)
    (x' := f (q,y.1)) (j := j') (i := i) (B := B (q,y.1)) inv
    (he' _ _ _ _ hj'') μ hμ hμ'
  exact angle c d c' d' w' (v ((q,y.1),y.2)) hn' u eq

end ProjectiveTwistorEinsteinGerms.Cards
