module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_angle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_segre_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

variable {ι E : Type}
private abbrev H4RelZ := ℂ × ℂ
private abbrev h4relPhi (s : CalibratedAffineTuple ι) := s.phi
private abbrev h4relO (s : CalibratedAffineTuple ι) := s.O
private abbrev h4relQ (s : CalibratedAffineTuple ι) := s.Q
private abbrev h4relAlpha (s : CalibratedAffineTuple ι) := s.alpha
private abbrev h4relC (s : CalibratedAffineTuple ι) := s.c
private abbrev h4relCoord (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) :=
  atlasCoord s.phi (s.Q x a b z) i
private abbrev h4relSees (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) :=
  AtlasInChart s.O (s.Q x a b z) i


private abbrev h4relChart (S : E → CalibratedAffineTuple ι) (a b : Bool) (i : ι)
    (t : (E × MPt) × H4RelZ) := h4relCoord (S t.1.1) t.1.2 a b t.2 i

private abbrev J := FixedTangent.Index
private abbrev Kod (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) (v : MPt) :=
  skyKod (h4relPhi s) (h4relAlpha s) (h4relQ s) x v a b z i

private def K (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) : MPt →L[ℂ] ℂ :=
  (h4relAlpha s i (h4relCoord s x a b z i)).comp
    (fderiv ℂ (fun y : MPt => h4relCoord s y a b z i) x)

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

private def rat (c d : Bool) (v : J → ℂ) : H4RelZ :=
  (ratio c (fun s => v (s,p1Hat d)),ratio d (fun s => v (p1Hat c,s)))

private theorem angle (c d c' d' : Bool) (w : H4RelZ) (v : J → ℂ)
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

private theorem pull {κ : Type} {s : CalibratedAffineTuple ι} {t : CalibratedAffineTuple κ} {x x' : MPt}
    {a b c d : Bool} {z w : H4RelZ} {i : ι} {j : κ}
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

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
private theorem linear (os : T_holo_osgood) (p : E)
    (f : (E × MPt) → MPt) (hf : AnalyticAt ℂ f (p,0))
    (hdf : HasFDerivAt (fun x => f (p,x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (R : (E × MPt) → J → MPt) (hR : AnalyticAt ℂ R (p,0)) (hf0 : f (p,0) = 0) :
    ∃ B : (E × MPt) → EndPt,
      (∀ᶠ u : (E × MPt) in 𝓝 (p,0), ∀ v, fderiv ℂ (fun x => f (u.1,x)) u.2 (B u v) = v) ∧
      ∀ j, AnalyticAt ℂ (fun t : (E × MPt) => B t (R (t.1,f t) j)) (p,0) := by
  let o : (E × MPt) := (p,0)
  let A (t : (E × MPt)) : EndPt := (fderiv ℂ f t).comp (ContinuousLinearMap.inr ℂ _ _)
  have eq : ∀ᶠ t in 𝓝 o, fderiv ℂ (fun x => f (t.1,x)) t.2 = A t :=
    hf.eventually_analyticAt.mono fun t h =>
      (h.differentiableAt.hasFDerivAt.comp t.2 (hasFDerivAt_prodMk_right t.1 t.2)).fderiv
  have a0 : A o = 1 := eq.self_of_nhds.symm.trans hdf.fderiv
  have ha : ∀ᶠ t in 𝓝 o, DifferentiableAt ℂ A t :=
    hf.fderiv.eventually_analyticAt.mono fun t h => h.differentiableAt.clm_comp
      (differentiableAt_const _)
  have hu : ∀ᶠ t in 𝓝 o, IsUnit (A t) :=
    ha.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [a0]; exact isUnit_one))
  have hn : AnalyticAt ℂ (fun t : (E × MPt) => R (t.1,f t)) o := by
    have hh : AnalyticAt ℂ R (o.1,f o) := by change AnalyticAt ℂ R (p,f (p,0)); rw [hf0]; exact hR
    exact hh.comp (f := fun t : (E × MPt) => (t.1,f t)) (x := o) (analyticAt_fst.prod hf)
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

theorem S_h_4_relative_angle_v6_v1
    (ki : T_h_4_relative_segre_v6) (os : T_holo_osgood) :
    T_h_4_relative_angle_v6 := by
  intro E ι κ _ _ _ U V P Q S T X Y hS hT p hp hq f hf hf0 hj a b z i hi c d w j hj' hm
  obtain ⟨m,hm,hk⟩ := hm
  obtain ⟨hr,_⟩ := ki _ _ _ _ hS (p,0) hp
  obtain ⟨gg',R,hR,hE⟩ := ki _ _ _ _ hT (p,0) hq
  let o : E × MPt := (p,0)
  obtain ⟨B,hB,hB'⟩ := linear os p f hf hj R hR hf0
  let v (y : (E × MPt) × H4RelZ) (n : J) :=
    K (S y.1.1) y.1.2 a b y.2 i (B y.1 (R (y.1.1,f y.1) n))
  have hana (n : J) : AnalyticAt ℂ (fun y => v y n) (o,z) :=
    ana os (o,z) (fun y : (E × MPt) × H4RelZ => K (S y.1.1) y.1.2 a b y.2 i)
      (fun y : (E × MPt) × H4RelZ => B y.1 (R (y.1.1,f y.1) n)) (fun n => (hr _ _ _ _ ⟨hp,hi⟩).2.2 (Pi.single n 1))
      ((hB' n).comp (f := fun y : (E × MPt) × H4RelZ => y.1) (x := (o,z)) analyticAt_fst)
  have e : ∃ l : ℂ, l ≠ 0 ∧ ∀ n, v (o,z) n = l * nullDir (c,d) w n := by
    simp only [v,o,hf0]
    exact pull (s := S p) (t := T p) (R := R (p,0)) (a := a) (b := b)
      (i := i) (z := z) (x := 0) (x' := 0) (j := j)
      hB.self_of_nhds (hE.self_of_nhds c d w j hj') m hm
        (by intro u; rw [hj.fderiv]; exact hk u)
  obtain ⟨l,hl,he⟩ := e
  have hn : v (o,z) (p1Hat c,p1Hat d) ≠ 0 := by simp [he,nullDir,p1Spinor,hl]
  let F (y : (E × MPt) × H4RelZ) := rat c d (v y)
  have F0 : F (o,z) = w := by
    have e₁ := angle c d c d w _ hn l he
    apply Prod.ext
    · exact e₁.1.elim And.right (fun h => (h.1 rfl).elim)
    · exact e₁.2.elim And.right (fun h => (h.1 rfl).elim)
  have hF : AnalyticAt ℂ F (o,z) :=
    ((hana (p1Other c,p1Hat d)).div (hana _) hn).prod
      ((hana (p1Hat c,p1Other d)).div (hana _) hn)
  let g (y : (E × MPt) × H4RelZ) := ((y.1.1,f y.1),F y)
  have hg : AnalyticAt ℂ g (o,z) :=
    (analyticAt_fst.prod hf |>.comp (f := fun y : (E × MPt) × H4RelZ => y.1)
      (x := (o,z)) analyticAt_fst).prod hF
  have e0 : g (o,z) = (o,w) := by simp only [g,F0,o,hf0]
  have gg := gg' c d w j ⟨hq,hj'⟩
  have hc : AnalyticAt ℂ (h4relChart T c d j) (g (o,z)) := by rw [e0]; exact gg.2.1
  refine ⟨F,hF,F0,hc.comp hg,?_⟩
  have hlm : ∀ᶠ y : (E × MPt) × H4RelZ in 𝓝 (o,z),
      h4relSees (T y.1.1) (f y.1) c d (F y) j ∧ v y (p1Hat c,p1Hat d) ≠ 0 ∧
      ∀ u, fderiv ℂ (fun x => f (y.1.1,x)) y.1.2 (B y.1 u) = u := by
    have ht : Tendsto g (𝓝 (o,z)) (𝓝 (o,w)) := by rw [← e0]; exact hg.continuousAt
    have ht' : Tendsto Prod.fst (𝓝 (o,z)) (𝓝 o) := continuousAt_fst
    exact ((ht.eventually gg.1).mono fun _ h => h.2).and
      (((hana _).continuousAt.eventually_ne hn).and (ht'.eventually hB))
  have tg : Tendsto g (𝓝 (o,z)) (𝓝 (o,w)) := by rw [← e0]; exact hg.continuousAt
  filter_upwards [hlm,tg.fst_nhds.eventually hE] with y hy he'
  obtain ⟨sees,hn',inv⟩ := hy
  refine ⟨sees,?_⟩
  intro c' d' w' j' hj'' μ hμ hμ'
  obtain ⟨u,_,eq⟩ := pull (s := S y.1.1) (t := T y.1.1)
    (A := fderiv ℂ (fun x => f (y.1.1,x)) y.1.2)
    (R := R (y.1.1,f y.1)) (a := a) (b := b) (z := y.2) (x := y.1.2)
    (x' := f y.1) (j := j') (i := i) (B := B y.1) inv
    (he' _ _ _ _ hj'') μ hμ hμ'
  exact angle c d c' d' w' (v y) hn' u eq

end ProjectiveTwistorEinsteinGerms.Cards

end
