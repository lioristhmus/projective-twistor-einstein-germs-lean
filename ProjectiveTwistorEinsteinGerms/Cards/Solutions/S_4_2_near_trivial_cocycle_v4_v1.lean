module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_near_trivial_cocycle_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_sup_complete_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_norming_analytic_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_passive_chart_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_bounded_trivial_coboundary_v4

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace H3SkySup

open Filter Metric
open scoped Topology BoundedContinuousFunction

open Asymptotics
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

private abbrev vec (d : ℕ) := Fin d → ℂ

private abbrev edges {I : Type} (U : I → Opens SkySpinPoint) (p : I × I) := U p.1 ⊓ U p.2
private abbrev faces {I : Type} (U : I → Opens SkySpinPoint) (p : I × I × I) :=
  U p.1 ⊓ U p.2.1 ⊓ U p.2.2

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {I : Type} (U : I → Opens SkySpinPoint) {d : ℕ}

private def triCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c : E →L[ℂ] vec d) : E →L[ℂ] vec d := a - (b+c)

private def difCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : E →L[ℂ] vec d) : E →L[ℂ] vec d := a - b

private theorem test :
    ∃ L : H3SkySup (edges U) d →L[ℂ] H3SkySup (faces U) d,
      ∀ w i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
        ev (faces U) d (i,j,k) x (L w) = ev (edges U) d (i,k) x w -
          (ev (edges U) d (i,j) x w + ev (edges U) d (j,k) x w) := by
  let F (p : I × I × I) (x : SkySpinPoint) :=
    triCLM (E := H3SkySup (edges U) d) (d := d) (ev (edges U) d (p.1,p.2.2) x)
      (ev (edges U) d (p.1,p.2.1) x) (ev (edges U) d (p.2.1,p.2.2) x)
  have hhol (w : H3SkySup (edges U) d) (p : I × I × I) (a b : Bool) (z : ℂ × ℂ)
      (hz : skySpinChart a b z ∈ faces U p) :
      DifferentiableAt ℂ (fun y => F p (skySpinChart a b y) w) z := by
    obtain ⟨i,j,k⟩ := p
    obtain ⟨⟨hi,hj⟩,hk⟩ := hz
    exact (H3SkySup.hol (U := edges U) (i,k) a b z ⟨hi,hk⟩ w).sub
      ((H3SkySup.hol (U := edges U) (i,j) a b z ⟨hi,hj⟩ w).add (H3SkySup.hol (U := edges U) (j,k) a b z ⟨hj,hk⟩ w))
  have bd (p : I × I × I) (x : SkySpinPoint) (_ : x ∈ faces U p)
      (w : H3SkySup (edges U) d) : ‖F p x w‖ ≤ (1+(1+1))*‖w‖ := by
    obtain ⟨i,j,k⟩ := p
    change ‖ev (edges U) d (i,k) x w -
      (ev (edges U) d (i,j) x w + ev (edges U) d (j,k) x w)‖ ≤ _
    rw [add_mul,one_mul,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ev_le _ _ w)
      ((norm_add_le _ _).trans (add_le_add (ev_le _ _ w) (ev_le _ _ w))))
  obtain ⟨L,hL⟩ := H3SkySup.liftCLM (faces U) F hhol (C := 1+(1+1)) (by positivity) bd
  exact ⟨L,fun w i j k x hi hj hk => hL (i,j,k) x ⟨⟨hi,hj⟩,hk⟩ w⟩

private def V (U : I → Opens SkySpinPoint) (v : vec d) (i : I) (x : SkySpinPoint)
    (u : H3SkySup U d) : vec d := fun l => v l + ev U d i x u l
private def debt (U : I → Opens SkySpinPoint) (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d)) (v : vec d) (p : P × H3SkySup U d) (ij : I × I) (x : SkySpinPoint) : vec d :=
  V U v ij.2 x p.2 - G p.1 ij.1 ij.2 x (V U v ij.1 x p.2)

private theorem Gzero
    (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d))
    (r M : ℝ) (hr : 0 < r)
    (geo : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖)
    (i j : I) (x : SkySpinPoint) (hi : x ∈ U i) (hj : x ∈ U j) :
    G 0 i j x = ContinuousLinearMap.id ℂ _ := by
  have h := (geo 0 (mem_ball_self hr) i j x hi hj).2
  simpa [sub_eq_zero] using h

omit [NormedSpace ℂ P] in
private theorem slices {E : Type} [NormedAddCommGroup E]
    (p : P × E) {r : ℝ} (hp : p ∈ ball 0 r) : p.1 ∈ ball 0 r ∧ ‖p.2‖ ≤ r ∧ ‖p.1‖ ≤ ‖p‖ := by
  exact ⟨mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt (mem_ball_zero_iff.mp hp)),
    (norm_snd_le _).trans (mem_ball_zero_iff.mp hp).le, norm_fst_le _⟩

private theorem residual
    (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d))
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (geo : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖)
    (holG : ∀ p ∈ ball 0 r, ∀ i j a b z, skySpinChart a b z ∈ U i →
      skySpinChart a b z ∈ U j →
        DifferentiableAt ℂ (fun w => G p i j (skySpinChart a b w)) z)
    (v : vec d)
    :
    ∃ f : P × H3SkySup U d → H3SkySup (edges U) d, ∀ p ∈ ball 0 r,
      ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) d (i,j) x (f p) = debt U G v p (i,j) x ∧
        ‖debt U G v p (i,j) x‖ ≤ (‖v‖ + r) + (M*r+1)*(‖v‖+r) := by
  classical
  let K := (‖v‖ + r) + (M*r+1)*(‖v‖+r)
  have h (p : P × H3SkySup U d) (hp : p ∈ ball 0 r) :
      ∃ w : H3SkySup (edges U) d, ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) d (i,j) x w = debt U G v p (i,j) x ∧ ‖debt U G v p (i,j) x‖ ≤ K := by
    have hseg := slices (P := P) (E := H3SkySup U d) p hp
    have hp' := hseg.1
    have hd i j a b z (hz : skySpinChart a b z ∈ edges U (i,j)) :
        DifferentiableAt ℂ (fun y => debt U G v p (i,j) (skySpinChart a b y)) z :=
      (differentiableAt_const v |>.add (H3SkySup.hol j a b z hz.2 p.2)).sub
        ((holG _ hp' i j a b z hz.1 hz.2).clm_apply
          ((differentiableAt_const v).add (H3SkySup.hol i a b z hz.1 p.2)))
    have hbd (e : I × I) (x : SkySpinPoint) (hx : x ∈ edges U e) :
        ‖debt U G v p e x‖ ≤ K := by
      have bound (i : I) : ‖V U v i x p.2‖ ≤ ‖v‖ + r :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((ev_le _ x p.2).trans
          hseg.2.1))
      have op : ‖G p.1 e.1 e.2 x‖ ≤ M*r+1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
        intro y
        have h := geo _ hp' e.1 e.2 x hx.1 hx.2
        have hdiff : ‖G p.1 e.1 e.2 x y - y‖ ≤ M*r*‖y‖ :=
          (ContinuousLinearMap.le_opNorm (G p.1 e.1 e.2 x -
            ContinuousLinearMap.id ℂ _) _).trans (mul_le_mul_of_nonneg_right
              (h.2.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hp').le hM))
              (norm_nonneg _))
        rw [add_mul,one_mul]
        have aux := norm_add_le (G p.1 e.1 e.2 x y - y) y
        rw [sub_add_cancel] at aux
        exact aux.trans (add_le_add hdiff le_rfl)
      exact (norm_sub_le _ _).trans (add_le_add (bound _)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul op (bound _) (norm_nonneg _) (by positivity))))
    obtain ⟨w,hw⟩ := realize (edges U) (debt U G v p)
      (fun e => hd e.1 e.2) (C := K) (by unfold K; positivity) hbd
    exact ⟨w,fun i j x hi hj => ⟨hw _ _ ⟨hi,hj⟩,hbd _ _ ⟨hi,hj⟩⟩⟩
  choose f hf using h
  refine ⟨fun p => if hp : p ∈ ball 0 r then f p hp else 0,?_⟩
  intro p hp
  simp only [dite_eq_left hp]
  exact hf p hp


private theorem ana
    (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d))
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (geo : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖)
    (v : vec d)
    (f : P × H3SkySup U d → H3SkySup (edges U) d)
    (hf : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) d (i,j) x (f p) = debt U G v p (i,j) x ∧
        ‖debt U G v p (i,j) x‖ ≤ (‖v‖+r)+(M*r+1)*(‖v‖+r))
    (complete : T_h_3_sky_sup_complete_v5)
    (weak : T_h_3_norming_analytic_v4) : AnalyticAt ℂ f 0 := by
  let : CompleteSpace (H3SkySup (edges U) d) := (complete _ _ _).1
  let T := {p : (I × I) × SkySpinPoint × Fin d // p.2.1 ∈ edges U p.1}
  let B : T → H3SkySup (edges U) d →L[ℂ] ℂ := fun p =>
    (ContinuousLinearMap.proj p.val.2.2 : vec d →L[ℂ] ℂ).comp
      (ev (edges U) d p.val.1 p.val.2.1)
  refine weak B ?_ f r ((‖v‖+r)+(M*r+1)*(‖v‖+r)) hr (by positivity) ?_ ?_
  · intro w C hC hw
    apply H3SkySup.bound w hC
    intro ij x hx
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro k
    exact hw ⟨(ij,x,k),hx⟩
  · rintro ⟨⟨⟨i,j⟩,x,k⟩,hx⟩ u hu
    have h1 : u.1 ∈ ball 0 r := mem_ball_zero_iff.mpr
      ((norm_fst_le u).trans_lt (mem_ball_zero_iff.mp hu))
    have hshift (m : I) : AnalyticAt ℂ (fun t : P × H3SkySup U d => V U v m x t.2) u :=
      (analyticAt_const (v := v)).add (((ev U d m x).analyticAt u.2).comp analyticAt_snd)
    have hG : AnalyticAt ℂ (fun t : P × H3SkySup U d => G t.1 i j x) u :=
      (geo u.1 h1 i j x hx.1 hx.2).1.comp analyticAt_fst
    have han : AnalyticAt ℂ (fun t => debt U G v t (i,j) x) u :=
      (hshift j).sub (((ContinuousLinearMap.id ℂ (vec d →L[ℂ] vec d)).analyticAt_bilinear
        (G u.1 i j x,V U v i x u.2)).comp
          (f := fun t : P × H3SkySup U d => (G t.1 i j x,V U v i x t.2)) (hG.prod (hshift i)))
    apply (((ContinuousLinearMap.proj k : vec d →L[ℂ] ℂ).analyticAt _).comp han).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with t ht
    exact congrFun (hf t ht i j x hx.1 hx.2).1.symm k
  · rintro ⟨⟨⟨i,j⟩,x,k⟩,hx⟩ u hu
    change ‖ev (edges U) d (i,j) x (f u) k‖ ≤ _
    rw [(hf u hu i j x hx.1 hx.2).1]
    exact (norm_le_pi_norm _ k).trans (hf u hu i j x hx.1 hx.2).2

private theorem vcmp {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f : X × Y → Z) (w : Z →L[ℂ] vec d) (g : Y →L[ℂ] vec d)
    (h : AnalyticAt ℂ f 0)
    (he : w ∘ (f ∘ (ContinuousLinearMap.inr ℂ X Y)) =ᶠ[𝓝 0] g)
    (u : Y) : w (fderiv ℂ f 0 (0,u)) = g u := by
  let inc := ContinuousLinearMap.inr ℂ X Y
  have hn : HasFDerivAt f (fderiv ℂ f 0) (inc 0) := by
    rw [map_zero]
    exact h.differentiableAt.hasFDerivAt
  have hu := w.hasFDerivAt.comp (0 : Y) (hn.comp (0 : Y) inc.hasFDerivAt)
  exact DFunLike.congr_fun (hu.unique (g.hasFDerivAt.congr_of_eventuallyEq he)) u

private theorem vert
    (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d))
    (r M : ℝ) (hr : 0 < r)
    (geo : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖)
    (v : vec d)
    (f : P × H3SkySup U d → H3SkySup (edges U) d)
    (hf : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) d (i,j) x (f p) = debt U G v p (i,j) x ∧
        ‖debt U G v p (i,j) x‖ ≤ (‖v‖+r)+(M*r+1)*(‖v‖+r))
    (ha : AnalyticAt ℂ f 0) (u : H3SkySup U d)
    (i j : I) (x : SkySpinPoint) (hi : x ∈ U i) (hj : x ∈ U j) :
    ev (edges U) d (i,j) x (fderiv ℂ f 0 (0,u)) = ev U d j x u - ev U d i x u := by
  let inc := ContinuousLinearMap.inr ℂ P (H3SkySup U d)
  have hinc : inc 0 = 0 := map_zero _
  let w := ev (edges U) d (i,j) x
  have he : w ∘ (f ∘ inc) =ᶠ[𝓝 0] (difCLM (E := H3SkySup U d) (d := d) (ev U d j x) (ev U d i x)) := by
    filter_upwards [inc.continuous.continuousAt.eventually (isOpen_ball.mem_nhds
      (show inc 0 ∈ ball 0 r by rw [hinc]; exact mem_ball_self hr))] with t ht
    change ev (edges U) d (i,j) x (f (inc t)) = ev U d j x t - ev U d i x t
    rw [(hf _ ht _ _ _ hi hj).1]
    change v + ev U d j x t - G 0 i j x (v + ev U d i x t) = _
    rw [Gzero U G r M hr geo i j x hi hj,ContinuousLinearMap.id_apply,add_sub_add_left_eq_sub]
  exact vcmp (X := P) (Y := H3SkySup U d) (Z := H3SkySup (edges U) d)
    (d := d) f w (difCLM (E := H3SkySup U d) (d := d) (ev U d j x) (ev U d i x)) ha he u

private theorem remBound
    (G : P → I → I → SkySpinPoint → (vec d →L[ℂ] vec d))
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (geo : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
       AnalyticAt ℂ (fun y => G y i j x) p ∧
       ‖G p i j x - ContinuousLinearMap.id ℂ _‖ ≤ M * ‖p‖)
    (coc : ∀ p ∈ ball 0 r, ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ∀ u, G p j k x (G p i j x u) = G p i k x u) (v : vec d)
    (f : P × H3SkySup U d → H3SkySup (edges U) d)
    (hf : ∀ p ∈ ball 0 r, ∀ i j x, x ∈ U i → x ∈ U j →
        ev (edges U) d (i,j) x (f p) = debt U G v p (i,j) x ∧
        ‖debt U G v p (i,j) x‖ ≤ (‖v‖+r)+(M*r+1)*(‖v‖+r))
    (L : H3SkySup (edges U) d →L[ℂ] H3SkySup (faces U) d)
    (hL : ∀ w i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
        ev (faces U) d (i,j,k) x (L w) = ev (edges U) d (i,k) x w -
          (ev (edges U) d (i,j) x w + ev (edges U) d (j,k) x w)) :
    (fun u => L (f u)) =O[𝓝 0] fun u => ‖u‖ * ‖f u‖ := by
  apply IsBigO.of_bound M
  filter_upwards [ball_mem_nhds (0 : P × H3SkySup U d) hr] with u hu
  have hseg := slices (P := P) (E := H3SkySup U d) u hu
  have hp := hseg.1
  have hh : ‖‖u‖ * ‖f u‖‖ = ‖u‖ * ‖f u‖ := Real.norm_of_nonneg (by positivity)
  rw [hh, ← mul_assoc]
  apply H3SkySup.bound _ (by positivity)
  rintro ⟨i,j,k⟩ x ⟨⟨hi,hj⟩,hk⟩
  have eq : ev (faces U) d (i,j,k) x (L (f u)) =
      (G u.1 j k x - ContinuousLinearMap.id ℂ (vec d) : vec d →L[ℂ] vec d) (ev (edges U) d (i,j) x (f u)) := by
    rw [hL _ i j k x hi hj hk,(hf u hu _ _ _ hi hk).1,(hf u hu _ _ _ hi hj).1,
      (hf u hu _ _ _ hj hk).1]
    simp only [debt,sub_apply,ContinuousLinearMap.id_apply,map_sub,
      coc _ hp _ _ _ _ hi hj hk]
    abel
  rw [eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    ((geo _ hp j k x hj hk).2.trans (mul_le_mul_of_nonneg_left hseg.2.2 hM))
    (ev_le _ _ _) (norm_nonneg _) (by positivity))

private theorem jointD {B V W : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (s : B → V) (v : W) (g : V × (ℂ × ℂ) → W) (p : B) (z : ℂ × ℂ)
    (hs : AnalyticAt ℂ s p) (hg : DifferentiableAt ℂ g (s p,z)) :
    DifferentiableAt ℂ (fun y : B × (ℂ × ℂ) => v + g (s y.1,y.2)) (p,z) := by
  have hy : AnalyticAt ℂ (fun y : B × (ℂ × ℂ) => (s y.1,y.2)) (p,z) :=
    (hs.comp_of_eq (show AnalyticAt ℂ (fun y : B × (ℂ × ℂ) => y.1) (p,z) from
      analyticAt_fst) rfl).prod analyticAt_snd
  exact (differentiableAt_const v).add (hg.comp (p,z)
    (f := fun y : B × (ℂ × ℂ) => (s y.1,y.2)) hy.differentiableAt)

theorem S_4_2_near_trivial_cocycle_v4_v1 (complete : T_h_3_sky_sup_complete_v5)
    (weak : T_h_3_norming_analytic_v4) (pass : T_h_3_passive_chart_v4)
    (exactSky : T_4_2_bounded_trivial_coboundary_v4) :
    T_4_2_near_trivial_cocycle_v4 := by
  intro P _ _ _ I U d i₀ x₀ hx cov G r M hr hM geo holG coc v
  let : CompleteSpace (H3SkySup U d) := (complete _ _ _).1
  let : CompleteSpace (H3SkySup (edges U) d) := (complete _ _ _).1
  let : CompleteSpace (H3SkySup (faces U) d) := (complete _ _ _).1
  obtain ⟨f,hf⟩ := residual U G r M hr hM geo holG v
  obtain ⟨L,hL⟩ := test U (d := d)
  have ha := ana U G r M hr hM geo v f hf complete weak
  have hD := vert U G r M hr geo v f hf ha
  have hrem := remBound U G r M hr hM geo coc v f hf L hL
  have hzero : f 0 = 0 := by
    apply H3SkySup.ext
    rintro ⟨i,j⟩ x ⟨hi,hj⟩
    rw [(hf _ (mem_ball_self hr) i j x hi hj).1, map_zero]
    change v + (0 : vec d) - G 0 i j x (v + (0 : vec d)) = 0
    rw [Gzero U G r M hr geo i j x hi hj,ContinuousLinearMap.id_apply,sub_self]
  have ran : ∀ y, L y = 0 ↔ ∃ x, fderiv ℂ f 0 (0,x) = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨u,⟨_,hu⟩,_⟩ := exactSky I U d cov i₀ x₀ hx y (by
        intro i j k x hi hj hk
        have eq := hL y i j k x hi hj hk
        rw [hy,map_zero] at eq
        exact (sub_eq_zero.mp eq.symm).symm)
      refine ⟨u,?_⟩
      apply H3SkySup.ext
      rintro ⟨i,j⟩ x ⟨hi,hj⟩
      exact (hD _ _ _ _ hi hj).trans (hu _ _ _ hi hj)
    · rintro ⟨u,rfl⟩
      apply H3SkySup.ext
      rintro ⟨i,j,k⟩ x ⟨⟨hi,hj⟩,hk⟩
      rw [hL _ i j k x hi hj hk,hD _ _ _ _ hi hk,hD _ _ _ _ hi hj,hD _ _ _ _ hj hk,
        map_zero]
      abel
  have mark : ∀ t, ∃! u, fderiv ℂ f 0 (0,u) = 0 ∧ ev U d i₀ x₀ u = t := by
    intro t
    obtain ⟨u,hu⟩ := realize U (fun _ _ => t)
      (fun _ _ _ _ _ => differentiableAt_const _) (norm_nonneg t) (fun _ _ _ => le_rfl)
    have hdz : fderiv ℂ f 0 (0,u) = 0 := by
      apply H3SkySup.ext
      rintro ⟨i,j⟩ x ⟨hi,hj⟩
      rw [hD _ i j x hi hj,hu _ _ hi,hu _ _ hj,sub_self,map_zero]
    refine ⟨u,⟨hdz,hu _ _ hx⟩,?_⟩
    rintro w ⟨hw,ht⟩
    obtain ⟨z,_,uniq⟩ := exactSky I U d cov i₀ x₀ hx 0 (by
      intro i j k x _ _ _
      simp)
    have eq0 : (0 : H3SkySup U d) = z := uniq 0 (by simp)
    have eq1 : w - u = z := uniq _ (by
      refine ⟨?_,?_⟩
      · change ev U d i₀ x₀ w - ev U d i₀ x₀ u = 0
        rw [ht,hu _ _ hx,sub_self]
      intro i j x hi hj
      change ev U d j x w - ev U d j x u - (ev U d i x w - ev U d i x u) = 0
      rw [hu _ _ hi,hu _ _ hj,sub_sub_sub_cancel_right,← hD _ _ _ _ hi hj,hw,map_zero])
    exact sub_eq_zero.mp (eq1.trans eq0.symm)
  obtain ⟨q,hq,hq0,_,hres,_⟩ := pass (W := P) (P := vec d) (E := H3SkySup U d)
    (F := H3SkySup (edges U) d) (G := H3SkySup (faces U) d) f L (ev U d i₀ x₀) ha hzero hrem ran mark
  let e := ContinuousLinearMap.inl ℂ P (vec d)
  let s := q ∘ e
  have hs : AnalyticAt ℂ s 0 := by
    have h : AnalyticAt ℂ q (e 0) := by rw [map_zero]; exact hq
    exact h.comp (e.analyticAt _)
  have hs0 : s 0 = 0 := by simp [s,hq0]
  have hl : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  have hm : Tendsto (fun y => (y,s y)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : P),(0 : H3SkySup U d)))
    rw [← hs0]
    exact (continuousAt_id.prodMk hs.continuousAt).tendsto
  refine ⟨s,hs,hs0,?_⟩
  filter_upwards [hs.eventually_analyticAt,hl.eventually hres,
    hm.eventually (ball_mem_nhds _ hr)] with p hp hb hn
  have he : f (p,s p) = 0 := hb.1
  refine ⟨hp,hb.2,?_,?_⟩
  · intro i j x hi hj
    have eq := (hf _ hn i j x hi hj).1
    rw [he,map_zero] at eq
    exact (sub_eq_zero.mp eq.symm).symm
  · intro i a b z hz
    exact jointD s v
      (fun t : H3SkySup U d × (ℂ × ℂ) => ev U d i (skySpinChart a b t.2) t.1)
      p z hp ((complete I U d).2 i a b (s p) z hz)

end ProjectiveTwistorEinsteinGerms.Cards
