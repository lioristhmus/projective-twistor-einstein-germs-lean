module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_passive_interpolation_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_joint_taylor_line_test_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_relative_taylor_factor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_holomorphic_of_joint_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem ek_curve_prod {P B X Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Set P} {W : Set B} {γ : B → P} {D : Set X}
    {F : P × X → Y} (hγ : AnalyticOnNhd ℂ γ W) (hm : Set.MapsTo γ W I)
    (hF : AnalyticOnNhd ℂ F (I ×ˢ D)) :
    AnalyticOnNhd ℂ (fun z : B × X => F (γ z.1,z.2)) (W ×ˢ D) := by
  intro z hz
  have hmap : AnalyticAt ℂ (fun w : B × X => (γ w.1,w.2)) z :=
    ((hγ z.1 hz.1).comp ((ContinuousLinearMap.fst ℂ B X).analyticAt z)).prod
      ((ContinuousLinearMap.snd ℂ B X).analyticAt z)
  exact (hF (γ z.1,z.2) ⟨hm hz.1,hz.2⟩).comp_of_eq hmap rfl

private theorem ek_left {P X : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : P} {x : X} {f : P × X → ℂ} (h : AnalyticAt ℂ f (a,x)) :
    AnalyticAt ℂ (fun u => f (u,x)) a :=
  h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

private theorem ek_line {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (p v : P) (u : ℂ) : AnalyticAt ℂ (fun t : ℂ => p + t • v) u :=
  analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt u)

private theorem ek_xt {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (line : T_e_5_joint_taylor_line_test_v5)
    (test : T_6_jet_trunc_eq_iff_congruent) {N : ℕ} {p : P} {f g : P → ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : ∀ v : P, JetCongruent N (fun t : ℂ => f (p + t • v))
      (fun t : ℂ => g (p + t • v))) : h5JetEq N p f g := by
  refine (line N p f g hf hg).mpr fun v => ?_
  exact (test N _ _ (hf.comp_of_eq (ek_line p v 0) (by simp))
    (hg.comp_of_eq (ek_line p v 0) (by simp))).mpr (h v)

private lemma ek_box (d : ℝ) (hd : 0 < d) :
    IsOpen (e1QuotientBox d (11/10)) ∧ IsPreconnected (e1QuotientBox d (11/10)) ∧
    (0 : Fin 3 → ℂ) ∈ e1QuotientBox d (11/10) := by
  have ho (i : Fin 3) (r : ℝ) : IsOpen {z : Fin 3 → ℂ | ‖z i‖ < r} :=
    isOpen_lt (continuous_apply i).norm continuous_const
  refine ⟨(ho 0 d).inter ((ho 1 d).inter (ho 2 (11/10))), ?_, by
    simp only [e1QuotientBox, mem_ofPred_eq, Pi.zero_apply, norm_zero]
    exact ⟨hd,hd,by norm_num⟩⟩
  have hc : Convex ℝ (e1QuotientBox d (11/10)) := by
    intro z hz w hw a b ha hb hab
    have h (x y : ℂ) (r : ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖a • x + b • y‖ < r :=
      mem_ball_zero_iff.mp ((convex_ball (0 : ℂ) r)
        (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy) ha hb hab)
    exact ⟨h _ _ d hz.1 hw.1, h _ _ d hz.2.1 hw.2.1, h _ _ _ hz.2.2 hw.2.2⟩
  exact hc.isPreconnected

/-- The one-variable result allows the cochain box to depend on direction.
Analytic continuation of each retained coefficient removes this dependence. -/
private theorem ek_box_extension (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic) (extJet : T_5_jet_coeff_basic)
    (osgood : T_holo_osgood)
    {d : ℝ} (hd : 0 < d) {N : ℕ} {f g : ℂ × (Fin 3 → ℂ) → ℂ}
    (hf : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ f (0,z))
    (hg : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ g (0,z))
    {d' : ℝ} (hd' : 0 < d')
    (he : ∀ z ∈ e1QuotientBox d' (11/10),
      JetCongruent N (fun t => f (t,z)) (fun t => g (t,z))) :
    ∀ z ∈ e1QuotientBox d (11/10), JetCongruent N (fun t => f (t,z)) (fun t => g (t,z)) := by
  obtain ⟨ho,hc,hz⟩ := ek_box d hd
  obtain ⟨ho',_,hz'⟩ := ek_box d' hd'
  have hfg : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ),
      jetTrunc N (fun t => f (t,z)) = jetTrunc N (fun t => g (t,z)) := by
    filter_upwards [ho.mem_nhds hz, ho'.mem_nhds hz'] with z h h'
    exact (test N _ _ (ek_left (hf z h)) (ek_left (hg z h))).mpr (he z h')
  intro z h
  refine (test N _ _ (ek_left (hf z h)) (ek_left (hg z h))).mp ?_
  refine (extJet N).2.2.2.2.2 _ _ fun k _ => ?_
  have h₁ := osgood _ _ _ ho (coeff N f hf k)
  have h₂ := osgood _ _ _ ho (coeff N g hg k)
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc hz ?_ h
  exact hfg.mono fun y hy => congrArg (fun u => jetCoeff N u k) hy

private theorem ek_puncture {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t) : f 0 = g 0 :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- Extend the directional equalities before specializing to any of the
particular cochain operators. Only the neighbourhood returned on a line
is direction-dependent. -/
private theorem ek_passive_box
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic)
    (extJet : T_5_jet_coeff_basic) (osgood : T_holo_osgood)
    {N : ℕ} {d : ℝ} (hd : 0 < d) (p : P)
    (f g : P × (Fin 3 → ℂ) → ℂ)
    (hf : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ f (p,z))
    (hg : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ g (p,z))
    (he : ∀ v : P, ∃ d' : ℝ, 0 < d' ∧ ∀ z ∈ e1QuotientBox d' (11/10),
      JetCongruent N (fun t => f (p + t • v,z)) (fun t => g (p + t • v,z))) :
    ∀ z ∈ e1QuotientBox d (11/10), h5JetEq N p (fun b => f (b,z)) (fun b => g (b,z)) := by
  intro z hz
  refine ek_xt line test (ek_left (hf z hz)) (ek_left (hg z hz)) fun v => ?_
  obtain ⟨d',hd',hjet⟩ := he v
  let B := fun w : ℂ × (Fin 3 → ℂ) => (p + w.1 • v,w.2)
  have hs (u : Fin 3 → ℂ) : AnalyticAt ℂ B (0,u) :=
    ((ek_line p v 0).comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ (Fin 3 → ℂ)).analyticAt (0,u)) rfl).prod
      ((ContinuousLinearMap.snd ℂ ℂ (Fin 3 → ℂ)).analyticAt _)
  have hb (u : Fin 3 → ℂ) : B (0,u) = (p,u) := by simp [B]
  exact ek_box_extension test coeff extJet osgood hd (N := N) (f := f ∘ B) (g := g ∘ B)
    (fun u hu => (hf u hu).comp_of_eq (hs u) (hb u))
    (fun u hu => (hg u hu).comp_of_eq (hs u) (hb u))
    hd' hjet z hz


private theorem ek_graph (factor : T_e_5_relative_taylor_factor_v5)
    (N : ℕ) {H : ℂ × ℂ → ℂ} (hH : AnalyticAt ℂ H (0,0)) :
    JetCongruent N (fun t => H (t,t ^ (N+1))) (fun t => H (t,0)) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hH.eventually_analyticAt
  let V := ball (0 : ℂ) r
  have hz : (0 : ℂ) ∈ V := mem_ball_self hr
  have hA (s : ℂ) (hs : s ∈ V) (t : ℂ) (ht : t ∈ V) : AnalyticAt ℂ H (t,s) :=
    h (show (t,s) ∈ ball ((0,0) : ℂ × ℂ) r from
      by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨ht,hs⟩)
  have hf : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => H (w.2,w.1)) (V ×ˢ V) := by
    intro w hw
    exact (hA _ hw.1 _ hw.2).comp_of_eq
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w).prod
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt w)) rfl
  have hg : AnalyticOnNhd ℂ (fun w : ℂ × ℂ => H (w.2,0)) (V ×ˢ V) := by
    intro w hw
    exact (hA _ hz _ hw.2).comp_of_eq
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt w).prod analyticAt_const) rfl
  have eq : ∀ t ∈ V, h5JetEq 0 (0 : ℂ) (fun s => H (t,s)) (fun _ => H (t,0)) := by
    intro t ht
    refine ⟨ek_left (hf (0,t) ⟨hz,ht⟩),analyticAt_const,?_⟩
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    ext
    simp only [iteratedFDeriv_zero_apply]
  obtain ⟨Q,hQ,he⟩ := factor isOpen_ball isOpen_ball hz 0
    (fun s t => H (t,s)) (fun _ t => H (t,0)) hf hg eq 1
  have ha : AnalyticAt ℂ (fun z : ℂ => z^(N+1)) 0 := analyticAt_id.pow _
  have hm : AnalyticAt ℂ (fun z : ℂ => (z^(N+1),z)) 0 := ha.prod analyticAt_id
  have hw : AnalyticAt ℂ (fun z : ℂ × ℂ => Q z.1 z.2) (0,0) :=
    hQ (0,0) ⟨by simpa [V] using hz,hz⟩
  refine ⟨fun t => Q (t^(N+1)) t, hw.comp_of_eq hm (by simp),?_⟩
  have eh : ∀ᶠ t : ℂ in 𝓝 0, t ^ (N+1) ∈ V :=
    ha.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [V] using hz))
  filter_upwards [eh,isOpen_ball.mem_nhds hz] with t h₁ h₂
  simpa only [smul_eq_mul, mul_one, zero_add, pow_one] using
    he (t^(N+1)) (by simpa [V] using h₁) t h₂

private theorem ek_move {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5) (factor : T_e_5_relative_taylor_factor_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    {I : Set P} {D : Set (Fin 3 → ℂ)} (hI : IsOpen I) (hD : IsOpen D)
    {p : P} (hp : p ∈ I) {N : ℕ} (b c : P → (Fin 3 → ℂ) → ℂ)
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ D))
    (hc : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ D))
    (he : ∀ y ∈ D, h5JetEq N p (fun u => b u y) (fun u => c u y))
    {z : P → (Fin 3 → ℂ)} (hz : AnalyticAt ℂ z p) (hy : z p ∈ D) :
    h5JetEq N p (fun u => b u (z u)) (fun u => c u (z u)) := by
  have hId : AnalyticAt ℂ (fun u => (u,z u)) p := analyticAt_id.prod hz
  refine ek_xt line test ((hb (p,z p) ⟨hp,hy⟩).comp_of_eq hId rfl)
    ((hc (p,z p) ⟨hp,hy⟩).comp_of_eq hId rfl) fun v => ?_
  obtain ⟨Q,hQ,eq⟩ := factor hI hD hp N b c hb hc he v
  have h₁ := hz.comp_of_eq (ek_line p v 0) (by simp)
  have h₂ : AnalyticAt ℂ (fun u : ℂ => (u,z (p + u • v))) 0 :=
    analyticAt_id.prod h₁
  refine ⟨fun u => Q u (z (p + u • v)),
    (hQ (0,z p) ⟨by simpa using hp,hy⟩).comp_of_eq h₂ (by simp),?_⟩
  have h₃ : ∀ᶠ u : ℂ in 𝓝 0, p + u • v ∈ I :=
    (ek_line p v 0).continuousAt.preimage_mem_nhds (hI.mem_nhds (by simpa using hp))
  have h₄ : ∀ᶠ u : ℂ in 𝓝 0, z (p + u • v) ∈ D :=
    h₁.continuousAt.preimage_mem_nhds (hD.mem_nhds (by simpa using hy))
  filter_upwards [h₃,h₄] with u hu hw
  exact eq u hu _ hw

/-- Insert a new scalar parameter in the input. Outside the overlap the values
are immaterial for holomorphy, but we keep the literal old functions there on
the two test curves. The remaining value at the origin follows by continuity. -/
private theorem ek_two_curves (factor : T_e_5_relative_taylor_factor_v5)
    {J : Set ℂ} (hJ : IsOpen J) (h0 : (0 : ℂ) ∈ J)
    {A : Set (Fin 3 → ℂ)} (N : ℕ) (b c f : ℂ → (Fin 3 → ℂ) → ℂ)
    (hc : AnalyticOnNhd ℂ (fun w : ℂ × (Fin 3 → ℂ) => c w.1 w.2) (J ×ˢ A))
    (hf : AnalyticOnNhd ℂ (fun w : ℂ × (Fin 3 → ℂ) => f w.1 w.2) (J ×ˢ A))
    (he : ∀ t ∈ J, ∀ z ∈ A, b t z - c t z = t^(N+1) * f t z) (ho : IsOpen A) :
    ∃ B : (ℂ × ℂ) → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × (Fin 3 → ℂ) => B w.1 w.2) ((J ×ˢ univ) ×ˢ A) ∧
      ∀ L : ℂ → ((Fin 3 → ℂ) → ℂ) → ℂ,
        AnalyticAt ℂ (fun t => L t (b t)) 0 →
        AnalyticAt ℂ (fun z : ℂ × ℂ => L z.1 (B z)) (0,0) →
        JetCongruent N (fun t => L t (b t)) (fun t => L t (c t)) := by
  classical
  let B := fun (p : ℂ × ℂ) z =>
    if p.2 = 0 then c p.1 z else
    if p.2 = p.1^(N+1) then b p.1 z else c p.1 z + p.2 * f p.1 z
  refine ⟨B,?_,?_⟩
  · intro p hp
    have proj := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (Fin 3 → ℂ)).analyticAt p
    have sub : AnalyticAt ℂ (fun w : (ℂ × ℂ) × (Fin 3 → ℂ) => (w.1.1,w.2)) p :=
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p.1).comp proj).prod
        ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) (Fin 3 → ℂ)).analyticAt p)
    have a := (hc (p.1.1,p.2) ⟨hp.1.1,hp.2⟩).comp_of_eq sub rfl
    have d := (hf (p.1.1,p.2) ⟨hp.1.1,hp.2⟩).comp_of_eq sub rfl
    have s := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p.1).comp proj
    refine (a.add (s.mul d)).congr ?_
    filter_upwards [((hJ.prod isOpen_univ).prod ho).mem_nhds hp] with w hw
    change c w.1.1 w.2 + w.1.2 * f w.1.1 w.2 = B w.1 w.2
    dsimp only [B]
    split
    · next h => rw [h, zero_mul,add_zero]
    split
    · next h => rw [h, ← he _ hw.1.1 _ hw.2]; abel
    rfl
  · intro L hb hB
    have bot (t : ℂ) : B (t,0) = c t := by funext z; simp [B]
    have top (t : ℂ) (ht : t ≠ 0) : B (t,t^(N+1)) = b t := by
      funext z
      simp [B,pow_ne_zero _ ht]
    have curve : AnalyticAt ℂ (fun t : ℂ => (t,t^(N+1))) 0 := analyticAt_id.prod (analyticAt_id.pow _)
    have t0 := ek_puncture hb.continuousAt
      (hB.comp_of_eq curve (by simp)).continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact congrArg (L t) (top t ht).symm)
    obtain ⟨q,hq,eq⟩ := ek_graph factor N hB
    refine ⟨q,hq,?_⟩
    filter_upwards [eq,hJ.mem_nhds h0] with t ht _
    change L t (B (t,t^(N+1))) - L t (B (t,0)) = _ at ht
    rw [bot] at ht
    by_cases h : t = 0
    · subst t
      exact (congrArg (fun a => a - L 0 (c 0)) t0).trans ht
    rw [top _ h] at ht
    exact ht

set_option maxHeartbeats 1050000 in
theorem S_e_5_passive_interpolation_v5_v1
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_e_5_relative_taylor_factor_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic)
    (extJet : T_5_jet_coeff_basic) (osgood : T_holo_osgood) :
    T_e_5_passive_interpolation_v5 := by
  intro P _ _ _ I W D d L hi hw hwi ho hd hf hl p hp N b c hb hc he z han hz
  have hpi := hwi hp
  let J := fun (p v : P) => {t : ℂ | p + t • v ∈ I}
  have hop (p v : P) : IsOpen (J p v) :=
    hi.preimage (continuous_iff_continuousAt.mpr fun t => (ek_line p v t).continuousAt)
  refine ek_move line factor test hw (ek_box d hd).1 hp
    (fun u => L u (b u)) (fun u => L u (c u)) (hf b hb) (hf c hc) ?_ han hz
  refine ek_passive_box line test coeff extJet osgood hd p (N := N)
    (fun w => L w.1 (b w.1) w.2) (fun w => L w.1 (c w.1) w.2)
    (fun z hz => hf b hb (p,z) ⟨hp,hz⟩) (fun z hz => hf c hc (p,z) ⟨hp,hz⟩) fun v => ?_
  let θ := fun t : ℂ => p + t • v
  have h0 : (0 : ℂ) ∈ J p v := by simpa [J] using hpi
  have hθ : AnalyticOnNhd ℂ θ (J p v) := fun t _ => ek_line p v t
  have hm : MapsTo θ (J p v) I := fun _ hu => hu
  obtain ⟨q,hq,heq⟩ := factor hi ho hpi N b c hb hc he v
  obtain ⟨A,hA',testCurve⟩ := ek_two_curves factor (hop p v) h0 N (b ∘ θ) (c ∘ θ) q
    (ek_curve_prod hθ hm hc) hq heq ho
  obtain ⟨d',pd',panel⟩ := hl p hp v
  refine ⟨min d d', lt_min hd pd', ?_⟩
  intro x hx
  have hz₁ : x ∈ e1QuotientBox d (11/10) :=
    ⟨hx.1.trans_le (min_le_left _ _),hx.2.1.trans_le (min_le_left _ _),hx.2.2⟩
  have hz₂ : x ∈ e1QuotientBox d' (11/10) :=
    ⟨hx.1.trans_le (min_le_right _ _),hx.2.1.trans_le (min_le_right _ _),hx.2.2⟩
  have hwb := ek_left (hf b hb (p,x) ⟨hp,hz₁⟩)
  exact testCurve (fun t r₁ => L (θ t) r₁ x) (hwb.comp_of_eq (ek_line p v 0) (by simp))
    (panel A hA' x hz₂)

end ProjectiveTwistorEinsteinGerms.Cards
end
