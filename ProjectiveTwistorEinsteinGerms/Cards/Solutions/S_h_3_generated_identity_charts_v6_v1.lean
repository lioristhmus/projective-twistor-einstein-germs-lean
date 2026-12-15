module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_generated_identity_charts_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_isometry_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_affine_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_covered_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

-- The parameter and metric construction is that of S_h_3_relative_initial_family_v5_v1.
-- Keep the family before restriction and prove the comparison with arbitrary diagram indices.
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

section

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

-- The second metric need only be known on a common ball with symmetry
-- and invertibility as germs. Extend the symmetry along each ball.
omit [FiniteDimensional ℂ B] in
private theorem h3v5Regular {Ω : Set B} {d : ℝ} {g : B → MetricField}
    (ho : IsOpen Ω) (hd : 0 < d)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g p.1 p.2 i j) (Ω ×ˢ ball 0 d))
    (hg : ∀ p ∈ Ω, ∀ᶠ x in 𝓝 (0 : MPt), (∀ i j, g p x i j = g p x j i) ∧ (g p x).det ≠ 0)
    (b : B) (hb : b ∈ Ω) :
    ∀ᶠ p : B × MPt in 𝓝 (b,0), (g p.1 p.2).det ≠ 0 ∧
      (∀ i j, g p.1 p.2 i j = g p.1 p.2 j i) := by
  have h0 : (0 : MPt) ∈ ball 0 d := mem_ball_self hd
  have hs (p : B) (hp : p ∈ Ω) (i j : Index) :
      AnalyticOnNhd ℂ (fun x => g p x i j) (ball 0 d) :=
    fun x hx => (ha i j (p,x) ⟨hp,hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hD := (AnalyticMatrixInverse.analyticAt_det (fun p : B × MPt => g p.1 p.2)
    (x := (b,0)) (fun i j => ha i j _ ⟨hb,h0⟩)).continuousAt.eventually_ne
      (hg b hb).self_of_nhds.2
  filter_upwards [hD, (ho.prod isOpen_ball).mem_nhds
    (show (b,(0 : MPt)) ∈ Ω ×ˢ ball 0 d from ⟨hb,h0⟩)] with p hp ht
  refine ⟨hp, fun i j => ?_⟩
  exact (hs p.1 ht.1 i j).eqOn_of_preconnected_of_eventuallyEq (hs p.1 ht.1 j i)
    (convex_ball (0 : MPt) d).isPreconnected h0 ((hg p.1 ht.1).mono fun _ h => h.1 i j) ht.2

-- Invert the actual total map (b,x) ↦ (b,F(b,x)). Both compositions
-- are identities on an open product, including transverse derivatives.
private theorem h3v5Inverse (p : B) (g : B × MPt → MPt)
    (ha : AnalyticAt ℂ g (p,0))
    (h : ∀ᶠ q in 𝓝 p, g (q,0) = 0 ∧
      HasFDerivAt (fun x => g (q,x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    ∃ r : B × MPt → MPt, ∀ᶠ y in 𝓝 (p,(0 : MPt)),
      AnalyticAt ℂ g y ∧ AnalyticAt ℂ r y ∧
      r (y.1, g y) = y.2 ∧ g (y.1, r y) = y.2 := by
  let _ : CompleteSpace B := FiniteDimensional.complete ℂ B
  let o : B × MPt := (p,0)
  let D := fderiv ℂ g o
  have hori : HasFDerivAt (fun q => g (q,0)) (0 : B →L[ℂ] MPt) p :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : MPt) p).congr_of_eventuallyEq (h.mono fun _ hh => hh.1)
  have e : D = ContinuousLinearMap.snd ℂ B MPt := by
    have hL := (ha.differentiableAt.hasFDerivAt.comp p
      (f := fun q : B => (q,(0 : MPt))) (hasFDerivAt_prodMk_left p 0)).unique hori
    have hR := (ha.differentiableAt.hasFDerivAt.comp 0
      (f := fun x : MPt => (p,x)) (hasFDerivAt_prodMk_right p 0)).unique h.self_of_nhds.2
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have e1 : D (a,0) = 0 := congrArg (fun H : B →L[ℂ] MPt => H a) hL
    have e2 : D (0,b) = b := congrArg (fun H : MPt →L[ℂ] MPt => H b) hR
    change D (a,b) = b
    calc
      D (a,b) = D ((a,0) + (0,b)) := by simp
      _ = b := by rw [map_add,e1,e2,zero_add]
  let A (t : B × MPt) := (t.1,g t)
  have aa : AnalyticAt ℂ A o := analyticAt_fst.prod ha
  let E := ContinuousLinearEquiv.refl ℂ (B × MPt)
  have hd : HasFDerivAt A E.toContinuousLinearMap o := by
    have et : E.toContinuousLinearMap = (ContinuousLinearMap.fst ℂ B MPt).prod D :=
      by rw [e]; exact ContinuousLinearMap.ext fun _ => rfl
    rw [et]
    exact hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A E.toContinuousLinearMap o := hd.fderiv ▸ aa.hasStrictFDerivAt
  let u := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ u.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ u.symm (A o) := u.analyticAt_symm' h0 aa hd.fderiv
  have hzero : A o = o := Prod.ext rfl h.self_of_nhds.1
  have ht : o ∈ u.target := hzero ▸ (show A o ∈ u.target from u.map_source h0)
  rw [hzero] at hg
  let r (t : B × MPt) := (u.symm t).2
  have hr : AnalyticAt ℂ r o := analyticAt_snd.comp hg
  refine ⟨r,?_⟩
  filter_upwards [ha.eventually_analyticAt,hr.eventually_analyticAt,
    u.open_source.mem_nhds h0,u.open_target.mem_nhds ht] with y hy hy' hs ht'
  refine ⟨hy,hy',congrArg Prod.snd (u.left_inv hs),?_⟩
  have ur : A (u.symm y) = y := u.right_inv ht'
  have w : (y.1,r y) = u.symm y := Prod.ext (congrArg Prod.fst ur).symm rfl
  rw [w]
  exact congrArg Prod.snd ur

omit [FiniteDimensional ℂ B] in
private theorem h3v5Joint (iso : T_8_1_marked_isometry_family_v4)
    {k : ℕ} (e : GenerationParam k ≃L[ℂ] B) (L : B → ℂ)
    (g h : B → MetricField) (p : B)
    (ag : ∀ i j, AnalyticAt ℂ (fun z : B × MPt => g z.1 z.2 i j) (p,0))
    (ah : ∀ i j, AnalyticAt ℂ (fun z : B × MPt => h z.1 z.2 i j) (p,0))
    (dg : ∀ᶠ t : B × MPt in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i))
    (dh : ∀ᶠ t : B × MPt in 𝓝 (p,0), (h t.1 t.2).det ≠ 0 ∧
      (∀ i j, h t.1 t.2 i j = h t.1 t.2 j i))
    (rec : ∀ᶠ q in 𝓝 p, IsMarkedEinsteinGerm (L q) (g q) ∧ IsMarkedEinsteinGerm (L q) (h q) ∧
      germPlusRecord (L q) (g q) = germPlusRecord (L q) (h q) ∧
      germMinusRecord (L q) (g q) = germMinusRecord (L q) (h q)) :
    ∃ f : B × MPt → MPt, AnalyticAt ℂ f (p,0) ∧
      ∀ᶠ q in 𝓝 p, IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (h q) := by
  let i := fun t : GenerationParam k × MPt => (e t.1,t.2)
  let j := fun t : B × MPt => (e.symm t.1,t.2)
  have ai : AnalyticAt ℂ i (e.symm p,0) :=
    ((e.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  have aj : AnalyticAt ℂ j (p,0) :=
    ((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  have h0 : i (e.symm p,0) = (p,(0 : MPt)) := Prod.ext (e.apply_symm_apply p) rfl
  have hi : Tendsto i (𝓝 (e.symm p,0)) (𝓝 (p,0)) := h0 ▸ ai.continuousAt.tendsto
  have he : Tendsto e (𝓝 (e.symm p)) (𝓝 p) := by
    simpa only [e.apply_symm_apply] using e.continuous.continuousAt (x := e.symm p) |>.tendsto
  obtain ⟨F,hF,hq⟩ := iso (e.symm p) (fun b => L (e b)) (fun b => g (e b)) (fun b => h (e b))
    (fun a b => (ag a b).comp_of_eq ai h0) (fun a b => (ah a b).comp_of_eq ai h0)
    (hi.eventually dg) (hi.eventually dh) (he.eventually rec)
  refine ⟨fun t => F (j t), hF.comp (f := j) (x := (p,0)) aj, ?_⟩
  filter_upwards [e.symm.continuous.continuousAt.eventually hq] with q hq'
  simpa only [e.apply_symm_apply] using hq'

private theorem h3v5FiniteCharts (iso : T_8_1_marked_isometry_family_v4)
    (jets : T_h_5_finite_analytic_jets_v1)
    {k : ℕ} (e : GenerationParam k ≃L[ℂ] B) (L : B → ℂ)
    (g h : B → MetricField) {r d : ℝ} {K W : Set B}
    (hK : IsCompact K) (hW : IsOpen W) (hk : K ⊆ W) (hr : 0 < r) (hd : 0 < d)
    (ag : ∀ i j, AnalyticOnNhd ℂ (fun z : B × MPt => g z.1 z.2 i j) (W ×ˢ ball 0 r))
    (ah : ∀ i j, AnalyticOnNhd ℂ (fun z : B × MPt => h z.1 z.2 i j) (W ×ˢ ball 0 d))
    (dg : ∀ p ∈ W, ∀ᶠ x in 𝓝 (0 : MPt), (∀ i j, g p x i j = g p x j i) ∧ (g p x).det ≠ 0)
    (dh : ∀ p ∈ W, ∀ᶠ x in 𝓝 (0 : MPt), (∀ i j, h p x i j = h p x j i) ∧ (h p x).det ≠ 0)
    (rec : ∀ q ∈ W, IsMarkedEinsteinGerm (L q) (g q) ∧ IsMarkedEinsteinGerm (L q) (h q) ∧
      germPlusRecord (L q) (g q) = germPlusRecord (L q) (h q) ∧
      germMinusRecord (L q) (g q) = germMinusRecord (L q) (h q)) :
    ∃ (s : Finset K) (U : K → Set B) (ε : ℝ), 0 < ε ∧
      (K ⊆ ⋃ u ∈ s, U u) ∧ ∀ u ∈ s, IsOpen (U u) ∧ u.val ∈ U u ∧
        IsCompact (closure (U u)) ∧ closure (U u) ⊆ W ∧
        ∃ F G : B × MPt → MPt,
          (∀ y ∈ closure (U u) ×ˢ closedBall (0 : MPt) ε,
            AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
            G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
            ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
              h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
          ∀ q ∈ closure (U u), IsFixedMarkIsometryVia (fun x => F (q,x)) (g q) (h q) := by
  classical
  let _ : LocallyCompactSpace B := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ B
  let good (U : Set B) (ε : ℝ) := ∃ F G : B × MPt → MPt,
          (∀ y ∈ closure U ×ˢ closedBall (0 : MPt) ε,
            AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
            G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
            ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
              h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
          ∀ q ∈ closure U, IsFixedMarkIsometryVia (fun x => F (q,x)) (g q) (h q)
  have atK (u : K) : ∃ U : Set B, IsOpen U ∧ u.val ∈ U ∧
      IsCompact (closure U) ∧ closure U ⊆ W ∧ ∀ᶠ ε in 𝓝 0, good U ε := by
    have hu := hk u.property
    obtain ⟨F,hF,hiso⟩ := h3v5Joint iso e L g h u.val
      (fun i j => ag i j _ ⟨hu,mem_ball_self hr⟩)
      (fun i j => ah i j _ ⟨hu,mem_ball_self hd⟩)
      (h3v5Regular hW hr ag dg _ hu) (h3v5Regular hW hd ah dh _ hu)
      (eventually_of_mem (hW.mem_nhds hu) rec)
    obtain ⟨G,hG⟩ := h3v5Inverse u.val F hF (hiso.mono fun _ hs => ⟨hs.2.1,hs.2.2.1⟩)
    obtain ⟨A,X,ha,hua,hx,hx0,hs⟩ := mem_nhds_prod_iff'.mp hG
    obtain ⟨Z,hZ,hZo,hZc⟩ := _root_.mem_nhds_iff.mp hiso
    obtain ⟨U,ho,hm,hsub,hc⟩ := exists_open_between_and_isCompact_closure
      (show IsCompact ({u.val} : Set B) from isCompact_singleton) (hW.inter (ha.inter hZo))
      (singleton_subset_iff.mpr ⟨hu,hua,hZc⟩)
    obtain ⟨ρ,hρ,hρx⟩ := Metric.isOpen_iff.mp hx _ hx0
    refine ⟨U,ho,hm (mem_singleton _),hc,fun _ hq => (hsub hq).1,?_⟩
    filter_upwards [Iio_mem_nhds hρ] with ε hε
    refine ⟨F,G,?_,fun _ hq => hZ (hsub hq).2.2⟩
    intro y hy
    have hy' : y ∈ A ×ˢ X := ⟨(hsub hy.1).2.1,hρx (closedBall_subset_ball hε hy.2)⟩
    have hh := hs hy'
    have hn := (ha.prod hx).mem_nhds hy'
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2, fun n => ?_⟩
    have hj := (jets (B × MPt) MPt MPt).2.1
    exact ⟨hj n y _ _ analyticAt_snd (eventually_of_mem hn fun _ hq => (hs hq).2.2.1.symm),
      hj n y _ _ analyticAt_snd (eventually_of_mem hn fun _ hq => (hs hq).2.2.2.symm)⟩
  choose U ho hm hc hs he using atK
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover U ho fun p hp =>
    mem_iUnion.mpr ⟨⟨p,hp⟩,hm ⟨p,hp⟩⟩
  have hall : ∀ᶠ ε in 𝓝 0, ∀ u : s, good (U u.val) ε := eventually_all.mpr fun u => he u.val
  obtain ⟨σ,hσ,hσ'⟩ := Metric.mem_nhds_iff.mp hall
  have hm' : σ / 2 ∈ ball (0 : ℝ) σ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hσ)]
    exact half_lt_self hσ
  exact ⟨s,U,σ/2,half_pos hσ,hs',fun u hu => ⟨ho u,hm u,hc u,hs u,hσ' hm' ⟨u,hu⟩⟩⟩

end

private theorem h3v5Slice {n : ℕ} {T : Set (GenerationParam n)}
    {δ ρ : ℝ} {F : GenerationParam n → CechPt → ℂ}
    (hF : IsCechBoundedFamily n T δ ρ F) (p : GenerationParam n) (hp : p ∈ T) :
    IsCechRep δ ρ (F p) := by
  have hs : DifferentiableOn ℂ (fun z : CechPt => (p, z)) (cechOverlapDomain δ ρ) :=
    (differentiableOn_const p).prodMk differentiableOn_id
  exact ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1.comp hs (fun _ hz => ⟨hp, hz⟩)⟩

private theorem h3v5Requests {k : ℕ} {P : GenerationPresentation}
    {pick : SameRootedSourceSelection P} {a : GenerationInput k} {ha : IsGenerationInput a}
    (hU : HasSameRootedOriginalUnit P pick a ha) :
    ∃ u : SameSourceAnalyticRequest P a, Nonempty (SameSourceOverlapRequest u.Tc) := by
  have h15 : (1 : ℝ) < 5 := by norm_num
  have h56 : (5 : ℝ) < 6 := by norm_num
  have h67 : (6 : ℝ) < 7 := by norm_num
  obtain ⟨W, hW⟩ := hU.2.2.2.2.2.2.1 5 6 7 h15 h56 h67
  let dir : K5Chart → K5Chart → Bool := fun i j =>
    if i.1 = j.1 then !i.2 && j.2 else !i.1 && j.1
  have hopp (i j : K5Chart) : i ≠ j → dir i j = !dir j i := by
    rcases i with ⟨a, b⟩
    rcases j with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hdiag (i : K5Chart) : dir i i = false := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> decide
  have hv : SameSourceOverlapRequest 5 :=
    ⟨2, 2, by norm_num, by norm_num, by norm_num, dir, hopp, hdiag⟩
  exact ⟨⟨5, 6, 7, h15, h56, h67, W, hW⟩, ⟨hv⟩⟩

-- Encode the whole old base at once, keeping the closure of an open
-- neighbourhood of K. The new amplitude will be evaluated at one.
private theorem h3v5Input (affine : T_9_10_joint_compact_affine_records_v1)
    (joint : T_9_10_joint_compact_records_v1)
    (records : T_2_4_generated_ray_at_one_bridge_v1)
    {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
    (C : B → CalibratedAffineTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ))
    (coords : H1RelativeContactSkyCoordinatesV1 Ω V C Qh)
    (hs : K.Nonempty) (hK : IsCompact K) (hp0 : ∀ b ∈ K, (b,(0 : MPt)) ∈ V)
    (hc : ∀ b ∈ Ω, IsCalibratedAffineObject (L b) (C b)) :
    ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] B) (W : Set B) (r : ℝ) (g : B → MetricField)
      (a : GenerationInput k),
      IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
      0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
      (∀ b ∈ W, CalibratedAffineRecovers (C b) (g b) ∧ IsMarkedEinsteinGerm (L b) (g b)) ∧
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
      (∀ b, a.label (e.symm b) = L b) ∧
      ∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g b) ∧
        generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g b) := by
  obtain ⟨Ω₀,r,G,_,_,ho,hko,_,hr,hp,han,hdet,hL,hg,_⟩ :=
    affine Ω K V L C Qh coords hK hp0 hc
  obtain ⟨U,_,_,hU,hku,hus,hcu,_,_,_,_,_,chart⟩ :=
    joint Ω₀ K r L G ho hK hko hr hL han (fun x hx => (hdet x hx).1)
  let _ : LocallyCompactSpace B := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ B
  obtain ⟨W,hW,hkw,hwu,hcw⟩ := exists_open_between_and_isCompact_closure hK hU hku
  let k := Module.finrank ℂ B
  let e : GenerationParam k ≃L[ℂ] B :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [GenerationParam,k])
  obtain ⟨_,_,δ,ρ,hplus,hminus,_⟩ := chart k e
  let g : B → MetricField := fun b x => G (b,x)
  let a : GenerationInput k := ⟨e ⁻¹' U, e ⁻¹' closure W, fun p => L (e p),
    fun p => germInput (L (e p)) (g (e p)) δ ρ, fun _ _ => 1, fun _ _ => 1⟩
  have hBound : IsBoundedGenerationInput a := by
    obtain ⟨M,hM⟩ := hcu.exists_bound_of_continuousOn (hL.continuousOn.mono hus)
    have hOne (i j : Fin 2) : ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1 := by
      apply le_trans _ (le_max_right M 1)
      by_cases h : i = j
      · simp [Matrix.one_apply,h]
      · simp [h]
    refine ⟨δ,ρ,max M 1,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,hplus,hminus,?_,
      fun _ i j => ⟨differentiableOn_const ((1 : P57Matrix ℂ) i j),
        differentiableOn_const ((1 : P57Matrix ℂ) i j)⟩,?_⟩
    · intro p h
      have he : AnalyticAt ℂ (fun z => e z) p := e.toContinuousLinearMap.analyticAt p
      exact ((hL (e p) (hus (subset_closure h))).comp he).differentiableAt.differentiableWithinAt
    · intro p h
      exact ⟨(hM (e p) (subset_closure h)).trans (le_max_left M 1),
        fun _ => ⟨Matrix.det_one,one_mul _,one_mul _,fun i j => ⟨hOne i j,hOne i j⟩⟩⟩
  have hRet : IsCompact a.retained := by
    change IsCompact (e.toHomeomorph ⁻¹' closure W)
    rw [← e.toHomeomorph.image_symm]
    exact hcw.image e.symm.continuous
  have hNonempty : a.retained.Nonempty := by
    obtain ⟨p,hpk⟩ := hs
    exact ⟨e.symm p,show e (e.symm p) ∈ closure W by rw [e.apply_symm_apply]; exact subset_closure (hkw hpk)⟩
  have ha : IsGenerationInput a :=
    ⟨hplus.1,hRet,hNonempty,fun _ ht => hwu ht,
      fun t ht => ⟨h3v5Slice hplus t ht,h3v5Slice hminus t ht⟩,Or.inr hBound⟩
  have hd : closure W ⊆ Ω₀ := hwu.trans (subset_closure.trans hus)
  have hw : W ⊆ Ω₀ := subset_closure.trans hd
  refine ⟨k,e,W,r,g,a,hW,hkw,hcw,?_,hr,?_,?_,fun b hb => hg b (hw hb),
    ha,hBound,rfl,fun b => congrArg L (e.apply_symm_apply b),?_⟩
  · intro b hb
    exact (coords.parent (hp (show (b,(0 : MPt)) ∈ Ω₀ ×ˢ ball 0 r from
      ⟨hd hb,mem_ball_self hr⟩))).1
  · exact fun _ hz => hp ⟨hw hz.1,hz.2⟩
  · exact fun i j _ hz => han i j _ ⟨hw hz.1,hz.2⟩
  · intro b hb
    have hm : e.symm b ∈ a.base := by
      change e (e.symm b) ∈ U
      rw [e.apply_symm_apply]
      exact hwu (subset_closure hb)
    have h := ha.2.2.2.2.1 _ hm
    change IsOriginalInput (germInput (L (e (e.symm b))) (g (e (e.symm b))) δ ρ) at h
    rw [e.apply_symm_apply] at h
    simpa only [a,e.apply_symm_apply] using records.2 (L b) (g b) (hg b (hw hb)).2 δ ρ h

private theorem h3v5Origin {ι : Type} {L : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 L O) : H3OriginAlgebraV4 L O := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,_⟩ := h
  obtain ⟨W,hW,_,hw,_⟩ := n
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,hw 0 (mem_of_mem_nhds hW),
    Filter.mem_of_superset hW fun x hx => (hw x hx).2.1⟩

-- On the original parameters and point coordinates, pull the actual
-- slit lines and the actual standard representatives, including their
-- joint factorial estimates. No independent choices of frames are made.
private theorem h3v5Pull (pull : T_h_1_slit_moving_point_pullback_v1)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {k N m : ℕ} {γ : Type} [Fintype γ] {a₀ : GenerationInput k} {Tin : ℝ}
    {I J K' M : Type} [Fintype I] [Fintype J] [Fintype K'] [Fintype M]
    {Δ : ConditionedDiagramData k I J K' M}
    {Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)}
    {sites : Set (H1PassivePointV1 k)} {f : GenerationParam k → ℂ → ℂ}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
      a₀ Tin 1 Δ f Y sites)
    (e : GenerationParam k ≃L[ℂ] B) (U : Set B) (ε : ℝ) (F : B × MPt → MPt)
    (hU : IsOpen U) (hε : 0 < ε)
    (hA : AnalyticOnNhd ℂ F (U ×ˢ ball (0 : MPt) ε))
    (hF : ∀ b ∈ U, F (b,0) = 0)
    (hsite : ∀ b ∈ U, ((e.symm b,1),0) ∈ sites) :
    let Z := fun b => Y (e.symm b) 1
    let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
    ∃ S : Set (B × MPt),
      IsOpen S ∧ U ×ˢ ({0} : Set MPt) ⊆ S ∧ S ⊆ U ×ˢ ball (0 : MPt) ε ∧
      MapsTo ξ S H.skyParent ∧
      (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
      AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
      ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
          (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
        R.flat = H.base.rootAtlas.flat ∘ ξ ∧
        ∀ c, R.index c = H.base.rootAtlas.index c ∧
          R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
          (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
          (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
          (∀ p q, (R.line c).frame.relativeSquare (p,q) =
            (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
          (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
          (∀ p ∈ R.X c, ∀ q ∈ R.V c,
            opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
          h4JointModuleFamilyV1 (R.X c) (R.V c) 0
            (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
          AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
            (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
          ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
            h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c) := by
  intro Z ξ
  let T := U ×ˢ ball (0 : MPt) ε
  let S := T ∩ ξ ⁻¹' H.skyParent
  have hξ : AnalyticOnNhd ℂ ξ T := fun _ hp =>
    (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod
      analyticAt_const).prod (hA _ hp)
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hp =>
    inter_mem ((hU.prod isOpen_ball).mem_nhds hp.1)
      ((hξ _ hp.1).continuousAt.preimage_mem_nhds (H.skyParent_open.mem_nhds hp.2))
  obtain ⟨R,hi,hX,hV,ht,hflat,hl,hs,hb,_⟩ :=
    pull H.base.rootAtlas S ξ hS (fun _ hp => hξ _ hp.1)
  refine ⟨S,hS,?_,fun _ hp => hp.1,fun _ hp => hp.2,?_,?_,R,hflat,?_⟩
  · rintro ⟨b,x⟩ ⟨hbu,hx⟩
    obtain rfl : x = 0 := hx
    refine ⟨⟨hbu,mem_ball_self hε⟩,H.skyParent_core (H.base.pointCore_sites ?_)⟩
    change ((e.symm b,1),F (b,0)) ∈ sites
    rw [hF b hbu]
    exact hsite b hbu
  · exact fun p hp => H.base.locally_standard _ (H.skyParent_subset hp.2).1
  · exact fun p hp => (H.base.coneVector_joint (ξ p) (H.skyParent_subset hp.2).1).comp
      (f := ξ) (x := p) (hξ _ hp.1)
  intro c
  refine ⟨hi c,hX c,hV c,fun p => congrFun (congrFun ht c) p,hl c,hs c,hb c,?_⟩
  rw [hi c,hV c,hX c,ht]
  have ax {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (p : (B × MPt) × E) (hp : p.1 ∈ S) :
      AnalyticAt ℂ (fun t : (B × MPt) × E => (ξ t.1,t.2)) p :=
    ((hξ p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨hlocal,han,hgeo⟩ := H.base.localGenerator_joint c
  refine ⟨fun p hp q hq => H.base.localGenerator_nonzero c (ξ p) hp.2 q hq,
    ⟨fun p hp => hlocal (ξ p) hp.2,?_,?_⟩,?_,?_⟩
  · intro r p hp
    exact (han r (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)
  · intro K W hk hks hw hws
    have hki := hk.image_of_continuousOn
      (show ContinuousOn ξ K from fun p hp => (hξ p (hks hp).1.1).continuousAt.continuousWithinAt)
    obtain ⟨M,A,hM,hA',hbound⟩ := hgeo (ξ '' K) W hki
      (image_subset_iff.mpr fun _ hp => (hks hp).2) hw hws
    exact ⟨M,A,hM,hA',fun p hp => hbound (ξ p) (mem_image_of_mem _ hp)⟩
  · intro p hp
    exact (H.base.skyFrame_joint c (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)
  · intro j p hp
    exact (H.coord_action_an c j (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 5200 in
theorem S_h_3_generated_identity_charts_v6_v1
    (iso : T_8_1_marked_isometry_family_v4)
    (jets : T_h_5_finite_analytic_jets_v1)
    (affine : T_9_10_joint_compact_affine_records_v1)
    (joint : T_9_10_joint_compact_records_v1)
    (records : T_2_4_generated_ray_at_one_bridge_v1)
    (cover : T_h_3_origin_covered_comparison_v4)
    (atlas : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (sky : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (recognize : T_5_7_affine_recognition_v1)
    (pull : T_h_1_slit_moving_point_pullback_v1) :
    T_h_3_generated_identity_charts_v6 := by
  intro P src pick unit H B ι _ _ _ Ω K V L O Qh coords hne hK h0 hc
  obtain ⟨k,e,W,r,g₀,a,hW,hkw,hcw,hWΩ,hr,hWV,hg₀,hr₀,ha,hBound,haK,haL,haR⟩ :=
    h3v5Input affine joint records Ω K V L _ Qh coords hne hK h0 hc
  obtain ⟨u,⟨v⟩⟩ := h3v5Requests (unit a ha)
  obtain ⟨empty,A,d,_,_,_,_,_,N,_,_,_,_,_,Op,hD,hA⟩ := H a ha u v
  obtain ⟨_,hMA,_,hd,_,_,_,_,_,_,_,_,_,_,hop⟩ := hA
  refine ⟨k,e,W,r,g₀,a,hW,hkw,hcw,hWΩ,hr,hWV,hg₀,hr₀,hBound,haK,haL,haR,
    ha,u,v,d,N,(fun p t => Op (p,t)),hd,empty,?_⟩
  intro I J' K' M' _ _ _ _ r₀ Δ hΔ
  obtain ⟨W',Tin,htin,htop,hsu,ha₀,hΔ₀,_,hM,hquad,m,γ,fin,H₀,_,hcore,_,hpar,hsky,hsep,J,ρ,M,_,_,
    _,hMJ,_,_,hρ,hmetric,_,_,_,_,hfib,hone,hall⟩ := hD r₀ Δ hΔ
  let _ : Fintype γ := fin
  let z := fun b => (e.symm b,(1 : ℂ))
  let Z := fun b => Op (z b)
  let g₁ : B → MetricField := fun b x => M (z b,x)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hm (b) (hb : b ∈ W) : z b ∈ a.retained ×ˢ closedBall (0 : ℂ) 1 := by
    refine ⟨?_,h1⟩
    rw [haK]
    change e (e.symm b) ∈ closure W
    rw [e.apply_symm_apply]
    exact subset_closure hb
  have hag : ∀ i j, AnalyticOnNhd ℂ (fun p : B × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ) := by
    intro i j p hp
    have hem : AnalyticAt ℂ (fun q : B × MPt => (z q.1,q.2)) p :=
      (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod
        analyticAt_const).prod analyticAt_snd
    exact (hmetric i j (z p.1,p.2) ⟨hMJ (hm _ hp.1),hp.2⟩).comp
      (f := fun q : B × MPt => (z q.1,q.2)) (x := p) hem
  have info (b : B) (hb : b ∈ W) :
      IsIndependentOperatorObjectV2 (L b) (Z b) ∧
      CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
      IsMarkedEinsteinGerm (L b) (g₁ b) ∧
      germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
      germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
      ∃ hp : e.symm b ∈ pick.domain a ha u v,
        HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b) := by
    obtain ⟨_,hi,_⟩ := hall (z b) (hm b hb)
    obtain ⟨hg,he,_⟩ := hfib (z b) (hMJ (hm b hb))
    obtain ⟨hp,ret,_,up,um⟩ := hone (e.symm b) (hMJ (hm b hb))
    change IsIndependentOperatorObjectV2 (1 * a.label (e.symm b)) (Z b) at hi
    change IsMarkedEinsteinGerm (1 * a.label (e.symm b)) (g₁ b) at he
    change germPlusRecord (1 * a.label (e.symm b)) (g₁ b) =
      generationPlus (a.input (e.symm b)) at up
    change germMinusRecord (1 * a.label (e.symm b)) (g₁ b) =
      generationMinus (a.input (e.symm b)) at um
    rw [one_mul,haL] at hi he up um
    rw [haL] at ret
    exact ⟨hi,hg,he,up.trans (haR b hb).1,um.trans (haR b hb).2,hp,ret⟩
  obtain ⟨s,U,ε,hε,hcov,charts⟩ := h3v5FiniteCharts iso jets e L g₀ g₁ hK hW hkw hr hρ hg₀ hag
    (fun b hb => (hr₀ b hb).1.2.mono fun _ h => ⟨h.1,h.2.1⟩)
    (fun b hb => (info b hb).2.1.2.mono fun _ h => ⟨h.1,h.2.1⟩)
    (fun b hb => ⟨(hr₀ b hb).2,(info b hb).2.2.1,(info b hb).2.2.2.1.symm,
      (info b hb).2.2.2.2.1.symm⟩)
  refine ⟨W',Tin,m,γ,fin,htin,htop,hsu,
    fun p hp => (hM (show (p,(1 : ℂ)) ∈ a.retained ×ˢ closedBall (0 : ℂ) 1 from ⟨hp,h1⟩)).1,
    ha₀,hΔ₀,hquad,H₀,hsep,hcore,hpar,hsky,?_,ρ,g₁,hρ,hag,info,
    s,U,ε,hε,hcov,?_⟩
  · intro b hb x hx
    obtain ⟨_,_,hcal,_,_,_,htri,_,_,_,_,hπ,_,hR,hpair,_,_,_,_,_,hC,_,_,_,_,hl⟩ := hop (z b) (hMA (hm b hb))
    rw [← hcal] at htri
    refine ⟨(hl x hx).1,⟨(hl x hx).2.1,?_,congrFun hC x,?_⟩,hpair,htri⟩
    · intro i j q
      change (Z b).rootTrans i j x ((Z b).modPatch i).1 ((Z b).modPatch i).2 q =
        h4P1RootTrans ((Z b).modPatch i) ((Z b).modPatch j)
         (p1p1Coord ((Z b).modPatch i) ((Z b).modPatch i) q)
      rw [hπ i,hπ j]
      exact hR i j x _ _ q
    · intro i q V hov con mem comp sub
      obtain ⟨r,θ,u⟩ := (hl x hx).2.2.1 i q V hov con mem comp sub
      exact ⟨r,θ,_,_,u⟩
  intro t ht
  obtain ⟨ho,hu,hcomp,hs,F,G,hfg,hiso⟩ := charts t ht
  refine ⟨ho,hu,hcomp,hs,F,G,hfg,?_,?_⟩
  · exact h3v5Pull pull H₀ e (U t) ε F ho hε
      (fun y hy => (hfg y ⟨subset_closure hy.1,ball_subset_closedBall hy.2⟩).1)
      (fun b hbu => (hiso b (subset_closure hbu)).2.1)
      (fun b hbu => ⟨hm b (hs (subset_closure hbu)),rfl⟩)
  intro b hb
  let O1 := O b
  let O2 := Z b
  let C := opToCalibratedAffine O1
  let D := opToCalibratedAffine O2
  let Lam := L b
  have hw := hs hb
  have hΩ := hWΩ (subset_closure hw)
  have hC₀ := hc b hΩ
  have hO2 := (info b hw).1
  have hD₀ : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,R,hR,_⟩ := hall (z b) (hm b hw)
  have hF := hiso b hb
  obtain ⟨h,hh,hBase⟩ := (recognize.2.2.1 Lam ι (Fin N) C D hC₀ hD₀ (g₀ b) (g₁ b)
    (hr₀ b hw).1 (info b hw).2.1).2.1 _ hF
  obtain ⟨g,hg,hInv,gInv,_⟩ := recognize.2.1.2.2 Lam ι (Fin N) C D hC₀ hD₀ h hh
  have gBase : g.base =ᶠ[𝓝 (0 : MPt)] fun x => G (b,x) := by
    have hp := hfg (b,0) ⟨hb,mem_closedBall_self hε.le⟩
    have han : AnalyticAt ℂ (fun x => G (b,x)) 0 :=
      hp.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hG0 : G (b,0) = 0 := by
      have hgf : G (b,F (b,0)) = 0 := hp.2.2.1
      have hF0 : F (b,0) = 0 := hF.2.1
      rwa [hF0] at hgf
    have ht0 : Tendsto (fun x => G (b,x)) (𝓝 0) (𝓝 0) := by
      simpa only [hG0] using han.continuousAt.tendsto
    filter_upwards [ht0.eventually hInv, ht0.eventually hBase, isOpen_ball.mem_nhds
      (mem_ball_self hε : (0 : MPt) ∈ ball 0 ε)] with x hix hbx hx
    change g.base (h.base (G (b,x))) = G (b,x) at hix
    change h.base (G (b,x)) = F (b,G (b,x)) at hbx
    have hfgx : F (b,G (b,x)) = x := (hfg (b,x) ⟨hb,ball_subset_closedBall hx⟩).2.2.2.1
    rwa [hbx,hfgx] at hix
  obtain ⟨Ct,hiT,_,_,hFlat,_,_,_,hSmall⟩ :=
    atlas (id : Fin N → Fin N) (fun _ => (0 : MPt)) R.atlas rfl hO2 (sky.1 O2 hO2).self_of_nhds
      R.standard R.rootAnalytic R.canonical R.canonicalBase
      (fun i q _ => R.cover (O2.modPatch i).1 (O2.modPatch i).2 (q 0,q 1))
  have hT : h4RootSliceStandardAtV1 Ct := fun p => hSmall p.1 p.2 0
  have hMarkT : Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 := by
    rw [hFlat 0]
    exact R.reference
  refine ⟨hF,h,g,R,hR,hh,hg,hBase,gBase,hInv,gInv,Ct,hT,hFlat,hiT,hMarkT,?_⟩
  intro hO1 α _ rs Cs hCs hr0 hMark
  exact cover Lam ι (Fin N) α (Fin N × γ) O1 O2 1 (fun _ => 1) id id h g hO1
    (h3v5Origin hO2) zero_lt_one rfl rfl rfl (hasFDerivAt_id (𝕜 := ℂ) (0 : Point))
    hh hg hInv gInv Cs Ct hCs hT hr0 (fun j _ hq => ⟨⟨j,rfl⟩,hq⟩) hMark hMarkT

end ProjectiveTwistorEinsteinGerms.Cards
end
