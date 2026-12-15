module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_contact_chart_pair_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology Matrix

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

-- Project back to the actual passive variables and restrict the operators
-- to a section. Test families can always be extended by the projection.
private theorem qc6Forward (pull : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → D} {i : D → E}
    (hb : ∀ t, AnalyticAt ℂ b t) (hi : ∀ t, AnalyticAt ℂ i t) (hbi : ∀ t, b (i t) = t)
    {Ω : Set E} {S U : Set F1PhasePt} {f : D → F1PhasePt → F1PhasePt}
    {k : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U (fun t => f (b t)) k) :
    h912ForwardEdgeV1 (i ⁻¹' Ω) S U f (fun t => k (i t)) := by
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have hic : Continuous i := continuous_iff_continuousAt.mpr fun t => (hi t).continuousAt
  refine ⟨h.paramOpen.preimage hic, h.srcOpen, h.srcConic, h.tgtOpen, h.tgtConic, ?_, ?_, ?_, ?_, ?_⟩
  · have a := h.cont.comp (f := fun t : D × F1PhasePt => (i t.1,t.2))
      (((hic.comp continuous_fst).prodMk continuous_snd).continuousOn
        (s := (i ⁻¹' Ω) ×ˢ U)) (fun _ ht => ⟨ht.1,ht.2⟩)
    simpa only [Function.comp_def, hbi] using a
  · intro p hp
    simpa only [hbi] using h.homog (i p) hp
  · intro p hp
    simpa only [hbi] using h.maps (i p) hp
  · intro p hp
    simpa only [hbi] using h.sheaf (i p) hp
  · intro A X Y hA hAs hx cx sx hy cy sy hm m P hP
    let C := Ω ∩ b ⁻¹' A
    have ho : IsOpen C := h.paramOpen.inter (hA.preimage hbc)
    have mi : MapsTo i A C := fun p hp => ⟨hAs hp,show b (i p) ∈ A by rwa [hbi]⟩
    have hPb := pull.1 b C A X m P ho (fun t _ => hb t) (fun _ ht => ht.2) hP
    have hK := h.transport C X Y ho inter_subset_left hx cx sx hy cy sy
      (fun t ht => hm (b t) ht.2) m _ hPb
    have hKi := pull.1 i A C Y m (fun t => k t (P (b t))) hA (fun t _ => hi t) mi hK
    simpa only [hbi] using hKi

private theorem qc6Inverse (pull : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → D} {i : D → E}
    (hb : ∀ t, AnalyticAt ℂ b t) (hi : ∀ t, AnalyticAt ℂ i t) (hbi : ∀ t, b (i t) = t)
    {Ω : Set E} {S U V W : Set F1PhasePt} {f g : D → F1PhasePt → F1PhasePt}
    {k j : E → F1ZSym → F1ZSym}
    (h : h912InverseEdgeV1 Ω S U V W (fun t => f (b t)) (fun t => g (b t)) k j) :
    h912InverseEdgeV1 (i ⁻¹' Ω) S U V W f g (fun t => k (i t)) (fun t => j (i t)) := by
  refine ⟨qc6Forward pull hb hi hbi (f := f) h.fwd, qc6Forward pull hb hi hbi (f := g) h.rev,
    h.revSub,h.innerOpen,h.innerConic,h.innerSub,?_,?_,?_,?_⟩
  · intro p hp
    simpa only [hbi] using h.innerMaps (i p) hp
  · intro p hp
    simpa only [hbi] using h.left (i p) hp
  · intro p hp
    simpa only [hbi] using h.cancelSrc (i p) hp
  · intro p hp
    simpa only [hbi] using h.cancelTgt (i p) hp

-- Local contact data, in each direction. The inverse is differentiated
-- on its own neighbourhood, with the multiplier pulled back before inversion.
private def qc6At (Φ Ψ : D → P9Pt → P9Pt) (c : D → P9Pt → ℂ) (μ : D) (y : P9Pt) :=
  (∀ᶠ t : D × P9Pt in 𝓝 (μ,y),
    AnalyticAt ℂ (fun z : D × P9Pt => Φ z.1 z.2) t ∧
    AnalyticAt ℂ (fun z : D × P9Pt => c z.1 z.2) t ∧
    c t.1 t.2 ≠ 0 ∧ Ψ t.1 (Φ t.1 t.2) = t.2 ∧
    ∀ v, p81ContactForm (Φ t.1 t.2) (fderiv ℂ (Φ t.1) t.2 v) =
      c t.1 t.2 * p81ContactForm t.2 v) ∧
  (∀ᶠ t : D × P9Pt in 𝓝 (μ,Φ μ y),
    AnalyticAt ℂ (fun z : D × P9Pt => Ψ z.1 z.2) t ∧ Φ t.1 (Ψ t.1 t.2) = t.2)

private lemma qc6Open {Φ Ψ : D → P9Pt → P9Pt} {c : D → P9Pt → ℂ} {p : D} {y : P9Pt}
    (h : qc6At Φ Ψ c p y) : ∀ᶠ t : D × P9Pt in 𝓝 (p,y), qc6At Φ Ψ c t.1 t.2 := by
  have hf : ContinuousAt (fun t : D × P9Pt => (t.1,Φ t.1 t.2)) (p,y) :=
    continuousAt_fst.prodMk h.1.self_of_nhds.1.continuousAt
  exact (eventually_eventually_nhds.mpr h.1).and (hf.eventually (eventually_eventually_nhds.mpr h.2))

private lemma qc6ReverseForm {F G : P9Pt → P9Pt} {a : ℂ} {y : P9Pt}
    (ha : a ≠ 0) (hF : DifferentiableAt ℂ F (G y)) (hG : DifferentiableAt ℂ G y)
    (hr : ∀ᶠ z in 𝓝 y, F (G z) = z)
    (hc : ∀ v, p81ContactForm (F (G y)) (fderiv ℂ F (G y) v) =
      a * p81ContactForm (G y) v) (v : P9Pt) :
    p81ContactForm (G y) (fderiv ℂ G y v) = a⁻¹ * p81ContactForm y v := by
  have he : F ∘ G =ᶠ[𝓝 y] id := hr
  have hd := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v)
    ((hF.hasFDerivAt.comp y hG.hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq he))
  change fderiv ℂ F (G y) (fderiv ℂ G y v) = v at hd
  have h := hc (fderiv ℂ G y v)
  rw [hr.self_of_nhds,hd] at h
  exact (inv_mul_cancel_left₀ ha _).symm.trans (congrArg (fun z => a⁻¹ * z) h.symm)

private lemma qc6Reverse {Φ Ψ : D → P9Pt → P9Pt} {c : D → P9Pt → ℂ} {p : D} {y : P9Pt}
    (h : qc6At Φ Ψ c p y) : qc6At Ψ Φ (fun b w => (c b (Ψ b w))⁻¹) p (Φ p y) := by
  have hleft : Ψ p (Φ p y) = y := h.1.self_of_nhds.2.2.2.1
  have hg : ContinuousAt (fun t : D × P9Pt => (t.1,Ψ t.1 t.2)) (p,Φ p y) :=
    continuousAt_fst.prodMk h.2.self_of_nhds.1.continuousAt
  constructor
  · have hn : ∀ᶠ t : D × P9Pt in 𝓝 (p,Φ p y), qc6At Φ Ψ c t.1 (Ψ t.1 t.2) := by
      apply hg.eventually (p := fun t => qc6At Φ Ψ c t.1 t.2)
      change ∀ᶠ t : D × P9Pt in 𝓝 (p,Ψ p (Φ p y)), qc6At Φ Ψ c t.1 t.2
      rw [hleft]
      exact qc6Open h
    filter_upwards [hn,h.2,eventually_eventually_nhds.mpr h.2] with t hf a ha
    have u := hf.1.self_of_nhds
    have ga : AnalyticAt ℂ (fun z : D × P9Pt => (z.1,Ψ z.1 z.2)) t :=
      analyticAt_fst.prod a.1
    refine ⟨a.1,(u.2.1.comp (f := fun z : D × P9Pt => (z.1,Ψ z.1 z.2)) ga).inv u.2.2.1,
      inv_ne_zero u.2.2.1,a.2,?_⟩
    apply qc6ReverseForm (F := Φ t.1) (G := Ψ t.1) (y := t.2) u.2.2.1
      (u.1.comp (f := fun z : P9Pt => (t.1,z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      (a.1.comp (f := fun z : P9Pt => (t.1,z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
      _ u.2.2.2.2
    have ev : ContinuousAt (fun z : P9Pt => (t.1,z)) t.2 := continuousAt_const.prodMk continuousAt_id
    exact ev.eventually (ha.mono fun _ z => z.2)
  · rw [hleft]
    exact h.1.mono fun _ u => ⟨u.1,u.2.2.2.1⟩

-- The two product balls and contact distance are the local-coordinate
-- arguments of the native vertex and the old relative double, respectively.
private lemma qc6Ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set F} {μ : F} {y : P9Pt}
    {Φ Ψ : F → P9Pt → P9Pt} {c : F → P9Pt → ℂ}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω)
    (h : (∀ᶠ t : F × P9Pt in 𝓝 (μ,y),
            AnalyticAt ℂ (fun z : F × P9Pt => Φ z.1 z.2) t ∧
            AnalyticAt ℂ (fun z : F × P9Pt => c z.1 z.2) t ∧
            c t.1 t.2 ≠ 0 ∧ Ψ t.1 (Φ t.1 t.2) = t.2 ∧
            ∀ v, p81ContactForm (Φ t.1 t.2) (fderiv ℂ (Φ t.1) t.2 v) =
              c t.1 t.2 * p81ContactForm t.2 v) ∧
          (∀ᶠ t : F × P9Pt in 𝓝 (μ,Φ μ y),
            AnalyticAt ℂ (fun z : F × P9Pt => Ψ z.1 z.2) t ∧ Φ t.1 (Ψ t.1 t.2) = t.2)) :
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2) := by
  obtain ⟨A,hA,U,hU,ha⟩ := mem_nhds_prod_iff.mp h.1
  obtain ⟨C,hC,V,hV,hc⟩ := mem_nhds_prod_iff.mp h.2
  obtain ⟨B,hB,hBo,hμB⟩ := mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hμ) (inter_mem hA hC))
  obtain ⟨r,hr,hur⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hvs⟩ := Metric.mem_nhds_iff.mp hV
  have hu := (Metric.ball_subset_ball (min_le_left r s)).trans hur
  have hv := (Metric.ball_subset_ball (min_le_right r s)).trans hvs
  exact ⟨B,min r s,hBo,hμB,fun _ hb => (hB hb).1,lt_min hr hs,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).1,
    fun t ht => (@hc t ⟨(hB ht.1).2.2,hv ht.2⟩).1,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).2.1,
    h.1.self_of_nhds.2.2.1,
    fun ν hν w hw => (@ha (ν,w) ⟨(hB hν).2.1,hu hw⟩).2.2.2.2,
    h.1.mono fun _ ht => ht.2.2.2.1, h.2.mono fun _ ht => ht.2⟩

private theorem qc6ContactNorm (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  simp only [max_assoc]
  congr 1
  ac_rfl

private theorem qc6ContactDist (y z : P9Pt) : ‖p9ToH2Pt y - p9ToH2Pt z‖ = dist y z := by
  have h : p9ToH2Pt (y - z) = p9ToH2Pt y - p9ToH2Pt z :=
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl))
  rw [← h, qc6ContactNorm, dist_eq_norm]

private theorem qc6Regular (pull : T_9_12_coordinate_to_family_transport_v1)
    (sym : T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1)
    {Ω : Set D} {S U : Set F1PhasePt} {Φ Ψ : D → P9Pt → P9Pt} {c : D → P9Pt → ℂ}
    {k : D → F1ZSym → F1ZSym}
    (hs : S ⊆ f1ConicSector) (hu : U ⊆ f1ConicSector)
    (a : h912ForwardEdgeV1 Ω S U (fun p => f1ContactSymplect (Φ p) (c p)) k)
    (h : ∀ p ∈ Ω, ∀ q ∈ U, qc6At Φ Ψ c p (f1PhaseToContact q)) :
    ∀ p ∈ Ω, ∀ q ∈ U,
      let f := f1ContactSymplect (Φ p) (c p)
      H3LocalOperatorGermV5 p q (f q) k ∧
      ∀ v : F1PhasePt, ∑ i : Fin 3, (f q).2 i * (fderiv ℂ f q v).1 i = ∑ i : Fin 3, q.2 i * v.1 i := by
  intro p hp q hq f
  constructor
  · refine ⟨Ω,S,U,Φ,Ψ,c,a.paramOpen,hp,a.srcOpen,a.srcConic,hs,a.tgtOpen,a.tgtConic,
      hu,hq,rfl,a.maps,a.sheaf,?_,?_⟩
    · intro l
      have hy := sym.2.2.1 (k := 0) univ S isOpen_univ a.srcOpen a.srcConic l
      have hy' := pull.1 (fun _ : D => (0 : H1PassiveParameterV1 0)) Ω univ S 0
        (fun _ => f1ZCoordY l) a.paramOpen (fun _ _ => analyticAt_const)
        (fun _ _ => mem_univ _) hy
      exact a.transport Ω S U a.paramOpen Subset.rfl a.srcOpen a.srcConic Subset.rfl
        a.tgtOpen a.tgtConic Subset.rfl a.maps 0 _ hy'
    · exact fun b hb w hw => qc6Ball (Φ := Φ) (Ψ := Ψ) (c := c) (y := f1PhaseToContact w)
        a.paramOpen hb (h b hb w hw)
  · let y := f1PhaseToContact q
    have ct : ContinuousAt (fun u : P9Pt => (p,u)) y := continuousAt_const.prodMk continuousAt_id
    obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (ct.eventually (h p hp q hq).1)
    refine sym.2.1.2.2.2 (Φ := Φ p) (c := c p) (y₀ := y) (r := r) ?_ ?_
      (fun _ hu => (br hu).2.2.1) (fun _ hu => (br hu).2.2.2.2)
      q ⟨hu hq,by rw [show f1PhaseToContact q = y from rfl,sub_self,norm_zero]; exact hr⟩
    · intro x hx
      exact ((br hx).1.comp (f := fun u : P9Pt => (p,u))
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    · intro x hx
      exact ((br hx).2.1.comp (f := fun u : P9Pt => (p,u))
        (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt

-- Use a common rectangle of genuine contact germs before quantizing.
private theorem qc6Parent {Φ Ψ : D → P9Pt → P9Pt} {c : D → P9Pt → ℂ} {p : D} {y : P9Pt}
    (h : qc6At Φ Ψ c p y) :
    ∃ (B : Set D) (r : ℝ), IsOpen B ∧ p ∈ B ∧ 0 < r ∧
      (∀ b ∈ B, ∀ w ∈ Metric.ball y r, qc6At Φ Ψ c b w) ∧
      ∀ b ∈ B, ∀ w ∈ Metric.ball (Φ p y) r,
        qc6At Ψ Φ (fun t x => (c t (Ψ t x))⁻¹) b w := by
  obtain ⟨A,hA,U,hU,ha⟩ := mem_nhds_prod_iff.mp (qc6Open h)
  obtain ⟨C,hC,V,hV,hc⟩ := mem_nhds_prod_iff.mp (qc6Open (qc6Reverse h))
  obtain ⟨B,hB,hBo,hp⟩ := mem_nhds_iff.mp (inter_mem hA hC)
  obtain ⟨r,hr,hur⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hvs⟩ := Metric.mem_nhds_iff.mp hV
  have hu := (Metric.ball_subset_ball (min_le_left r s)).trans hur
  have hv := (Metric.ball_subset_ball (min_le_right r s)).trans hvs
  exact ⟨B,min r s,hBo,hp,lt_min hr hs,
    fun b hb w hw => @ha (b,w) ⟨(hB hb).1,hu hw⟩,
    fun b hb w hw => @hc (b,w) ⟨(hB hb).2,hv hw⟩⟩

/-- Pull the geometry back by a projection, apply H.2 and restrict both
maps along the same section. The contact law on the inverse follows by
differentiation. Matched subwindows are exactly where both cancellations
are used, with no requirement that the outer rectangles be exchanged. -/
theorem S_h_4_contact_chart_pair_v6_v1
    (quant : T_9_12_darboux_inverse_edge_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (sym : T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1) : T_h_4_contact_chart_pair_v6 := by
  intro D _ _ _ p z Φ Ψ c y f g hz hΦ hΨ hc hn hl hlft hrgt
  have h : qc6At Φ Ψ c p y := by
    refine ⟨?_,hΨ.eventually_analyticAt.and hrgt⟩
    exact hΦ.eventually_analyticAt.and (hc.eventually_analyticAt.and
      ((hc.continuousAt.eventually_ne hn).and (hlft.and hl)))
  obtain ⟨B,r,hB,hp,hr,a,a'⟩ := qc6Parent h
  let n := Module.finrank ℂ D
  let e : D ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let E := H1PassiveParameterV1 n
  let b := fun t : H1PassiveParameterV1 n => e.symm t.1
  let i := fun u : D => ((e u, (0 : ℂ)) : H1PassiveParameterV1 n)
  have hb : ∀ t, AnalyticAt ℂ b t := fun _ => (e.symm.analyticAt _).comp analyticAt_fst
  have hi : ∀ u, AnalyticAt ℂ i u := fun u => (e.analyticAt u).prod analyticAt_const
  have hbi (u : D) : b (i u) = u := e.symm_apply_apply u
  let lift := fun t : E × P9Pt => (b t.1, t.2)
  have ha : ∀ t, AnalyticAt ℂ lift t :=
    fun t => ((hb t.1).comp analyticAt_fst).prod analyticAt_snd
  have hm : i p ∈ b ⁻¹' B := show b (i p) ∈ B by rwa [hbi]
  have hleft : ∀ᶠ t : E × P9Pt in 𝓝 (i p,y), Ψ (b t.1) (Φ (b t.1) t.2) = t.2 := by
    apply (ha (i p,y)).continuousAt.tendsto.eventually (p := fun x => Ψ x.1 (Φ x.1 x.2) = x.2)
    simpa only [lift,hbi] using hlft
  have hright : ∀ᶠ t : E × P9Pt in 𝓝 (i p,Φ (b (i p)) y),
      Φ (b t.1) (Ψ (b t.1) t.2) = t.2 := by
    rw [hbi]
    apply (ha (i p,Φ p y)).continuousAt.tendsto.eventually (p := fun x => Φ x.1 (Ψ x.1 x.2) = x.2)
    simpa only [lift,hbi] using hrgt
  obtain ⟨Ω,l,m,S,U,V,W,K,J,_,h0,sub,hl₀,_,_,_,hs,hu,_,hw,edge,right,af,ag,_⟩ :=
    quant (b ⁻¹' B) (i p) y r (fun t => Φ (b t)) (fun t => Ψ (b t)) (fun t => c (b t))
      (hB.preimage (e.symm.continuous.comp continuous_fst)) hm hr
      (fun t ht => ((a _ ht.1 _ ht.2).1.self_of_nhds.1).comp (f := lift) (ha t))
      (by
        rw [hbi]
        exact fun t ht => ((a' _ ht.1 _ ht.2).1.self_of_nhds.1).comp (f := lift) (ha t))
      (fun t ht => ((a _ ht.1 _ ht.2).1.self_of_nhds.2.1).comp (f := lift) (ha t))
      (by rwa [hbi]) (fun t ht u hu => (a _ ht _ hu).1.self_of_nhds.2.2.2.2)
      hleft hright
  have ed := qc6Inverse pull hb hi hbi (f := f) (g := g) edge
  let Δ := i ⁻¹' Ω
  have hΔ : Δ ⊆ B := by
    intro t ht
    have ht' : b (i t) ∈ B := sub ht
    rwa [hbi] at ht'
  have hS : S ⊆ f1ConicSector := fun _ hq => (hs hq).1
  have hU : U ⊆ f1ConicSector := fun _ hq => (hu hq).1
  have hV := ed.revSub.trans hS
  have hzW : z ∈ W := by
    apply hw
    refine ⟨hz,?_⟩
    change ‖p9ToH2Pt y - p9ToH2Pt y‖ < l
    rw [sub_self,norm_zero]
    exact hl₀
  have hright' : ∀ t ∈ Δ, ∀ q ∈ V, f t (g t q) = q := by
    intro t ht
    simpa only [hbi] using right (i t) ht
  have reg := qc6Regular pull sym (Φ := Φ) (Ψ := Ψ) (c := c) hS hU ed.fwd
    (fun t ht q hq => a t (hΔ ht) _ (by
      rw [Metric.mem_ball,← qc6ContactDist]
      exact (hu hq).2))
  have reg' := qc6Regular pull sym (Φ := Ψ) (Ψ := Φ) (c := fun t w => (c t (Ψ t w))⁻¹)
    hU hV ed.rev (fun t ht q hq => a' t (hΔ ht) _ (by
      rw [Metric.mem_ball,← qc6ContactDist]
      rw [hbi] at hs
      exact (hs (ed.revSub hq)).2))
  refine ⟨Δ,S,U,V,W,fun t => K (i t),fun t => J (i t),h0,hzW,ed.innerMaps p h0 hzW,
    hS,hU,ed,?_,hright'⟩
  refine ⟨ed.fwd.paramOpen,ed.innerOpen,ed.rev.tgtOpen,ed.innerConic,ed.rev.tgtConic,
    ?_,?_,fun t ht q hq => ed.fwd.homog t ht q (ed.innerSub hq),ed.rev.homog,
    fun t ht q hq _ => ⟨ed.left t ht q (ed.innerSub hq),reg t ht q (ed.innerSub hq)⟩,
    fun t ht q hq _ => ⟨hright' t ht q hq,reg' t ht q hq⟩,?_,?_,?_⟩
  · intro x hx
    have u := (af (i x.1,x.2) ⟨hx.1,ed.innerSub hx.2⟩).comp
      (f := fun t : D × F1PhasePt => (i t.1,t.2))
      (((hi x.1).comp analyticAt_fst).prod analyticAt_snd)
    simpa only [Function.comp_def,hbi] using u
  · intro x hx
    have u := (ag (i x.1,x.2) ⟨hx.1,hx.2⟩).comp
      (f := fun t : D × F1PhasePt => (i t.1,t.2))
      (((hi x.1).comp analyticAt_fst).prod analyticAt_snd)
    simpa only [Function.comp_def,hbi] using u
  · intro t ht X Y ox cx sx oy cy sy
    exact ed.fwd.sheaf t ht X Y ox cx (sx.trans ed.revSub) oy cy (sy.trans ed.innerSub)
  · intro t ht X Y ox cx sx oy cy sy
    exact ed.rev.sheaf t ht X Y ox cx (sx.trans ed.innerSub) oy cy sy
  · intro t ht X Y ox cx sx oy cy sy mf mg
    exact ⟨ed.cancelSrc t ht X Y X ox cx (sx.trans ed.revSub) oy cy (sy.trans ed.innerSub)
      ox cx sx Subset.rfl mf mg,
      ed.cancelTgt t ht Y X Y oy cy (sy.trans ed.innerSub) ox cx sx oy cy sy Subset.rfl mg mf⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
