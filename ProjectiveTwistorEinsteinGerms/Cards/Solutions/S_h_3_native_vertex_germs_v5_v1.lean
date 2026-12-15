module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_native_vertex_germs_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h3ng_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h3ng_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma h3ng_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma h3ng_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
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

/-- For the inverse direction shrink the parameter set together with
the conic target to keep the actual inverse image in the standard tube.
The two families are evaluated on the constant position symbols. -/
theorem S_h_3_native_vertex_germs_v5_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) : T_h_3_native_vertex_germs_v5 := by
  delta T_h_3_native_vertex_germs_v5
  intro Germ D ι _ _ O b i q₀ Ω_in U_parent Ω rV rZ rTh Us Ur Φ Ψ K J p₀ σ₀ V T h
  obtain ⟨ho,_,_,_,_,_,_,_,hUs,hso,hsc,_,hro,hrc,hrs,_,hΨ,hop,hK,hJ,
    F,G,c,d,hform,hcontact⟩ := h
  have hto : IsOpen T := h3ng_tube_open Metric.isOpen_ball
  have htc : f1IsConic T := h3ng_tube_conic V rZ rTh
  have ht : T ⊆ f1ConicSector := fun _ h => h.1
  have heo : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have hec : f1IsConic f1ConicSector := fun _ h _ hm => mul_ne_zero hm h
  let S := Us ∩ f1ConicSector
  have hSo : IsOpen S := hso.inter heo
  have hSc : f1IsConic S := fun q hq z hz => ⟨hsc q hq.1 z hz,hec q hq.2 z hz⟩
  have hMap : ∀ p ∈ Ω, MapsTo (Φ p) T S := by
    intro p hp z hz
    refine ⟨hrs ((hop p hp).1 hz),?_⟩
    rw [(hform p).1]
    exact mul_ne_zero (inv_ne_zero (((hcontact p hp).1 z hz).1.self_of_nhds.2.2.1)) hz.1
  have hCy : ∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W →
      ∀ l : Fin 3, f1ZIsAnalytic 0 W (f1ZCoordY l) :=
    fun W hWo hWc => (hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 W hWo hWc).2.1
  constructor
  · intro p hp q hq
    refine ⟨Ω,S,T,F,G,c,ho,hp,hSo,hSc,Set.inter_subset_right,hto,htc,ht,hq,
      ?_,?_,?_,?_,?_⟩
    · exact congrFun (hform p).1.symm q
    · intro μ hμ
      change MapsTo (f1ContactSymplect (F μ) (c μ)) T S
      rw [← (hform μ).1]
      exact hMap μ hμ
    · intro μ hμ
      change f1IsSheafLocalOpMap S T (K μ) (f1ContactSymplect (F μ) (c μ))
      rw [← (hform μ).1]
      intro A B ha hc hs hb hbc hbs hm
      exact (hop μ hμ).2.2.2.2.2.2.2.1 A B ha hc
        (hs.trans (Set.inter_subset_left.trans (hUs μ hμ))) hb hbc hbs hm
    · intro l
      exact hK Ω ho Subset.rfl S T 0 (fun _ => f1ZCoordY l) hSo hSc
        (fun μ hμ => Set.inter_subset_left.trans (hUs μ hμ)) hto htc Subset.rfl hMap
        (h3ng_const ho (hCy S hSo hSc l))
    · intro μ hμ z hz
      exact h3ng_ball (Φ := F) (Ψ := G) (c := c) (y := f1PhaseToContact z) ho hμ
        ((hcontact μ hμ).1 z hz)
  · intro p hp q hq hqT
    obtain ⟨B,W,hBo,hpB,hBs,hWo,hWc,hqW,hWs,hMapJ⟩ :=
      rect Ω Ur T Ψ ho hro hrc hto htc hΨ.continuousOn
        (fun μ hμ => (hop μ hμ).2.2.2.2.1) p hp q hq hqT
    have hWe : W ⊆ f1ConicSector := by
      intro z hz
      have hh := ht (hMapJ p hpB hz)
      rw [(hform p).2.1] at hh
      exact right_ne_zero_of_mul (show (d p (f1PhaseToContact z))⁻¹ * z.2 0 ≠ 0 from hh)
    refine ⟨B,T,W,G,F,d,hBo,hpB,hto,htc,ht,hWo,hWc,hWe,hqW,?_,?_,?_,?_,?_⟩
    · exact congrFun (hform p).2.1.symm q
    · intro μ hμ
      change MapsTo (f1ContactSymplect (G μ) (d μ)) W T
      rw [← (hform μ).2.1]
      exact hMapJ μ hμ
    · intro μ hμ
      change f1IsSheafLocalOpMap T W (J μ) (f1ContactSymplect (G μ) (d μ))
      rw [← (hform μ).2.1]
      intro A C ha hc hs hco hcc hcs hm
      exact (hop μ (hBs hμ)).2.2.2.2.2.2.2.2.1 A C ha hc hs hco hcc
        (fun _ hz => ⟨hWs (hcs hz), hMapJ μ hμ (hcs hz)⟩) hm
    · intro l
      exact hJ B hBo hBs T W 0 (fun _ => f1ZCoordY l) hto htc Subset.rfl
        hWo hWc hWs hMapJ (h3ng_const hBo (hCy T hto htc l))
    · intro μ hμ z hz
      exact h3ng_ball (Φ := G) (Ψ := F) (c := d) (y := f1PhaseToContact z) hBo hμ
        ((hcontact μ (hBs hμ)).2 z (hWs hz))

end ProjectiveTwistorEinsteinGerms.Cards
end
