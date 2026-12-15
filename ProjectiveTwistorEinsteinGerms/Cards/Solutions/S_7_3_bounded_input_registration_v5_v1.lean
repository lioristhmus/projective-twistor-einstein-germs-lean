module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_bounded_input_registration_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_einstein_registration_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_linearized_weyl_family_v1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem reg_cechOverlap_mono {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechOverlapDomain δ ρ ⊆ cechOverlapDomain δ' ρ' := by
  intro p hp
  refine ⟨⟨lt_of_lt_of_le hp.1.1 hδ, lt_of_lt_of_le hp.1.2 hρ⟩, hp.2.1,
    ⟨lt_of_lt_of_le hp.2.2.1 hδ, lt_of_lt_of_le hp.2.2.2 hρ⟩⟩

private theorem reg_cechChart_mono {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ') (hρ : ρ ≤ ρ') :
    cechChartDomain δ ρ ⊆ cechChartDomain δ' ρ' := by
  intro p hp
  exact ⟨lt_of_lt_of_le hp.1 hδ, lt_of_lt_of_le hp.2 hρ⟩

private theorem reg_cech_same_fun {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (h1 : IsCechRep δ₁ ρ₁ F) (h2 : IsCechRep δ₂ ρ₂ F) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min h1.1 h2.1, lt_min h1.2.1 h2.2.1,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem reg_minus_factorial_and_encode
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    {c : CechClassRep} (hc : IsCechClassRep c) :
    let U := residueFlatRecordMinus (residueFlatContourMinus c.2.2)
    ResidueFactorialMinus U ∧
    IsCechClassRep (ordinaryEncodeMinusRep U) ∧
    CechClassRepEquiv (-6) (ordinaryEncodeMinusRep U) c ∧
    CechClassRepEquiv (-6) c (ordinaryEncodeMinusRep U) := by
  obtain ⟨U, hU_fac, δ', ρ', hδ'_pos, hρ'_gt, hδ'_le, hρ'_le, aN, aS, haN, haS, hsum1⟩ :=
    hCorr.2.1 c.1 c.2.1 c.2.2 hc
  obtain ⟨δe, ρe, hrep_e, hsum2⟩ := hCorr.2.2.2 U hU_fac
  have hcoh_c_e : CechCohomologous (-6) c.1 c.2.1 c.2.2 δe ρe (residueEncoderMinus U) := by
    refine ⟨min δ' δe, min ρ' ρe, lt_min hδ'_pos hrep_e.1, lt_min hρ'_gt hrep_e.2.1,
      le_trans (min_le_left _ _) hδ'_le, min_le_right _ _,
      le_trans (min_le_left _ _) hρ'_le, min_le_right _ _,
      aN, aS, haN.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)),
      haS.mono (reg_cechChart_mono (min_le_left _ _) (min_le_left _ _)), ?_⟩
    intro p hp
    have h1 := hsum1 p (reg_cechOverlap_mono (min_le_left _ _) (min_le_left _ _) hp)
    have h2 := hsum2 p (reg_cechOverlap_mono (min_le_right _ _) (min_le_right _ _) hp)
    have heq : c.2.2 p - cechDiff (-6) aN aS p = residueEncoderMinus U p := h1.unique h2
    linear_combination heq
  obtain ⟨_, _, _, hrec⟩ := hRepInd.2.2 U hU_fac c.1 c.2.1 c.2.2 δe ρe hc hcoh_c_e
  have hU_eq : residueFlatRecordMinus (residueFlatContourMinus c.2.2) = U := funext hrec
  rw [hU_eq]
  have hex : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus U) := ⟨(δe, ρe), hrep_e⟩
  have hrep_enc : IsCechClassRep (ordinaryEncodeMinusRep U) := by
    unfold IsCechClassRep ordinaryEncodeMinusRep
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hcoh_e_enc : CechCohomologous (-6) δe ρe (residueEncoderMinus U)
      (ordinaryEncodeMinusRep U).1 (ordinaryEncodeMinusRep U).2.1 (ordinaryEncodeMinusRep U).2.2 := by
    have hfn : (ordinaryEncodeMinusRep U).2.2 = residueEncoderMinus U := by
      unfold ordinaryEncodeMinusRep; rw [dite_eq_left hex]
    rw [hfn]
    exact reg_cech_same_fun hrep_e (by rwa [← hfn])
  have hce : CechClassRepEquiv (-6) c (ordinaryEncodeMinusRep U) :=
    (hEquiv (-6)).trans (x := ⟨c, hc⟩) (y := ⟨(δe, ρe, residueEncoderMinus U), hrep_e⟩)
      (z := ⟨ordinaryEncodeMinusRep U, hrep_enc⟩) hcoh_c_e hcoh_e_enc
  have hec : CechClassRepEquiv (-6) (ordinaryEncodeMinusRep U) c :=
    (hEquiv (-6)).symm (x := ⟨c, hc⟩) (y := ⟨ordinaryEncodeMinusRep U, hrep_enc⟩) hce
  exact ⟨hU_fac, hrep_enc, hec, hce⟩

private theorem reg_minusProjection_smul {r : ℕ} (t : ℂ) (T : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (fun u p => t * T u p) = t • HighestSpinor.minusProjection T := by
  have havg : HighestSpinor.average (fun u p => t * T u p) =
      fun u p => t * HighestSpinor.average T u p := by
    funext u p
    unfold HighestSpinor.average
    simp_rw [← Finset.mul_sum]
    ring
  have hrec : HighestSpinor.record (HighestSpinor.average (fun u p => t * T u p)) =
      t • HighestSpinor.record (HighestSpinor.average T) := by
    funext k
    simp only [HighestSpinor.record, havg, Pi.smul_apply, smul_eq_mul]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [hrec, map_smul, map_smul]

private theorem reg_residueFlatContourMinus_const_mul (t : ℂ) (F : CechPt → ℂ)
    (x : ResidueFlatPoint) (B : Fin 4 → Fin 2) :
    residueFlatContourMinus (fun z => t * F z) x B = t * residueFlatContourMinus F x B := by
  unfold residueFlatContourMinus
  have hfun : (fun z : ℂ => (∏ i : Fin 4, residueNorthSpinor z (B i)) *
      (t * F (residueFlatIncidence x z, z))) =
      fun z => t * ((∏ i : Fin 4, residueNorthSpinor z (B i)) *
        F (residueFlatIncidence x z, z)) := by
    funext z; ring
  rw [hfun, circleIntegral.integral_const_mul]
  ring

private theorem reg_residueFlatRecordMinus_const_mul
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    {δ ρ : ℝ} {F : CechPt → ℂ} (hF : IsCechRep δ ρ F) (t : ℂ) (r : ℕ) :
    residueFlatRecordMinus (residueFlatContourMinus (fun z => t * F z)) r =
      t • residueFlatRecordMinus (residueFlatContourMinus F) r := by
  have hfac := reg_minus_factorial_and_encode hEquiv hRepInd hCorr (c := (δ, ρ, F)) hF
  set U := residueFlatRecordMinus (residueFlatContourMinus F)
  have hU_fac : ResidueFactorialMinus U := hfac.1
  obtain ⟨ε₁, hε₁_pos, hEq_enc, _⟩ :=
    hRepInd.2.2 U hU_fac δ ρ F
      (ordinaryEncodeMinusRep U).1 (ordinaryEncodeMinusRep U).2.1 hF
      (by
        have hfn : (ordinaryEncodeMinusRep U).2.2 = residueEncoderMinus U := by
          unfold ordinaryEncodeMinusRep
          have hex : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus U) := by
            obtain ⟨δe, ρe, hre, _⟩ := hCorr.2.2.2 U hU_fac; exact ⟨(δe, ρe), hre⟩
          rw [dite_eq_left hex]
        simpa [CechClassRepEquiv, hfn] using hfac.2.2.2)
  obtain ⟨ε₂, hε₂_pos, hSmooth, _, _, _⟩ := hFlatRec.2 U hU_fac
  have hcd : ∀ B : Fin 4 → Fin 2, ContDiffAt ℂ r (fun x => residueFlatContourMinus F x B) 0 := by
    intro B
    have hev : (fun x => residueFlatContourMinus F x B) =ᶠ[𝓝 (0 : ResidueFlatPoint)]
        fun x => residueFlatContourMinus (residueEncoderMinus U) x B :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε₁_pos)) fun x hx =>
        hEq_enc x hx B
    exact ((hSmooth B r).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε₂_pos))).congr_of_eventuallyEq hev
  have harr : residueFlatArrayMinus (residueFlatContourMinus (fun z => t * F z)) r =
      fun u p => t * residueFlatArrayMinus (residueFlatContourMinus F) r u p := by
    funext u p
    unfold residueFlatArrayMinus
    have hfn : (fun x => residueFlatContourMinus (fun z => t * F z) x (fun i => u (Sum.inr i))) =
        fun x => t • residueFlatContourMinus F x (fun i => u (Sum.inr i)) := by
      funext x
      exact reg_residueFlatContourMinus_const_mul t F x (fun i => u (Sum.inr i))
    rw [hfn, iteratedFDeriv_const_smul_apply' (hcd (fun i => u (Sum.inr i)))]
    rfl
  unfold residueFlatRecordMinus
  rw [harr, reg_minusProjection_smul]
  rfl

private theorem scaled_input_admitted {k : ℕ} (a : GenerationInput k)
    (e : GenerationParam (k+1) ≃L[ℂ] (GenerationParam k × ℂ))
    (ha : IsGenerationInput a) (hb : IsBoundedGenerationInput a) :
    IsGenerationInput (scaledNegativeInputV1 a e) ∧
    IsBoundedGenerationInput (scaledNegativeInputV1 a e) := by
  let b := scaledNegativeInputV1 a e
  obtain ⟨δ,ρ,M,hdom,hp,hm,hl,hs,hB⟩ := hb
  have hopen : IsOpen b.base := (ha.1.prod isOpen_ball).preimage e.continuous
  have hret : IsCompact b.retained := by
    change IsCompact (e.toHomeomorph ⁻¹' (a.retained ×ˢ closedBall (0 : ℂ) 1))
    rw [← e.toHomeomorph.image_symm]
    exact (ha.2.1.prod (isCompact_closedBall _ _)).image e.symm.continuous
  have hne : b.retained.Nonempty := by
    obtain ⟨p,hp'⟩ := ha.2.2.1
    refine ⟨e.symm (p,0),?_⟩
    change e (e.symm (p,0)) ∈ a.retained ×ˢ closedBall (0 : ℂ) 1
    rw [e.apply_symm_apply]
    exact ⟨hp',mem_closedBall_self zero_le_one⟩
  have hsub : b.retained ⊆ b.base :=
    fun _ h => ⟨ha.2.2.2.1 h.1,closedBall_subset_ball (by norm_num : (1:ℝ) < 2) h.2⟩
  let π₁ : GenerationParam (k+1) →L[ℂ] GenerationParam k :=
    (ContinuousLinearMap.fst ℂ (GenerationParam k) ℂ).comp e.toContinuousLinearMap
  let π₂ : GenerationParam (k+1) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (GenerationParam k) ℂ).comp e.toContinuousLinearMap
  have hπ : MapsTo π₁ b.base a.base := fun _ h => h.1
  have hZ : DifferentiableOn ℂ
      (fun z : GenerationParam (k+1) × CechPt => (π₁ z.1, z.2))
      (b.base ×ˢ cechOverlapDomain δ ρ) :=
    ((π₁.comp (ContinuousLinearMap.fst ℂ (GenerationParam (k+1)) CechPt)).differentiable.differentiableOn).prodMk
      differentiableOn_snd
  have hZ' : MapsTo (fun z : GenerationParam (k+1) × CechPt => (π₁ z.1, z.2))
      (b.base ×ˢ cechOverlapDomain δ ρ) (a.base ×ˢ cechOverlapDomain δ ρ) :=
    fun _ h => ⟨h.1.1,h.2⟩
  have hBnd : IsBoundedGenerationInput b := by
    refine ⟨δ,ρ,M,fun q h => hdom (e q).1 h.1,
      ⟨hopen,hp.2.1,hp.2.2.1,hp.2.2.2.1.comp hZ hZ',?_⟩,
      ⟨hopen,hm.2.1,hm.2.2.1,?_,?_⟩,hl.comp π₁.differentiable.differentiableOn hπ,
      fun c i j => ⟨(hs c i j).1.comp π₁.differentiable.differentiableOn hπ,
        (hs c i j).2.comp π₁.differentiable.differentiableOn hπ⟩,
      fun _ h => hB _ h.1⟩
    · obtain ⟨M',hM⟩ := hp.2.2.2.2
      exact ⟨M',fun _ h => hM _ h.1⟩
    · have hd : DifferentiableOn ℂ (fun z : GenerationParam (k+1) × CechPt => (e z.1).2)
          (b.base ×ˢ cechOverlapDomain δ ρ) :=
        (π₂.comp (ContinuousLinearMap.fst ℂ (GenerationParam (k+1)) CechPt)).differentiable.differentiableOn
      exact hd.mul (hm.2.2.2.1.comp hZ hZ')
    · obtain ⟨M',hM⟩ := hm.2.2.2.2
      refine ⟨2*M',?_⟩
      intro q hq z hz
      change ‖(e q).2 * (a.input (e q).1).2.2.2 z‖ ≤ 2 * M'
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hq.2).le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hM _ hq.1 z hz) (by norm_num))
  refine ⟨⟨hopen,hret,hne,hsub,?_,Or.inr hBnd⟩,hBnd⟩
  intro q hq
  have hrep := ha.2.2.2.2.1 _ hq.1
  exact ⟨hrep.1,hrep.2.1,hrep.2.2.1,(differentiableOn_const (e q).2).mul hrep.2.2.2⟩

private theorem exists_cartan_for_scaled (hCartan : T_6_1_cartan_family_uniform_geometry_v1)
    (P : GenerationPresentation) {n : ℕ} (b : GenerationInput n) (hb : IsGenerationInput b) :
    ∃ Wc : CartanGenerationWitness n, IsCartanGenerationWitness P b Wc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, Wc, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hWc, _⟩ :=
    hCartan (2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num) P n b hb
  exact ⟨Wc,hWc⟩

/-- Construct the input first and keep the Cartan witness arbitrary,
so an analytic request in the fixed presentation can supply its own. -/
theorem S_7_3_bounded_input_registration_v5_v1
    (hEquiv : T_3_1_cech_cohomologous_equivalence)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (hCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hCartan : T_6_1_cartan_family_uniform_geometry_v1)
    (hFamily : T_7_3_einstein_registration_family_v5)
    (hWeyl : T_7_3_linearized_weyl_family_v1) :
    T_7_3_bounded_input_registration_v5 := by
  intro P k a ha hb
  let Q := GenerationParam k × ℂ
  let e : GenerationParam (k+1) ≃L[ℂ] (GenerationParam k × ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [GenerationParam])
  let b := scaledNegativeInputV1 a e
  obtain ⟨hGen,hBound⟩ := scaled_input_admitted a e ha hb
  have hrec : ∀ p ∈ a.base, ∀ t ∈ ball (0 : ℂ) 2,
        e.symm (p,t) ∈ b.base ∧ b.label (e.symm (p,t)) = a.label p ∧
        generationPlus (b.input (e.symm (p,t))) = generationPlus (a.input p) ∧
        generationMinus (b.input (e.symm (p,t))) = fun r => t • generationMinus (a.input p) r := by
    intro p hp t ht
    have he := e.apply_symm_apply (p,t)
    have hmem : e.symm (p,t) ∈ b.base := by
      change e (e.symm (p,t)) ∈ a.base ×ˢ ball (0 : ℂ) 2
      rw [he]
      exact ⟨hp,ht⟩
    refine ⟨hmem,?_,?_,?_⟩
    · change a.label (e (e.symm (p,t))).1 = _
      rw [he]
    · change generationPlus (a.input (e (e.symm (p,t))).1) = _
      rw [he]
    · funext r
      simp only [b,scaledNegativeInputV1,generationMinus,he]
      exact reg_residueFlatRecordMinus_const_mul hEquiv hRepInd hCorr hFlatRec
        (ha.2.2.2.2.1 p hp).2 t r
  refine ⟨e,hGen,hBound,hrec,exists_cartan_for_scaled hCartan P b hGen,?_⟩
  intro Wc hWc Tc hc hct
  let W := a.base ×ˢ ball (0 : ℂ) Wc.Tb
  let K := a.retained ×ˢ closedBall (0 : ℂ) Tc
  let Λ := fun q : Q => q.2 * a.label q.1
  let g := fun (q : Q) (t : ℂ) => Wc.metric (e.symm (q.1,t)) q.2
  let E := fun (q : Q) (t : ℂ) => Wc.frame (e.symm (q.1,t)) q.2
  let ψ := fun q => linearizedNegWeyl (Λ q) (g q) (E q)
  have hW : IsOpen W := ha.1.prod isOpen_ball
  have hK : IsCompact K := ha.2.1.prod (isCompact_closedBall _ _)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) Tc := by
    rw [mem_closedBall_zero_iff,norm_one]
    exact hc
  have hKn : K.Nonempty := ha.2.2.1.prod ⟨1,h1⟩
  have hKW : K ⊆ W := Set.prod_mono ha.2.2.2.1 (closedBall_subset_ball hct)
  have hME : ∀ q ∈ W, ∀ t ∈ ball (0 : ℂ) 2,
      IsMarkedNormalEinsteinOn (Λ q) (g q t) Wc.radius ∧
      IsRadialFrameOn (g q t) Wc.radius (E q t) ∧
      germPlusRecord (Λ q) (g q t) = (fun r => q.2 • generationPlus (a.input q.1) r) ∧
      germMinusRecord (Λ q) (g q t) = fun r => t • q.2 • generationMinus (a.input q.1) r := by
    intro q hq t ht
    obtain ⟨hm,hl,hp,hn⟩ := hrec q.1 hq.1 t ht
    obtain ⟨_,hEin,hRad,_,_,_,_,_,_,_,hp',hn'⟩ :=
      hWc.2.2.2.2.2 (e.symm (q.1,t)) hm q.2 (ball_subset_closedBall hq.2)
    rw [hl] at hEin
    rw [hl,hp] at hp'
    rw [hl,hn] at hn'
    refine ⟨hEin,hRad,hp',hn'.trans ?_⟩
    funext r
    exact smul_comm q.2 t (generationMinus (a.input q.1) r)
  let Ω := (W ×ˢ ball (0 : ℂ) 2) ×ˢ ball (0 : Point) Wc.radius
  let σ := fun v : (Q × ℂ) × Point =>
    (e.symm (v.1.1.1,v.1.2), v.1.1.2,v.2)
  have hσ : AnalyticOnNhd ℂ σ Ω := by
    intro v _
    have hq : AnalyticAt ℂ (fun w : (Q × ℂ) × Point => w.1.1) v :=
      ((ContinuousLinearMap.fst ℂ Q ℂ).analyticAt _).comp
        ((ContinuousLinearMap.fst ℂ (Q × ℂ) Point).analyticAt v)
    have ht : AnalyticAt ℂ (fun w : (Q × ℂ) × Point => w.1.2) v :=
      ((ContinuousLinearMap.snd ℂ Q ℂ).analyticAt _).comp
        ((ContinuousLinearMap.fst ℂ (Q × ℂ) Point).analyticAt v)
    have hp := ((ContinuousLinearMap.fst ℂ (GenerationParam k) ℂ).analyticAt _).comp hq
    have hε := ((ContinuousLinearMap.snd ℂ (GenerationParam k) ℂ).analyticAt _).comp hq
    exact ((e.symm.toContinuousLinearMap.analyticAt _).comp (hp.prod ht)).prod
      (hε.prod ((ContinuousLinearMap.snd ℂ (Q × ℂ) Point).analyticAt v))
  have hσmap : MapsTo σ Ω
      (b.base ×ˢ (ball (0 : ℂ) Wc.Tin ×ˢ ball (0 : Point) Wc.radius)) :=
    fun _ h => ⟨(hrec _ h.1.1.1 _ h.1.2).1,ball_subset_ball hWc.2.1.le h.1.1.2,h.2⟩
  have hg : ∀ i j, AnalyticOnNhd ℂ (fun v : (Q × ℂ) × Point => g v.1.1 v.1.2 v.2 i j) Ω :=
    fun i j v hv => (hWc.2.2.2.1 i j (σ v) (hσmap hv)).comp_of_eq (hσ v hv) rfl
  have hE : ∀ i j, AnalyticOnNhd ℂ (fun v : (Q × ℂ) × Point => E v.1.1 v.1.2 v.2 i j) Ω :=
    fun i j v hv => (hWc.2.2.2.2.1 i j (σ v) (hσmap hv)).comp_of_eq (hσ v hv) rfl
  have hlin := hWeyl Q W Λ 2 Wc.radius (fun v => g v.1 v.2) (fun v => E v.1 v.2)
    (fun q r => q.2 • generationMinus (a.input q.1) r)
    hW (by norm_num) hWc.2.2.1 hg hE (fun q hq t ht =>
      ⟨(hME q hq t ht).1,(hME q hq t ht).2.1,(hME q hq t ht).2.2.2⟩)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have hι : ∀ v : Q × Point, AnalyticAt ℂ (fun w : Q × Point => ((w.1,(0 : ℂ)),w.2)) v :=
    fun v => (((ContinuousLinearMap.fst ℂ Q Point).analyticAt v).prod analyticAt_const).prod
      ((ContinuousLinearMap.snd ℂ Q Point).analyticAt v)
  obtain ⟨Z,hZ,hκ⟩ := hFamily Q W K Λ (fun q => g q 0) Wc.radius (fun q => E q 0) ψ
    hW hK hKn hKW
    (fun q hq => ⟨(hME q hq 0 h0).1,(hME q hq 0 h0).2.1,(hlin.2 q hq).1⟩)
    (fun i j v hv => (hg i j ((v.1,0),v.2) ⟨⟨hv.1,h0⟩,hv.2⟩).comp_of_eq (hι v) rfl)
    (fun i j v hv => (hE i j ((v.1,0),v.2) ⟨⟨hv.1,h0⟩,hv.2⟩).comp_of_eq (hι v) rfl)
    (fun q hq => (hlin.2 q hq).2.1) hlin.1
  refine ⟨hME,hlin.1,hlin.2,Z,hZ,hκ,?_⟩
  obtain ⟨V,R,s,t,r,M,Ψ,H,Γ,_,_,hVW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    I,ε,U_in,O,hKI,hIV,_,_,hFam,hβ,_,hbd,hA⟩ := hZ
  let J : Set (GenerationParam k) := (fun p => (p,(1:ℂ))) ⁻¹' I
  have hJ : IsOpen J := hFam.1.preimage (continuous_id.prodMk continuous_const)
  have hJK : a.retained ⊆ J := fun _ h => hKI ⟨h,h1⟩
  have hJW : J ⊆ a.base := fun _ h => (hVW (hIV h)).1
  refine ⟨J,O,hJ,hJK,hJW,hFam.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,?_,?_,?_⟩
  · intro v hv
    have hmap : AnalyticAt ℂ (fun w : GenerationParam k × (Fin 3 → ℂ) => ((w.1,(1:ℂ)),w.2)) v :=
      (((ContinuousLinearMap.fst ℂ (GenerationParam k) (Fin 3 → ℂ)).analyticAt v).prod analyticAt_const).prod
        ((ContinuousLinearMap.snd ℂ (GenerationParam k) (Fin 3 → ℂ)).analyticAt v)
    exact (hβ ((v.1,1),v.2) ⟨hv.1,hv.2⟩).comp_of_eq hmap rfl
  · intro C hC hsub
    obtain ⟨L,hL⟩ := hbd C hC hsub
    exact ⟨L,fun p hp => hL (p,1) ⟨hp,h1⟩⟩
  intro p hp
  have hq : (p,(1:ℂ)) ∈ I := hp
  have hw := hVW (hIV hq)
  obtain ⟨_,hO,_,_,_,_,_,hObj,_,_,_,_,hd,hp',hn',hreg⟩ := hA (p,1) hq
  have hP : germPlusRecord (Λ (p,1)) (g (p,1) 0) = generationPlus (a.input p) := by
    rw [(hME (p,1) hw 0 h0).2.2.1]
    simp
  have hN : negMasslessFreeRecord (ψ (p,1)) = generationMinus (a.input p) := by
    rw [(hlin.2 (p,1) hw).2.2]
    simp
  have hReg := hreg (a.input p) (ha.2.2.2.2.1 p (hJW hp)) hP hN
  have hsub : O ⊆ (Z (p,1)).O false true := by
    rw [hO]
    exact (hFam.2.2.2.2.2.1 (p,1) hq).2.2.2.2.1
  have hΛ : Λ (p,1) = a.label p := one_mul _
  rw [hΛ] at hObj hReg hd hp' hn' hP
  exact ⟨hsub,hObj,hReg.1,hd,hp'.trans hP,hn'.trans hN,hReg.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
