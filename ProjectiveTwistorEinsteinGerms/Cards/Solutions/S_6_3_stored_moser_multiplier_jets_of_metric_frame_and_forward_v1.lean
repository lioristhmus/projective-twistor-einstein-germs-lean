module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_and_jets_moser_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_form_joint_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_finset_sum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_reciprocal_mul_from_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology BigOperators

private def SameScalarJet (N : ℕ) (f g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ jetTrunc N f = jetTrunc N g

private theorem SameScalarJet.mul (ringJet : T_6_jet_trunc_ring_hom) {N : ℕ}
    {f g h k : ℂ → ℂ} (a : SameScalarJet N f g) (b : SameScalarJet N h k) :
    SameScalarJet N (fun ε => f ε * h ε) (fun ε => g ε * k ε) := by
  refine ⟨a.1.fun_mul b.1,a.2.1.fun_mul b.2.1,?_⟩
  rw [(ringJet N f h a.1 b.1).2.1,(ringJet N g k a.2.1 b.2.1).2.1,a.2.2,b.2.2]

private theorem SameScalarJet.sum (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (ringJet : T_6_jet_trunc_ring_hom)
    {N : ℕ} {ι : Type} [Fintype ι] {f g : ι → ℂ → ℂ}
    (h : ∀ i, SameScalarJet N (f i) (g i)) :
    SameScalarJet N (fun ε => ∑ i, f i ε) (fun ε => ∑ i, g i ε) := by
  refine ⟨Finset.univ.analyticAt_fun_sum (fun i _ => (h i).1),
    Finset.univ.analyticAt_fun_sum (fun i _ => (h i).2.1),?_⟩
  rw [jetTrunc_finset_sum ringJet N Finset.univ f (fun i _ => (h i).1),
    jetTrunc_finset_sum ringJet N Finset.univ g (fun i _ => (h i).2.1)]
  exact Finset.sum_congr rfl (fun i _ => (h i).2.2)

private theorem SameScalarJet.const (N : ℕ) (c : ℂ) : SameScalarJet N (fun _ => c) (fun _ => c) :=
  ⟨analyticAt_const,analyticAt_const,rfl⟩

private theorem physicalHilbertEvaluationJets (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum)
    (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (P : GenerationPresentation) (i : K5Chart)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ) (w v : P9Pt)
    (metric : ∀ a b, SameScalarJet N (fun ε => g ε (hitBase (P.physicalChart i) w) a b)
      (fun ε => h ε (hitBase (P.physicalChart i) w) a b))
    (frame : ∀ a b, SameScalarJet N (fun ε => F ε (hitBase (P.physicalChart i) w) a b)
      (fun ε => G ε (hitBase (P.physicalChart i) w) a b)) :
    SameScalarJet N
      (fun ε => generationHilbertFrameSign i * hilbertForm (g ε) (F ε) P.physicalChart i w v)
      (fun ε => generationHilbertFrameSign i * hilbertForm (h ε) (G ε) P.physicalChart i w v) := by
  let c := P.physicalChart i
  have dir (a : Index) : SameScalarJet N (fun ε => canonDir (F ε) c w a)
      (fun ε => canonDir (G ε) c w a) :=
    (SameScalarJet.sum jetTrunc_finset_sum) ringJet fun b =>
      (frame a b).mul ringJet (SameScalarJet.const N (nullDir c (hitDir w) b))
  have covec (a : Index) : SameScalarJet N (fun ε => hilbertCovec (g ε) (F ε) c w a)
      (fun ε => hilbertCovec (h ε) (G ε) c w a) :=
    (SameScalarJet.sum jetTrunc_finset_sum) ringJet fun b => (dir b).mul ringJet (metric b a)
  have form : SameScalarJet N (fun ε => hilbertForm (g ε) (F ε) P.physicalChart i w v)
      (fun ε => hilbertForm (h ε) (G ε) P.physicalChart i w v) := by
    simp only [hilbertForm,sum_apply,smul_apply,smul_eq_mul]
    exact (SameScalarJet.sum jetTrunc_finset_sum) ringJet fun a =>
      (covec a).mul ringJet (SameScalarJet.const N (hitCoordCLM c a v))
  exact (SameScalarJet.const N (generationHilbertFrameSign i)).mul ringJet form

private abbrev HitPointAndTangent := (Fin 5 ⊕ Fin 5) → ℂ

private theorem movingPhysicalHilbertEvaluationJets (analyticAt_actualHilbertForm_joint : T_6_3_analytic_at_actual_hilbert_form_joint_type0) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (hitBase_analyticAt : T_6_3_hit_base_analytic_at) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum)
    (ringJet : T_6_jet_trunc_ring_hom) (comp : T_6_jet_multivariate_comp_vec)
    (residueJet : T_6_jet_trunc_residue) (N : ℕ) (P : GenerationPresentation) (i : K5Chart)
    (g h F G : ℂ → MetricField) (w y u v : ℂ → P9Pt)
    (aw : AnalyticAt ℂ w 0) (ay : AnalyticAt ℂ y 0)
    (au : AnalyticAt ℂ u 0) (av : AnalyticAt ℂ v 0)
    (samePoint : jetTruncVec N w = jetTruncVec N y)
    (sameTangent : jetTruncVec N u = jetTruncVec N v) :
    let x := hitBase (P.physicalChart i) (w 0)
    (∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => g t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => h t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => F t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => G t.1 t.2 a b) (0,x)) →
    (∀ᶠ x' in 𝓝 x, ∀ a b, jetTrunc N (fun t => g t x' a b) = jetTrunc N (fun t => h t x' a b) ∧
      jetTrunc N (fun t => F t x' a b) = jetTrunc N (fun t => G t x' a b)) →
    SameScalarJet N
      (fun ε => generationHilbertFrameSign i * hilbertForm (g ε) (F ε) P.physicalChart i (w ε) (u ε))
      (fun ε => generationHilbertFrameSign i * hilbertForm (h ε) (G ε) P.physicalChart i (y ε) (v ε)) := by
  intro x joint same
  let A : ℂ → HitPointAndTangent := fun ε => Sum.elim (w ε) (u ε)
  let B : ℂ → HitPointAndTangent := fun ε => Sum.elim (y ε) (v ε)
  let pos := fun q : HitPointAndTangent => fun j : Fin 5 => q (.inl j)
  let vec := fun q : HitPointAndTangent => fun j : Fin 5 => q (.inr j)
  let assemble (G₁ G₂ : ℂ → MetricField) (q : ℂ × HitPointAndTangent) (_ : Unit) :=
    generationHilbertFrameSign i * hilbertForm (G₁ q.1) (G₂ q.1) P.physicalChart i (pos q.2) (vec q.2)
  let L := assemble g F
  let R := assemble h G
  have analyticPair (a b : ℂ → P9Pt) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) :
      AnalyticAt ℂ (fun ε => (Sum.elim (a ε) (b ε) : HitPointAndTangent)) 0 := by
    apply AnalyticAt.pi
    intro j
    cases j with
    | inl k => exact (analyticAt_pi_iff.mp ha) k
    | inr k => exact (analyticAt_pi_iff.mp hb) k
  have aA : AnalyticAt ℂ A 0 := analyticPair w u aw au
  have aB : AnalyticAt ℂ B 0 := analyticPair y v ay av
  have sameStates : jetTruncVec N A = jetTruncVec N B := by
    funext j
    cases j with
    | inl k => exact congrFun samePoint k
    | inr k => exact congrFun sameTangent k
  have sameCenter : A 0 = B 0 := by
    funext j
    exact (residueJet N (fun ε => A ε j)).symm.trans
      ((congrArg (Amplitude.residue N) (congrFun sameStates j)).trans
        (residueJet N (fun ε => B ε j)))
  have aPos (q : HitPointAndTangent) : AnalyticAt ℂ pos q := by
    exact AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ⊕ Fin 5 => ℂ) (.inl j)).analyticAt q
  have aVec (q : HitPointAndTangent) : AnalyticAt ℂ vec q := by
    exact AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ⊕ Fin 5 => ℂ) (.inr j)).analyticAt q
  have outer (g' F' : ℂ → MetricField)
      (gA : ∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => g' t.1 t.2 a b) (0,x))
      (fA : ∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => F' t.1 t.2 a b) (0,x)) :
      AnalyticAt ℂ (assemble g' F') (0,A 0) := by
    let view := fun q : ℂ × HitPointAndTangent => (q.1,pos q.2)
    have hSnd : AnalyticAt ℂ (fun q : ℂ × HitPointAndTangent => q.2) (0,A 0) := analyticAt_snd
    have hp : AnalyticAt ℂ (fun q : ℂ × HitPointAndTangent => pos q.2) (0,A 0) :=
      (aPos (A 0)).comp (f := fun q : ℂ × HitPointAndTangent => q.2) (x := ((0 : ℂ),A 0)) hSnd
    have hv : AnalyticAt ℂ view (0,A 0) := analyticAt_fst.prod hp
    have hf := analyticAt_actualHilbertForm_joint P.physicalChart i g' F' (0,w 0) gA fA
    have hForm : AnalyticAt ℂ (fun q : ℂ × HitPointAndTangent =>
        hilbertForm (g' q.1) (F' q.1) P.physicalChart i (pos q.2)) (0,A 0) :=
      hf.comp (f := view) (x := (0,A 0)) hv
    have hVec : AnalyticAt ℂ (fun q : ℂ × HitPointAndTangent => vec q.2) (0,A 0) :=
      (aVec (A 0)).comp (f := fun q : ℂ × HitPointAndTangent => q.2) (x := ((0 : ℂ),A 0)) hSnd
    let eval := (ContinuousLinearMap.apply ℂ ℂ : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ) →L[ℂ] ℂ)
    have he := (eval.analyticAt_bilinear
      (vec (A 0),hilbertForm (g' 0) (F' 0) P.physicalChart i (pos (A 0)))).comp₂ hVec hForm
    exact AnalyticAt.pi fun _ => analyticAt_const.fun_mul he
  have aL : AnalyticAt ℂ L (0,A 0) :=
    outer g F (fun a b => (joint a b).1) (fun a b => (joint a b).2.2.1)
  have aR : AnalyticAt ℂ R (0,A 0) :=
    outer h G (fun a b => (joint a b).2.1) (fun a b => (joint a b).2.2.2)
  have nearSlice (A : ℂ → MetricField)
      (aA : ∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => A t.1 t.2 a b) (0,x)) :
      ∀ᶠ x' in 𝓝 x, ∀ a b, AnalyticAt ℂ (fun ε => A ε x' a b) 0 := by
    have ins : ContinuousAt (fun x' : Point => ((0 : ℂ),x')) x := continuousAt_const.prodMk continuousAt_id
    exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (ins.tendsto.eventually (aA a b).eventually_analyticAt).mono fun _ hz =>
        analyticAt_amplitude_slice hz
  let base := fun q : HitPointAndTangent => hitBase (P.physicalChart i) (pos q)
  have hBase : ContinuousAt base (A 0) :=
    (hitBase_analyticAt (P.physicalChart i) (w 0)).continuousAt.comp
      (f := pos) (x := A 0) (aPos (A 0)).continuousAt
  have sameOuter : ∀ᶠ q in 𝓝 (A 0),
      jetTruncVec N (fun ε => L (ε,q)) = jetTruncVec N (fun ε => R (ε,q)) := by
    have events := (nearSlice g (fun a b => (joint a b).1)).and
      ((nearSlice h (fun a b => (joint a b).2.1)).and
        ((nearSlice F (fun a b => (joint a b).2.2.1)).and
          ((nearSlice G (fun a b => (joint a b).2.2.2)).and same)))
    have he := hBase.tendsto.eventually events
    filter_upwards [he] with q hq
    funext j
    exact ((physicalHilbertEvaluationJets jetTrunc_finset_sum) ringJet N P i g h F G (pos q) (vec q)
      (fun a b => ⟨hq.1 a b,hq.2.1 a b,(hq.2.2.2.2 a b).1⟩)
      (fun a b => ⟨hq.2.2.1 a b,hq.2.2.2.1 a b,(hq.2.2.2.2 a b).2⟩)).2.2
  have val := comp (Fin 5 ⊕ Fin 5) Unit N L R A B aA aB aL aR sameOuter sameStates
  have aL' : AnalyticAt ℂ (fun ε => L (ε,A ε)) 0 :=
    aL.comp (f := fun ε : ℂ => (ε,A ε)) (x := (0 : ℂ)) (analyticAt_id.prod aA)
  have aR0 : AnalyticAt ℂ R (0,B 0) := by rw [← sameCenter]; exact aR
  have aR' : AnalyticAt ℂ (fun ε => R (ε,B ε)) 0 :=
    aR0.comp (f := fun ε : ℂ => (ε,B ε)) (x := (0 : ℂ)) (analyticAt_id.prod aB)
  exact ⟨analyticAt_pi_iff.mp aL' (),analyticAt_pi_iff.mp aR' (),congrFun val ()⟩

private theorem storedMultiplier_readout
    (P : GenerationPresentation) (i : K5Chart) (g F : ℂ → MetricField)
    (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ) (z : P9Pt) (hz : z ∈ D.chart i)
    (laws : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε)) :
    let M := fun (ε : ℂ) (w : P9Pt) => storedMoser (Y ε) i false w
    let u := PrescribedMoserField.basis 0
    let front := fun ε => Y ε (.moserMultiplier i false) z
    let back := fun ε => Y ε (.moserMultiplier i true) z
    (front =ᶠ[𝓝 (0 : ℂ)] fun ε =>
      generationHilbertFrameSign i * hilbertForm (g ε) (F ε) P.physicalChart i (M ε z)
        (fderiv ℂ (M ε) z u)) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ), front ε * back ε = 1 := by
  dsimp only
  have hPivot : k5AlphaCLM z (PrescribedMoserField.basis 0) = 1 := by
    simp [k5AlphaCLM,PrescribedMoserField.basis]
  refine ⟨?_,?_⟩
  · filter_upwards [laws] with ε law
    obtain ⟨_,_,h⟩ := law
    have read := (h i z hz).2.2.2.1 (PrescribedMoserField.basis 0)
    simpa only [hPivot,mul_one] using read.symm
  · filter_upwards [laws] with ε law
    obtain ⟨_,_,h⟩ := law
    exact (h i z hz).2.2.2.2.1

set_option maxHeartbeats 1400000 in
/-- Equal amplitude jets of the actual metric, radial frame, and stored
forward maps determine both stored contact multipliers through the same
order. The pulled-back Hilbert form is evaluated at the moving physical
endpoint using the spatial derivative of that very same forward map. -/
private theorem storedMoserMultiplierJets_of_metric_frame_and_forward (analyticAndJets_moserVariation : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_analytic_and_jets_moser_variation) (analyticAt_actualHilbertForm_joint : T_6_3_analytic_at_actual_hilbert_form_joint_type0) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (hitBase_analyticAt : T_6_3_hit_base_analytic_at) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (jetTrunc_finset_sum : T_6_jet_trunc_ring_hom → T_6_3_jet_trunc_finset_sum) (jetTrunc_reciprocal_mul_from_germ : T_6_jet_trunc_inv → T_6_3_jet_trunc_reciprocal_mul_from_germ)
    (ringJet : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (residueJet : T_6_jet_trunc_residue) (comp : T_6_jet_multivariate_comp_vec)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (N : ℕ) (P : GenerationPresentation) (i : K5Chart)
    (g h F G : ℂ → MetricField) (D E : GenerationDomains) (Y Z : ℂ → StoredRayTuple ℂ)
    (z : P9Pt) (hD : z ∈ D.chart i) (hE : z ∈ E.chart i)
    (givenY : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε))
    (givenZ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (hilbertForm (h ε) (G ε) P.physicalChart) E (Z ε)) :
    let M := fun q : ℂ × P9Pt => storedMoser (Y q.1) i false q.2
    let H := fun q : ℂ × P9Pt => storedMoser (Z q.1) i false q.2
    let x := hitBase (P.physicalChart i) (M (0,z))
    AnalyticAt ℂ M (0,z) → AnalyticAt ℂ H (0,z) →
    (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => M (ε,w)) = jetTruncVec N (fun ε => H (ε,w))) →
    (∀ a b, AnalyticAt ℂ (fun t : ℂ × Point => g t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => h t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => F t.1 t.2 a b) (0,x) ∧
      AnalyticAt ℂ (fun t : ℂ × Point => G t.1 t.2 a b) (0,x)) →
    (∀ᶠ x' in 𝓝 x, ∀ a b, jetTrunc N (fun t => g t x' a b) = jetTrunc N (fun t => h t x' a b) ∧
      jetTrunc N (fun t => F t x' a b) = jetTrunc N (fun t => G t x' a b)) →
    ∀ inv : Bool, jetTrunc N (fun ε => Y ε (.moserMultiplier i inv) z) =
      jetTrunc N (fun ε => Z ε (.moserMultiplier i inv) z) := by
  intro M H x hM hH sameForward analyticEntries sameEntries
  let u := PrescribedMoserField.basis 0
  let dM := fun ε => fderiv ℂ (fun w => M (ε,w)) z u
  let dH := fun ε => fderiv ℂ (fun w => H (ε,w)) z u
  obtain ⟨aM,aH,sameVariation⟩ := analyticAndJets_moserVariation commute reads basic N z u M H hM hH sameForward
  have pull := (movingPhysicalHilbertEvaluationJets analyticAt_actualHilbertForm_joint analyticAt_amplitude_slice hitBase_analyticAt jetTrunc_finset_sum) ringJet comp residueJet N P i g h F G
    (fun ε => M (ε,z)) (fun ε => H (ε,z)) dM dH
    (analyticAt_amplitude_slice hM) (analyticAt_amplitude_slice hH)
    aM aH sameForward.self_of_nhds sameVariation analyticEntries sameEntries
  let mf := fun ε => Y ε (.moserMultiplier i false) z
  let mg := fun ε => Z ε (.moserMultiplier i false) z
  let nf := fun ε => Y ε (.moserMultiplier i true) z
  let ng := fun ε => Z ε (.moserMultiplier i true) z
  obtain ⟨readY,unitY⟩ := storedMultiplier_readout P i g F D Y z hD givenY
  obtain ⟨readZ,unitZ⟩ := storedMultiplier_readout P i h G E Z z hE givenZ
  have aMf : AnalyticAt ℂ mf 0 := pull.1.congr readY.symm
  have aMg : AnalyticAt ℂ mg 0 := pull.2.1.congr readZ.symm
  have forwards : jetTrunc N mf = jetTrunc N mg :=
    (jetTrunc_congr_germ N readY).trans (pull.2.2.trans (jetTrunc_congr_germ N readZ).symm)
  have unitF := jetTrunc_reciprocal_mul_from_germ invJet N mf nf aMf unitY
  have unitG := jetTrunc_reciprocal_mul_from_germ invJet N mg ng aMg unitZ
  intro inv
  cases inv
  · exact forwards
  · change jetTrunc N nf = jetTrunc N ng
    calc
      jetTrunc N nf = jetTrunc N nf * (jetTrunc N ng * jetTrunc N mg) := by rw [unitG,mul_one]
      _ = (jetTrunc N nf * jetTrunc N mf) * jetTrunc N ng := by rw [forwards]; ac_rfl
      _ = jetTrunc N ng := by rw [unitF,one_mul]

/-- The card `T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward`. -/
theorem S_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward_v1
    (h1 : T_6_3_analytic_and_jets_moser_variation)
    (h2 : T_6_3_analytic_at_actual_hilbert_form_joint_type0)
    (h3 : T_6_3_analytic_at_amplitude_slice)
    (h4 : T_6_3_hit_base_analytic_at)
    (h5 : T_6_3_jet_trunc_congr_germ)
    (h6 : T_6_3_jet_trunc_finset_sum)
    (h7 : T_6_3_jet_trunc_reciprocal_mul_from_germ)
    (h8 : T_6_jet_trunc_ring_hom)
    (h9 : T_6_jet_trunc_inv)
    (h10 : T_6_jet_trunc_residue)
    (h11 : T_6_jet_multivariate_comp_vec)
    (h12 : T_6_amp_coeff_spatial_deriv)
    (h13 : T_6_jet_coeff_trunc_formula)
    (h14 : T_5_jet_coeff_basic) :
    T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward := by
  unfold T_6_3_stored_moser_multiplier_jets_of_metric_frame_and_forward
  intro N P i g h F G D E Y Z z hD hE givenY givenZ
  exact @storedMoserMultiplierJets_of_metric_frame_and_forward (fun _ _ _ => h1) h2 h3 h4 h5 (fun _ => h6) (fun _ => h7) h8 h9 h10 h11 h12 h13 h14 N P i g h F G D E Y Z z hD hE givenY givenZ

end ProjectiveTwistorEinsteinGerms.Cards
