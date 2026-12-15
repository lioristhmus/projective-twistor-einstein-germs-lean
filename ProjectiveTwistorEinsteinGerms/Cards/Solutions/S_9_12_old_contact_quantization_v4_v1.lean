module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_contact_quantization_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private def contactDoubleShape : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    let Q := fun p : H1PassiveParameterV1 k => opToCalibratedAffine (O p.1 p.2)
    let VY := h1RelativeContactOverlapV1 F.param Q
    let VOp := h4RelOldDoublePhaseV1 O F.param
    let Φ := h4RelOldDoubleMapV1 O
    (∀ i j, VOp i j = F.torsorParent i j) ∧
    (∀ i j, VOp i j = {u | u.2.2 0 ≠ 0 ∧ (u.1, f1PhaseToContact u.2) ∈ VY i j}) ∧
    (∀ i j, IsOpen (VOp i j) ∧ IsOpen (VY i j)) ∧
    (∀ i j, Set.MapsTo (Φ i j) (VOp i j) (VOp j i) ∧
      ∀ u ∈ VOp i j, Φ j i (Φ i j u) = u) ∧
    (∀ i j u, u ∈ VOp i j →
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (Bi Bj : Set P9Pt),
        let Ui := h4RelDoubleConeV1 Bi
        let Uj := h4RelDoubleConeV1 Bj
        IsOpen Ω ∧ u.1 ∈ Ω ∧ Ω ⊆ F.param ∧ IsOpen Bi ∧ IsOpen Bj ∧
        IsOpen Ui ∧ f1IsConic Ui ∧ u.2 ∈ Ui ∧
        IsOpen Uj ∧ f1IsConic Uj ∧ (Φ i j u).2 ∈ Uj ∧
        Ω ×ˢ Ui ⊆ VOp i j ∧ Ω ×ˢ Uj ⊆ VOp j i ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).phiY i j p.2)
          (Ω ×ˢ Bi) ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).phiY j i p.2)
          (Ω ×ˢ Bj))

open Filter
open scoped Topology Matrix

private theorem h4Rdb_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h4Rdb_reconstruct {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem h4Rdb_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem h4Rdb_project_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4Rdb_unit_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem h4Rdb_project_an (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h4Rdb_cone_open {B : Set P9Pt} (hB : IsOpen B) :
    IsOpen (h4RelDoubleConeV1 B) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((h4Rdb_project_an q hq.1).continuousAt.eventually (hB.mem_nhds hq.2))

private theorem h4Rdb_cone_conic (B : Set P9Pt) : f1IsConic (h4RelDoubleConeV1 B) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (h4Rdb_project_scale q c hc).symm ▸ hq.2⟩

private theorem h4Rdb_lite_inverse {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hSec : q.2 0 ≠ 0 := (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq)
  let y := f1PhaseToContact q
  have hy : y ∈ O.OY i j := (hO.2.2.2.2.2.1 i j).1 hq
  have hz : O.phiY i j y ∈ O.OY j i := hA.2.2.2.2.1 i j hy
  have hInv := hA.2.2.2.2.2.1 i j y hy
  have hMul := hC.1.2.2 i j i y hy hz
  rw [hC.1.2.1 i y ((hA.2.1 i j).2 hy)] at hMul
  have hc := right_ne_zero_of_mul_eq_one hMul
  have hcInv := eq_inv_of_mul_eq_one_left hMul
  let t := (O.cY i j y)⁻¹ * q.2 0
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hc) hSec
  have hForward : f1ContactSymplect (O.phiY i j) (O.cY i j) q =
      f1ContactToPhase (O.phiY i j y) t := rfl
  have hSlot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [hForward]
  simp only [f1ContactSymplect, h4Rdb_project _ ht, hSlot, hInv, hcInv, inv_inv]
  change f1ContactToPhase y (O.cY i j y * ((O.cY i j y)⁻¹ * q.2 0)) = q
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact h4Rdb_reconstruct hSec

private theorem contactDouble :
    contactDoubleShape := by
  intro k ι V E U C α β fi fv fe fu fc fa fb a Tin R D L O sites F
  dsimp only
  let Q := fun p : H1PassiveParameterV1 k => opToCalibratedAffine (O p.1 p.2)
  let VY := h1RelativeContactOverlapV1 F.param Q
  let VOp := h4RelOldDoublePhaseV1 O F.param
  let Φ := h4RelOldDoubleMapV1 O
  have hFib (p : H1PassiveParameterV1 k) (hp : p ∈ F.param) :
      IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) :=
    F.base.fibre p (F.param_subset hp)
  have hSat (i j : ι) (p : H1PassiveParameterV1 k) (q : F1PhasePt)
      (hq : q.2 0 ≠ 0) (hY : (p, f1PhaseToContact q) ∈ VY i j) :
      (p,q) ∈ F.torsorParent i j := by
    obtain ⟨t, ht, hpt⟩ := F.torsorParent_covers i j (p, f1PhaseToContact q) hY
    have hh := F.torsorParent_conic i j p _ hpt (q.2 0 / t) (div_ne_zero hq ht)
    change (p, ((f1ContactToPhase (f1PhaseToContact q) t).1,
      (q.2 0 / t) • (f1ContactToPhase (f1PhaseToContact q) t).2)) ∈ F.torsorParent i j at hh
    rwa [h4Rdb_lift_scale, div_mul_cancel₀ _ ht, h4Rdb_reconstruct hq] at hh
  have hRead (i j : ι) (u : H1PassiveParameterV1 k × F1PhasePt) (hu : u ∈ VOp i j) :
      u.2.2 0 ≠ 0 ∧ (u.1, f1PhaseToContact u.2) ∈ VY i j := by
    obtain ⟨hp, hq⟩ := hu
    have h := hFib u.1 hp
    exact ⟨(h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hq),
      hp, (h.2.2.2.2.2.1 i j).1 hq⟩
  have hParent (i j : ι) : VOp i j = F.torsorParent i j := by
    ext u
    constructor
    · intro hu
      exact hSat i j u.1 u.2 (hRead i j u hu).1 (hRead i j u hu).2
    · exact F.torsorParent_actual i j u
  have hExact (i j : ι) :
      VOp i j = {u | u.2.2 0 ≠ 0 ∧ (u.1, f1PhaseToContact u.2) ∈ VY i j} := by
    ext u
    constructor
    · exact hRead i j u
    · intro hu
      exact F.torsorParent_actual i j u (hSat i j u.1 u.2 hu.1 hu.2)
  have hOpen (i j : ι) : IsOpen (VOp i j) ∧ IsOpen (VY i j) := by
    refine ⟨(hParent i j).symm ▸ F.torsorParent_open i j, ?_⟩
    have hEq : VY i j =
        (fun z : H1PassiveParameterV1 k × P9Pt => (z.1, f1ContactToPhase z.2 1)) ⁻¹'
          F.torsorParent i j := by
      ext z
      change z ∈ VY i j ↔ (z.1, f1ContactToPhase z.2 1) ∈ F.torsorParent i j
      rw [← hParent i j, hExact i j]
      simp only [Set.mem_ofPred_eq, h4Rdb_project _ one_ne_zero]
      exact ⟨fun h => ⟨one_ne_zero, h⟩, And.right⟩
    rw [hEq]
    exact (F.torsorParent_open i j).preimage
      (continuous_fst.prodMk (h4Rdb_unit_cont.comp continuous_snd))
  have hGeom (i j : ι) : Set.MapsTo (Φ i j) (VOp i j) (VOp j i) ∧
      ∀ u ∈ VOp i j, Φ j i (Φ i j u) = u := by
    constructor
    · intro u hu
      obtain ⟨hp, hq⟩ := hu
      exact ⟨hp, ((hFib u.1 hp).2.2.2.2.2.1 i j).2 hq⟩
    · intro u hu
      obtain ⟨hp, hq⟩ := hu
      exact Prod.ext rfl (h4Rdb_lite_inverse (hFib u.1 hp) i j hq)
  refine ⟨hParent, hExact, hOpen, hGeom, ?_⟩
  intro i j u hu
  let v := Φ i j u
  have hv : v ∈ VOp j i := (hGeom i j).1 hu
  obtain ⟨A, Bi, hAo, hBio, hpA, hyi, hAi⟩ :=
    isOpen_prod_iff.mp (hOpen i j).2 u.1 (f1PhaseToContact u.2) (hRead i j u hu).2
  obtain ⟨B, Bj, hBo, hBjo, hpB, hyj, hBj⟩ :=
    isOpen_prod_iff.mp (hOpen j i).2 v.1 (f1PhaseToContact v.2) (hRead j i v hv).2
  refine ⟨A ∩ B, Bi, Bj, hAo.inter hBo, ⟨hpA, hpB⟩, ?_, hBio, hBjo,
    h4Rdb_cone_open hBio, h4Rdb_cone_conic Bi, ⟨(hRead i j u hu).1, hyi⟩,
    h4Rdb_cone_open hBjo, h4Rdb_cone_conic Bj, ⟨(hRead j i v hv).1, hyj⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (hAi (show (p, f1PhaseToContact u.2) ∈ A ×ˢ Bi from ⟨hp.1, hyi⟩)).1
  · rintro ⟨p,q⟩ h
    change (p,q) ∈ VOp i j
    rw [hExact i j]
    exact ⟨h.2.1, hAi ⟨h.1.1, h.2.2⟩⟩
  · rintro ⟨p,q⟩ h
    change (p,q) ∈ VOp j i
    rw [hExact j i]
    exact ⟨h.2.1, hBj ⟨h.1.2, h.2.2⟩⟩
  · exact (F.transition_an i j).mono (fun _ h => hAi ⟨h.1.1, h.2⟩)
  · exact (F.transition_an j i).mono (fun _ h => hBj ⟨h.1.2, h.2⟩)

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

private theorem iqPhaseRead (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem iqPhaseReconstruct {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase])
    (funext fun i => by
      fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel₀ _ hq])

private theorem iqContactNorm (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  simp only [max_assoc]
  congr 1
  ac_rfl

private theorem iqContactDist (y z : P9Pt) : ‖p9ToH2Pt y - p9ToH2Pt z‖ = dist y z := by
  have h : p9ToH2Pt (y - z) = p9ToH2Pt y - p9ToH2Pt z :=
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl))
  rw [← h, iqContactNorm, dist_eq_norm]

private theorem iqFibreAtlas {ι : Type} {l : ℂ} {O : IndependentOperatorTuple ι}
    (hF : IsIndependentOperatorObjectV2 l O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  hF.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1

private theorem iqFibreContactLaw {ι : Type} {l : ℂ} {O : IndependentOperatorTuple ι}
    (hF : IsIndependentOperatorObjectV2 l O) (i j : ι)
    (y : P9Pt) (hy : y ∈ O.OY i j) (v : P9Pt) :
    p81ContactForm (O.phiY i j y) (fderiv ℂ (O.phiY i j) y v) =
      O.cY i j y * p81ContactForm y v := by
  have hA := iqFibreAtlas hF
  have hDarb := hF.2.2.2.1
  have hCont := hF.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  calc
    p81ContactForm (O.phiY i j y) (fderiv ℂ (O.phiY i j) y v) =
        O.alphaY j (O.phiY i j y) (fderiv ℂ (O.phiY i j) y v) :=
      (hDarb j _ ((hA.2.1 j i).2 (hA.2.2.2.2.1 i j hy)) _).symm
    _ = O.cY i j y * O.alphaY i y v := hCont.2.2.2.2 i j y hy v
    _ = O.cY i j y * p81ContactForm y v :=
      congrArg (fun z => O.cY i j y * z) (hDarb i y ((hA.2.1 i j).2 hy) v)

private theorem iqParentTube {P : Type} {Ω : Set P} {W : Set (P × P9Pt)}
    {U : Set F1PhasePt} {G : Set (P × F1PhasePt)}
    (y₀ : P9Pt) (r₀ : ℝ)
    (hFoot : Ω ×ˢ Metric.ball y₀ r₀ ⊆ W) (hTube : U ⊆ h2ConicTube (p9ToH2Pt y₀) r₀)
    (hLift : ∀ u ∈ W, ∀ v : ℂ, v ≠ 0 → (u.1, f1ContactToPhase u.2 v) ∈ G) :
    Ω ×ˢ U ⊆ G := by
  rintro ⟨p, q⟩ hu
  have hq : q ∈ h2ConicTube (p9ToH2Pt y₀) r₀ := hTube hu.2
  have hy : f1PhaseToContact q ∈ Metric.ball y₀ r₀ := by
    rw [Metric.mem_ball, ← iqContactDist]
    exact hq.2
  have hpq : (p, f1PhaseToContact q) ∈ Ω ×ˢ Metric.ball y₀ r₀ := ⟨hu.1, hy⟩
  have hq0 : q.2 0 ≠ 0 := hq.1
  have hlifted : (p, f1ContactToPhase (f1PhaseToContact q) (q.2 0)) ∈ G :=
    hLift (p, f1PhaseToContact q) (hFoot hpq) (q.2 0) hq0
  rw [iqPhaseReconstruct hq0] at hlifted
  exact hlifted

private theorem iqTubeLift {y y₀ : P9Pt} {r₀ : ℝ} {v : ℂ} (hv : v ≠ 0)
    (hy : y ∈ Metric.ball y₀ r₀) : f1ContactToPhase y v ∈ h2ConicTube (p9ToH2Pt y₀) r₀ := by
  refine ⟨hv, ?_⟩
  rw [iqPhaseRead _ hv, iqContactDist]
  exact hy

/-- Restrict the existing local quantizer's same pair on the retained product windows. -/
private theorem iqCloseJointPatch {k : ℕ}
    (hLocal : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    {Ω Ω₀ : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k} {r₀ : ℝ}
    {yi yj : H1PassiveParameterV1 k → P9Pt}
    {f g : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ}
    {Wi Wj : Set (H1PassiveParameterV1 k × P9Pt)}
    {Gi Gj : Set (H1PassiveParameterV1 k × F1PhasePt)}
    (h₀Ω : Ω₀ ⊆ Ω) (hO₀ : IsOpen Ω₀) (hp₁ : p₀ ∈ Ω₀) (hr₀ : 0 < r₀)
    (hRead : ∀ p ∈ Ω, f p (yi p) = yj p)
    (hyi : ContinuousAt yi p₀) (hyj : ContinuousAt yj p₀)
    (hWi₀ : Ω₀ ×ˢ Metric.ball (yi p₀) r₀ ⊆ Wi)
    (hWj₀ : Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀ ⊆ Wj)
    (hGi : ∀ u ∈ Wi, ∀ v : ℂ, v ≠ 0 → (u.1, f1ContactToPhase u.2 v) ∈ Gi)
    (hGj : ∀ u ∈ Wj, ∀ v : ℂ, v ≠ 0 → (u.1, f1ContactToPhase u.2 v) ∈ Gj)
    (hΦ : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × P9Pt => f u.1 u.2)
      (Ω₀ ×ˢ Metric.ball (yi p₀) r₀))
    (hΨ : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × P9Pt => g u.1 u.2)
      (Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀))
    (hC : AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × P9Pt => c u.1 u.2)
      (Ω₀ ×ˢ Metric.ball (yi p₀) r₀))
    (hc₀ : c p₀ (yi p₀) ≠ 0)
    (hLaw : ∀ p ∈ Ω₀, ∀ y ∈ Metric.ball (yi p₀) r₀, ∀ v : P9Pt,
      p81ContactForm (f p y) (fderiv ℂ (f p) y v) = c p y * p81ContactForm y v)
    (hInvI : ∀ᶠ u : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, yi p₀), g u.1 (f u.1 u.2) = u.2)
    (hInvJ : ∀ᶠ u : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, f p₀ (yi p₀)),
      f u.1 (g u.1 u.2) = u.2) :
    let P := H1PassiveParameterV1 k
    let Φ (p : P) := f1ContactSymplect (f p) (c p)
    let Ψ (p : P) := f1ContactSymplect (g p) (fun y => (c p (g p y))⁻¹)
    ∃ (Ωq Ω' : Set P) (Us Ut Ur Ui : Set F1PhasePt) (kQ kInv : P → F1ZSym → F1ZSym),
      IsOpen Ωq ∧ Ωq ⊆ Ω ∧ IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ωq ∧
      IsOpen Us ∧ f1IsConic Us ∧ Us ⊆ f1ConicSector ∧ IsOpen Ut ∧ f1IsConic Ut ∧
      IsOpen Ur ∧ f1IsConic Ur ∧ IsOpen Ui ∧ f1IsConic Ui ∧ Ur ⊆ Us ∧ Ui ⊆ Ut ∧
      Ω' ×ˢ Ut ⊆ Gi ∧ Ω' ×ˢ Us ⊆ Gj ∧
      (∀ p ∈ Ω', f p (yi p) = yj p ∧
        ∀ v : ℂ, v ≠ 0 → f1ContactToPhase (yi p) v ∈ Ui ∧ f1ContactToPhase (yj p) v ∈ Ur) ∧
      (∀ p ∈ Ω', MapsTo (Φ p) Ut Us ∧ MapsTo (Ψ p) Ur Ut ∧ MapsTo (Φ p) Ui Ur ∧
        f1IsSheafLocalOpMap Us Ut (kQ p) (Φ p) ∧
        f1IsSheafLocalOpMap Ut Ur (kInv p) (Ψ p)) ∧
      (∀ p ∈ Ω', ∀ Vt Vr Vi : Set F1PhasePt,
        IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
        IsOpen Vr → f1IsConic Vr → Vr ⊆ Ur →
        IsOpen Vi → f1IsConic Vi → Vi ⊆ Ui → Vi ⊆ Vt →
        MapsTo (Ψ p) Vr Vt → MapsTo (Φ p) Vi Vr →
        ∀ m A, f1ZIsAnalytic m Vt A → f1ZEqOn Vi (kQ p (kInv p A)) A) ∧
      (∀ p ∈ Ω', ∀ z₀ ∈ Ur, Φ p (Ψ p z₀) = z₀) ∧
      (∀ (Ω₁ : Set P) (Vs Vt : Set F1PhasePt) (m : ℤ) (A : P → F1ZSym),
        IsOpen Ω₁ → Ω₁ ⊆ Ωq →
        IsOpen Vs → f1IsConic Vs → Vs ⊆ Us →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
        (∀ p ∈ Ω₁, MapsTo (Φ p) Vt Vs) →
        f4FamilyIsAnalytic m Ω₁ Vs A →
        f4FamilyIsAnalytic m Ω₁ Vt (fun p => kQ p (A p))) ∧
      ∀ (Ω₁ : Set P) (Vt Vr : Set F1PhasePt) (m : ℤ) (A : P → F1ZSym),
        IsOpen Ω₁ → Ω₁ ⊆ Ωq →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ Ut →
        IsOpen Vr → f1IsConic Vr → Vr ⊆ Ur →
        (∀ p ∈ Ω₁, MapsTo (Ψ p) Vr Vt) →
        f4FamilyIsAnalytic m Ω₁ Vt A →
        f4FamilyIsAnalytic m Ω₁ Vr (fun p => kInv p (A p)) := by
  intro P Φ Ψ
  obtain ⟨Ωq, ri', rj', Us, Ut, Ur, Ui, kQ, kInv, hq⟩ :=
    hLocal.2.2.2.1 Ω₀ p₀ (yi p₀) r₀ f g c hO₀ hp₁ hr₀ hΦ hΨ hC hc₀ hLaw hInvI hInvJ
  rcases hq with ⟨hQo, hq0, hqsub, hri', hri'le, hrj', hrj'le,
    hUso, hUsc, hUsTube, hUto, hUtc, hUtTube, hUro, hUrc, hUrTube, hUrU,
    hUio, hUic, hUiTube, hUiU, hMap, hInvMap, hInMap, _, hPhaseInv, hK, hKi, _, hRightInv, hAn, hInvAn⟩
  let Sa := Ωq ∩ yi ⁻¹' Metric.ball (yi p₀) ri' ∩
    yj ⁻¹' Metric.ball (f p₀ (yi p₀)) rj'
  have hiNear : yi ⁻¹' Metric.ball (yi p₀) ri' ∈ 𝓝 p₀ :=
    hyi.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hri'))
  have hjNear : yj ⁻¹' Metric.ball (f p₀ (yi p₀)) rj' ∈ 𝓝 p₀ := by
    rw [hRead p₀ (h₀Ω hp₁)]
    exact hyj.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrj'))
  have hSa : Sa ∈ 𝓝 p₀ := inter_mem (inter_mem (hQo.mem_nhds hq0) hiNear) hjNear
  obtain ⟨Ω', hsub, hO', hp'⟩ := mem_nhds_iff.mp hSa
  have h'Q : Ω' ⊆ Ωq := fun _ hp => (hsub hp).1.1
  have h'₀ : Ω' ⊆ Ω₀ := h'Q.trans hqsub
  have hWi' : Ω' ×ˢ Metric.ball (yi p₀) r₀ ⊆ Wi :=
    fun _ hu => hWi₀ ⟨h'₀ hu.1, hu.2⟩
  have hWj' : Ω' ×ˢ Metric.ball (f p₀ (yi p₀)) r₀ ⊆ Wj :=
    fun _ hu => hWj₀ ⟨h'₀ hu.1, hu.2⟩
  have hParentI : Ω' ×ˢ Ut ⊆ Gi := iqParentTube (yi p₀) r₀ hWi' hUtTube hGi
  have hParentJ : Ω' ×ˢ Us ⊆ Gj := iqParentTube (f p₀ (yi p₀)) r₀ hWj' hUsTube hGj
  have hUsSector : Us ⊆ f1ConicSector := fun _ h => (hUsTube h).1
  have hPhaseInv' : ∀ p ∈ Ω', ∀ z₀ ∈ Ur, Φ p (Ψ p z₀) = z₀ :=
    fun p hp => hPhaseInv p (h'Q hp)
  refine ⟨Ωq, Ω', Us, Ut, Ur, Ui, kQ, kInv, hQo, hqsub.trans h₀Ω, hO', hp', h'Q,
    hUso, hUsc, hUsSector, hUto, hUtc, hUro, hUrc, hUio, hUic, hUrU, hUiU,
    hParentI, hParentJ, ?_, ?_, ?_, hPhaseInv', hAn, hInvAn⟩
  · intro p hp
    refine ⟨hRead p (h₀Ω (hqsub (h'Q hp))), ?_⟩
    intro v hv
    have hiBall : yi p ∈ Metric.ball (yi p₀) ri' := (hsub hp).1.2
    have hjBall : yj p ∈ Metric.ball (f p₀ (yi p₀)) rj' := (hsub hp).2
    exact ⟨hUiTube (iqTubeLift hv hiBall), hUrTube (iqTubeLift hv hjBall)⟩
  · intro p hp
    exact ⟨hMap p (h'Q hp), hInvMap p (h'Q hp), hInMap p (h'Q hp), hK p (h'Q hp), hKi p (h'Q hp)⟩
  · intro p hp
    exact hRightInv p (h'Q hp)

theorem S_9_12_old_contact_quantization_v4_v1
    (hLocal : T_h_4c2d_lorentz_family_schwarz_and_op_quant_primitives_v1_projective_v1)
    (hPhase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1) :
    T_9_12_old_contact_quantization_v4 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P i j Ω p₀ y₀
    hΩ hp₀ Q Y hOldI f g c Φ Ψ yi yj Wi Wj hWi hWj hi₀ hj₀ Gi Gj
  have hDb := contactDouble F
  have hPh := hPhase F
  have hYo (b d : ι) : IsOpen (Y b d) := (hDb.2.2.1 b d).2
  have hFib (p : P) (hp : p ∈ F.param) : IsIndependentOperatorObjectV2 (L p.1 p.2) (Q p) :=
    F.base.fibre p (F.param_subset hp)
  have hAt (p : P) (hp : p ∈ F.param) : IsHoloAtlas 5 (Q p).UY (Q p).OY (Q p).phiY :=
    iqFibreAtlas (hFib p hp)
  have hOldJ : (p₀, yj p₀) ∈ Y j i :=
    ⟨hOldI.1, (hAt p₀ hOldI.1).2.2.2.2.1 i j hOldI.2⟩
  have hyi : ContinuousAt yi p₀ := continuousAt_const
  have hPair : ContinuousAt (fun μ : P => (μ,y₀)) p₀ :=
    (continuousAt_id : ContinuousAt (id : P → P) p₀).prodMk
      (continuousAt_const : ContinuousAt (fun _ : P => y₀) p₀)
  have hyj : ContinuousAt yj p₀ :=
    ((F.transition_an i j) (p₀, y₀) hOldI).continuousAt.comp_of_eq hPair rfl
  have hGi : ∀ u ∈ Y i j ∩ Wi, ∀ v : ℂ, v ≠ 0 →
      (u.1, f1ContactToPhase u.2 v) ∈ Gi := by
    intro u hu v hv
    have hPr : f1PhaseToContact (f1ContactToPhase u.2 v) = u.2 := iqPhaseRead _ hv
    refine ⟨?_, ?_⟩
    · rw [hDb.2.1 i j]
      exact ⟨hv, by simpa only [hPr, Prod.eta] using hu.1⟩
    · simpa only [hPr, Prod.eta] using hu.2
  have hGj : ∀ u ∈ Y j i ∩ Wj, ∀ v : ℂ, v ≠ 0 →
      (u.1, f1ContactToPhase u.2 v) ∈ Gj := by
    intro u hu v hv
    have hPr : f1PhaseToContact (f1ContactToPhase u.2 v) = u.2 := iqPhaseRead _ hv
    refine ⟨?_, ?_⟩
    · rw [hDb.2.1 j i]
      exact ⟨hv, by simpa only [hPr, Prod.eta] using hu.1⟩
    · simpa only [hPr, Prod.eta] using hu.2
  let Si := (Y i j ∩ Wi) ∩ (Ω ×ˢ (univ : Set P9Pt))
  let Sj := (Y j i ∩ Wj) ∩ (Ω ×ˢ (univ : Set P9Pt))
  have hSio : IsOpen Si := ((hYo i j).inter hWi).inter (hΩ.prod isOpen_univ)
  have hSjo : IsOpen Sj := ((hYo j i).inter hWj).inter (hΩ.prod isOpen_univ)
  obtain ⟨Pi₀, Bi, hPio, hBio, hpi, hbi, hiAll⟩ :=
    isOpen_prod_iff.mp hSio p₀ (yi p₀) ⟨⟨hOldI, hi₀⟩, hp₀, trivial⟩
  obtain ⟨Pj₀, Bj, hPjo, hBjo, hpj, hbj, hjAll⟩ :=
    isOpen_prod_iff.mp hSjo p₀ (yj p₀) ⟨⟨hOldJ, hj₀⟩, hp₀, trivial⟩
  obtain ⟨ri, hri, hBi⟩ := Metric.isOpen_iff.mp hBio (yi p₀) hbi
  obtain ⟨rj, hrj, hBj⟩ := Metric.isOpen_iff.mp hBjo (yj p₀) hbj
  let Ω₀ := Pi₀ ∩ Pj₀
  let r₀ := min ri rj
  have hO₀ : IsOpen Ω₀ := hPio.inter hPjo
  have hp₁ : p₀ ∈ Ω₀ := ⟨hpi, hpj⟩
  have hr₀ : 0 < r₀ := lt_min hri hrj
  have hIA : Ω₀ ×ˢ Metric.ball (yi p₀) r₀ ⊆ Si :=
    fun _ hu => hiAll ⟨hu.1.1, hBi (Metric.ball_subset_ball (min_le_left _ _) hu.2)⟩
  have hJA : Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀ ⊆ Sj :=
    fun _ hu => hjAll ⟨hu.1.2, hBj (Metric.ball_subset_ball (min_le_right _ _) hu.2)⟩
  have h₀Ω : Ω₀ ⊆ Ω := by
    intro μ hμ
    have hPair : (μ, yi p₀) ∈ Pi₀ ×ˢ Bi := ⟨hμ.1, hbi⟩
    exact (hiAll hPair).2.1
  have hΦ : AnalyticOnNhd ℂ (fun u : P × P9Pt => f u.1 u.2) (Ω₀ ×ˢ Metric.ball (yi p₀) r₀) :=
    (F.transition_an i j).mono (fun _ h => (hIA h).1.1)
  have hΨ : AnalyticOnNhd ℂ (fun u : P × P9Pt => g u.1 u.2) (Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀) :=
    (F.transition_an j i).mono (fun _ h => (hJA h).1.1)
  have hC : AnalyticOnNhd ℂ (fun u : P × P9Pt => c u.1 u.2) (Ω₀ ×ˢ Metric.ball (yi p₀) r₀) :=
    (hPh.2.1 i j).mono (fun _ h => (hIA h).1.1)
  have hc₀ : c p₀ (yi p₀) ≠ 0 := (hPh.1 i j (p₀, yi p₀) hOldI).2
  have hLaw (p : P) (hp : p ∈ Ω₀) (y : P9Pt) (hy : y ∈ Metric.ball (yi p₀) r₀)
      (v : P9Pt) : p81ContactForm (f p y) (fderiv ℂ (f p) y v) = c p y * p81ContactForm y v := by
    have hY : (p,y) ∈ Y i j := (hIA ⟨hp,hy⟩).1.1
    exact iqFibreContactLaw (hFib p hY.1) i j y hY.2 v
  have hProdI : Ω₀ ×ˢ Metric.ball (yi p₀) r₀ ∈ 𝓝 (p₀, yi p₀) :=
    IsOpen.mem_nhds (hO₀.prod Metric.isOpen_ball) ⟨hp₁, Metric.mem_ball_self hr₀⟩
  have hProdJ : Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀ ∈ 𝓝 (p₀, f p₀ (yi p₀)) :=
    IsOpen.mem_nhds (hO₀.prod Metric.isOpen_ball) ⟨hp₁, Metric.mem_ball_self hr₀⟩
  have hInvI : ∀ᶠ u : P × P9Pt in 𝓝 (p₀, yi p₀), g u.1 (f u.1 u.2) = u.2 :=
    Filter.Eventually.mono hProdI fun u hu =>
      let hy := (hIA hu).1.1
      (hAt u.1 hy.1).2.2.2.2.2.1 i j u.2 hy.2
  have hInvJ : ∀ᶠ u : P × P9Pt in 𝓝 (p₀, f p₀ (yi p₀)), f u.1 (g u.1 u.2) = u.2 :=
    Filter.Eventually.mono hProdJ fun u hu =>
      let hy := (hJA hu).1.1
      (hAt u.1 hy.1).2.2.2.2.2.1 j i u.2 hy.2
  have hWi₀ : Ω₀ ×ˢ Metric.ball (yi p₀) r₀ ⊆ Y i j ∩ Wi := fun _ hu => (hIA hu).1
  have hWj₀ : Ω₀ ×ˢ Metric.ball (f p₀ (yi p₀)) r₀ ⊆ Y j i ∩ Wj := fun _ hu => (hJA hu).1
  have hRead : ∀ p ∈ Ω, f p (yi p) = yj p := fun _ _ => rfl
  exact iqCloseJointPatch hLocal (Ω := Ω) (Ω₀ := Ω₀) (p₀ := p₀) (r₀ := r₀)
    (yi := yi) (yj := yj) (f := f) (g := g) (c := c) (Wi := Y i j ∩ Wi) (Wj := Y j i ∩ Wj) (Gi := Gi) (Gj := Gj)
    h₀Ω hO₀ hp₁ hr₀ hRead hyi hyj hWi₀ hWj₀ hGi hGj hΦ hΨ hC hc₀ hLaw hInvI hInvJ

end ProjectiveTwistorEinsteinGerms.Cards
end
