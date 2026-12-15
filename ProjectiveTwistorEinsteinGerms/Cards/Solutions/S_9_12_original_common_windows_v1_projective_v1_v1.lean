module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_common_windows_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_root_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_rooted_relative_transversal_v1_projective_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_triangle_windows_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pulled_original_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_relative_actual_double_buffer_v1.
section
set_option autoImplicit false
/-- Actual relative double phase overlaps are open and are exactly the full
nonzero conifications of the actual relative contact overlaps. Old phase maps
in the two directions are literal inverses. At every retained double point
one gets a common parameter neighborhood, with positive and opposite conic
windows in the original double domains. This has no triple or operator-output
analyticity claim. -/
private def T_h_4c2d_relative_actual_double_buffer_v1_projective_v1 : Prop :=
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
end

-- Proof adapted from S_h_4c2d_relative_actual_double_buffer_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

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

private theorem S_h_4c2d_relative_actual_double_buffer_v1_projective_v1_v1 :
    T_h_4c2d_relative_actual_double_buffer_v1_projective_v1 := by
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


end ProjectiveStep0
end

-- Local proposition from T_9_12_original_multiple_interiors_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1 and H.4 on the original moving family. Start with retained roots
in the same sky direction. The only extra domain test is on the old
incidences near this one, at scale one and when the indicated charts
are active. The quadruple test alone suffices for all four faces.
Each face has its three actual operator tags and relative interior at
the specified phase. The fourth face starts at the image in chart j. -/
private def T_9_12_original_multiple_interiors_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ),
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let p := s.1
    let idx := F.base.rootAtlas.index
    let i := idx c
    let σ := (Q p).modPatch i
    let root (d : α) :=
      let τ := (Q p).modPatch (idx d)
      (s,h912OldAngleV1 σ τ q) ∈ F.base.rootCore d ∧
      (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)
    let r₀ : H1PassiveParameterV1 k × MPt × ℂ × ℂ := (p,s.2,q 0,q 1)
    let sky (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      (Q r.1).Q r.2.1 σ.1 σ.2 r.2.2
    let active (j : ι) (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      AtlasInChart (Q r.1).OY (sky r) j
    let y (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      atlasCoord (Q r.1).phiY (sky r) i
    let Φ (i j : ι) := f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    let tag (i j : ι) (x : F1PhasePt) :=
      ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
        p ∈ (F.base.opParent b).param ∧ x ∈ (F.base.opParent b).U_i
    let face (i j l : ι) (x : F1PhasePt) :=
      x ∈ f1ConicSector ∧
      (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
        u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i j l} ∧
      tag i j x ∧ tag j l (Φ i j x) ∧ tag i l x ∧ Φ j l (Φ i j x) = Φ i l x
    (s,q) ∈ F.base.rootCore c →
    ∀ (d e : α), root d → root e → ∀ t : ℂ, t ≠ 0 →
      let j := idx d
      let l := idx e
      let x := f1ContactToPhase (y r₀) t
      p ∈ F.param ∧
      ((∀ᶠ r in 𝓝 r₀, active i r → active j r → active l r →
          f1ContactToPhase (y r) 1 ∈ (Q r.1).O3Op i j l) →
        face i j l x) ∧
      ∀ f : α, root f →
        let n := idx f
        (∀ᶠ r in 𝓝 r₀, active i r → active j r → active l r → active n r →
          f1ContactToPhase (y r) 1 ∈ (Q r.1).O4Op i j l n) →
        (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
          u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O4Op i j l n} ∧
        face i j l x ∧ face i l n x ∧ face i j n x ∧ face j l n (Φ i j x) ∧
        ∃ (B : Set (H1PassiveParameterV1 k)) (W : Set F1PhasePt),
          IsOpen B ∧ p ∈ B ∧ B ⊆ F.param ∧ IsOpen W ∧ f1IsConic W ∧ x ∈ W ∧
          ∀ u ∈ B, W ⊆ (Q u).O4Op i j l n
end

-- Proof adapted from S_9_12_original_multiple_interiors_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- The elementary phase formulas follow the old triangle proof.
private theorem mtag_reconstruct {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by
      fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem mtag_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem mtag_project_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem mtag_project_an (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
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

private theorem mtag_cone_open {B : Set P9Pt} (hB : IsOpen B) :
    IsOpen (h4RelDoubleConeV1 B) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((mtag_project_an q hq.1).continuousAt.eventually (hB.mem_nhds hq.2))

private theorem mtag_cone_conic (B : Set P9Pt) : f1IsConic (h4RelDoubleConeV1 B) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (mtag_project_scale q c hc).symm ▸ hq.2⟩

private theorem mtag_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem mtag_classical {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 Λ O) (i j l : ι) (q : F1PhasePt)
    (hq : q ∈ O.O3Op i j l) :
    f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i l) (O.cY i l) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  let y := f1PhaseToContact q
  let t := (O.cY i j y)⁻¹ * q.2 0
  have hy : y ∈ O.OY i j := (h.2.2.2.2.2.1 i j).1 ((h.1.2.2.1 i j l).2.2.1 hq)
  have hq' := h.2.2.2.2.2.2.1 i j l hq
  have ht : t ≠ 0 := (h.2.2.2.2.1 j).1 ((h.1.2.1 j l).2.2 hq')
  have hz : O.phiY i j y ∈ O.OY j l := by
    have hz' : f1PhaseToContact (f1ContactToPhase (O.phiY i j y) t) ∈ O.OY j l :=
      (h.2.2.2.2.2.1 j l).1 hq'
    rwa [mtag_project _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,mtag_project _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

private theorem mtag_scale {D : Set F1PhasePt} (hc : f1IsConic D)
    {q : F1PhasePt} (hq : q.2 0 ≠ 0)
    (h : f1ContactToPhase (f1PhaseToContact q) 1 ∈ D) : q ∈ D := by
  have hh := hc _ h (q.2 0) hq
  rwa [mtag_lift_scale,mul_one,mtag_reconstruct hq] at hh

-- Each ruling has just two charts. Passing through the middle chart
-- gives the same coordinate and preserves both denominator tests.
private theorem mtag_angle (σ τ υ : P1P1Chart) (q : H3ModQ)
    (hd : (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0))
    (he : (σ.1 ≠ υ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ υ.2 → q 1 ≠ 0)) :
    h912OldAngleV1 τ υ (h912OldAngleV1 σ τ q) = h912OldAngleV1 σ υ q ∧
    (τ.1 ≠ υ.1 → h912OldAngleV1 σ τ q 0 ≠ 0) ∧
    (τ.2 ≠ υ.2 → h912OldAngleV1 σ τ q 1 ≠ 0) := by
  have comp (a b c : Bool) (z : ℂ) :
      p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z := by
    cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  have den (a b c : Bool) (z : ℂ) (h : a ≠ b → z ≠ 0) (g : a ≠ c → z ≠ 0)
      (r : b ≠ c) : p1FactorCoord a b z ≠ 0 := by
    by_cases hab : a = b
    · subst b
      simpa [p1FactorCoord] using g r
    · simpa [p1FactorCoord,hab] using h hab
  refine ⟨?_,den _ _ _ _ hd.1 he.1,den _ _ _ _ hd.2 he.2⟩
  funext l
  fin_cases l
  · exact comp σ.1 τ.1 υ.1 (q 0)
  · exact comp σ.2 τ.2 υ.2 (q 1)

variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)

private def mtag_label (i j : ι) (p : H1PassiveParameterV1 k) (q : F1PhasePt) :=
  ∃ b : β, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
    p ∈ (F.base.opParent b).param ∧ q ∈ (F.base.opParent b).U_i

private theorem mtag_pair (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    (c d : α) (s : H1PassivePointV1 k) (q : H3ModQ) (t : ℂ) (ht : t ≠ 0) :
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let R := O s.1.1 s.1.2
    let σ := R.modPatch i
    let τ := R.modPatch j
    let q' := h912OldAngleV1 σ τ q
    let x := h1SymbolSkyLift R s.2 i ((q 0,q 1),t)
    (s,q) ∈ F.base.rootCore c → (s,q') ∈ F.base.rootCore d →
    (σ.1 ≠ τ.1 → q 0 ≠ 0) → (σ.2 ≠ τ.2 → q 1 ≠ 0) →
    mtag_label F i j s.1 x ∧
    (∃ w : ℂ, w ≠ 0 ∧ f1ContactSymplect (R.phiY i j) (R.cY i j) x =
      h1SymbolSkyLift R s.2 j ((q' 0,q' 1),w)) ∧
    ∀ᶠ r : H1PassiveParameterV1 k × MPt × ℂ × ℂ in 𝓝 (s.1,s.2,q 0,q 1),
      let Z := O r.1.1 r.1.2
      AtlasInChart Z.OY (Z.Q r.2.1 σ.1 σ.2 r.2.2) j := by
  intro i j R σ τ q' x hc hd h0 h1
  obtain ⟨b,Ω,W,Z,H,hs,_,hq,_,_,_,_,_,_,h⟩ :=
    pairs F c d s q hc hd h0 h1 univ univ_mem univ univ_mem univ univ_mem
  obtain ⟨_,hb,_,_,_,_,hw,he,hx,_⟩ := h s hs q hq t ht
  refine ⟨⟨b,H.label_i,H.label_j,hb,hx⟩,⟨_,hw,he⟩,?_⟩
  let read := fun r : H1PassiveParameterV1 k × MPt × ℂ × ℂ =>
    ((r.1,r.2.1),(![r.2.2.1,r.2.2.2] : H3ModQ))
  have hread : Continuous read := by
    refine (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_pi fun l => ?_)
    fin_cases l <;> fun_prop
  have hqv : (![q 0,q 1] : H3ModQ) = q := by
    funext l
    fin_cases l <;> rfl
  have mem : read (s.1,s.2,q 0,q 1) ∈ Ω ×ˢ W := ⟨hs,hqv.symm ▸ hq⟩
  have hn := hread.continuousAt.preimage_mem_nhds ((H.open_base.prod H.open_target).mem_nhds mem)
  refine Filter.mem_of_superset hn ?_
  intro r hr
  exact (h _ hr.1 _ hr.2 t ht).2.2.2.1

-- Fix the extra slice level at its original value. This section of
-- the moving incidence transports an eventual membership to an open
-- neighbourhood of the actual contact coordinate.
private theorem mtag_interior (trans : T_9_12_rooted_relative_transversal_v1_projective_v1)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ) (hc : (s,q) ∈ F.base.rootCore c)
    (P : H1PassiveParameterV1 k → Set F1PhasePt) :
    let i := F.base.rootAtlas.index c
    let σ := (O s.1.1 s.1.2).modPatch i
    let y (r : H1PassiveParameterV1 k × MPt × ℂ × ℂ) :=
      let Z := O r.1.1 r.1.2
      atlasCoord Z.phiY (Z.Q r.2.1 σ.1 σ.2 r.2.2) i
    let r₀ : H1PassiveParameterV1 k × MPt × ℂ × ℂ := (s.1,s.2,q 0,q 1)
    (∀ᶠ r in 𝓝 r₀, AtlasInChart (O r.1.1 r.1.2).OY
        ((O r.1.1 r.1.2).Q r.2.1 σ.1 σ.2 r.2.2) i →
      f1ContactToPhase (y r) 1 ∈ P r.1) →
    (s.1,y r₀) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
      u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ P u.1} := by
  intro i σ y r₀ hn
  obtain ⟨j,J,_,_,ha,he,_,hsec,hgood⟩ := (trans F).2 c s q hc
  let a₀ := (s.1,y r₀,s.2 j)
  let u₀ := (s.1,y r₀)
  let add := fun u : H1PassiveParameterV1 k × P9Pt => (u.1,u.2,s.2 j)
  have hAdd : Tendsto add (𝓝 u₀) (𝓝 a₀) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  let read := fun u : H1PassiveParameterV1 k × P9Pt => (u.1,J (add u))
  have hJ : Tendsto J (𝓝 a₀) (𝓝 r₀.2) := by
    rw [← show J a₀ = r₀.2 from he]
    exact ha.continuousAt
  have hr : Tendsto read (𝓝 u₀) (𝓝 r₀) :=
    (continuous_fst.tendsto u₀).prodMk_nhds (hJ.comp hAdd)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hr.eventually hn,hr.eventually hgood,hAdd.eventually hsec] with u hu hv hw
  have hparam : u.1 ∈ F.param := (F.skyParent_subset hv.1).2.1
  have hP : f1ContactToPhase (y (read u)) 1 ∈ P u.1 := hu hv.2.2.2.2.1
  have hy : y (read u) = u.2 := hw.1
  rw [hy] at hP
  exact ⟨hparam,hP⟩

private theorem mtag_phase_read {ι : Type} {Q : IndependentOperatorTuple ι} {Λ : ℂ}
    (obj : IsIndependentOperatorObjectV2 Λ Q) (i j : ι) (q : F1PhasePt)
    (hq : q ∈ Q.OOp i j) :
    let x := f1ContactSymplect (Q.phiY i j) (Q.cY i j) q
    x ∈ f1ConicSector ∧ f1PhaseToContact x = Q.phiY i j (f1PhaseToContact q) := by
  intro x
  have hx : x ∈ f1ConicSector :=
    (obj.2.2.2.2.1 j).1 ((obj.1.2.1 j i).2.2 ((obj.2.2.2.2.2.1 i j).2 hq))
  exact ⟨hx,mtag_project _ (show (Q.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 from hx)⟩

-- Move the original fourth face by the inverse transition on the
-- actual relative double. Openness of the fibre alone would not do.
private theorem mtag_fourth (dbl : T_h_4c2d_relative_actual_double_buffer_v1_projective_v1)
    (i j l n : ι) (p : H1PassiveParameterV1 k) (x : F1PhasePt) :
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let x' := f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j) x
    p ∈ F.param → x ∈ (Q p).OOp i j →
    (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
      u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O4Op i j l n} →
    x' ∈ f1ConicSector ∧
    (p,f1PhaseToContact x') ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
      u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op j l n} := by
  intro Q x' hp hx h4
  let B := H1PassiveParameterV1 k
  let W := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (Q p)) j i
  let z : B × P9Pt := (p,f1PhaseToContact x')
  let g (u : B × P9Pt) := (u.1,(Q u.1).phiY j i u.2)
  have obj (p : B) (hp : p ∈ F.param) := F.base.fibre p (F.param_subset hp)
  have ho := (dbl F).2.2.1 j i
  have hji := (dbl F).2.2.2.1 j i
  have hin : x' ∈ (Q p).OOp j i := ((obj p hp).2.2.2.2.2.1 i j).2 hx
  have hz : z ∈ W := ⟨hp,((obj p hp).2.2.2.2.2.1 j i).1 hin⟩
  have hg : ContinuousAt g z :=
    continuousAt_fst.prodMk ((F.transition_an j i z hz).continuousAt)
  have hback : f1ContactSymplect ((Q p).phiY j i) ((Q p).cY j i) x' = x :=
    congrArg Prod.snd (((dbl F).2.2.2.1 i j).2 (p,x) ⟨hp,hx⟩)
  have he : g z = (p,f1PhaseToContact x) := by
    have hy := (mtag_phase_read (obj p hp) j i x' hin).2
    rw [hback] at hy
    exact Prod.ext rfl hy.symm
  rw [← he] at h4
  refine ⟨(mtag_phase_read (obj p hp) i j x hx).1,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ho.2.mem_nhds hz, hg.eventually (mem_interior_iff_mem_nhds.mp h4)] with u hu h
  let q := f1ContactToPhase u.2 1
  let v := f1ContactSymplect ((Q u.1).phiY j i) ((Q u.1).cY j i) q
  have hq : (u.1,q) ∈ h4RelOldDoublePhaseV1 O F.param j i := by
    rw [(dbl F).2.1 j i]
    refine ⟨one_ne_zero,?_⟩
    have hq' : f1PhaseToContact q = u.2 := mtag_project _ one_ne_zero
    rw [hq']
    exact hu
  have o := obj u.1 hu.1
  obtain ⟨hv,hproj⟩ := mtag_phase_read o j i q hq.2
  have hproj' : f1PhaseToContact v = (g u).2 :=
    hproj.trans (congrArg ((Q u.1).phiY j i) (mtag_project _ one_ne_zero))
  have hunit : f1ContactToPhase (f1PhaseToContact v) 1 ∈ (Q u.1).O4Op i j l n := by
    rw [hproj']
    exact h.2
  have hfull := mtag_scale (o.1.2.2.2.1 i j l n).2.1 hv hunit
  have e : f1ContactSymplect ((Q u.1).phiY i j) ((Q u.1).cY i j) v = q :=
    congrArg Prod.snd (hji.2 (u.1,q) hq)
  have h3 := o.2.2.2.2.2.2.2.1 i j l n hfull
  rw [e] at h3
  exact ⟨hu.1,h3⟩

private theorem mtag_rectangle {B : Type} [TopologicalSpace B]
    (A : Set B) (P : B → Set F1PhasePt)
    (hc : ∀ p ∈ A, f1IsConic (P p)) (p : B) (x : F1PhasePt) (hx : x ∈ f1ConicSector)
    (h : (p,f1PhaseToContact x) ∈ interior {u : B × P9Pt |
      u.1 ∈ A ∧ f1ContactToPhase u.2 1 ∈ P u.1}) :
    ∃ (Ω : Set B) (W : Set F1PhasePt), IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ A ∧
      IsOpen W ∧ f1IsConic W ∧ x ∈ W ∧ ∀ r ∈ Ω, W ⊆ P r := by
  obtain ⟨Ω,Y,ho,hy,hp,hxY,hs⟩ :=
    isOpen_prod_iff.mp isOpen_interior p (f1PhaseToContact x) h
  have hΩ : Ω ⊆ A := by
    intro u hu
    exact (interior_subset (hs (show (u,f1PhaseToContact x) ∈ Ω ×ˢ Y from ⟨hu,hxY⟩))).1
  refine ⟨Ω,h4RelDoubleConeV1 Y,ho,hp,hΩ,mtag_cone_open hy,mtag_cone_conic Y,⟨hx,hxY⟩,?_⟩
  intro u hu z hz
  exact mtag_scale (hc u (hΩ hu)) hz.1
    (interior_subset (hs (show (u,f1PhaseToContact z) ∈ Ω ×ˢ Y from ⟨hu,hz.2⟩))).2

set_option maxHeartbeats 650000 in
/-- Use the original root pair on each leg, including after a change
of ruling chart. Pass the local incidence tests to contact interiors by
the analytic right inverse and move the fourth face on the old double. -/
private theorem S_9_12_original_multiple_interiors_v1_projective_v1_v1
    (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    (trans : T_9_12_rooted_relative_transversal_v1_projective_v1)
    (dbl : T_h_4c2d_relative_actual_double_buffer_v1_projective_v1) :
    T_9_12_original_multiple_interiors_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c s q Q p idx i σ root r₀
    sky active y Φ tag face hc d e hd he t ht j l x
  have hs := (F.base.labelledCore_actual i _ (F.base.rootCore_actual c hc).1).1
  have hp : p ∈ F.param := (F.skyParent_subset (F.skyParent_core hs)).2.1
  have obj (u) (hu : u ∈ F.param) := F.base.fibre u (F.param_subset hu)
  have hx : x ∈ f1ConicSector := ht
  have hproj : f1PhaseToContact x = y r₀ := mtag_project _ ht
  have pair (d' : α) (hd' : root d') :=
    mtag_pair F pairs c d' s q t ht hc hd'.1 hd'.2.1 hd'.2.2
  have second (d' e' : α) (hd' : root d') (he' : root e') :
      tag (idx d') (idx e') (Φ i (idx d') x) := by
    let τ := (Q p).modPatch (idx d')
    let υ := (Q p).modPatch (idx e')
    let v := h912OldAngleV1 σ τ q
    obtain ⟨hcomp,h0,h1⟩ := mtag_angle σ τ υ q hd'.2 he'.2
    obtain ⟨w,hw,himg⟩ := (pair d' hd').2.1
    have hnext : (s,h912OldAngleV1 τ υ v) ∈ F.base.rootCore e' := by
      rw [show h912OldAngleV1 τ υ v = _ from hcomp]
      exact he'.1
    have him : Φ i (idx d') x = h1SymbolSkyLift (Q p) s.2 (idx d') ((v 0,v 1),w) := himg
    rw [him]
    exact (mtag_pair F pairs d' e' s v w hw hd'.1 hnext h0 h1).1
  have make (d' e' : α) (hd' : root d') (he' : root e')
      (hint : (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
        u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i (idx d') (idx e')}) :
      face i (idx d') (idx e') x := by
    have hmem := mtag_scale ((obj p hp).1.2.2.1 i (idx d') (idx e')).2.1 hx
      (interior_subset hint).2
    exact ⟨hx,hint,(pair d' hd').1,second d' e' hd' he',(pair e' he').1,
      mtag_classical (obj p hp) i (idx d') (idx e') x hmem⟩
  have hj : ∀ᶠ r in 𝓝 r₀, active j r := (pair d hd).2.2
  have hl : ∀ᶠ r in 𝓝 r₀, active l r := (pair e he).2.2
  refine ⟨hp,?_,?_⟩
  · intro h3
    apply make d e hd he
    rw [hproj]
    apply mtag_interior F trans c s q hc (fun u => (Q u).O3Op i j l)
    filter_upwards [h3,hj,hl] with r hr hj' hl' hi
    exact hr hi hj' hl'
  intro f hf n h4
  have hn : ∀ᶠ r in 𝓝 r₀, active n r := (pair f hf).2.2
  have hQ : (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
      u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O4Op i j l n} := by
    rw [hproj]
    apply mtag_interior F trans c s q hc (fun u => (Q u).O4Op i j l n)
    filter_upwards [h4,hj,hl,hn] with r hr hj' hl' hn' hi
    exact hr hi hj' hl' hn'
  have hsub (u) (hu : u ∈ F.param) := ((obj u hu).1.2.2.2.1 i j l n).2.2
  have fij := make d e hd he (by
    refine interior_mono ?_ hQ
    exact fun u h => ⟨h.1,(hsub u.1 h.1).1 h.2⟩)
  have fil := make e f he hf (by
    refine interior_mono ?_ hQ
    exact fun u h => ⟨h.1,(hsub u.1 h.1).2.1 h.2⟩)
  have fin' := make d f hd hf (by
    refine interior_mono ?_ hQ
    exact fun u h => ⟨h.1,(hsub u.1 h.1).2.2 h.2⟩)
  have hmem := mtag_scale ((obj p hp).1.2.2.2.1 i j l n).2.1 hx (interior_subset hQ).2
  have hop := ((obj p hp).1.2.2.1 i j l).2.2.1 ((hsub p hp).1 hmem)
  obtain ⟨hx',hint⟩ := mtag_fourth F dbl i j l n p x hp hop hQ
  have bridge : Φ j l (Φ i j x) = Φ i l x := fij.2.2.2.2.2
  have hln : tag l n (Φ j l (Φ i j x)) := by
    rw [bridge]
    exact second e f he hf
  have hmem' := mtag_scale ((obj p hp).1.2.2.1 j l n).2.1 hx' (interior_subset hint).2
  refine ⟨hQ,fij,fil,fin',⟨hx',hint,second d e hd he,hln,second d f hd hf,
    mtag_classical (obj p hp) j l n (Φ i j x) hmem'⟩,?_⟩
  exact mtag_rectangle F.param (fun u => (Q u).O4Op i j l n)
    (fun u hu => ((obj u hu).1.2.2.2.1 i j l n).2.1) p x hx hQ


end ProjectiveStep1
end

-- Proof adapted from S_9_12_original_common_windows_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem commonConic {U V : Set F1PhasePt}
    (hU : f1IsConic U) (hV : f1IsConic V) : f1IsConic (U ∩ V) :=
  fun q h c hc => ⟨hU q h.1 c hc,hV q h.2 c hc⟩

set_option maxHeartbeats 800000 in
/-- Pull each original edge only on a base carrying its original tag.
For each face use the corresponding old triple to read the associator
on all subwindows. Intersect the bases and the three windows in chart
i, retaining the fourth window separately in chart j. -/
private theorem S_9_12_original_common_windows_v1_projective_v1_v1
    (multi : T_9_12_original_multiple_interiors_v1_projective_v1)
    (triangle : T_9_12_original_triangle_windows_v1_projective_v1)
    (old : T_9_12_pulled_original_edge_v1_projective_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1) :
    T_9_12_original_common_windows_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R₀ D L O sites F c s q Q p idx i σ root r₀
    sky active y Φ tag hc d e hd he t ht j l x ℓ π Δ μ₀ R edge face base three ho hπ hμ heq
  obtain ⟨hp,hthree,hfour⟩ := multi F c s q hc d e hd he t ht
  let P := H1PassiveParameterV1 ℓ
  let geom (i j l : ι) (x : F1PhasePt) :=
    x ∈ f1ConicSector ∧
    (p,f1PhaseToContact x) ∈ interior {u : H1PassiveParameterV1 k × P9Pt |
      u.1 ∈ F.param ∧ f1ContactToPhase u.2 1 ∈ (Q u.1).O3Op i j l} ∧
    tag i j x ∧ tag j l (Φ i j x) ∧ tag i l x ∧ Φ j l (Φ i j x) = Φ i l x
  let tri (i j l : ι) (x : F1PhasePt) (B : Set P) (W : Set F1PhasePt) :=
    base B ∧ IsOpen W ∧ f1IsConic W ∧ x ∈ W ∧
    edge B i j x ∧ edge B j l (Φ i j x) ∧ edge B i l x ∧
    Φ j l (Φ i j x) = Φ i l x ∧ face B W i j l
  have back (A : Set (H1PassiveParameterV1 k)) (ha : IsOpen A) (h : p ∈ A) :
      Δ ∩ π ⁻¹' A ∈ 𝓝 μ₀ :=
    inter_mem (ho.mem_nhds hμ) ((hπ μ₀ hμ).continuousAt.preimage_mem_nhds
      (ha.mem_nhds (show π μ₀ ∈ A from heq.symm ▸ h)))
  have takeEdge (u v : ι) (z : F1PhasePt) (htag : tag u v z) :
      ∃ A ∈ 𝓝 μ₀, ∀ B, B ⊆ A → edge B u v z := by
    obtain ⟨Ω,S,T,N,I,ψ,hΩ,hpΩ,_,hz,hact,hE,hchange⟩ := (old F).2 u v p z hp htag
    refine ⟨Δ ∩ π ⁻¹' Ω,back Ω hΩ hpΩ,?_⟩
    intro B hB
    refine ⟨htag,S,T,N,I,ψ,hz,hE.innerMaps p hpΩ hz,fun _ h => hact _ (hB h).2,?_⟩
    intro Γ hΓ hsub
    exact (hchange π Γ hΓ (hπ.mono (fun _ h => (hB (hsub h)).1))
      (fun _ h => (hB (hsub h)).2)).2.2
  -- The same smaller triangle will work for any further restriction
  -- of its base and phase product still containing the incidence.
  have takeFace (u v w : ι) (z : F1PhasePt) (hg : geom u v w z) :
      ∃ A ∈ 𝓝 μ₀, ∃ W : Set F1PhasePt, IsOpen W ∧ f1IsConic W ∧ z ∈ W ∧
        ∀ B Z, IsOpen B → μ₀ ∈ B → B ⊆ A → IsOpen Z → f1IsConic Z → z ∈ Z → Z ⊆ W →
          tri u v w z B Z := by
    obtain ⟨hsec,hint,hij,hjl,hil,hcomp⟩ := hg
    obtain ⟨A,ha,hij'⟩ := takeEdge u v z hij
    obtain ⟨B,hb,hjl'⟩ := takeEdge v w (Φ u v z) hjl
    obtain ⟨C,hc,hil'⟩ := takeEdge u w z hil
    obtain ⟨Ω,S,W,hΩ,hpΩ,hF,hW,cW,hzW,_,htri⟩ :=
      (triangle F).2.1 u v w p z hsec hint hij hjl hil
    refine ⟨(Δ ∩ π ⁻¹' Ω) ∩ A ∩ B ∩ C,
      inter_mem (inter_mem (inter_mem (back Ω hΩ hpΩ) ha) hb) hc,W,hW,cW,hzW,?_⟩
    intro B' Z oB pB sub oZ cZ zZ zW
    have hΔ : B' ⊆ Δ := fun _ h => (sub h).1.1.1.1
    have hπΩ : MapsTo π B' Ω := fun _ h => (sub h).1.1.1.2
    have hπF : B' ⊆ π ⁻¹' F.param := fun _ h => hF (hπΩ h)
    refine ⟨⟨oB,pB,hΔ,hπF,fun μ h => F.base.fibre (π μ) (F.param_subset (hπF h))⟩,
      oZ,cZ,zZ,hij' _ (fun _ h => (sub h).1.1.2),hjl' _ (fun _ h => (sub h).1.2),
      hil' _ (fun _ h => (sub h).2),hcomp,?_⟩
    intro Γ N oΓ sΓ oN cN sN
    obtain ⟨hwin,hC,hAdj,_⟩ := htri Ω N hΩ (Subset.refl Ω) oN cN (sN.trans zW)
    have map : MapsTo π Γ Ω := fun _ h => hπΩ (sΓ h)
    have an := hπ.mono (sΓ.trans hΔ)
    exact ⟨fun μ h => (hwin.1 (π μ) (map h)).2,
      pull.1 π Γ Ω N 0 (fun u' => (Q u').COp u v w) oΓ an map hC,
      pull.1 π Γ Ω N 0 (fun u' => f1ZAdjoint 0 ((Q u').COp u v w)) oΓ an map hAdj⟩
  constructor
  · intro h3
    obtain ⟨A,ha,W,hW,cW,hx,h⟩ := takeFace i j l x (hthree h3)
    obtain ⟨B,hB,oB,pB⟩ := mem_nhds_iff.mp ha
    exact ⟨B,W,h B W oB pB hB hW cW hx (Subset.refl W)⟩
  intro f hf n h4
  obtain ⟨_,g₁,g₂,g₃,g₄,A₀,W₀,h₀,p₀,_,o₀,c₀,z₀,sub₀⟩ := hfour f hf h4
  obtain ⟨A₁,h₁,W₁,o₁,c₁,z₁,r₁⟩ := takeFace i j l x g₁
  obtain ⟨A₂,h₂,W₂,o₂,c₂,z₂,r₂⟩ := takeFace i l n x g₂
  obtain ⟨A₃,h₃,W₃,o₃,c₃,z₃,r₃⟩ := takeFace i j n x g₃
  obtain ⟨A₄,h₄,J,oJ,cJ,zJ,r₄⟩ := takeFace j l n (Φ i j x) g₄
  obtain ⟨B,hB,oB,pB⟩ := mem_nhds_iff.mp
    (inter_mem (back A₀ h₀ p₀) (inter_mem (inter_mem h₁ h₂) (inter_mem h₃ h₄)))
  let W := W₀ ∩ W₁ ∩ W₂ ∩ W₃
  have hWo : IsOpen W := ((o₀.inter o₁).inter o₂).inter o₃
  have hWc : f1IsConic W := commonConic (commonConic (commonConic c₀ c₁) c₂) c₃
  have hxW : x ∈ W := ⟨⟨⟨z₀,z₁⟩,z₂⟩,z₃⟩
  have t₁ := r₁ B W oB pB (fun _ h => (hB h).2.1.1) hWo hWc hxW (fun _ h => h.1.1.2)
  obtain ⟨_,_,_,_,_,hln,hin,hln',f₂⟩ :=
    r₂ B W oB pB (fun _ h => (hB h).2.1.2) hWo hWc hxW (fun _ h => h.1.2)
  obtain ⟨_,_,_,_,_,hjn,_,hjn',f₃⟩ :=
    r₃ B W oB pB (fun _ h => (hB h).2.2.1) hWo hWc hxW (fun _ h => h.2)
  obtain ⟨_,_,_,_,_,_,_,hjn'',f₄⟩ :=
    r₄ B J oB pB (fun _ h => (hB h).2.2.2) oJ cJ zJ (Subset.refl J)
  exact ⟨B,W,J,t₁,oJ,cJ,zJ,hin,hjn,hln,hln',hjn',hjn'',
    fun μ h _ hz => sub₀ (π μ) (hB h).1.2 hz.1.1.1,f₂,f₃,f₄⟩


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_original_common_windows_v1_projective_v1_v1
    (arg0 : T_9_12_tagged_root_pair_v1_projective_v1)
    (arg1 : T_9_12_rooted_relative_transversal_v1_projective_v1)
    (arg2 : T_9_12_original_triangle_windows_v1_projective_v1)
    (arg3 : T_9_12_pulled_original_edge_v1_projective_v1)
    (arg4 : T_9_12_coordinate_to_family_transport_v1) :
    T_9_12_original_common_windows_v1_projective_v1 := by
  have aux0 : T_h_4c2d_relative_actual_double_buffer_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_relative_actual_double_buffer_v1_projective_v1_v1
  have aux1 : T_9_12_original_multiple_interiors_v1_projective_v1 := @ProjectiveStep1.S_9_12_original_multiple_interiors_v1_projective_v1_v1 (@arg0) (@arg1) (@aux0)
  exact @ProjectiveStep2.S_9_12_original_common_windows_v1_projective_v1_v1 (@aux1) (@arg2) (@arg3) (@arg4)

end ProjectiveTwistorEinsteinGerms.Cards
end
