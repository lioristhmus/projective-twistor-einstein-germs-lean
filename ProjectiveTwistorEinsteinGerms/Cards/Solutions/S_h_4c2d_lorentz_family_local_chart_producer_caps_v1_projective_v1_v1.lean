module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_lorentz_family_local_sky_core_v1.
section
/-!
# Appendix H.4 / S3 Helper Card S3.3x-D2: Closed Sky Cores near a Point-Core Parameter
(`T_h_4c2d_lorentz_family_local_sky_core_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; single public
proposition; `set_option autoImplicit false`).

One-sided generic form of the closed-star refinement step of Thm. H.4 L4717–4719.  Let `R` be a
finite refinement (indices `ref`) of the relative family `O` on an open parameter set `Ω_s`
containing a point-core parameter `p₁`, with conic phase tubes `U_sq` (and partner tubes
`U_sq'`, `U_tgt'` across the chart swap `sw`) such that
- the refinement reads the `O`-sky coordinates exactly where they lie in `R.UY`,
- `U_sq j` lies over `R.UY j` and inside `R.UOp j`,
- on `R.UOp j` the partner phase map is a contact symplectomorphism `f1ContactSymplect (Φ j p) (c j p)`
  with `Φ j` jointly continuous and `c j p ≠ 0` over `R.UY j`,
- all points of `U_sq j` (resp. `U_sq' i`) are `ε`-close in contact coordinates to one labelled
  compact-core point at `p₁` in chart `ref j` (resp. at `p₂` in chart `refB i`),
- the buffered sky coverage B1 (at `t = 1`) holds at `p₁`.
Then there are an open neighbourhood `N ⊆ Ω_s` of `p₁` and closed `p`-independent sky cores
`Z j ab` covering the closed unit bidisc of every affine sky chart such that every `(p, z)` with
`p ∈ N`, `z ∈ Z j ab` satisfies B1 in chart `j` together with both `ε`-proximity statements.
-/





set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology

/-- S3 Helper S3.3x-D2: closed `p`-independent sky cores with uniform B1 and labelled-core
`ε`-proximity on a neighbourhood of a point-core parameter. -/
private def T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_s : Set (H1PassiveParameterV1 k)) (p₁ p₂ : H1PassiveParameterV1 k) (ε : ℝ) (n : ℕ)
    (ref refB : Fin n → ι) (sw : Fin n → Fin n)
    (R R' : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (JA : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_sq U_sq' U_tgt' : Fin n → Set F1PhasePt)
    (Φ : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ),
    IsOpen Ω_s → p₁ ∈ Ω_s → (p₁, (0 : MPt)) ∈ F.base.pointCore →
    (∀ j, IsOpen (U_sq j)) →
    (∀ i, IsOpen (U_sq' i) ∧ f1IsConic (U_sq' i) ∧ IsOpen (U_tgt' i) ∧ f1IsConic (U_tgt' i)) →
    -- `O`-sky coordinates in `R.UY j` are read by the refinement chart `j`
    (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) →
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ (R p).UY j →
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j =
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j)) →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
      AtlasInChart (R p₁).OY ((R p₁).Q 0 ab1 ab2 z) j →
      AtlasInChart (O p₁.1 p₁.2).OY ((O p₁.1 p₁.2).Q 0 ab1 ab2 z) (ref j) ∧
      atlasCoord (O p₁.1 p₁.2).phiY ((O p₁.1 p₁.2).Q 0 ab1 ab2 z) (ref j) =
        atlasCoord (R p₁).phiY ((R p₁).Q 0 ab1 ab2 z) j) →
    -- `U_sq j` lies over `R.UY j` inside `R.UOp j`
    (∀ p ∈ Ω_s, ∀ (j : Fin n), ∀ q ∈ U_sq j, q ∈ (R p).UOp j ∧ f1PhaseToContact q ∈ (R p).UY j) →
    -- Partner phase map is a jointly continuous contact symplectomorphism over `R.UY j`
    (∀ p ∈ Ω_s, ∀ (j : Fin n),
      (∀ q ∈ (R p).UOp j,
        opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 p))) (conjCalibratedAffineHom (JA (h4ConjParamV1 p)))
          (sw j) j q = f1ContactSymplect (Φ j p) (c j p) q) ∧
      (∀ y ∈ (R p).UY j, c j p y ≠ 0 ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ j x.1 x.2) (p, y))) →
    -- Labelled compact-core `ε`-proximity of the tubes
    (∀ (j : Fin n), ∃ v : H3ModQ, ((p₁, (0 : MPt)), v) ∈ F.base.labelledCore (ref j) ∧
      ∀ q ∈ U_sq j, dist (f1PhaseToContact q)
        (atlasCoord (O p₁.1 p₁.2).phiY
          ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch (ref j)).1
            ((O p₁.1 p₁.2).modPatch (ref j)).2 (v 0, v 1)) (ref j)) < ε) →
    (∀ (i : Fin n), ∃ v : H3ModQ, ((p₂, (0 : MPt)), v) ∈ F.base.labelledCore (refB i) ∧
      ∀ q ∈ U_sq' i, dist (f1PhaseToContact q)
        (atlasCoord (O p₂.1 p₂.2).phiY
          ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch (refB i)).1
            ((O p₂.1 p₂.2).modPatch (refB i)).2 (v 0, v 1)) (refB i)) < ε) →
    -- Buffered sky coverage B1 at `p₁` (`t = 1`)
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
      AtlasInChart (R p₁).OY ((R p₁).Q 0 ab1 ab2 z) j ∧
      f1ContactToPhase (atlasCoord (R p₁).phiY ((R p₁).Q 0 ab1 ab2 z) j) 1 ∈ U_sq j ∧
      opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 p₁))) (conjCalibratedAffineHom (JA (h4ConjParamV1 p₁)))
        (sw j) j (f1ContactToPhase (atlasCoord (R p₁).phiY ((R p₁).Q 0 ab1 ab2 z) j) 1) ∈
        f1ConjPhaseSet (U_sq' (sw j) ∩ U_tgt' j)) →
    ∃ (N : Set (H1PassiveParameterV1 k)) (Z : Fin n → Bool → Bool → Set (ℂ × ℂ)),
      IsOpen N ∧ p₁ ∈ N ∧ N ⊆ Ω_s ∧
      (∀ (j : Fin n) (ab1 ab2 : Bool), IsClosed (Z j ab1 ab2)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → ∃ j : Fin n, z ∈ Z j ab1 ab2) ∧
      (∀ p ∈ N, ∀ (j : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ), z ∈ Z j ab1 ab2 →
        let i := sw j
        let q₁ := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) 1
        let qbar₁ := opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 p)))
          (conjCalibratedAffineHom (JA (h4ConjParamV1 p))) i j q₁
        AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
        q₁ ∈ U_sq j ∧
        qbar₁ ∈ f1ConjPhaseSet (U_sq' i ∩ U_tgt' j) ∧
        (∃ v₁ : H3ModQ, ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore (ref j) ∧
          dist (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j)
            (atlasCoord (O p₁.1 p₁.2).phiY
              ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch (ref j)).1
                ((O p₁.1 p₁.2).modPatch (ref j)).2 (v₁ 0, v₁ 1)) (ref j)) < ε) ∧
        (∃ v₂ : H3ModQ, ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore (refB i) ∧
          dist (conjVec (f1PhaseToContact qbar₁))
            (atlasCoord (O p₂.1 p₂.2).phiY
              ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch (refB i)).1
                ((O p₂.1 p₂.2).modPatch (refB i)).2 (v₂ 0, v₂ 1)) (refB i)) < ε))
end

-- Proof adapted from S_h_4c2d_lorentz_family_local_sky_core_v1_v1.
section
/-! # Proof of `T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1`
Openness of the B1 set in `(p, z)` near `p₁` (moving sky continuity `s3-3x-C` and joint continuity of
the contact symplectomorphism), then a finite closed-ball refinement of the open cover of the closed unit
bidisc and the compact tube lemma. -/





set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology

private lemma s3xd_ptc_ctp (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s3xd_ptc_conj (q : F1PhasePt) : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec, star_div₀]

private lemma s3xd_conj_ctp (y : P9Pt) (t : ℂ) :
    ((conjVec (f1ContactToPhase y t).1, conjVec (f1ContactToPhase y t).2) : F1PhasePt) =
      (conjVec (f1ContactToPhase y 1).1, star t • conjVec (f1ContactToPhase y 1).2) := by
  refine Prod.ext rfl (funext fun l => ?_); fin_cases l <;> simp [f1ContactToPhase, conjVec]

private lemma s3xd_conic_iff {W : Set F1PhasePt} (hW : f1IsConic W) (a b : F1Coord) {s : ℂ} (hs : s ≠ 0) :
    ((a, s • b) : F1PhasePt) ∈ W ↔ ((a, b) : F1PhasePt) ∈ W := by
  refine ⟨fun h => ?_, fun h => hW (a, b) h s hs⟩
  have h2 := hW (a, s • b) h s⁻¹ (inv_ne_zero hs); rwa [inv_smul_smul₀ hs] at h2

private lemma s3xd_ctp_cont : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
  refine Continuous.prodMk (continuous_pi fun l => ?_) (continuous_pi fun l => ?_) <;> fin_cases l
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 4
  · exact continuous_const
  · exact continuous_const.mul (continuous_apply 2)
  · exact continuous_const.mul (continuous_apply 3)

private lemma s3xd_conjPhase_cont : Continuous (fun q : F1PhasePt => ((conjVec q.1, conjVec q.2) : F1PhasePt)) :=
  ((continuous_pi fun l => Complex.continuous_conj.comp ((continuous_apply l).comp continuous_fst))).prodMk
    (continuous_pi fun l => Complex.continuous_conj.comp ((continuous_apply l).comp continuous_snd))

private theorem S_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1_v1
    (hC : T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_s p₁ p₂ ε n ref refB sw R R' JA
    U_sq U_sq' U_tgt' Φ c hΩo hp₁ hcore hUo hUo' hRO hOR hTube hPh hLabF hLabB hB1
  -- The base B1 predicate in chart `j`
  let Base : Fin n → Bool → Bool → H1PassiveParameterV1 k × (ℂ × ℂ) → Prop := fun j ab1 ab2 x =>
    x.1 ∈ Ω_s ∧ AtlasInChart (R x.1).OY ((R x.1).Q 0 ab1 ab2 x.2) j ∧
    f1ContactToPhase (atlasCoord (R x.1).phiY ((R x.1).Q 0 ab1 ab2 x.2) j) 1 ∈ U_sq j ∧
    opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 x.1))) (conjCalibratedAffineHom (JA (h4ConjParamV1 x.1)))
      (sw j) j (f1ContactToPhase (atlasCoord (R x.1).phiY ((R x.1).Q 0 ab1 ab2 x.2) j) 1) ∈
      f1ConjPhaseSet (U_sq' (sw j) ∩ U_tgt' j)
  have hWo : ∀ j, IsOpen (U_sq' (sw j) ∩ U_tgt' j) := fun j => (hUo' (sw j)).1.inter (hUo' j).2.2.1
  have hWc : ∀ j, f1IsConic (U_sq' (sw j) ∩ U_tgt' j) := fun j q hq s hs =>
    ⟨(hUo' (sw j)).2.1 q hq.1 s hs, (hUo' j).2.2.2 q hq.2 s hs⟩
  -- Step 1: the base predicate holds near `(p₁, z₀)` for the B1 chart at `(p₁, z₀)`
  have hEv : ∀ (ab1 ab2 : Bool) (z₀ : ℂ × ℂ), ∃ j : Fin n, ∀ᶠ x in 𝓝 (p₁, z₀), Base j ab1 ab2 x := by
    intro ab1 ab2 z₀
    obtain ⟨j, hIn1, hq1, hqb1⟩ := hB1 ab1 ab2 z₀
    obtain ⟨hInO, hEqO⟩ := hOR ab1 ab2 z₀ j hIn1
    obtain ⟨hEvIn, hCont⟩ := (hC F p₁ hcore).1 ab1 ab2 z₀ (ref j) hInO
    refine ⟨j, ?_⟩
    let fO : H1PassiveParameterV1 k × (ℂ × ℂ) → P9Pt := fun x =>
      atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) (ref j)
    have hfO1 : fO (p₁, z₀) = atlasCoord (R p₁).phiY ((R p₁).Q 0 ab1 ab2 z₀) j := hEqO
    have hT1 := hTube p₁ hp₁ j _ hq1
    rw [s3xd_ptc_ctp _ one_ne_zero, ← hfO1] at hT1
    -- membership of `f1ContactToPhase (fO x) 1` in `U_sq j`
    have hEvV : ∀ᶠ x in 𝓝 (p₁, z₀), f1ContactToPhase (fO x) 1 ∈ U_sq j :=
      (s3xd_ctp_cont.continuousAt.comp hCont).preimage_mem_nhds ((hUo j).mem_nhds (by
        show f1ContactToPhase (fO (p₁, z₀)) 1 ∈ U_sq j; rw [hfO1]; exact hq1))
    -- the conjugated unit-scale partner phase point
    let gA : H1PassiveParameterV1 k × (ℂ × ℂ) → F1PhasePt := fun x =>
      (conjVec (f1ContactToPhase (Φ j x.1 (fO x)) 1).1, conjVec (f1ContactToPhase (Φ j x.1 (fO x)) 1).2)
    have hPhEq : ∀ p ∈ Ω_s, ∀ y : P9Pt, f1ContactToPhase y 1 ∈ U_sq j →
        ((conjVec (opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 p))) (conjCalibratedAffineHom (JA (h4ConjParamV1 p)))
          (sw j) j (f1ContactToPhase y 1)).1,
          conjVec (opCompPhaseMap (conjOpTuple (R' (h4ConjParamV1 p))) (conjCalibratedAffineHom (JA (h4ConjParamV1 p)))
          (sw j) j (f1ContactToPhase y 1)).2) : F1PhasePt) =
          (conjVec (f1ContactToPhase (Φ j p y) 1).1, star ((c j p y)⁻¹ * 1) • conjVec (f1ContactToPhase (Φ j p y) 1).2) ∧
        star ((c j p y)⁻¹ * 1) ≠ 0 := by
      intro p hp y hy
      have hT := hTube p hp j _ hy
      rw [(hPh p hp j).1 _ hT.1]
      have hy' : y ∈ (R p).UY j := by have h := hT.2; rwa [s3xd_ptc_ctp y one_ne_zero] at h
      have hc : c j p y ≠ 0 := ((hPh p hp j).2 y hy').1
      refine ⟨?_, star_ne_zero.2 (mul_ne_zero (inv_ne_zero hc) one_ne_zero)⟩
      have hS : f1ContactSymplect (Φ j p) (c j p) (f1ContactToPhase y 1) = f1ContactToPhase (Φ j p y) ((c j p y)⁻¹ * 1) := by
        simp only [f1ContactSymplect, s3xd_ptc_ctp y one_ne_zero]; rfl
      rw [hS, s3xd_conj_ctp]
    have hgA1 : gA (p₁, z₀) ∈ U_sq' (sw j) ∩ U_tgt' j := by
      have h := hPhEq p₁ hp₁ (fO (p₁, z₀)) (by rw [hfO1]; exact hq1)
      have hqb := hqb1; rw [← hfO1, f1ConjPhaseSet, Set.mem_ofPred_eq, h.1] at hqb
      exact (s3xd_conic_iff (hWc j) _ _ h.2).1 hqb
    have hEvG : ∀ᶠ x in 𝓝 (p₁, z₀), gA x ∈ U_sq' (sw j) ∩ U_tgt' j := by
      have hΦc := ((hPh p₁ hp₁ j).2 (fO (p₁, z₀)) hT1.2).2
      have hc2 : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, fO x)) (p₁, z₀) :=
        continuousAt_fst.prodMk hCont
      exact ((s3xd_conjPhase_cont.continuousAt.comp (s3xd_ctp_cont.continuousAt.comp
        (ContinuousAt.comp_of_eq hΦc hc2 rfl)))).preimage_mem_nhds
        ((hWo j).mem_nhds hgA1)
    have hEvΩ : ∀ᶠ x in 𝓝 (p₁, z₀), x.1 ∈ Ω_s :=
      (continuous_fst.tendsto (p₁, z₀)).eventually (hΩo.mem_nhds hp₁)
    filter_upwards [hEvΩ, hEvIn, hEvV, hEvG] with x hx1 hx2 hx3 hx4
    have hT := hTube x.1 hx1 j _ hx3
    rw [s3xd_ptc_ctp _ one_ne_zero] at hT
    obtain ⟨hInR, hEqR⟩ := hRO x.1 hx1 ab1 ab2 x.2 j hx2 hT.2
    refine ⟨hx1, hInR, ?_, ?_⟩
    · rw [hEqR]; exact hx3
    · have h := hPhEq x.1 hx1 (fO x) hx3
      have h2 := (s3xd_conic_iff (hWc j) _ _ h.2).2 hx4
      rw [← h.1] at h2; rw [hEqR]; exact h2
  -- Step 2: finite closed-ball refinement of the open cover of the closed unit bidisc
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let A : Bool → Bool → Fin n → Set (ℂ × ℂ) := fun ab1 ab2 j => {z | ∀ᶠ x in 𝓝 (p₁, z), Base j ab1 ab2 x}
  have hAo : ∀ ab1 ab2 j, IsOpen (A ab1 ab2 j) := fun ab1 ab2 j =>
    (isOpen_setOfPred_eventually_nhds (p := Base j ab1 ab2)).preimage
      (Continuous.prodMk continuous_const continuous_id : Continuous fun z : ℂ × ℂ => (p₁, z))
  have hBall : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n, ∃ r > (0 : ℝ), ball z r ⊆ A ab1 ab2 j := fun ab1 ab2 z => by
    obtain ⟨j, hj⟩ := hEv ab1 ab2 z
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hAo ab1 ab2 j) z hj
    exact ⟨j, r, hr, hsub⟩
  choose J r hr hrA using hBall
  have hSub : ∀ ab1 ab2 : Bool, ∃ t : Finset (ℂ × ℂ), K ⊆ ⋃ z ∈ t, ball z (r ab1 ab2 z / 2) := fun ab1 ab2 =>
    let ⟨t, _, ht⟩ := hKc.elim_nhds_subcover (fun z => ball z (r ab1 ab2 z / 2))
      (fun z _ => ball_mem_nhds z (half_pos (hr ab1 ab2 z)))
    ⟨t, ht⟩
  choose T hT using hSub
  let Z : Fin n → Bool → Bool → Set (ℂ × ℂ) := fun j ab1 ab2 =>
    ⋃ z ∈ (T ab1 ab2).filter (fun z => J ab1 ab2 z = j), closedBall z (r ab1 ab2 z / 2)
  have hZc : ∀ j ab1 ab2, IsCompact (Z j ab1 ab2) := fun j ab1 ab2 =>
    Finset.isCompact_biUnion _ (fun z _ => isCompact_closedBall z _)
  have hZA : ∀ j ab1 ab2, Z j ab1 ab2 ⊆ A ab1 ab2 j := fun j ab1 ab2 y hy => by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
    have hJ := (Finset.mem_filter.1 hz).2
    rw [← hJ]; exact hrA ab1 ab2 z (mem_ball.2 ((mem_closedBall.1 hyz).trans_lt (half_lt_self (hr ab1 ab2 z))))
  -- Step 3: compact tube lemma
  have hEvN : ∀ᶠ p in 𝓝 p₁, ∀ t : Fin n × Bool × Bool, ∀ z ∈ Z t.1 t.2.1 t.2.2, Base t.1 t.2.1 t.2.2 (p, z) :=
    Filter.eventually_all.2 fun t =>
      (hZc t.1 t.2.1 t.2.2).eventually_forall_of_forall_eventually
        (P := fun p z => Base t.1 t.2.1 t.2.2 (p, z)) (fun y hy => hZA t.1 t.2.1 t.2.2 hy)
  obtain ⟨N₀, hN₀, hN₀o, hp₁N₀⟩ := _root_.eventually_nhds_iff.1 hEvN
  refine ⟨N₀ ∩ Ω_s, Z, hN₀o.inter hΩo, ⟨hp₁N₀, hp₁⟩, fun _ hp => hp.2,
    fun j ab1 ab2 => (hZc j ab1 ab2).isClosed, fun ab1 ab2 z h1 h2 => ?_, fun p hp j ab1 ab2 z hz => ?_⟩
  · have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hT ab1 ab2 hzK)
    exact ⟨J ab1 ab2 w, Set.mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨hw, rfl⟩, ball_subset_closedBall hzw⟩⟩
  · obtain ⟨_, hInR, hq, hqb⟩ := hN₀ p hp.1 (j, ab1, ab2) z hz
    refine ⟨hInR, hq, hqb, ?_, ?_⟩
    · obtain ⟨v₁, hv₁, hd₁⟩ := hLabF j
      refine ⟨v₁, hv₁, ?_⟩
      have h := hd₁ _ hq; rwa [s3xd_ptc_ctp _ one_ne_zero] at h
    · obtain ⟨v₂, hv₂, hd₂⟩ := hLabB (sw j)
      refine ⟨v₂, hv₂, ?_⟩
      have h := hd₂ _ hqb.1; rwa [s3xd_ptc_conj] at h


end ProjectiveStep0
end

-- Proof adapted from S_h_4c2d_lorentz_family_local_chart_producer_caps_v1_v1.
section
/-! # Proof of `T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1` (S3.3x)
Take the S3.1 comparison family `Ω_m ∋ p₀`, apply the restriction-stable `ε`-chart
`T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1` (S3.3x-D1), apply the one-sided sky-core lemma
`T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1` (S3.3x-D2) on both sides, and cut the paired chart down to a
conjugation-symmetric open `Ω_p ⊆ Ω₁ ∩ Ω_fin ∩ N_F ∩ conj⁻¹ N_B`.  The barred core is the forward
core when `p₀` is real (all data then coincide literally) and the barred D2 core otherwise. -/





set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology Classical

private lemma s3xe_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (funext fun l => star_star (p.1 l)) (star_star p.2)
private lemma s3xe_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  ((continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)).comp continuous_fst).prodMk
    (Complex.continuous_conj.comp continuous_snd)
private lemma s3xe_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k) (S : Set (H1PassiveParameterV1 k)) (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k), IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s3xe_conjParam_cont), ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩,
      fun _ hp => hp.1, fun _ => by ext p; simp [Set.mem_preimage, s3xe_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩
private lemma s3xe_exI54 {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 α15 α16 α17 α18 α19 α20 α21 α22 α23 α24 α25 α26 α27 α28 α29 α30 α31 α32 α33 α34 α35 α36 α37 α38 α39 α40 α41 α42 α43 α44 α45 α46 α47 α48 α49 α50 α51 α52 α53 α54 : Sort*}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → α15 → α16 → α17 → α18 → α19 → α20 → α21 → α22 → α23 → α24 → α25 → α26 → α27 → α28 → α29 → α30 → α31 → α32 → α33 → α34 → α35 → α36 → α37 → α38 → α39 → α40 → α41 → α42 → α43 → α44 → α45 → α46 → α47 → α48 → α49 → α50 → α51 → α52 → α53 → α54 → Prop}
    (a1 : α1) (a2 : α2) (a3 : α3) (a4 : α4) (a5 : α5) (a6 : α6) (a7 : α7) (a8 : α8) (a9 : α9) (a10 : α10) (a11 : α11) (a12 : α12) (a13 : α13) (a14 : α14) (a15 : α15) (a16 : α16) (a17 : α17) (a18 : α18) (a19 : α19) (a20 : α20) (a21 : α21) (a22 : α22) (a23 : α23) (a24 : α24) (a25 : α25) (a26 : α26) (a27 : α27) (a28 : α28) (a29 : α29) (a30 : α30) (a31 : α31) (a32 : α32) (a33 : α33) (a34 : α34) (a35 : α35) (a36 : α36) (a37 : α37) (a38 : α38) (a39 : α39) (a40 : α40) (a41 : α41) (a42 : α42) (a43 : α43) (a44 : α44) (a45 : α45) (a46 : α46) (a47 : α47) (a48 : α48) (a49 : α49) (a50 : α50) (a51 : α51) (a52 : α52) (a53 : α53) (a54 : α54)
    (h : P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54) : ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, h⟩

private lemma s3xe_hide {P : Prop} (h : ∀ G : Prop, (P → G) → G) : P := h P id
private lemma s3xe_ex50 {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 α15 α16 α17 α18 α19 α20 α21 α22 α23 α24 α25 α26 α27 α28 α29 α30 α31 α32 α33 α34 α35 α36 α37 α38 α39 α40 α41 α42 α43 α44 α45 α46 α47 α48 α49 α50 : Sort*} {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → α15 → α16 → α17 → α18 → α19 → α20 → α21 → α22 → α23 → α24 → α25 → α26 → α27 → α28 → α29 → α30 → α31 → α32 → α33 → α34 → α35 → α36 → α37 → α38 → α39 → α40 → α41 → α42 → α43 → α44 → α45 → α46 → α47 → α48 → α49 → α50 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50) (k : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 → G) : G := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, h⟩ := h; exact k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 h
private lemma s3xe_ex4 {α1 α2 α3 α4 : Sort*} {P : α1 → α2 → α3 → α4 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4, P a1 a2 a3 a4) (k : ∀ a1 a2 a3 a4, P a1 a2 a3 a4 → G) : G := by
  obtain ⟨a1, a2, a3, a4, h⟩ := h; exact k a1 a2 a3 a4 h
private lemma s3xe_ex2 {α1 α2 : Sort*} {P : α1 → α2 → Prop} {G : Prop}
    (h : ∃ a1 a2, P a1 a2) (k : ∀ a1 a2, P a1 a2 → G) : G := by
  obtain ⟨a1, a2, h⟩ := h; exact k a1 a2 h
private lemma s3xe_and25 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ A24 ∧ A25)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → A20 → A21 → A22 → A23 → A24 → A25 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s3xe_and9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
private lemma s3xe_and6 {A1 A2 A3 A4 A5 A6 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

set_option maxHeartbeats 400000 in
/-- Final solution theorem for S3 Helper S3.3x (`T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1`). -/
private theorem S_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1_v1
    (hD1 : T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1)
    (hD2 : T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ Ω_c Ω₁ f₁ φ_exp ψ_exp
    g₁ e₁ S₁ hPLC r_g W_g hCapOpen
    _ hCapKeep hCapB2 hF1 _ _ hΩc_sub hΩc_sym hΩm hΩ₁o hK hΩ₁_sub _ p₀ hp₀K ε hε
  apply s3xe_hide; intro G hG
  obtain ⟨_, _, hKsub, hKsym, _, _, hΩ₀F, _, hΩ₀L⟩ := hPLC
  refine s3xe_ex4 (hΩm p₀ hp₀K) (fun Ω_m ρ_base J_aff_orig J_aff_orig_bar hΩmAll => ?_)
  refine s3xe_and9 hΩmAll (fun _ hp₀m hΩm_c hReal_m _ hPaired hPairedBar hGermF hGermB => ?_)
  -- Step 1: hypotheses of S3.3x-D1
  have hbar_c : ∀ p, h4ConjParamV1 p ∈ Ω_m → p ∈ Ω_c := fun p hp => by
    have h := hΩc_sym _ (hΩm_c hp); rwa [s3xe_conjParam_invol] at h
  have hU₀ : Ω_m ∪ h4ConjParamV1 ⁻¹' Ω_m ⊆ Ω₀ := Set.union_subset (fun p hp => hΩc_sub (hΩm_c hp))
    (fun p hp => hΩc_sub (hbar_c p (Set.mem_preimage.1 hp)))
  have hp₀core : (p₀, (0 : MPt)) ∈ F.base.pointCore := F.base.pointCore_center p₀ (hKsub hp₀K)
  have hp₀bcore : (h4ConjParamV1 p₀, (0 : MPt)) ∈ F.base.pointCore :=
    F.base.pointCore_center _ (hKsub (hKsym p₀ hp₀K))
  obtain ⟨Ω_fin, n, hD1All⟩ :=
    hD1 F f₁ Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ ε hF1
      (fun p hp => hΩ₀F (hΩc_sub (hΩm_c hp)))
      (fun p hp => hΩ₀F (hΩc_sub (hbar_c p (Set.mem_preimage.1 hp))))
      hp₀m hp₀core hp₀bcore (fun p hp => (hΩ₀L p (hU₀ hp)).1) hPaired hPairedBar
      Ω₀ r_g W_g hCapOpen
      (fun p hp hpCore i b c w hIn => hCapKeep p (hU₀ hp) hpCore i b c w hIn)
      (fun i j p hp y₁ hy₁ y₂ hy₂ ⟨ps, s, hps, h1, h2, h3⟩ =>
        hCapB2 i j p (hU₀ hp) y₁ hy₁ y₂ hy₂ ⟨ps, s, fun m => ⟨hU₀ (hps m).1, (hps m).2⟩, h1, h2, h3⟩) hε
  refine s3xe_ex50 hD1All (fun ref refBar chartSwap chartSwapBar R R_bar h_to h_to_bar h_from h_from_bar
    J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp _ JOp_bar _
    TOp TOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar
    q0 q0_bar rZ rTh phi_st phi_st_bar straight straight_bar iso isoInv iso_bar isoInv_bar τ_J τ_J_bar hD1b => ?_)
  refine s3xe_and25 hD1b (fun hΩfo hp₀f hΩf_m hn _ _ hSC hChF hChB hB8F hB8B
    hE1F hE2F hE3F hE4F' hE5F hE6F hE7F hE1B hE2B hE3B hE4B' hE5B hE6B hE7B => ?_)
  obtain ⟨Φ, c, hE4F⟩ := hE4F'
  obtain ⟨Φ_bar, c_bar, hE4B⟩ := hE4B'
  -- Step 2: one-sided sky cores (S3.3x-D2) on both sides
  have hΩfbo : IsOpen (h4ConjParamV1 ⁻¹' Ω_fin) := hΩfo.preimage s3xe_conjParam_cont
  have hp₀bf : h4ConjParamV1 p₀ ∈ h4ConjParamV1 ⁻¹' Ω_fin := by
    rw [Set.mem_preimage, s3xe_conjParam_invol]; exact hp₀f
  refine s3xe_ex2 (hD2 F Ω_fin p₀ (h4ConjParamV1 p₀) ε n ref refBar chartSwapBar R R_bar J_aff_bar U_sq U_sq_bar U_tgt_bar Φ c
      hΩfo hp₀f hp₀core (fun j => (hE7F j).1) hE7B hE1F (hE2F p₀ hp₀f) hE3F hE4F hE5F hE5B hE6F)
    (fun N_F Z_F hD2F => ?_)
  refine s3xe_and6 hD2F (fun hNFo hp₀NF _ hZFc hZFcov hGoodF => ?_)
  refine s3xe_ex2 (hD2 F (h4ConjParamV1 ⁻¹' Ω_fin) (h4ConjParamV1 p₀) p₀ ε n refBar ref chartSwap R_bar R J_aff U_sq_bar U_sq U_tgt
      Φ_bar c_bar hΩfbo hp₀bf hp₀bcore (fun i => (hE7B i).1) hE7F hE1B (hE2B _ hp₀bf) hE3B hE4B hE5B hE5F hE6B)
    (fun N_B Z_B hD2B => ?_)
  refine s3xe_and6 hD2B (fun hNBo hp₀NB _ hZBc hZBcov hGoodB => ?_)
  -- Step 3: the symmetric chart `Ω_p`
  obtain ⟨Ω_p, hΩpo, hp₀p, hΩpS, hΩpsym⟩ := s3xe_sym_open p₀ (Ω₁ ∩ Ω_fin ∩ N_F ∩ h4ConjParamV1 ⁻¹' N_B)
    (((hΩ₁o.inter hΩfo).inter hNFo).inter (hNBo.preimage s3xe_conjParam_cont)) ⟨⟨⟨hK hp₀K, hp₀f⟩, hp₀NF⟩, hp₀NB⟩
  have hΩp1 : Ω_p ⊆ Ω₁ := fun p hp => (hΩpS hp).1.1.1
  have hΩpf : Ω_p ⊆ Ω_fin := fun p hp => (hΩpS hp).1.1.2
  have hΩpNF : Ω_p ⊆ N_F := fun p hp => (hΩpS hp).1.2
  have hΩpbf : h4ConjParamV1 ⁻¹' Ω_p ⊆ h4ConjParamV1 ⁻¹' Ω_fin := Set.preimage_mono hΩpf
  have hΩpbNB : h4ConjParamV1 ⁻¹' Ω_p ⊆ N_B := fun pb hpb => by
    have h : h4ConjParamV1 (h4ConjParamV1 pb) ∈ N_B := (hΩpS (Set.mem_preimage.1 hpb)).2
    rwa [s3xe_conjParam_invol] at h
  -- Step 4: the barred core
  have hZbc : ∀ (i : Fin n) (ab1 ab2 : Bool),
      IsClosed (if h4ConjParamV1 p₀ = p₀ then Z_F i ab1 ab2 else Z_B i ab1 ab2) := by
    intro i ab1 ab2
    by_cases hreal : h4ConjParamV1 p₀ = p₀
    · rw [ite_eq_left hreal]; exact hZFc i ab1 ab2
    · rw [ite_eq_right hreal]; exact hZBc i ab1 ab2
  have hCovB : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_p, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
      ∃ i : Fin n, z ∈ (if h4ConjParamV1 p₀ = p₀ then Z_F i ab1 ab2 else Z_B i ab1 ab2) := by
    intro _ _ ab1 ab2 z h1 h2
    by_cases hreal : h4ConjParamV1 p₀ = p₀
    · obtain ⟨i, hi⟩ := hZFcov ab1 ab2 z h1 h2; exact ⟨i, by rw [ite_eq_left hreal]; exact hi⟩
    · obtain ⟨i, hi⟩ := hZBcov ab1 ab2 z h1 h2; exact ⟨i, by rw [ite_eq_right hreal]; exact hi⟩
  have hGoodB' : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_p, ∀ (i : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      z ∈ (if h4ConjParamV1 p₀ = p₀ then Z_F i ab1 ab2 else Z_B i ab1 ab2) →
      let j := chartSwap i
      let r₁ := f1ContactToPhase (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i) 1
      let rbar₁ := opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pb)))
        (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb))) j i r₁
      AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i ∧
      r₁ ∈ U_sq_bar i ∧
      rbar₁ ∈ f1ConjPhaseSet (U_sq j ∩ U_tgt i) ∧
      (∃ v₁ : H3ModQ, ((h4ConjParamV1 p₀, (0 : MPt)), v₁) ∈ F.base.labelledCore (refBar i) ∧
        dist (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i)
          (atlasCoord (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).phiY
            ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).Q 0
              ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).modPatch (refBar i)).1
              ((O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2).modPatch (refBar i)).2 (v₁ 0, v₁ 1)) (refBar i)) < ε) ∧
      (∃ v₂ : H3ModQ, ((p₀, (0 : MPt)), v₂) ∈ F.base.labelledCore (ref j) ∧
        dist (conjVec (f1PhaseToContact rbar₁))
          (atlasCoord (O p₀.1 p₀.2).phiY
            ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
              ((O p₀.1 p₀.2).modPatch (ref j)).2 (v₂ 0, v₂ 1)) (ref j)) < ε) := by
    intro pb hpb i ab1 ab2 z hz
    by_cases hreal : h4ConjParamV1 p₀ = p₀
    · rw [ite_eq_left hreal] at hz
      have hpbp : pb ∈ Ω_p := by rw [hΩpsym hreal] at hpb; exact hpb
      have h := hGoodF pb (hΩpNF hpbp) i ab1 ab2 z hz
      obtain ⟨hrefEq, hswEq, hREq, -, -, hJEq, hUtEq, hUsEq, -⟩ := hSC hreal (hReal_m hreal).2
      rw [hrefEq, hswEq, hREq, hJEq, hUtEq, hUsEq, hreal] at h
      rw [hrefEq, hREq, hUsEq, hreal]
      exact h
    · rw [ite_eq_right hreal] at hz
      exact hGoodB pb (hΩpbNB hpb) i ab1 ab2 z hz
  -- Step 5: package
  exact hG ⟨Ω_p, ρ_base, ρ_base, n, s3xe_exI54 ref refBar chartSwap chartSwapBar R R_bar h_to h_to_bar h_from h_from_bar
    J_aff_orig J_aff_orig_bar J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp JOp_bar TOp TOp_bar
    ZOp ZOp_bar jMod jMod_bar comp comp_bar V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar q0 q0_bar rZ rTh rZ rTh
    phi_st phi_st_bar straight straight_bar iso isoInv iso_bar isoInv_bar τ_J τ_J_bar
    (fun _ j ab1 ab2 z => z ∈ Z_F j ab1 ab2)
    (fun _ i ab1 ab2 z => z ∈ (if h4ConjParamV1 p₀ = p₀ then Z_F i ab1 ab2 else Z_B i ab1 ab2))
    ⟨hΩpo, hp₀p, hΩp1, hn,
     fun hreal => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24⟩ :=
        hSC hreal (hReal_m hreal).2
      exact ⟨hΩpsym hreal, e1, e2, e3, e4, e5, (hReal_m hreal).2, e6, e7, e8, e9, e10, e12, e13, e14, e15,
        e16, e17, e18, e19, rfl, rfl, rfl, e20, e21, e22, e23, e24,
        funext fun _ => funext fun i => funext fun ab1 => funext fun ab2 => funext fun z => by simp only [ite_eq_left hreal]⟩,
     fun Ω'' hO hS => hChF Ω'' hO (hS.trans hΩpf),
     fun Ω'' hO hS => hChB Ω'' hO (hS.trans hΩpbf),
     fun p hp => hGermF p (hΩf_m (hΩpf hp)),
     fun pb hpb => hGermB pb (Set.mem_preimage.2 (hΩf_m (hΩpf (Set.mem_preimage.1 hpb)))),
     fun p hp => hB8F p (hΩpf hp),
     fun pb hpb => hB8B pb (hΩpbf hpb),
     fun j ab1 ab2 => hΩpo.prod (hZFc j ab1 ab2).isOpen_compl,
     fun i ab1 ab2 => (hΩpo.preimage s3xe_conjParam_cont).prod (hZbc i ab1 ab2).isOpen_compl,
     fun _ _ ab1 ab2 z h1 h2 => hZFcov ab1 ab2 z h1 h2,
     hCovB,
     fun p hp j ab1 ab2 z hz => hGoodF p (hΩpNF hp) j ab1 ab2 z hz,
     hGoodB'⟩⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1_v1
    (arg0 : T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1)
    (arg1 : T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1 := by
  have aux0 : T_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_lorentz_family_local_sky_core_v1_projective_v1_v1 (@arg0)
  exact @ProjectiveStep1.S_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1_v1 (@arg1) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
