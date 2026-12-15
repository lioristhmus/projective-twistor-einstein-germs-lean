module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_torsor_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_affine_records_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem spinor_hat_ne_zero {v : SpinIndex → ℂ} (hv : v ≠ 0) :
    v (p1Hat (h1SpinorChartV1 v)) ≠ 0 := by
  by_cases h0 : v 0 = 0
  · simp only [h1SpinorChartV1, h0, decide_true, p1Hat, ite_true]
    intro h1
    apply hv
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · simp [h1SpinorChartV1, h0, p1Hat]

private theorem spinor_p1Same {v : SpinIndex → ℂ} {a : Bool}
    (ha : v (p1Hat a) ≠ 0) :
    P1Same (h1SpinorChartV1 v) (h1SpinorAffCoordV1 (h1SpinorChartV1 v) v)
      a (h1SpinorAffCoordV1 a v) := by
  by_cases h0 : v 0 = 0
  · cases a with
    | false =>
      simp [p1Hat] at ha
      exact absurd h0 ha
    | true =>
      simp only [h1SpinorChartV1, h0, decide_true]
      exact Or.inl ⟨rfl, rfl⟩
  · cases a with
    | false =>
      simp only [h1SpinorChartV1, h0, decide_false]
      exact Or.inl ⟨rfl, rfl⟩
    | true =>
      have h1 : v 1 ≠ 0 := by simpa [p1Hat] using ha
      simp only [h1SpinorChartV1, h0, decide_false, h1SpinorAffCoordV1, Bool.false_eq_true,
        ite_false, ite_true]
      exact Or.inr ⟨Bool.false_ne_true, div_ne_zero h1 h0, (inv_div (v 1) (v 0)).symm⟩

private theorem p1Spinor_hat_ne_zero (a : Bool) (z : ℂ) :
    p1Spinor a z (p1Hat a) ≠ 0 := by
  simp [p1Spinor]

private theorem p1Spinor_affCoord (a : Bool) (z : ℂ) :
    h1SpinorAffCoordV1 a (p1Spinor a z) = z := by
  cases a <;> simp [h1SpinorAffCoordV1, p1Spinor, p1Hat]

private theorem p1Same_to_spinor_hat {v : SpinIndex → ℂ} (hv : v ≠ 0)
    {a : Bool} {z : ℂ}
    (h : P1Same (h1SpinorChartV1 v) (h1SpinorAffCoordV1 (h1SpinorChartV1 v) v) a z) :
    v (p1Hat a) ≠ 0 ∧ h1SpinorAffCoordV1 a v = z := by
  have h0ne := spinor_hat_ne_zero hv
  rcases h with ⟨hEqA, hEqZ⟩ | ⟨hNeA, hNz, hInv⟩
  · subst hEqA
    exact ⟨h0ne, hEqZ⟩
  · cases hc : h1SpinorChartV1 v with
    | false =>
      cases a with
      | false => exact absurd hc hNeA
      | true =>
        have hv0 : v 0 ≠ 0 := by
          rw [hc] at h0ne
          simpa [p1Hat] using h0ne
        have hdiv : v 1 / v 0 ≠ 0 := by
          simpa [hc, h1SpinorAffCoordV1] using hNz
        have hv1 : v 1 ≠ 0 := left_ne_zero_of_mul (by
          rw [div_eq_mul_inv] at hdiv
          exact hdiv)
        refine ⟨by simpa [p1Hat] using hv1, ?_⟩
        rw [hInv]
        simp [hc, h1SpinorAffCoordV1, inv_div]
    | true =>
      have hv0 : v 0 = 0 := of_decide_eq_true hc
      have hzero : h1SpinorAffCoordV1 (h1SpinorChartV1 v) v = 0 := by
        simp [hc, h1SpinorAffCoordV1, hv0]
      exact absurd hzero hNz

private theorem spinorAffCoord_analytic (a : Bool) (v : SpinIndex → ℂ)
    (hv : v (p1Hat a) ≠ 0) :
    AnalyticAt ℂ (h1SpinorAffCoordV1 a) v := by
  cases a with
  | false =>
    have h0 : v 0 ≠ 0 := by simpa [p1Hat] using hv
    have heq : h1SpinorAffCoordV1 false = fun u => u 1 / u 0 := by
      funext u; simp [h1SpinorAffCoordV1]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (1 : SpinIndex)).analyticAt v).div
      ((ContinuousLinearMap.proj (R := ℂ) (0 : SpinIndex)).analyticAt v) h0
  | true =>
    have h1 : v 1 ≠ 0 := by simpa [p1Hat] using hv
    have heq : h1SpinorAffCoordV1 true = fun u => u 0 / u 1 := by
      funext u; simp [h1SpinorAffCoordV1]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (0 : SpinIndex)).analyticAt v).div
      ((ContinuousLinearMap.proj (R := ℂ) (1 : SpinIndex)).analyticAt v) h1

private theorem spinorPair_analytic (σ : P1P1Chart)
    (u : (SpinIndex → ℂ) × (SpinIndex → ℂ))
    (h1 : u.1 (p1Hat σ.1) ≠ 0) (h2 : u.2 (p1Hat σ.2) ≠ 0) :
    AnalyticAt ℂ
      (fun q : (SpinIndex → ℂ) × (SpinIndex → ℂ) =>
        (![h1SpinorAffCoordV1 σ.1 q.1, h1SpinorAffCoordV1 σ.2 q.2] : H3ModQ)) u := by
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact (spinorAffCoord_analytic σ.1 u.1 h1).comp_of_eq analyticAt_fst rfl
  · exact (spinorAffCoord_analytic σ.2 u.2 h2).comp_of_eq analyticAt_snd rfl

private theorem atlas_same_chart {ι : Type}
    {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (h : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (same : AtlasSame O phi p q) (i : ι) :
    (AtlasInChart O p i ↔ AtlasInChart O q i) ∧
      (AtlasInChart O p i → atlasCoord phi p i = atlasCoord phi q i) := by
  have back : q.2 ∈ O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (phi q.1 i) same.2)

private theorem angle_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

theorem S_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1_v1
    (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hTorsor : T_h_1_relative_torsor_parent_v1)
    (hMetric : T_9_10_joint_compact_metric_v1)
    (hRecords : T_9_10_joint_compact_affine_records_v1) :
    T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites R
  dsimp only
  let B := R.param
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
    fun s => opToCalibratedAffine (O s.1 s.2)
  let Λ : H1PassiveParameterV1 k → ℂ := fun s => L s.1 s.2
  let Of : H1PassiveParameterV1 k → IndependentOperatorTuple ι := fun s => O s.1 s.2
  let Qh : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) → ι × P9Pt :=
    h1CanonicalHomogeneousSkyV1 O
  have hRead := hReadout a Tin Rrad D L O sites R.base
  dsimp only at hRead
  obtain ⟨hCover, hChart⟩ := hRead
  have hOldAn (c : α) :
      AnalyticOnNhd ℂ
        (fun p : H1PassivePointV1 k × H3ModQ =>
          let o := O p.1.1.1 p.1.1.2
          let i := R.base.rootAtlas.index c
          atlasCoord o.phiY
            (o.Q p.1.2 (o.modPatch i).1 (o.modPatch i).2 (p.2 0, p.2 1)) i)
        (R.base.rootAtlas.X c ×ˢ R.base.rootAtlas.V c) := by
    have hOpenC : IsOpen (R.base.rootAtlas.X c ×ˢ R.base.rootAtlas.V c) :=
      (R.base.rootAtlas.open_base c).prod (R.base.rootAtlas.open_angle c)
    obtain ⟨_, ⟨hDenAn, hRatio⟩, _⟩ := hChart c
    intro p hp
    apply analyticAt_pi_iff.mpr
    intro j
    have hDiv : AnalyticAt ℂ
        (fun q : H1PassivePointV1 k × H3ModQ =>
          h1CoordSymbolActionReadV2 R.base c j q /
            opModPrincipal 0 (R.base.rootAtlas.standard c q.1 (R.base.localGenerator c q.1))
              (q.2 0, q.2 1) 1) p :=
      (R.coord_action_an c j p hp).div (hDenAn p hp) (hRatio p hp).1
    refine hDiv.congr ?_
    filter_upwards [hOpenC.mem_nhds hp] with q hq
    exact (hRatio q hq).2 j
  let Wspin (c : α) (σ : P1P1Chart) : Set ((SpinIndex → ℂ) × (SpinIndex → ℂ)) :=
    {u | u.1 (p1Hat σ.1) ≠ 0 ∧ u.2 (p1Hat σ.2) ≠ 0 ∧
      (![h1SpinorAffCoordV1 σ.1 u.1, h1SpinorAffCoordV1 σ.2 u.2] : H3ModQ) ∈
        R.base.rootAtlas.V c}
  have hWspinOpen (c : α) (σ : P1P1Chart) : IsOpen (Wspin c σ) := by
    have h1 : IsOpen {u : (SpinIndex → ℂ) × (SpinIndex → ℂ) | u.1 (p1Hat σ.1) ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply (p1Hat σ.1)).comp continuous_fst)
    have h2 : IsOpen {u : (SpinIndex → ℂ) × (SpinIndex → ℂ) | u.2 (p1Hat σ.2) ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply (p1Hat σ.2)).comp continuous_snd)
    let f : (SpinIndex → ℂ) × (SpinIndex → ℂ) → H3ModQ :=
      fun u => ![h1SpinorAffCoordV1 σ.1 u.1, h1SpinorAffCoordV1 σ.2 u.2]
    have hf : ContinuousOn f
        ({u | u.1 (p1Hat σ.1) ≠ 0} ∩ {u | u.2 (p1Hat σ.2) ≠ 0}) :=
      fun u hu => (spinorPair_analytic σ u hu.1 hu.2).continuousAt.continuousWithinAt
    have hEq : Wspin c σ =
        ({u | u.1 (p1Hat σ.1) ≠ 0} ∩ {u | u.2 (p1Hat σ.2) ≠ 0}) ∩
          f ⁻¹' R.base.rootAtlas.V c := by
      ext u
      simp [Wspin, f, and_assoc]
    rw [hEq]
    exact hf.isOpen_inter_preimage (h1.inter h2) (R.base.rootAtlas.open_angle c)
  have hPatchNbhd (s₀ : H1PassivePointV1 k) (c : α) (hs₀ : s₀ ∈ R.base.rootAtlas.X c) :
      ∃ N : Set (H1PassivePointV1 k),
        IsOpen N ∧ s₀ ∈ N ∧ N ⊆ R.base.rootAtlas.X c ∧
        ∀ s ∈ N, (O s.1.1 s.1.2).modPatch (R.base.rootAtlas.index c) =
          (O s₀.1.1 s₀.1.2).modPatch (R.base.rootAtlas.index c) := by
    obtain ⟨N₀, hN₀sub, hN₀o, hs₀N₀⟩ := mem_nhds_iff.mp (R.modPatch_locally_constant c s₀ hs₀)
    exact ⟨N₀ ∩ R.base.rootAtlas.X c, hN₀o.inter (R.base.rootAtlas.open_base c),
      ⟨hs₀N₀, hs₀⟩, inter_subset_right, fun s hs => hN₀sub hs.1⟩
  let patchU (s₀ : H1PassivePointV1 k) (c : α) : Set (H1PassivePointV1 k) :=
    if h : s₀ ∈ R.base.rootAtlas.X c then (hPatchNbhd s₀ c h).choose else univ
  have hPatchU_open (s₀ : H1PassivePointV1 k) (c : α) : IsOpen (patchU s₀ c) := by
    by_cases h : s₀ ∈ R.base.rootAtlas.X c
    · simp only [patchU, h, dite_true]
      exact (hPatchNbhd s₀ c h).choose_spec.1
    · simp only [patchU, h, dite_false]
      exact isOpen_univ
  have hPatchU_mem (s₀ : H1PassivePointV1 k) (c : α) : s₀ ∈ patchU s₀ c := by
    by_cases h : s₀ ∈ R.base.rootAtlas.X c
    · simp only [patchU, h, dite_true]
      exact (hPatchNbhd s₀ c h).choose_spec.2.1
    · simp only [patchU, h, dite_false]
      trivial
  have hPatchU_spec (s₀ : H1PassivePointV1 k) (c : α) (h : s₀ ∈ R.base.rootAtlas.X c) :
      patchU s₀ c ⊆ R.base.rootAtlas.X c ∧
      ∀ s ∈ patchU s₀ c,
        (O s.1.1 s.1.2).modPatch (R.base.rootAtlas.index c) =
          (O s₀.1.1 s₀.1.2).modPatch (R.base.rootAtlas.index c) := by
    simp only [patchU, h, dite_true]
    exact (hPatchNbhd s₀ c h).choose_spec.2.2
  let siteNbhd (s₀ : H1PassivePointV1 k) : Set (H1PassivePointV1 k) :=
    R.skyParent ∩ ⋂ c : α, patchU s₀ c
  have hSiteNbhd_open (s₀ : H1PassivePointV1 k) : IsOpen (siteNbhd s₀) :=
    R.skyParent_open.inter (isOpen_iInter_of_finite fun c => hPatchU_open s₀ c)
  have hSiteNbhd_mem (s₀ : H1PassivePointV1 k) (hs₀ : s₀ ∈ R.base.pointCore) :
      s₀ ∈ siteNbhd s₀ :=
    ⟨R.skyParent_core hs₀, mem_iInter.mpr fun c => hPatchU_mem s₀ c⟩
  let P : Set (H1PassivePointV1 k) := ⋃ s₀ ∈ R.base.pointCore, siteNbhd s₀
  have hP_open : IsOpen P := isOpen_biUnion fun s₀ _ => hSiteNbhd_open s₀
  have hP_core : R.base.pointCore ⊆ P :=
    fun s₀ hs₀ => mem_biUnion hs₀ (hSiteNbhd_mem s₀ hs₀)
  have hP_sky : P ⊆ R.skyParent :=
    iUnion₂_subset fun _ _ => inter_subset_left
  have hP_param : P ⊆ B ×ˢ univ :=
    hP_sky.trans (R.skyParent_subset.trans inter_subset_right)
  have hIndB : ∀ s ∈ B, IsIndependentOperatorObjectV2 (Λ s) (Of s) :=
    fun s hs => R.base.fibre s (R.param_subset hs)
  have hSameSky : ∀ p ∈ P, ∀ (a' b' : Bool) (z : ℂ × ℂ),
      AtlasSame (Of p.1).OY (Of p.1).phiY
        (Qh (p, (p1Spinor a' z.1, p1Spinor b' z.2))) ((Of p.1).Q p.2 a' b' z) := by
    intro p hp a' b' z
    have hCompat := (R.sky_at p (hP_sky hp)).1
    have h1 := spinor_p1Same (p1Spinor_hat_ne_zero a' z.1)
    have h2 := spinor_p1Same (p1Spinor_hat_ne_zero b' z.2)
    rw [p1Spinor_affCoord] at h1 h2
    exact hCompat _ _ _ a' b' z ⟨h1, h2⟩
  have hHomRead : ∀ p : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k),
      p.1 ∈ P → p.2.1 ≠ 0 → p.2.2 ≠ 0 →
      ∃ i : ι, (∀ᶠ q in 𝓝 p, AtlasInChart (Of q.1.1).OY (Qh q) i) ∧
        AnalyticAt ℂ (fun q : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) =>
          atlasCoord (Of q.1.1).phiY (Qh q) i) p := by
    intro p hpP hlam hpi
    obtain ⟨s₀, hs₀Core, hpNbhd⟩ := mem_iUnion₂.mp hpP
    let a₀ := h1SpinorChartV1 p.2.1
    let b₀ := h1SpinorChartV1 p.2.2
    let z₀ := (h1SpinorAffCoordV1 a₀ p.2.1, h1SpinorAffCoordV1 b₀ p.2.2)
    obtain ⟨c, v₀, hv₀Core, hSame₀⟩ := hCover s₀ hs₀Core a₀ b₀ z₀
    have hv₀Act := R.base.rootCore_actual c hv₀Core
    have hs₀X : s₀ ∈ R.base.rootAtlas.X c := hv₀Act.2.1
    have hv₀V : v₀ ∈ R.base.rootAtlas.V c := hv₀Act.2.2
    let i := R.base.rootAtlas.index c
    let σ := (O s₀.1.1 s₀.1.2).modPatch i
    obtain ⟨hLamHat, hLamEq⟩ := p1Same_to_spinor_hat hlam hSame₀.1
    obtain ⟨hPiHat, hPiEq⟩ := p1Same_to_spinor_hat hpi hSame₀.2
    have hpW : p.2 ∈ Wspin c σ := by
      refine ⟨hLamHat, hPiHat, ?_⟩
      have hVec : (![h1SpinorAffCoordV1 σ.1 p.2.1, h1SpinorAffCoordV1 σ.2 p.2.2] : H3ModQ) = v₀ := by
        rw [hLamEq, hPiEq, angle_eta]
      rw [hVec]
      exact hv₀V
    have hpPatch : p.1 ∈ patchU s₀ c := mem_iInter.mp hpNbhd.2 c
    have hNo : IsOpen (R.skyParent ∩ patchU s₀ c) := R.skyParent_open.inter (hPatchU_open s₀ c)
    have hOpenNW : IsOpen ((R.skyParent ∩ patchU s₀ c) ×ˢ Wspin c σ) :=
      hNo.prod (hWspinOpen c σ)
    have hpNW : p ∈ (R.skyParent ∩ patchU s₀ c) ×ˢ Wspin c σ := ⟨⟨hpNbhd.1, hpPatch⟩, hpW⟩
    let wMap : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) → H1PassivePointV1 k × H3ModQ :=
      fun q => (q.1, ![h1SpinorAffCoordV1 σ.1 q.2.1, h1SpinorAffCoordV1 σ.2 q.2.2])
    have hAgree (q : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k))
        (hq : q ∈ (R.skyParent ∩ patchU s₀ c) ×ˢ Wspin c σ) :
        AtlasInChart (Of q.1.1).OY (Qh q) i ∧
        atlasCoord (Of q.1.1).phiY (Qh q) i =
          atlasCoord (Of q.1.1).phiY
            ((Of q.1.1).Q q.1.2 ((Of q.1.1).modPatch i).1 ((Of q.1.1).modPatch i).2
              ((wMap q).2 0, (wMap q).2 1)) i := by
      rcases hq with ⟨⟨hqSky, hqPatch⟩, hqW⟩
      have hqX : q.1 ∈ R.base.rootAtlas.X c := (hPatchU_spec s₀ c hs₀X).1 hqPatch
      have hModEq : (Of q.1.1).modPatch i = σ := (hPatchU_spec s₀ c hs₀X).2 q.1 hqPatch
      have hSame1 := spinor_p1Same hqW.1
      have hSame2 := spinor_p1Same hqW.2.1
      have hAtlasSame : AtlasSame (Of q.1.1).OY (Of q.1.1).phiY (Qh q)
          ((Of q.1.1).Q q.1.2 σ.1 σ.2
            (h1SpinorAffCoordV1 σ.1 q.2.1, h1SpinorAffCoordV1 σ.2 q.2.2)) :=
        (R.sky_at q.1 hqSky).1 _ _ _ σ.1 σ.2 _ ⟨hSame1, hSame2⟩
      obtain ⟨U₀, hLift⟩ := R.base.rootAtlas.lift c q.1 hqX
      have hPtCone :
          ((h1SpinorAffCoordV1 σ.1 q.2.1, h1SpinorAffCoordV1 σ.2 q.2.2), (1 : ℂ)) ∈
            h1SymbolCone (R.base.rootAtlas.V c) :=
        ⟨hqW.2.2, one_ne_zero⟩
      have hInMod : AtlasInChart (Of q.1.1).OY
          ((Of q.1.1).Q q.1.2 ((Of q.1.1).modPatch i).1 ((Of q.1.1).modPatch i).2
            (h1SpinorAffCoordV1 σ.1 q.2.1, h1SpinorAffCoordV1 σ.2 q.2.2)) i :=
        (hLift.2.2.2.2.2.2 _ hPtCone).1
      have hInSig : AtlasInChart (Of q.1.1).OY
          ((Of q.1.1).Q q.1.2 σ.1 σ.2
            (h1SpinorAffCoordV1 σ.1 q.2.1, h1SpinorAffCoordV1 σ.2 q.2.2)) i := by
        simpa only [hModEq] using hInMod
      have hObjq := hIndB q.1.1 ((R.skyParent_subset hqSky).2.1)
      have hHolo : IsHoloAtlas 5 (Of q.1.1).UY (Of q.1.1).OY (Of q.1.1).phiY :=
        hObjq.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      have hSameChart := atlas_same_chart hHolo hAtlasSame i
      have hInQh : AtlasInChart (Of q.1.1).OY (Qh q) i := hSameChart.1.mpr hInSig
      refine ⟨hInQh, ?_⟩
      have hEq1 := hSameChart.2 hInQh
      simpa only [wMap, hModEq, Matrix.cons_val_zero, Matrix.cons_val_one] using hEq1
    refine ⟨i, Filter.eventually_of_mem (hOpenNW.mem_nhds hpNW) fun q hq => (hAgree q hq).1, ?_⟩
    have hwAn : AnalyticAt ℂ wMap p :=
      analyticAt_fst.prod
        ((spinorPair_analytic σ p.2 hLamHat hPiHat).comp_of_eq analyticAt_snd rfl)
    have hwpMem : wMap p ∈ R.base.rootAtlas.X c ×ˢ R.base.rootAtlas.V c :=
      ⟨(hPatchU_spec s₀ c hs₀X).1 hpPatch, hpW.2.2⟩
    have hCompAn := (hOldAn c (wMap p) hwpMem).comp_of_eq hwAn rfl
    refine hCompAn.congr ?_
    filter_upwards [hOpenNW.mem_nhds hpNW] with q hq
    exact (hAgree q hq).2.symm
  have hRel : H1RelativeContactSkyCoordinatesV1 B P Cf Qh :=
    hTorsor B P Λ Of Qh hP_open hP_param hIndB (fun p hp => R.sky_at p (hP_sky hp))
      R.transition_an R.torsorParent R.torsorParent_open R.torsorParent_actual
      R.torsorParent_conic R.torsorParent_covers R.torsor_neg1_an hHomRead hSameSky
  have hKcompact : IsCompact K :=
    R.base.parameter_compact.prod (isCompact_closedBall (0 : ℂ) Rrad)
  have hKpt : ∀ s ∈ K, (s, (0 : MPt)) ∈ P :=
    fun s hs => hP_core (R.base.pointCore_center s hs)
  have hCalB : ∀ s ∈ B, IsCalibratedAffineObject (Λ s) (Cf s) :=
    fun s hs => (hIndB s hs).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ω, r, G, Cbd, R₀, hΩo, hKΩ, hΩcomp, hr, hUsub, hGan, hGdet, hΛan,
      hRecEin, hCpos, hR0pos, hBounds, hCompAn, hGermEq, hFam⟩ :=
    hRecords B K P Λ Cf Qh hRel hKcompact hKpt hCalB
  have hRecFull : ∀ s ∈ Ω,
      G (s, 0) = FixedTangent.metric ∧
      CalibratedAffineRecovers (Cf s) (fun x => G (s, x)) ∧
      IsMarkedEinsteinGerm (Λ s) (fun x => G (s, x)) ∧
      ∀ g : MetricField, CalibratedAffineRecovers (Cf s) g →
        (fun x => G (s, x)) =ᶠ[𝓝 (0 : MPt)] g := by
    intro s hs
    have hsP : ∀ t ∈ ({s} : Set (H1PassiveParameterV1 k)), (t, (0 : MPt)) ∈ P := by
      intro t ht
      rw [mem_singleton_iff.mp ht]
      exact hUsub ⟨hs, Metric.mem_ball_self hr⟩
    obtain ⟨Ωs, _, Gs, _, hsΩs, _, _, _, _, hGsSpec⟩ :=
      hMetric B {s} P Λ Cf Qh hRel isCompact_singleton hsP hCalB
    obtain ⟨hGs0, _, hGsUniq⟩ := hGsSpec s (hsΩs (mem_singleton s))
    have hEqG : (fun x => Gs (s, x)) =ᶠ[𝓝 (0 : MPt)] (fun x => G (s, x)) :=
      hGsUniq (fun x => G (s, x)) (hRecEin s hs).1
    refine ⟨(hEqG.self_of_nhds).symm.trans hGs0, (hRecEin s hs).1, (hRecEin s hs).2, ?_⟩
    intro g hg
    exact hEqG.symm.trans (hGsUniq g hg)
  exact ⟨P, hP_open, hP_core, hP_sky, hRel, Ω, r, G, Cbd, R₀,
    hΩo, hKΩ, hΩcomp, hr, hUsub, hGan, hGdet, hΛan, hRecFull,
    hCpos, hR0pos, hBounds, hCompAn, hGermEq, hFam⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
