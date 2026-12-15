module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_family_prescribed_root_sheaf_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_symm
import Mathlib.Tactic.NormNum

/-!
# Solution Card: Relative-Family Records, Prescribed-Sheaf Root Lift, and All-Weyl / `Λ = 0` Realization (`S_9_10_relative_family_records_sheaf_counit_v1_projective_v1_v1`)

Thin, universal assembly from 8 closed theorem cards (completely independent of any specific
existential presentation `P`):
1. Combines `T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1` with `HasSameRootedRetainedIndependentCounitProjective`
   to identify each retained fibre's counit-decoded Einstein germ with the jointly holomorphic family
   metric `G (u, ·)` and its complete holomorphic curvature records `Up u, Um u`.
2. Combines `T_h_1_family_prescribed_root_sheaf_lift_v1` and `T_h_1_slit_moving_point_pullback_v1`
   with `HasSameRootedIndependentCounit` to lift any family prescribed-root sheaf calibration
   (with no pre-cooked `rootAtlas`) to fibrewise rooted counits on the same `(P, pick)`.
3. Combines `HasSameRootedOriginalUnit` with `T_8_2_chiral_limits_core_v1`, `T_2_4_metric_level`,
   and `T_2_4_generated_ray_at_one_bridge_v1` to realize `pick.operator` explicitly at all `Λ : ℂ`
   (including `Λ = 0`) and across pure self-dual, pure anti-self-dual, mixed Petrov/Weyl, and flat
   Minkowski regimes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

private def s2K5Direction (i j : K5Chart) : Bool :=
  if i.1 = j.1 then !i.2 && j.2 else !i.1 && j.1

private theorem s2K5Direction_opposite (i j : K5Chart) :
    i ≠ j → s2K5Direction i j = !s2K5Direction j i := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> decide

private theorem s2K5Direction_diagonal (i : K5Chart) : s2K5Direction i i = false := by
  rcases i with ⟨i₁, i₂⟩
  cases i₁ <;> cases i₂ <;> decide

private lemma s2_atlas_to_local_at_zero {ι α : Type} [Fintype α]
    {Q : IndependentOperatorTuple ι} {y : MPt} {ret : MPt → ι → H3ModQ → Prop}
    (hy : y = 0)
    (A' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => Q) (fun _ : MPt => y) ret) :
    ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α)
        (fun _ : MPt => Q) (fun _ => (0 : MPt)),
      (∀ c, R_old.index c = A'.index c) ∧
      (∀ c, R_old.X c = A'.X c) ∧
      (∀ c, R_old.V c = A'.V c) ∧
      (∀ c, R_old.standard c 0 = A'.standard c 0) ∧
      (∀ c q, (R_old.line c).frame.line (0, q) = (A'.line c).frame.line (0, q)) ∧
      (∀ c q, (R_old.line c).frame.relativeSquare (0, q) =
        (A'.line c).frame.relativeSquare (0, q)) ∧
      (∀ c, (R_old.line c).frame.baseFrame 0 = (A'.line c).frame.baseFrame 0) ∧
      R_old.flat 0 = A'.flat 0 := by
  subst hy
  exact ⟨
    { index := A'.index
      X := A'.X
      V := A'.V
      open_base := A'.open_base
      open_angle := A'.open_angle
      standard := A'.standard
      line := A'.line
      lift := A'.lift
      flat := A'.flat
      flat_iso := A'.flat_iso
      square := A'.square
      angular := A'.angular },
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl⟩

private lemma s2_pullback_const_zero {B ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {ret : B → ι → H3ModQ → Prop}
    (hPull : T_h_1_slit_moving_point_pullback_v1)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x ret)
    (s₀ : B) (hx₀ : x s₀ = 0) :
    ∃ R_old : H1LocalSlitProjectiveCalibrationV1 (α := α)
        (fun _ : MPt => O s₀) (fun _ => (0 : MPt)),
      (∀ c, R_old.index c = A.index c) ∧
      (∀ c, (0 : MPt) ∈ R_old.X c ↔ s₀ ∈ A.X c) ∧
      (∀ c, R_old.V c = A.V c) ∧
      (∀ c, R_old.standard c 0 = A.standard c s₀) ∧
      (∀ c q, (R_old.line c).frame.line (0, q) = (A.line c).frame.line (s₀, q)) ∧
      (∀ c q, (R_old.line c).frame.relativeSquare (0, q) =
        (A.line c).frame.relativeSquare (s₀, q)) ∧
      (∀ c, (R_old.line c).frame.baseFrame 0 = (A.line c).frame.baseFrame s₀) ∧
      R_old.flat 0 = A.flat s₀ := by
  obtain ⟨A', hIdx, hX, hV, hStd, hFlat, hLine, hSq, hBase, _⟩ :=
    hPull A (Set.univ : Set MPt) (fun _ : MPt => s₀) isOpen_univ analyticOnNhd_const
  obtain ⟨R_old, hIdx', hX', hV', hStd', hLine', hSq', hBase', hFlat'⟩ :=
    s2_atlas_to_local_at_zero hx₀ A'
  refine ⟨R_old,
    fun c => (hIdx' c).trans (hIdx c),
    fun c => ?_,
    fun c => (hV' c).trans (hV c),
    fun c => (hStd' c).trans (congrFun (congrFun hStd c) 0),
    fun c q => (hLine' c q).trans (hLine c 0 q),
    fun c q => (hSq' c q).trans (hSq c 0 q),
    fun c => (hBase' c).trans (hBase c 0),
    hFlat'.trans (congrFun hFlat 0)⟩
  rw [hX' c, hX c]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

private lemma s2_realize_single_input
    {P : GenerationPresentation} {pick : SameRootedSourceSelection P}
    (hUnit : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hCongr : T_4_3_marked_einstein_germ_congr)
    (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a) :
    let a₀ := singleGenerationInput Λ a
    let ha₀ := sameRootedSingleInput Λ a ha
    ∃ (u : SameSourceAnalyticRequest P a₀)
      (v : SameSourceOverlapRequest u.Tc)
      (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
      let out := pick.operator a₀ ha₀ u v 0 h0
      IsIndependentOperatorObjectV2 Λ out.tuple ∧
      h4HasOrder0SymbolLaw out.tuple ∧
      IsCalibratedAffineObject Λ (opToCalibratedAffine out.tuple) ∧
      ∃ g : MetricField,
        CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
        IsMarkedEinsteinGerm Λ g ∧
        normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
        germPlusRecord Λ g = generationPlus a ∧
        germMinusRecord Λ g = generationMinus a ∧
        ∀ δ' ρ' : ℝ, IsOriginalInput (germInput Λ g δ' ρ') →
          OriginalInputEquiv (germInput Λ g δ' ρ') a := by
  let a₀ := singleGenerationInput Λ a
  let ha₀ := sameRootedSingleInput Λ a ha
  have hU := hUnit a₀ ha₀
  obtain ⟨W, hW⟩ := hU.2.2.2.2.2.2.1 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  let u : SameSourceAnalyticRequest P a₀ :=
    ⟨2, 3, 4, by norm_num, by norm_num, by norm_num, W, hW⟩
  let v : SameSourceOverlapRequest u.Tc :=
    ⟨(5 : ℝ) / 4, (5 : ℝ) / 4, by norm_num, by norm_num, by norm_num,
      s2K5Direction, s2K5Direction_opposite, s2K5Direction_diagonal⟩
  obtain ⟨ℓ, ℓMax, K, Cc, _, hUnif, _, _, hOverlaps⟩ := hU.2.2.2.2.2.2.2 u
  obtain ⟨_, _, _, hRetSub, hΩSub, _, _, _, hAt⟩ := hOverlaps v
  have h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v :=
    hRetSub (Set.mem_singleton 0)
  obtain ⟨C₀, g, n, C₁, ref, ref', _, _, hCO, hIndOp, hOrd0, _, hRecRay, hRecCO,
    _, _, _, _, _, _, _, _, _, _, _, hRecUniq⟩ := hAt 0 h0
  have hRay := hBridge.1 P 0 a₀ W (pick.analytic a₀ ha₀ u) ha₀ hW.2.2.2.2.1 hUnif.1 0 (hΩSub h0)
  obtain ⟨_, _, _, g_ray, _, hgRayUniq, hgRayEin, _⟩ := hRay
  have hgEin : IsMarkedEinsteinGerm Λ g :=
    hCongr Λ g g_ray (hgRayUniq g hRecRay) hgRayEin
  have hLam : normalProlongationLambda g (fun _ => 1) 0 = Λ :=
    hCO.2.2.2.2.2.2.2.2.2.2 g hRecCO
  obtain ⟨hgp, hgm, hEquiv⟩ := hRecUniq g hRecCO
  exact ⟨u, v, h0, hIndOp, hOrd0, hCO, g, hRecCO, hgEin, hLam, hgp, hgm, hEquiv⟩

private lemma s2_realize_marked_germ
    {P : GenerationPresentation} {pick : SameRootedSourceSelection P}
    (hUnit : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha)
    (hMetric : T_2_4_metric_level)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hCongr : T_4_3_marked_einstein_germ_congr)
    (hIsoSymm : T_2_4_fixed_mark_isometric_symm)
    (Λ : ℂ) (h : MetricField) (hhEin : IsMarkedEinsteinGerm Λ h) :
    ∃ (δ ρ_in : ℝ) (ha : IsOriginalInput (germInput Λ h δ ρ_in)),
      let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
      let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
      ∃ (u : SameSourceAnalyticRequest P a₀)
        (v : SameSourceOverlapRequest u.Tc)
        (h0 : (0 : GenerationParam 0) ∈ pick.domain a₀ ha₀ u v),
        let out := pick.operator a₀ ha₀ u v 0 h0
        IsIndependentOperatorObjectV2 Λ out.tuple ∧
        h4HasOrder0SymbolLaw out.tuple ∧
        ∃ g : MetricField,
          CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g ∧
          IsMarkedEinsteinGerm Λ g ∧
          normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
          germPlusRecord Λ g = germPlusRecord Λ h ∧
          germMinusRecord Λ g = germMinusRecord Λ h ∧
          FixedMarkIsometric g h ∧ FixedMarkIsometric h g := by
  obtain ⟨_, _, δ, ρ_in, ha⟩ := (hMetric Λ).2.1 h hhEin
  obtain ⟨hGenP, hGenM⟩ := hBridge.2 Λ h hhEin δ ρ_in ha
  obtain ⟨u, v, h0, hIndOp, hOrd0, _, g, hRecCO, hgEin, hLam, hgp, hgm, hEquiv⟩ :=
    s2_realize_single_input hUnit hBridge hCongr Λ (germInput Λ h δ ρ_in) ha
  obtain ⟨_, _, δ', ρ', haG⟩ := (hMetric Λ).2.1 g hgEin
  have hIsoGH : FixedMarkIsometric g h :=
    (hMetric Λ).2.2.1 g h hgEin hhEin δ' ρ' δ ρ_in haG ha (hEquiv δ' ρ' haG)
  have hIsoHG : FixedMarkIsometric h g := hIsoSymm Λ g h hgEin hhEin hIsoGH
  exact ⟨δ, ρ_in, ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
    hgp.trans hGenP, hgm.trans hGenM, hIsoGH, hIsoHG⟩

/-- Proof of `T_9_10_relative_family_records_sheaf_counit_v1_projective_v1` from eight closed theorem cards. -/
theorem S_9_10_relative_family_records_sheaf_counit_v1_projective_v1_v1
    (hRelBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hSheafLift : T_h_1_family_prescribed_root_sheaf_lift_v1)
    (hPull : T_h_1_slit_moving_point_pullback_v1)
    (hChiralCore : T_8_2_chiral_limits_core_v1)
    (hMetric : T_2_4_metric_level)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hCongr : T_4_3_marked_einstein_germ_congr)
    (hIsoSymm : T_2_4_fixed_mark_isometric_symm) :
    T_9_10_relative_family_records_sheaf_counit_v1_projective_v1 := by
  intro P pick hUnit hIndep hRetained
  refine ⟨?_, ?_, ?_⟩
  · -- Clause (1): Relative bounded independent operator family + retained fibre counit
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites R
    obtain ⟨P_open, hP_open, hCoreSub, hPSub, hRelSky, Ω, r, G, Cbd, R₀,
      hΩ_open, hKSub, hClComp, hrPos, hΩrSub, hGAn, hGSym, hΛAn, hGSpec,
      hCbdPos, hR₀Pos, hFactBd, hCompAn, hRecGerm, hCech⟩ :=
      hRelBridge a Tin Rrad D L O sites R
    refine ⟨P_open, hP_open, hCoreSub, hPSub, hRelSky, Ω, r, G, Cbd, R₀,
      hΩ_open, hKSub, hClComp, hrPos, hΩrSub, hGAn, hGSym, hΛAn, hGSpec,
      hCbdPos, hR₀Pos, hFactBd, hCompAn, hRecGerm, hCech, ?_⟩
    intro u hu
    have huΩ : u ∈ Ω := hKSub hu
    obtain ⟨hs, hO, _, K_ep, hKeep, hStd, hCov, hFlat, hCounit⟩ := hRetained R.base u hu
    have hCalU : IsCalibratedAffineObject (L u.1 u.2) (opToCalibratedAffine (O u.1 u.2)) :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hLamG : normalProlongationLambda (fun x => G (u, x)) (fun _ => 1) 0 = L u.1 u.2 :=
      hCalU.2.2.2.2.2.2.2.2.2.2 (fun x => G (u, x)) (hGSpec u huΩ).2.1
    refine ⟨hs, hO, hLamG, K_ep, hKeep, hStd, hCov, hFlat, hCounit, ?_⟩
    intro g hgRec
    have hgEq : (fun x => G (u, x)) =ᶠ[𝓝 (0 : MPt)] g := (hGSpec u huΩ).2.2.2 g hgRec
    classical
    let g' : H1PassiveParameterV1 k → MetricField :=
      fun q => if q = u then g else fun x => G (q, x)
    have hg'Rec : ∀ t ∈ Ω, CalibratedAffineRecovers (opToCalibratedAffine (O t.1 t.2)) (g' t) := by
      intro t ht
      by_cases htu : t = u
      · subst htu; simpa [g'] using hgRec
      · simp only [g', htu, ↓reduceIte]; exact (hGSpec t ht).2.1
    obtain ⟨hEqP, hEqM⟩ := hRecGerm g' hg'Rec u huΩ
    have hPlusEq : germPlusRecord (L u.1 u.2) g =
        germPlusRecord (L u.1 u.2) (fun x => G (u, x)) := by
      simpa [g'] using hEqP.self_of_nhds.symm
    have hMinusEq : germMinusRecord (L u.1 u.2) g =
        germMinusRecord (L u.1 u.2) (fun x => G (u, x)) := by
      simpa [g'] using hEqM.self_of_nhds.symm
    exact ⟨hgEq, hPlusEq, hMinusEq, hCalU.2.2.2.2.2.2.2.2.2.2 g hgRec⟩
  · -- Clause (2): Family prescribed root sheaf calibration lift + fibre counit on same (P, pick)
    intro B ι _ _ _ P_site O x K χ
    obtain ⟨anchor, α, finite, A, rootCore, localGenerator, hAnchor, hSub, hCoreComp,
      hCoreSub, hCoreCov, hStd, hGenAn, hGenJoint, hGenNe, hGenOne, hMargins,
      hFlatIso, hFlatRef, hAngAnchor, hAngRead, hSlitRead⟩ := hSheafLift χ
    refine ⟨anchor, α, finite, A, rootCore, localGenerator, hAnchor, hSub, hCoreComp,
      hCoreSub, hCoreCov, hStd, hGenAn, hGenJoint, hGenNe, hGenOne, hMargins,
      hFlatIso, hFlatRef, hAngAnchor, hAngRead, hSlitRead, ?_⟩
    let _ : Fintype α := finite
    intro s₀ Λ hs₀ hx₀ hO₀ hSkyCov
    obtain ⟨R_old, hIdx, hX, hV, hStdEq, hLineEq, hSqEq, hBaseEq, hFlatEq⟩ :=
      s2_pullback_const_zero hPull A s₀ hx₀
    have hOldStd : SameSourceOldStraightening R_old := by
      intro c hc
      obtain ⟨q, rZ, rTheta, phase, straight, inv, hCh⟩ := hStd c s₀ ((hX c).mp hc)
      refine ⟨q, R_old.V c, rZ, rTheta, phase, straight, inv, Subset.rfl, ?_⟩
      rw [hIdx c, hV c, hStdEq c]
      rwa [hx₀] at hCh
    have hOldCov : SameSourceOldAngularCover R_old := by
      intro a b q
      obtain ⟨i, h1, h2, hK⟩ := hSkyCov a b q
      obtain ⟨c, hci, hcore⟩ := hCoreCov i (s₀, _) hK
      obtain ⟨_, hXc, hVc⟩ := hCoreSub c hcore
      refine ⟨c, (hX c).mpr hXc, ?_, ?_, ?_⟩
      · simpa only [hIdx c, hci] using h1
      · simpa only [hIdx c, hci] using h2
      · simpa only [hIdx c, hci, hV c] using hVc
    have hOldFlat : R_old.flat 0 ((false, false), false) f1CalibratedConePt = (O s₀).coneFrame 0 := by
      rw [hFlatEq, ← hx₀]
      exact hFlatRef s₀ hs₀
    have hCounit := hIndep Λ ι α (O s₀) (fun _ => 0) R_old hO₀ rfl hOldStd hOldCov hOldFlat
    exact ⟨R_old, hIdx, hX, hV, hStdEq, hLineEq, hSqEq, hBaseEq, hFlatEq,
      hOldStd, hOldCov, hOldFlat, hCounit⟩
  · -- Clause (3): Explicit Λ = 0 & pure-chiral / all-Weyl (Petrov) realization via pick.operator
    refine ⟨fun Λ a ha => s2_realize_single_input hUnit hBridge hCongr Λ a ha, ?_, ?_⟩
    · intro Λ U₀ V₀
      obtain ⟨hSD, hASD, hMix⟩ := hChiralCore.2.2.2.2.2.2 Λ U₀ V₀
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨h, ρ, E, hhEin, hhNorm, hhFrame, hU0, hUhi, hPos, hSDW, hWeyl⟩ := hSD
        obtain ⟨δ, ρ_in, ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
          hgp, hgm, hIsoGH, hIsoHG⟩ :=
          s2_realize_marked_germ hUnit hMetric hBridge hCongr hIsoSymm Λ h hhEin
        have hPosIn : IsPurePositiveInput (germInput Λ h δ ρ_in) :=
          (hChiralCore.2.2.1 Λ h δ ρ_in hhEin ha).1.mp hPos
        have hPosG : IsPurePositiveChiralRecord Λ g := fun r => by
          rw [hgm]; exact hPos r
        exact ⟨h, ρ, E, δ, ρ_in, hhEin, hhNorm, hhFrame, hU0, hUhi, hPos, hSDW, hWeyl,
          ha, hPosIn, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam, hPosG,
          hgp, hgm, hIsoGH, hIsoHG⟩
      · obtain ⟨h, ρ, E, hhEin, hhNorm, hhFrame, hV0, hVhi, hNeg, hASDW, hWeyl⟩ := hASD
        obtain ⟨δ, ρ_in, ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
          hgp, hgm, hIsoGH, hIsoHG⟩ :=
          s2_realize_marked_germ hUnit hMetric hBridge hCongr hIsoSymm Λ h hhEin
        have hNegIn : IsPureNegativeInput (germInput Λ h δ ρ_in) :=
          (hChiralCore.2.2.1 Λ h δ ρ_in hhEin ha).2.mp hNeg
        have hNegG : IsPureNegativeChiralRecord Λ g := fun r => by
          rw [hgp]; exact hNeg r
        exact ⟨h, ρ, E, δ, ρ_in, hhEin, hhNorm, hhFrame, hV0, hVhi, hNeg, hASDW, hWeyl,
          ha, hNegIn, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam, hNegG,
          hgp, hgm, hIsoGH, hIsoHG⟩
      · obtain ⟨h, ρ, E, hhEin, hhNorm, hhFrame, hU0, hV0, hWeylP, hWeylM⟩ := hMix
        obtain ⟨δ, ρ_in, ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
          hgp, hgm, hIsoGH, hIsoHG⟩ :=
          s2_realize_marked_germ hUnit hMetric hBridge hCongr hIsoSymm Λ h hhEin
        exact ⟨h, ρ, E, δ, ρ_in, hhEin, hhNorm, hhFrame, hU0, hV0, hWeylP, hWeylM,
          ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam, hgp, hgm, hIsoGH, hIsoHG⟩
    · obtain ⟨hFlatEin, _, _, _, _, hFlatPos, hFlatNeg, _⟩ := hChiralCore.2.2.2.2.2.1
      obtain ⟨δ, ρ_in, ha, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
        hgp, hgm, hIsoGH, hIsoHG⟩ :=
        s2_realize_marked_germ hUnit hMetric hBridge hCongr hIsoSymm 0 flatMetricField hFlatEin
      have hPosIn : IsPurePositiveInput (germInput 0 flatMetricField δ ρ_in) :=
        (hChiralCore.2.2.1 0 flatMetricField δ ρ_in hFlatEin ha).1.mp hFlatPos
      have hNegIn : IsPureNegativeInput (germInput 0 flatMetricField δ ρ_in) :=
        (hChiralCore.2.2.1 0 flatMetricField δ ρ_in hFlatEin ha).2.mp hFlatNeg
      have hDblIn : IsDoubleChiralZeroInput (germInput 0 flatMetricField δ ρ_in) :=
        ⟨ha, hNegIn.2, hPosIn.2⟩
      have hPosG : IsPurePositiveChiralRecord 0 g := fun r => by
        rw [hgm]; exact hFlatPos r
      have hNegG : IsPureNegativeChiralRecord 0 g := fun r => by
        rw [hgp]; exact hFlatNeg r
      exact ⟨δ, ρ_in, ha, hDblIn, u, v, h0, hIndOp, hOrd0, g, hRecCO, hgEin, hLam,
        hPosG, hNegG, hIsoGH, hIsoHG⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
