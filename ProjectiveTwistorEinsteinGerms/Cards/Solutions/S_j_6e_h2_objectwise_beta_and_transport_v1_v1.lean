module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2_objectwise_beta_and_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Germ, Normal-Chart, Root-Atlas, and Sky/Clock Utilities -/

private lemma h2_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h2_cal hO).1.1

private lemma h2_locMod {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h2_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h2_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h2_recovers_germ {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR

private lemma h2_pullback_id (g : MetricField) : ActualNonlinearMetricPullback.pullback id g = g := by
  have hJ : ∀ x : Point, ActualNonlinearMetricPullback.jacobian id x = 1 := fun x => by
    ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  funext x; simp [ActualNonlinearMetricPullback.pullback, hJ x]

private lemma h2_recovers_of_id_comp (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C₁ C₂ h) (hb : h.base = id)
    {g : MetricField} (hRec₂ : CalibratedAffineRecovers C₂ g) :
    CalibratedAffineRecovers C₁ g := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hRec₁, _⟩ := h57cal.1.2.1 Λ ι C₁ hC₁
  have hIso := (h57aff.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g hRec₁ hRec₂).1 h hh
  have hEq : g =ᶠ[𝓝 (0 : Point)] g₁ := by
    have hPb := hIso.2.2.2; rw [hb, h2_pullback_id] at hPb; exact hPb
  exact h2_recovers_germ hRec₁ hEq

private lemma h2_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    {h₁ h₂ : CalibratedAffineHom ι κ}
    (hh₁ : IsCalibratedAffineComparison C₁ C₂ h₁) (hh₂ : IsCalibratedAffineComparison C₁ C₂ h₂)
    (hb : h₁.base =ᶠ[𝓝 (0 : MPt)] h₂.base) :
    CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ := by
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hg₁, _⟩ := h57cal.1.2.1 Λ ι C₁ hC₁
  obtain ⟨g₂, _, _, _, _, _, _, _, _, hg₂, _⟩ := h57cal.1.2.1 Λ κ C₂ hC₂
  exact (h57aff.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g₂ hg₁ hg₂).2.2 h₁ h₂ hh₁ hh₂ hb

private lemma h2_normChart_shrink {Λ : ℂ} {g hN : MetricField} {ρ₁ ρ₂ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hC : IsCanonicalNormalChartOf Λ g hN ρ₂ E φ ψ) (hpos : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂) :
    IsCanonicalNormalChartOf Λ g hN ρ₁ E φ ψ :=
  ⟨⟨hpos, hC.1.2.1, fun x hx => hC.1.2.2 x (Metric.ball_subset_ball hle hx)⟩,
   ⟨hC.2.1.1, fun x hx => hC.2.1.2 x (Metric.ball_subset_ball hle hx)⟩,
   hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1,
   hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
   fun x hx => hC.2.2.2.2.2.2.2.2.2.2 x (Metric.ball_subset_ball hle hx)⟩

private lemma h2_p1p1_of_same {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz,
          fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h1⟩ | ⟨hne, _, h1⟩
    · simp [p1p1Coord, p1FactorCoord, he, h1]
    · simp [p1p1Coord, p1FactorCoord, hne, h1]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩
    · simp [p1p1Coord, p1FactorCoord, he, h2]
    · simp [p1p1Coord, p1FactorCoord, hne, h2]

private lemma h2_skyCovering_of_orig {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0) :
    J6SkyCoveringRootAtlas O (fun _ : MPt => (0 : MPt)) root.atlas := by
  refine ⟨rfl, fun a ha W hWO hW => ⟨(root.standard a ha W hWO hW).1, (root.standard a ha W hWO hW).2.1⟩,
    fun a b q => ?_, root.reference⟩
  rcases root.cover a b q with ⟨c, w, hcX, hwV, hSame⟩
  have hP := h2_p1p1_of_same hSame
  refine ⟨c, hcX, hP.1, hP.2.1, ?_⟩
  have hEq : (![(p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).1,
      (p1p1Coord (a, b) (O.modPatch (root.atlas.index c)) q).2] : H3ModQ) = w := by
    funext k; fin_cases k <;> simp [hP.2.2]
  dsimp only; rwa [hEq]

private def h2_orig_of_direct_quant {Λ : ℂ} {n : ℕ} {Q : IndependentOperatorTuple (Fin n)}
    (hQ : IsIndependentOperatorObjectV2 Λ Q)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i))
    (hIdx : ∀ i, A.index i = i ∧ A.X i = univ ∧ A.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i})
    (hStd : ∀ i s, A.standard i s = id)
    (hFlat : ∀ s, A.flat s ((false, false), false) f1CalibratedConePt = Q.coneFrame 0) :
    H4OriginalRootAtEndpointV1 (α := Fin n) Q 0 := by
  have hLM := h2_locMod hQ
  have hW0 : (0 : MPt) ∈ hLM.choose := mem_of_mem_nhds hLM.choose_spec.1
  have hMod0 := hLM.choose_spec.2.2.1 0 hW0
  have hRt := hLM.choose_spec.2.2.2.2.1
  have hBase := hLM.choose_spec.2.2.2.2.2.2.2.2.1
  have hBaseCoc := hLM.choose_spec.2.2.2.2.2.2.2.2.2.2.1
  refine
    { keep := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q.modDom 0 i
      atlas := A
      cover := fun l m z => by
        rcases hMod0.2.2.2.1 l m z with ⟨j, hl, hm, hIn⟩
        let w := p1p1Coord (l, m) (Q.modPatch j) z
        have hSame : P1P1Same l m z (Q.modPatch j).1 (Q.modPatch j).2 w := by
          refine ⟨?_, ?_⟩
          · by_cases h : l = (Q.modPatch j).1
            · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
            · right; exact ⟨h, hl h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
          · by_cases h : m = (Q.modPatch j).2
            · left; exact ⟨h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
            · right; exact ⟨h, hm h, by simp [w, p1p1Coord, p1FactorCoord, h]⟩
        have hDom : (w, (1 : ℂ)) ∈ Q.modDom 0 j := (hMod0.2.1 j w 1).mpr ⟨one_ne_zero, hIn⟩
        refine ⟨j, ![w.1, w.2], by rw [(hIdx j).2.1]; trivial, by rw [(hIdx j).2.2]; exact hDom, ?_⟩
        simpa [(hIdx j).1] using hSame
      standard := fun a _ _ _ _ => ⟨fun _ hv => by simpa [hStd] using hv,
        fun _ _ _ _ _ _ => by simp [hStd], fun _ _ _ _ h => by simpa [hStd] using h⟩
      rootAnalytic := fun i j q hq => by
        have hAn := (hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0, q 1) hq.2.2.2.1 hq.2.2.2.2.1).1
        have hEmb : AnalyticAt ℂ (fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) q :=
          analyticAt_const.prod
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt q).prod
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt q))
        exact AnalyticAt.comp
          (g := fun xp : MPt × (ℂ × ℂ) => Q.rootTrans i j xp.1 (Q.modPatch i).1 (Q.modPatch i).2 xp.2)
          (f := fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) hAn hEmb
      canonical := fun i j q hq => by
        have hR := hRt i j (Q.modPatch i).1 (Q.modPatch i).2 0 hW0 (q 0, q 1) hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨hR.2.2.1, (hBase i j).2 0 hW0, hR.2.2.2⟩
      canonicalBase := fun i j k _ _ => hBaseCoc i j k 0 hW0
      reference := hFlat 0 }

private lemma h2_local_sky_clock_flat {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    ∃ (W : Set MPt) (f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      IsOpen W ∧ (0 : MPt) ∈ W ∧
      (∀ x ∈ W, h4HasLocalSkyModuleDataV1 O x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u) ∧
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O.coneFrame x ∧
        O.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f_O x I z) W := by
  have hCal := h2_cal hO
  rcases hCal.1.2.2.1 with ⟨W_hol, hWholN, hHol⟩
  rcases _root_.mem_nhds_iff.mp hWholN with ⟨U_hol, hUholSub, hUholO, h0Uhol⟩
  rcases _root_.mem_nhds_iff.mp hCal.1.2.2.2 with ⟨U_sky, hUskySub, hUskyO, h0Usky⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W_ph, hWphN, hWphO, hPh⟩
  have h0Wph : (0 : MPt) ∈ W_ph := mem_of_mem_nhds hWphN
  rcases h2_locMod hO with ⟨W_mod, hWmodN, hWmodO, hModAt, _, _, _, _, _, _, _, _, _, _, _, hConeNz, f_O, hFiso, hFan, hFref⟩
  have h0Wmod : (0 : MPt) ∈ W_mod := mem_of_mem_nhds hWmodN
  rcases _root_.mem_nhds_iff.mp hCal.2.2.2.2.1 with ⟨U_clk, hUclkSub, hUclkO, h0Uclk⟩
  let W : Set MPt := U_hol ∩ U_sky ∩ W_ph ∩ W_mod ∩ U_clk
  have hWO : IsOpen W := (((hUholO.inter hUskyO).inter hWphO).inter hWmodO).inter hUclkO
  have h0W : (0 : MPt) ∈ W := ⟨⟨⟨⟨h0Uhol, h0Usky⟩, h0Wph⟩, h0Wmod⟩, h0Uclk⟩
  refine ⟨W, f_O, hWO, h0W, fun x hx => ?_, fun I z hz => (hFan I z hz).mono (fun _ hu => hu.1.2)⟩
  refine ⟨⟨W, hWO.mem_nhds hx, hWO,
    fun a b y hy => hHol a b y ⟨hUholSub hy.1.1.1.1.1, hy.2⟩,
    fun u hu => ⟨hUskySub hu.1.1.1.2, hPh u hu.1.1.2, hModAt u hu.1.2⟩⟩, ?_,
    hFiso x hx.1.2, hFref x hx.1.2, hConeNz x hx.1.2⟩
  filter_upwards [hUclkO.mem_nhds hx.2] with u hu
  exact (hUclkSub hu).2.2.2.1

private lemma h2_ref_near_open {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    {h_to : CalibratedAffineHom ι κ}
    (hVsrc : ∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a : κ, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ x ∈ W, h4IsOpRefinementNear O O' ref x ∧
        ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ h_to.Vsrc i := by
  have hEv : ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧
          AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
        (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
          O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a))) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.UOp a) ∧
        (∀ a b : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
          AtlasInChart O'.OY (O'.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) t ∈ O'.OOp a b)) ∧
      (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v →
        opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) := by
    filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  rcases _root_.mem_nhds_iff.mp hEv with ⟨W, hWsub, hWO, h0W⟩
  refine ⟨W, hWO, h0W, fun x hx => ⟨?_, fun a b z i hIn => ?_⟩⟩
  · filter_upwards [hWO.mem_nhds hx] with u hu; exact hWsub hu
  · rcases ((hWsub hx).1 a b z).1 with ⟨k, hkIn, hkSame⟩
    have hA := h2_at hO; have hA' := h2_at hO'
    have hS : AtlasSame O.OY O.phiY (i, atlasCoord O.phiY (O.Q x a b z) i)
        (ref k, atlasCoord O'.phiY (O'.Q x a b z) k) :=
      h2_same_trans hA (h2_same_symm hA (h2_in_coord hIn)) (h2_same_symm hA hkSame)
    rw [hVsrc i]
    refine ⟨(hA.2.1 i (ref k)).2 hS.1, k, hS.1, ?_⟩
    rw [hS.2]; exact (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)

/-! ### Section 2: Main Theorem (`S_j_6e_h2_objectwise_beta_and_transport_v1_v1`) -/

/-- Main theorem proving S4 Helper H2 (`T_j_6e_h2_objectwise_beta_and_transport_v1`). -/
theorem S_j_6e_h2_objectwise_beta_and_transport_v1_v1
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (h83ra : T_8_3_ray_affine_physical_hom_v1)
    (h4c1 : T_h_4c1_direct_rooted_quantizer_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh2a2 : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hh2c : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1) :
    T_j_6e_h2_objectwise_beta_and_transport_v1 := by
  refine ⟨hh2a2, hh2c.1, hh2c.2, ?_, ?_⟩
  -- =========================================================================
  -- Clause (4): Global Objectwise Comparison Assignment `β` (Clause 0c of T_j_6e)
  -- =========================================================================
  · intro Can hCanValid hCanGerm
    have hEx : ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
        (O : IndependentOperatorTuple ι) (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O),
        ∃ B : J6eObjectBetaEntry Λ O root Can, IsValidJ6eObjectBetaEntry Λ O root Can B := by
      intro Λ ι α _ O root hO
      let C := opToCalibratedAffine O
      have hC : IsCalibratedAffineObject Λ C := h2_cal hO
      -- Step 1: Recover unique germ `g_rec`, set `B.gE := M₀.g_can`, use germ-invariance for `Can Λ B.gE B.hgE = M₀`
      obtain ⟨g_rec, _, _, _, _, _, _, _, _, hRec0, hUniq0, hgRec, _⟩ := h57cal.1.2.1 Λ ι C hC
      let M₀ := Can Λ g_rec hgRec
      have hM₀ := hCanValid Λ g_rec hgRec
      let gE : MetricField := M₀.g_can
      have hgE : IsMarkedEinsteinGerm Λ gE := hM₀.2.1
      have hEqM : Can Λ gE hgE = M₀ := hCanGerm Λ gE g_rec hgE hgRec hM₀.1
      let M := Can Λ gE hgE
      have hM : IsValidJ6eCanonicalModelData Λ gE M := hCanValid Λ gE hgE
      have hMgE : M.g_can = gE := by change (Can Λ gE hgE).g_can = M₀.g_can; rw [hEqM]
      have hRecB : CalibratedAffineRecovers C gE := h2_recovers_germ hRec0 hM₀.1
      have hUniqB : ∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] gE :=
        fun g' hg' => (hUniq0 g' hg').trans hM₀.1.symm
      have hOutDiag : J6SimultaneousOutputDiagram Λ O gE := hj6a.2.2.2.1 Λ ι O gE hO hRecB hgE
      -- Step 2: Direct quantizer Q_FO = Q(F(O)) and its original root atlas old_FO
      rcases h4c1 Λ ι C hC with ⟨n_FO, Q_FO, h_FO_to, h_FO_from, hQFO, hOrdFO, _, hE0FO, hB0FO,
        _, _, _, _, hFOtoB, hFOfrB, hFOtoC, hFOfrC, hFOtoFr, hFOfrTo, A_FO, hIdxFO, hStdFO, _, hFlFO⟩
      let C_FO := opToCalibratedAffine Q_FO
      have hC_FO : IsCalibratedAffineObject Λ C_FO := h2_cal hQFO
      have hRecFO : CalibratedAffineRecovers C_FO gE :=
        h2_recovers_of_id_comp h57aff h57cal hC_FO hC hFOfrC hFOfrB hRecB
      let old_FO : H4OriginalRootAtEndpointV1 (α := Fin n_FO) Q_FO 0 :=
        h2_orig_of_direct_quant hQFO A_FO hIdxFO hStdFO hFlFO
      have hSkyFO : J6SkyCoveringRootAtlas Q_FO (fun _ : MPt => (0 : MPt)) old_FO.atlas :=
        h2_skyCovering_of_orig old_FO
      have hSkyO : J6SkyCoveringRootAtlas O (fun _ : MPt => (0 : MPt)) root.atlas :=
        h2_skyCovering_of_orig root
      -- Step 3: Canonical model fields on M (using hMgE : M.g_can = gE)
      let _ : Fintype M.κ_can := M.fintype_can
      let C_Qcan := opToCalibratedAffine M.Q_can
      have hJ6Can : J6CanonicalModel Λ gE M.S_can M.C_can M.Q_can M.h_can_to M.h_can_from := hMgE ▸ hM.2.2.1
      have hCcan : IsCalibratedAffineObject Λ M.C_can := hJ6Can.2.2.2.1
      have hRecCcan : CalibratedAffineRecovers M.C_can gE := hJ6Can.2.2.2.2.1
      have hQcan : IsIndependentOperatorObjectV2 Λ M.Q_can := hJ6Can.2.2.2.2.2.2.1
      have hCQcan : IsCalibratedAffineObject Λ C_Qcan := h2_cal hQcan
      have hCanToB : M.h_can_to.base = id := hJ6Can.2.2.2.2.2.2.2.2.2.2.2.1
      have hCanToC : IsCalibratedAffineComparison M.C_can C_Qcan M.h_can_to :=
        hJ6Can.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hRecQcan : CalibratedAffineRecovers C_Qcan gE := hM.2.2.2.2.1
      have h0Wcan : (0 : MPt) ∈ M.W_can := hM.2.2.2.2.2.2.2.1
      have hSkyCan : J6SkyCoveringRootAtlas M.Q_can (fun _ : MPt => (0 : MPt)) (M.oldQ_can 0 h0Wcan).atlas :=
        hM.2.2.2.2.2.2.2.2.2.2.1 h0Wcan
      -- Step 4: Exact calibrated-affine h_theta, h_Qtheta, h_beta and their inverses over id
      have hExTheta : ∃ h_theta : CalibratedAffineHom ι M.κ_can,
          IsCalibratedAffineComparison C M.C_can h_theta ∧ h_theta.base = id := by
        have hSc1 := hM.2.2.2.1
        have hSc2 := hJ6Can.2.2.2.2.2.1
        exact h57aff.1 Λ ι C hC gE hRecB M.κ_can M.fintype_can M.S_can hJ6Can.1 hJ6Can.2.2.1
          M.C_can hCcan hRecCcan hSc1.1 hSc1.2.1 hSc1.2.2
          hSc2.1 hSc2.2.1 hSc2.2.2.1 hSc2.2.2.2.1 hSc2.2.2.2.2
      rcases hExTheta with ⟨h_theta, hThC, hThB⟩
      rcases h57aff.2.1.2.2 Λ ι M.κ_can C M.C_can hC hCcan h_theta hThC with
        ⟨h_thetaInv, hThInvC, _, _, hThInvId, _⟩
      have hThInvB : h_thetaInv.base = id := hThInvId hThB
      let h_Qtheta : CalibratedAffineHom (Fin n_FO) (Fin M.n_can) :=
        h4CompAffHom M.C_can (h4CompAffHom C h_FO_from h_theta) M.h_can_to
      have hQthC : IsCalibratedAffineComparison C_FO C_Qcan h_Qtheta :=
        hAffComp Λ (Fin n_FO) M.κ_can (Fin M.n_can) C_FO M.C_can C_Qcan
          (h4CompAffHom C h_FO_from h_theta) M.h_can_to hC_FO hCcan hCQcan
          (hAffComp Λ (Fin n_FO) ι M.κ_can C_FO C M.C_can h_FO_from h_theta hC_FO hC hCcan hFOfrC hThC) hCanToC
      have hQthB : h_Qtheta.base = id := by
        funext x; change M.h_can_to.base (h_theta.base (h_FO_from.base x)) = x; rw [hFOfrB, hThB, hCanToB]; rfl
      rcases h57aff.2.1.2.2 Λ (Fin n_FO) (Fin M.n_can) C_FO C_Qcan hC_FO hCQcan h_Qtheta hQthC with
        ⟨h_QthetaInv, hQthInvC, _, _, hQthInvId, _⟩
      have hQthInvB : h_QthetaInv.base = id := hQthInvId hQthB
      let h_beta : CalibratedAffineHom ι (Fin M.n_can) := h4CompAffHom C_FO h_FO_to h_Qtheta
      have hBetaC : IsCalibratedAffineComparison C C_Qcan h_beta :=
        hAffComp Λ ι (Fin n_FO) (Fin M.n_can) C C_FO C_Qcan h_FO_to h_Qtheta hC hC_FO hCQcan hFOtoC hQthC
      have hBetaB : h_beta.base = id := by
        funext x; change h_Qtheta.base (h_FO_to.base x) = x; rw [hFOtoB, hQthB]; rfl
      rcases h57aff.2.1.2.2 Λ ι (Fin M.n_can) C C_Qcan hC hCQcan h_beta hBetaC with
        ⟨h_betaInv, hBetaInvC, _, _, hBetaInvId, hBetaV1, hBetaV2, hBetaF1, hBetaF2, _⟩
      have hBetaInvB : h_betaInv.base = id := hBetaInvId hBetaB
      -- Roundtrip germ equalities (all over literal base = id!)
      have hThRT1 : CalibratedAffineComparisonGermEq C C (h4CompAffHom M.C_can h_theta h_thetaInv) (idCalibratedAffineHom C) :=
        h2_germ_eq_of_base h57aff h57cal hC hC
          (hAffComp Λ ι M.κ_can ι C M.C_can C h_theta h_thetaInv hC hCcan hC hThC hThInvC)
          (h57aff.2.1.1 Λ ι C hC) (Eventually.of_forall fun x => by change h_thetaInv.base (h_theta.base x) = x; rw [hThB, hThInvB]; rfl)
      have hThRT2 : CalibratedAffineComparisonGermEq M.C_can M.C_can (h4CompAffHom C h_thetaInv h_theta) (idCalibratedAffineHom M.C_can) :=
        h2_germ_eq_of_base h57aff h57cal hCcan hCcan
          (hAffComp Λ M.κ_can ι M.κ_can M.C_can C M.C_can h_thetaInv h_theta hCcan hC hCcan hThInvC hThC)
          (h57aff.2.1.1 Λ M.κ_can M.C_can hCcan) (Eventually.of_forall fun x => by change h_theta.base (h_thetaInv.base x) = x; rw [hThInvB, hThB]; rfl)
      have hQthRT1 : CalibratedAffineComparisonGermEq C_FO C_FO (h4CompAffHom C_Qcan h_Qtheta h_QthetaInv) (idCalibratedAffineHom C_FO) :=
        h2_germ_eq_of_base h57aff h57cal hC_FO hC_FO
          (hAffComp Λ (Fin n_FO) (Fin M.n_can) (Fin n_FO) C_FO C_Qcan C_FO h_Qtheta h_QthetaInv hC_FO hCQcan hC_FO hQthC hQthInvC)
          (h57aff.2.1.1 Λ (Fin n_FO) C_FO hC_FO) (Eventually.of_forall fun x => by change h_QthetaInv.base (h_Qtheta.base x) = x; rw [hQthB, hQthInvB]; rfl)
      have hQthRT2 : CalibratedAffineComparisonGermEq C_Qcan C_Qcan (h4CompAffHom C_FO h_QthetaInv h_Qtheta) (idCalibratedAffineHom C_Qcan) :=
        h2_germ_eq_of_base h57aff h57cal hCQcan hCQcan
          (hAffComp Λ (Fin M.n_can) (Fin n_FO) (Fin M.n_can) C_Qcan C_FO C_Qcan h_QthetaInv h_Qtheta hCQcan hC_FO hCQcan hQthInvC hQthC)
          (h57aff.2.1.1 Λ (Fin M.n_can) C_Qcan hCQcan) (Eventually.of_forall fun x => by change h_Qtheta.base (h_QthetaInv.base x) = x; rw [hQthInvB, hQthB]; rfl)
      have hBetaRT1 : CalibratedAffineComparisonGermEq C C (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C) :=
        h2_germ_eq_of_base h57aff h57cal hC hC
          (hAffComp Λ ι (Fin M.n_can) ι C C_Qcan C h_beta h_betaInv hC hCQcan hC hBetaC hBetaInvC)
          (h57aff.2.1.1 Λ ι C hC) (Eventually.of_forall fun x => by change h_betaInv.base (h_beta.base x) = x; rw [hBetaB, hBetaInvB]; rfl)
      have hBetaRT2 : CalibratedAffineComparisonGermEq C_Qcan C_Qcan (h4CompAffHom C h_betaInv h_beta) (idCalibratedAffineHom C_Qcan) :=
        h2_germ_eq_of_base h57aff h57cal hCQcan hCQcan
          (hAffComp Λ (Fin M.n_can) ι (Fin M.n_can) C_Qcan C C_Qcan h_betaInv h_beta hCQcan hC hCQcan hBetaInvC hBetaC)
          (h57aff.2.1.1 Λ (Fin M.n_can) C_Qcan hCQcan) (Eventually.of_forall fun x => by change h_beta.base (h_betaInv.base x) = x; rw [hBetaInvB, hBetaB]; rfl)
      -- Step 5: J6SimultaneousBetaComparison directly from our witnesses + 3 calls to hCounit
      have hBetaSim : J6SimultaneousBetaComparison Λ O (fun _ : MPt => (0 : MPt)) root.atlas gE := by
        have hKeepCan : (M.oldQ_can 0 h0Wcan).keep = fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M.Q_can.modDom 0 i :=
          hM.2.2.2.2.2.2.2.2.2.2.2 0 h0Wcan
        refine ⟨hOutDiag, M.κ_can, M.fintype_can, n_FO, M.n_can, M.S_can, M.C_can, Q_FO, M.Q_can,
          h_FO_to, h_FO_from, h_theta, h_thetaInv, M.h_can_to, M.h_can_from, h_Qtheta, h_QthetaInv, h_beta, h_betaInv,
          hJ6Can, hQFO, hOrdFO, hE0FO, hB0FO, hRecFO,
          hFOtoC, hFOtoB, hFOfrC, hFOfrB, hFOtoFr, hFOfrTo,
          hThC, hThB, hThInvC, hThInvB, hThRT1, hThRT2,
          hQthC, Eventually.of_forall (congrFun hQthB), hQthInvC, Eventually.of_forall (congrFun hQthInvB),
          (h57aff.2.2.2 Λ (Fin n_FO) (Fin M.n_can) C_FO C_Qcan hC_FO hCQcan).1 h_Qtheta hQthC, hQthRT1, hQthRT2,
          hBetaC, Eventually.of_forall (congrFun hBetaB), hBetaInvC, Eventually.of_forall (congrFun hBetaInvB),
          (h57aff.2.2.2 Λ ι (Fin M.n_can) C C_Qcan hC hCQcan).1 h_beta hBetaC, hBetaRT1, hBetaRT2,
          A_FO, hKeepCan ▸ (M.oldQ_can 0 h0Wcan).atlas, ?_⟩
        have hIdD : HasFDerivAt (id : Point → Point) (ContinuousLinearMap.id ℂ Point) 0 := hasFDerivAt_id 0
        have hC_cast : ∀ (k : MPt → Fin M.n_can → H3ModQ → Prop) (hk : k = fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M.Q_can.modDom 0 i)
            (At : H1SlitProjectiveCalibrationAtlasV1 (α := Fin M.n_can) (fun _ => M.Q_can) (fun _ => (0 : MPt)) k),
            J6SkyCoveringRootAtlas M.Q_can (fun _ => (0 : MPt)) At →
            J6SkyCoveringRootAtlas M.Q_can (fun _ => (0 : MPt)) (hk ▸ At) := by
          rintro _ rfl At hAt; exact hAt
        have hSkyCan' := hC_cast _ hKeepCan (M.oldQ_can 0 h0Wcan).atlas hSkyCan
        exact ⟨hSkyFO, hSkyCan',
          hCounit Λ ι (Fin n_FO) α (Fin n_FO) O Q_FO 1 (fun _ => 1) id id h_FO_to h_FO_from hO hQFO
            zero_lt_one rfl rfl rfl hIdD hFOtoC hFOfrC
            (Eventually.of_forall fun x => by simp [hFOtoB, hFOfrB]) (Eventually.of_forall fun x => by simp [hFOtoB, hFOfrB])
            (fun _ => 0) (fun _ => 0) root.atlas A_FO rfl rfl hSkyO.2.1 hSkyFO.2.1 hSkyO.2.2.1 hSkyFO.2.2.1 hSkyO.2.2.2 hSkyFO.2.2.2,
          hCounit Λ (Fin n_FO) (Fin M.n_can) (Fin n_FO) (Fin M.n_can) Q_FO M.Q_can 1 (fun _ => 1) id id h_Qtheta h_QthetaInv hQFO hQcan
            zero_lt_one rfl rfl rfl hIdD hQthC hQthInvC
            (Eventually.of_forall fun x => by simp [hQthB, hQthInvB]) (Eventually.of_forall fun x => by simp [hQthB, hQthInvB])
            (fun _ => 0) (fun _ => 0) A_FO (hKeepCan ▸ (M.oldQ_can 0 h0Wcan).atlas) rfl rfl hSkyFO.2.1 hSkyCan'.2.1 hSkyFO.2.2.1 hSkyCan'.2.2.1 hSkyFO.2.2.2 hSkyCan'.2.2.2,
          hCounit Λ ι (Fin M.n_can) α (Fin M.n_can) O M.Q_can 1 (fun _ => 1) id id h_beta h_betaInv hO hQcan
            zero_lt_one rfl rfl rfl hIdD hBetaC hBetaInvC
            (Eventually.of_forall fun x => by simp [hBetaB, hBetaInvB]) (Eventually.of_forall fun x => by simp [hBetaB, hBetaInvB])
            (fun _ => 0) (fun _ => 0) root.atlas (hKeepCan ▸ (M.oldQ_can 0 h0Wcan).atlas) rfl rfl hSkyO.2.1 hSkyCan'.2.1 hSkyO.2.2.1 hSkyCan'.2.2.1 hSkyO.2.2.2 hSkyCan'.2.2.2⟩
      -- Step 6: Three unpacked fixed-mark legs (rhoLeg, QthetaLeg, betaLeg) + S2 composition J6eFixedMarkLegComp
      rcases hh2a2.1 Λ O Q_FO h_FO_to h_FO_from root old_FO hO hQFO hFOtoC hFOfrC
          (Eventually.of_forall fun x => by simp [hFOtoB, hFOfrB])
          (Eventually.of_forall fun x => by simp [hFOtoB, hFOfrB]) with ⟨rhoLeg, hRhoLeg, _, _⟩
      rcases hh2a2.1 Λ Q_FO M.Q_can h_Qtheta h_QthetaInv old_FO (M.oldQ_can 0 h0Wcan) hQFO hQcan hQthC hQthInvC
          (Eventually.of_forall fun x => by simp [hQthB, hQthInvB])
          (Eventually.of_forall fun x => by simp [hQthB, hQthInvB]) with ⟨QthetaLeg, hQthLeg, _, _⟩
      rcases hh2a2.1 Λ O M.Q_can h_beta h_betaInv root (M.oldQ_can 0 h0Wcan) hO hQcan hBetaC hBetaInvC
          (Eventually.of_forall fun x => by simp [hBetaB, hBetaInvB])
          (Eventually.of_forall fun x => by simp [hBetaB, hBetaInvB]) with ⟨betaLeg, hBetaLeg, hVsrcS, hVsrcT⟩
      have hCompLeg : J6eFixedMarkLegComp Λ O Q_FO M.Q_can root (M.oldQ_can 0 h0Wcan) rhoLeg QthetaLeg betaLeg :=
        hh2c.1 Λ O Q_FO M.Q_can h_FO_to h_FO_from h_Qtheta h_QthetaInv h_beta h_betaInv
          root old_FO (M.oldQ_can 0 h0Wcan) rhoLeg QthetaLeg betaLeg
          hO hQFO hQcan hFOtoC hFOfrC hQthC hQthInvC hBetaC hBetaInvC
          (Eventually.of_forall fun x => by simp [hFOtoB, hQthB, hBetaB])
          hRhoLeg hQthLeg hBetaLeg
      -- Step 7: Moving open neighborhood W_beta ⊆ M.W_can with sky/clock/flat/refinement/Vsrc coverage
      rcases h2_local_sky_clock_flat hO with ⟨W_O, f_O, hW_OO, h0W_O, hW_Op, hF_Oan⟩
      rcases h2_local_sky_clock_flat hBetaLeg.1 with ⟨W_src, _, hW_srcO, h0W_src, hW_srcp, _⟩
      rcases h2_local_sky_clock_flat hBetaLeg.2.1 with ⟨W_tgt, _, hW_tgtO, h0W_tgt, hW_tgtp, _⟩
      rcases h2_ref_near_open hO hBetaLeg.1 hBetaLeg.2.2.1 hVsrcS with ⟨W_rs, hW_rsO, h0W_rs, hW_rsp⟩
      rcases h2_ref_near_open hQcan hBetaLeg.2.1 hBetaLeg.2.2.2.1 hVsrcT with ⟨W_rt, hW_rtO, h0W_rt, hW_rtp⟩
      let W_beta : Set MPt := M.W_can ∩ W_O ∩ W_src ∩ W_tgt ∩ W_rs ∩ W_rt
      have hWbetaO : IsOpen W_beta :=
        ((((hM.2.2.2.2.2.2.1.inter hW_OO).inter hW_srcO).inter hW_tgtO).inter hW_rsO).inter hW_rtO
      have h0Wbeta : (0 : MPt) ∈ W_beta := ⟨⟨⟨⟨⟨h0Wcan, h0W_O⟩, h0W_src⟩, h0W_tgt⟩, h0W_rs⟩, h0W_rt⟩
      -- Step 8: ONE shared normal-chart radius ρ_O ≤ M.ρ_can for ALL FOUR (O, betaLeg.srcObj, M.Q_can, betaLeg.tgtObj)
      --         via T_8_3 + T_5_7 Clause (2a) (ZERO [Fintype ι] needed — resolves Trap 7 cleanly!)
      have hAdmQcan0 : j6eCalPullbackAdm Λ C_Qcan gE M.hN_can M.ρ_can M.E_can M.φ_can M.ψ_can := hMgE ▸ hM.2.2.2.2.2.1
      rcases (h83ra.2.1 Λ M.κ_can M.fintype_can M.S_can hJ6Can.1 gE hJ6Can.2.1).2
          M.hN_can M.ρ_can M.E_can M.φ_can M.ψ_can hAdmQcan0.1 with ⟨ρ_ray, hρrayPos, hρrayLe, hRayAdm⟩
      have hBetaB_fromSrc := hBetaLeg.2.2.2.2.2.2.2.2.2.2
      have hBetaB_fromTgt := hBetaB_fromSrc.2.2.2.2.2.2.2.2.2
      have hRecSrc : CalibratedAffineRecovers (opToCalibratedAffine betaLeg.srcObj) gE :=
        h2_recovers_of_id_comp h57aff h57cal (h2_cal hBetaLeg.1) hC
          hBetaB_fromSrc.2.2.2.1 hBetaB_fromSrc.1 hRecB
      have hRecTgt : CalibratedAffineRecovers (opToCalibratedAffine betaLeg.tgtObj) gE :=
        h2_recovers_of_id_comp h57aff h57cal (h2_cal hBetaLeg.2.1) hCQcan
          hBetaB_fromTgt.2.2.2.1 hBetaB_fromTgt.1 hRecQcan
      rcases h57cal.2.1.2 Λ ι M.κ_can M.fintype_can C M.S_can gE hC hRecB hJ6Can.1 hJ6Can.2.1
          M.hN_can ρ_ray M.E_can M.φ_can M.ψ_can hRayAdm with ⟨ρ₁, hρ₁Pos, hρ₁Le, hAdmO_1, _, _⟩
      rcases h57cal.2.1.2 Λ (Fin betaLeg.m) M.κ_can M.fintype_can (opToCalibratedAffine betaLeg.srcObj) M.S_can gE
          (h2_cal hBetaLeg.1) hRecSrc hJ6Can.1 hJ6Can.2.1
          M.hN_can ρ_ray M.E_can M.φ_can M.ψ_can hRayAdm with ⟨ρ₂, hρ₂Pos, hρ₂Le, hAdmSrc_2, _, _⟩
      rcases h57cal.2.1.2 Λ (Fin betaLeg.n) M.κ_can M.fintype_can (opToCalibratedAffine betaLeg.tgtObj) M.S_can gE
          (h2_cal hBetaLeg.2.1) hRecTgt hJ6Can.1 hJ6Can.2.1
          M.hN_can ρ_ray M.E_can M.φ_can M.ψ_can hRayAdm with ⟨ρ₃, hρ₃Pos, hρ₃Le, hAdmTgt_3, _, _⟩
      let ρ_O : ℝ := min (min ρ₁ ρ₂) ρ₃
      have hρOPos : 0 < ρ_O := lt_min (lt_min hρ₁Pos hρ₂Pos) hρ₃Pos
      have hρO_le1 : ρ_O ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hρO_le2 : ρ_O ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hρO_le3 : ρ_O ≤ ρ₃ := min_le_right _ _
      have hρO_leCan : ρ_O ≤ M.ρ_can := hρO_le1.trans (hρ₁Le.trans hρrayLe)
      have hNC_O : IsCanonicalNormalChartOf Λ gE M.hN_can ρ_O M.E_can M.φ_can M.ψ_can :=
        h2_normChart_shrink hAdmQcan0.1 hρOPos hρO_leCan
      -- Package the entry B and discharge every conjunct of IsValidJ6eObjectBetaEntry!
      refine ⟨⟨gE, hgE, ⟨n_FO, Q_FO, old_FO, h_FO_to, h_FO_from, h_theta, h_thetaInv,
        h_Qtheta, h_QthetaInv, h_beta, h_betaInv, rhoLeg, QthetaLeg, betaLeg, W_beta, ρ_O⟩⟩, ?_⟩
      refine ⟨hRecB, hUniqB, hOutDiag, hBetaSim,
        hQFO, hOrdFO, hE0FO, hB0FO, hRecFO, hSkyFO,
        hFOtoC, hFOtoB, hFOfrC, hFOfrB, hFOtoFr, hFOfrTo,
        hThC, hThB, hThInvC, hThInvB, hThRT1, hThRT2,
        rfl, hQthC, hQthB, hQthInvC, hQthInvB, hQthRT1, hQthRT2,
        rfl, hBetaC, hBetaB, hBetaInvC, hBetaInvB, hBetaV1, hBetaV2, hBetaF1, hBetaF2,
        hBetaRT1, hBetaRT2,
        hRhoLeg, ⟨h0Wcan, hQthLeg, hBetaLeg, hCompLeg⟩,
        hWbetaO, h0Wbeta, fun _ hx => hx.1.1.1.1.1,
        ⟨f_O, fun x hx => (hW_Op x hx.1.1.1.1.2).2.2,
          fun I z hz => (hF_Oan I z hz).mono (fun _ hx => hx.1.1.1.1.2)⟩,
        fun x hx => ⟨(hW_Op x hx.1.1.1.1.2).1, (hW_Op x hx.1.1.1.1.2).2.1,
          (hW_srcp x hx.1.1.1.2).1, (hW_srcp x hx.1.1.1.2).2.1, (hW_rsp x hx.1.2).1,
          (hW_tgtp x hx.1.1.2).1, (hW_tgtp x hx.1.1.2).2.1, (hW_rtp x hx.2).1,
          (hW_rsp x hx.1.2).2, (hW_rtp x hx.2).2⟩,
        hρOPos, hρO_leCan,
        ⟨hNC_O, fun F A hF hB hP hD => hAdmO_1 F A hF (Metric.ball_subset_ball hρO_le1 hB) hP hD⟩,
        ⟨hNC_O, fun F A hF hB hP hD => hAdmSrc_2 F A hF (Metric.ball_subset_ball hρO_le2 hB) hP hD⟩,
        ⟨hNC_O, fun F A hF hB hP hD => hAdmQcan0.2 F A hF (Metric.ball_subset_ball hρO_leCan hB) hP hD⟩,
        ⟨hNC_O, fun F A hF hB hP hD => hAdmTgt_3 F A hF (Metric.ball_subset_ball hρO_le3 hB) hP hD⟩⟩
    exact ⟨fun Λ _ _ _ O root hO => (hEx Λ O root hO).choose,
      fun Λ _ _ _ O root hO => (hEx Λ O root hO).choose_spec⟩
  -- =========================================================================
  -- Clause (5): Clause (1a) — Objectwise Fixed-Mark Transport τ_O Between ANY Two Valid (Can₁, β₁), (Can₂, β₂)
  -- =========================================================================
  · intro Can₁ Can₂ β₁ β₂ hCan1 hCan2 hBeta1 hBeta2 Λ ι α _ O root hO
    dsimp only
    let B₁ := β₁ Λ O root hO
    let B₂ := β₂ Λ O root hO
    let M₁ := Can₁ Λ B₁.gE B₁.hgE
    let M₂ := Can₂ Λ B₂.gE B₂.hgE
    let C_O := opToCalibratedAffine O
    let C_Q₁ := opToCalibratedAffine M₁.Q_can
    let C_Q₂ := opToCalibratedAffine M₂.Q_can
    have hM₁ := hCan1 Λ B₁.gE B₁.hgE
    have hM₂ := hCan2 Λ B₂.gE B₂.hgE
    have hB₁ := hBeta1 Λ O root hO
    have hB₂ := hBeta2 Λ O root hO
    have hC_O : IsCalibratedAffineObject Λ C_O := h2_cal hO
    have hQ₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
    have hQ₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
    have hC_Q₁ : IsCalibratedAffineObject Λ C_Q₁ := h2_cal hQ₁
    have hC_Q₂ : IsCalibratedAffineObject Λ C_Q₂ := h2_cal hQ₂
    -- Extract h_beta, h_betaInv, betaLeg validity from hB₁ and hB₂
    have hB₁_mid := hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hB₂_mid := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hBeta₁C : IsCalibratedAffineComparison C_O C_Q₁ B₁.data.h_beta := hB₁_mid.1
    have hBeta₁B : B₁.data.h_beta.base = id := hB₁_mid.2.1
    have hBeta₁InvC : IsCalibratedAffineComparison C_Q₁ C_O B₁.data.h_betaInv := hB₁_mid.2.2.1
    have hBeta₁InvB : B₁.data.h_betaInv.base = id := hB₁_mid.2.2.2.1
    rcases hB₁_mid.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨h0₁, _, hLeg₁, _⟩
    have hBeta₂C : IsCalibratedAffineComparison C_O C_Q₂ B₂.data.h_beta := hB₂_mid.1
    have hBeta₂B : B₂.data.h_beta.base = id := hB₂_mid.2.1
    have hBeta₂InvC : IsCalibratedAffineComparison C_Q₂ C_O B₂.data.h_betaInv := hB₂_mid.2.2.1
    have hBeta₂InvB : B₂.data.h_betaInv.base = id := hB₂_mid.2.2.2.1
    rcases hB₂_mid.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨h0₂, _, hLeg₂, _⟩
    -- Build h_tau := β₂ ∘ β₁⁻¹ and h_tauInv := β₁ ∘ β₂⁻¹, both over literal base = id
    let h_tau : CalibratedAffineHom (Fin M₁.n_can) (Fin M₂.n_can) :=
      h4CompAffHom C_O B₁.data.h_betaInv B₂.data.h_beta
    let h_tauInv : CalibratedAffineHom (Fin M₂.n_can) (Fin M₁.n_can) :=
      h4CompAffHom C_O B₂.data.h_betaInv B₁.data.h_beta
    have hTauC : IsCalibratedAffineComparison C_Q₁ C_Q₂ h_tau :=
      hAffComp Λ (Fin M₁.n_can) ι (Fin M₂.n_can) C_Q₁ C_O C_Q₂ B₁.data.h_betaInv B₂.data.h_beta
        hC_Q₁ hC_O hC_Q₂ hBeta₁InvC hBeta₂C
    have hTauB : h_tau.base = id := by
      funext x; change B₂.data.h_beta.base (B₁.data.h_betaInv.base x) = x; rw [hBeta₁InvB, hBeta₂B]; rfl
    have hTauInvC : IsCalibratedAffineComparison C_Q₂ C_Q₁ h_tauInv :=
      hAffComp Λ (Fin M₂.n_can) ι (Fin M₁.n_can) C_Q₂ C_O C_Q₁ B₂.data.h_betaInv B₁.data.h_beta
        hC_Q₂ hC_O hC_Q₁ hBeta₂InvC hBeta₁C
    have hTauInvB : h_tauInv.base = id := by
      funext x; change B₁.data.h_beta.base (B₂.data.h_betaInv.base x) = x; rw [hBeta₂InvB, hBeta₁B]; rfl
    -- Build unpacked leg tauLeg and S2 leg composition tauLeg ∘ β₁(O) ≃ β₂(O)
    rcases hh2a2.1 Λ M₁.Q_can M₂.Q_can h_tau h_tauInv (M₁.oldQ_can 0 h0₁) (M₂.oldQ_can 0 h0₂)
        hQ₁ hQ₂ hTauC hTauInvC
        (Eventually.of_forall fun x => by simp [hTauB, hTauInvB])
        (Eventually.of_forall fun x => by simp [hTauB, hTauInvB]) with ⟨tauLeg, hTauLeg, _, _⟩
    have hCompTau : J6eFixedMarkLegComp Λ O M₁.Q_can M₂.Q_can root (M₂.oldQ_can 0 h0₂)
        B₁.data.betaLeg tauLeg B₂.data.betaLeg :=
      hh2c.1 Λ O M₁.Q_can M₂.Q_can B₁.data.h_beta B₁.data.h_betaInv h_tau h_tauInv B₂.data.h_beta B₂.data.h_betaInv
        root (M₁.oldQ_can 0 h0₁) (M₂.oldQ_can 0 h0₂) B₁.data.betaLeg tauLeg B₂.data.betaLeg
        hO hQ₁ hQ₂ hBeta₁C hBeta₁InvC hTauC hTauInvC hBeta₂C hBeta₂InvC
        (Eventually.of_forall fun x => by simp [hBeta₁B, hTauB, hBeta₂B])
        hLeg₁ hTauLeg hLeg₂
    refine ⟨h_tau, h_tauInv, tauLeg, h0₁, h0₂, hTauC, hTauB, hTauInvC, hTauInvB, ?_, ?_, ?_, hTauLeg, hCompTau⟩
    · exact h2_germ_eq_of_base h57aff h57cal hC_Q₁ hC_Q₁
        (hAffComp Λ (Fin M₁.n_can) (Fin M₂.n_can) (Fin M₁.n_can) C_Q₁ C_Q₂ C_Q₁ h_tau h_tauInv hC_Q₁ hC_Q₂ hC_Q₁ hTauC hTauInvC)
        (h57aff.2.1.1 Λ (Fin M₁.n_can) C_Q₁ hC_Q₁)
        (Eventually.of_forall fun x => by change h_tauInv.base (h_tau.base x) = x; rw [hTauB, hTauInvB]; rfl)
    · exact h2_germ_eq_of_base h57aff h57cal hC_Q₂ hC_Q₂
        (hAffComp Λ (Fin M₂.n_can) (Fin M₁.n_can) (Fin M₂.n_can) C_Q₂ C_Q₁ C_Q₂ h_tauInv h_tau hC_Q₂ hC_Q₁ hC_Q₂ hTauInvC hTauC)
        (h57aff.2.1.1 Λ (Fin M₂.n_can) C_Q₂ hC_Q₂)
        (Eventually.of_forall fun x => by change h_tau.base (h_tauInv.base x) = x; rw [hTauInvB, hTauB]; rfl)
    · exact h2_germ_eq_of_base h57aff h57cal hC_O hC_Q₂
        (hAffComp Λ ι (Fin M₁.n_can) (Fin M₂.n_can) C_O C_Q₁ C_Q₂ B₁.data.h_beta h_tau hC_O hC_Q₁ hC_Q₂ hBeta₁C hTauC)
        hBeta₂C (Eventually.of_forall fun x => by change h_tau.base (B₁.data.h_beta.base x) = B₂.data.h_beta.base x; rw [hBeta₁B, hTauB, hBeta₂B]; rfl)

end ProjectiveTwistorEinsteinGerms.Cards

end
