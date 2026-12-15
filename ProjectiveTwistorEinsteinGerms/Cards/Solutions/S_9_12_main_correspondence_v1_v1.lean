module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_main_correspondence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_simultaneous_diagram_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6d_lorentz_real_instantiation_and_2iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_1_normal_spin_transport_and_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_5_source_obstruction_six_modes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_7_lorentz_antilinear_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_4_operator_infinity_point_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_family_moving_three_edges_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_sky_constancy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_spin_frame_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_single_P_shared_generation_and_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_original_unit_for_same_generated_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_arbitrary_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_geometric_root_to_angular_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_angular_calibration_root_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_conditioned_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_real_and_chiral_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_ray_record_classification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ordinary_physical_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_chiral_cotangent_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ordinary_coupled_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_hom_bijection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_existence_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_anchored_real_structure_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1

/-!
# Solution Card: Theorem 9.12 Final Integration (`S_9_12_main_correspondence_v1_v1`)

Slim single-`(P, pick)` assembly of `T_9_12_main_correspondence_v1` directly from 44 `closed`
cards (zero `S_extra_defs`, zero `D_*`/`C_*`/`S_*` imports, zero equating of distinct existential
witnesses, zero legacy symbol-law or raw frame-generator hypotheses, zero division by `Λ`,
strictly `[propext, Classical.choice, Quot.sound]`):
- Wires `out.root` on `out = pick.operator ...` directly into `J6SkyCoveringRootAtlas`,
  `J6SimultaneousBetaComparison`, `J6SourceSideAlphaComparison`, and `T_j_6d` operator-level 2-isos;
- Wires the actual Theorem 9.10 counit `h4FixedRootChartSelectedPhysicalCounitV1` through one single
  unified existential carrying `IsRootedOpPhysicalComparisonV1` + literal roundtrip + re-tagged
  canonical normal charts + `T_j_6` Part III `J6SimultaneousNaturality` + `T_j_6d` Part 2d (explicit
  2-isos) + `T_j_6d` Part 3 (off-origin curved `B i w` covariance) on the exact same `(O₁, O₂, cTo, cFrom)`;
- Simultaneously recovers every marked local analytic Einstein germ (all Weyl types and all `Λ : ℂ`
  incl. `Λ = 0`) with wired `α_A`, proves universal rooted `s ≠ 1` scaling rigidity directly on
  `IsRootedOpPhysicalComparisonV1` & `IsRootedOpRealStructureV1`, and couples Lorentz-real source
  inputs simultaneously to curved `J_LT` paired cocycles (`T_j_6d` Part 1) and global rooted
  operator real structures (`T_h_4c2d`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix TensorProduct Classical

private theorem p1p1Same_of_coord (a b : Bool) (τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : a ≠ τ.1 → q.1 ≠ 0) (h2 : b ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same a b q τ.1 τ.2 (p1p1Coord (a, b) τ q) := by
  constructor
  · by_cases h : a = τ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : b = τ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · exact Or.inr ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private theorem out_root_props {Λ : ℂ} (out : SameRootedGeneratedOperator)
    (hInd : IsIndependentOperatorObjectV2 Λ out.tuple)
    (hIXV : ∀ i, out.root.index i = i ∧ out.root.X i = Set.univ ∧
      out.root.V i = {q | sameSourceKeep out.tuple 0 i q})
    (hStd : ∀ i s, out.root.standard i s = id)
    (hFlat : ∀ s, out.root.flat s ((false, false), false) f1CalibratedConePt = out.tuple.coneFrame 0) :
    J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
    h4RootSliceStandardAtV1 out.root ∧
    (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : Fin out.n) (q : H3ModQ),
      P1P1Same a b z (out.tuple.modPatch i).1 (out.tuple.modPatch i).2 (q 0, q 1) ∧
      sameSourceKeep out.tuple 0 i q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMod, _⟩ := hInd
  obtain ⟨W, hW_nhd, _, hAt, _⟩ := hMod
  obtain ⟨_, hDomIff, _, hSkyCov, _⟩ := hAt 0 (mem_of_mem_nhds hW_nhd)
  have hSliceStd : h4RootSliceStandardAtV1 out.root := by
    intro a _ W' _ _
    rw [hStd a 0]
    exact ⟨fun _ hv => hv, fun _ _ _ _ _ _ => rfl⟩
  have hCover : ∀ a b (q : ℂ × ℂ), ∃ c : Fin out.n, (0 : MPt) ∈ out.root.X c ∧
      let τ := out.tuple.modPatch (out.root.index c)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a, b) τ q
      (![w.1, w.2] : H3ModQ) ∈ out.root.V c := by
    intro a b q
    obtain ⟨i, h1, h2, hIn⟩ := hSkyCov a b q
    refine ⟨i, (hIXV i).2.1.symm ▸ Set.mem_univ (0 : MPt), ?_⟩
    rw [(hIXV i).1]
    refine ⟨h1, h2, ?_⟩
    rw [(hIXV i).2.2]
    exact (hDomIff i (p1p1Coord (a, b) (out.tuple.modPatch i) q) 1).2 ⟨one_ne_zero, hIn⟩
  refine ⟨⟨rfl, hSliceStd, hCover, hFlat 0⟩, hSliceStd, ?_⟩
  intro a b z
  obtain ⟨i, h1, h2, hIn⟩ := hSkyCov a b z
  refine ⟨i, ![((p1p1Coord (a, b) (out.tuple.modPatch i) z).1),
      ((p1p1Coord (a, b) (out.tuple.modPatch i) z).2)], ?_, ?_⟩
  · simpa using p1p1Same_of_coord a b (out.tuple.modPatch i) z h1 h2
  · exact (hDomIff i (p1p1Coord (a, b) (out.tuple.modPatch i) z) 1).2 ⟨one_ne_zero, hIn⟩

private theorem canonicalNormalChart_shrink {Λ : ℂ} {g hN : MetricField} {ρ ρ' : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hChart : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ) (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsCanonicalNormalChartOf Λ g hN ρ' E φ ψ := by
  obtain ⟨hN_ein, hE, hφAn, hφ0, hφD, hψAn, hψ0, hψD, hψφ, hφψ, hBall⟩ := hChart
  exact ⟨⟨hρ', hN_ein.2.1, fun x hx => hN_ein.2.2 x (Metric.ball_subset_ball hle hx)⟩,
    ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hle hx)⟩,
    hφAn, hφ0, hφD, hψAn, hψ0, hψD, hψφ, hφψ,
    fun x hx => hBall x (Metric.ball_subset_ball hle hx)⟩

private theorem fixed_mark_retag_normal_chart {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {g₂ hN₂ : MetricField} {ρ₂ ρ' : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => c.affHom.base 0) rt}
    (hComp : IsRootedOpPhysicalComparisonV1 O₁ O₂ 1 (fun _ => 1) id id c Cs Ct)
    (hc0 : c.affHom.base 0 = 0)
    (hChart : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (hρ' : 0 < ρ') :
    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ c Cs Ct := by
  rcases hComp with ⟨⟨hAn, _, _, hD, hArrRest⟩, hRest⟩
  have hψ0 : ψ₂ 0 = 0 := hChart.2.2.2.2.2.2.1
  have hφ0 : φ₂ 0 = 0 := hChart.2.2.2.1
  have hE0 : E₂ 0 = 1 := hChart.2.1.1
  have hJacEq : ActualNonlinearMetricPullback.jacobian φ₂ 0 =
      ActualNonlinearMetricPullback.jacobian id 0 := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hChart.2.2.2.2.1.fderiv, (hasFDerivAt_id (0 : Point)).fderiv]
  refine ⟨⟨hAn, ?_, ?_, ?_, hArrRest⟩, hRest⟩
  · rw [hc0, hψ0]
    exact Metric.mem_ball_self hρ'
  · rw [hc0, hψ0, hφ0]
  · rw [hc0, hψ0, hE0, hJacEq]
    simpa [hc0] using hD

private theorem cechClassRepEquiv_refl (m : ℤ) (c : CechClassRep) (hc : IsCechClassRep c) :
    CechClassRepEquiv m c c :=
  ⟨c.1, c.2.1, hc.1, hc.2.1, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0,
    fun p _ => by simp [cechDiff]⟩

private theorem originalInputEquiv_refl (a : OriginalInputRep) (ha : IsOriginalInput a) :
    OriginalInputEquiv a a :=
  ⟨cechClassRepEquiv_refl 2 a.1 ha.1, cechClassRepEquiv_refl (-6) a.2 ha.2⟩

private theorem s912_pick_spec {P : GenerationPresentation} {pick : SameRootedSourceSelection P}
    (hUnitAll : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (p : GenerationParam k) (hp : p ∈ pick.domain a ha u v) :
    let out := pick.operator a ha u v p hp
    IsIndependentOperatorObjectV2 (a.label p) out.tuple ∧
    J6SkyCoveringRootAtlas out.tuple (fun _ => (0 : MPt)) out.root ∧
    h4RootSliceStandardAtV1 out.root ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (i : Fin out.n) (q : H3ModQ),
      P1P1Same ab1 ab2 z (out.tuple.modPatch i).1 (out.tuple.modPatch i).2 (q 0, q 1) ∧
      sameSourceKeep out.tuple 0 i q) ∧
    (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine out.tuple) g' →
      germPlusRecord (a.label p) g' = generationPlus (a.input p) ∧
      germMinusRecord (a.label p) g' = generationMinus (a.input p)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hForV⟩ := (hUnitAll a ha).2.2.2.2.2.2.2 u
  obtain ⟨_, _, _, _, _, _, _, _, hForP⟩ := hForV v
  obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨hIXV, hStd, _, hFlat⟩, _, hRecAll⟩ := hForP p hp
  obtain ⟨hSky, hSlStd, hP1Cov⟩ := out_root_props (pick.operator a ha u v p hp) hInd hIXV hStd hFlat
  exact ⟨hInd, hSky, hSlStd, hP1Cov, fun g' hg' => ⟨(hRecAll g' hg').1, (hRecAll g' hg').2.1⟩⟩

private lemma s912_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)

private lemma s912_cone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩

private lemma s912_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl

private lemma s912_opMod_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW2o : IsOpen W2) (hW2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hs : W2 ⊆ W1) (hv : opModIsAnalytic d W1 v) : opModIsAnalytic d W2 v := by
  have hSub : opModToH3Set W2 ⊆ opModToH3Set W1 := fun _ h => hs h
  have hO2 : IsOpen (opModToH3Set W2) :=
    hW2o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hs hpt), hO2,
    fun qt hqt c hc => (hW2c _ hqt).2 c hc, fun qt hqt => (hW2c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSub)⟩

private lemma s912_exists_slit_pt (σ : P1P1Chart) (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = σ ∧ z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q, t) := by
  let s : Bool := decide (t.im = 0 ∧ t.re ≤ 0)
  let I : F1ConeCoverIdx := (σ, s)
  let z : F1QuadricPt := f1SkyConeChartInv σ (q.1, q.2, t)
  have ht_slit : t ∈ f1SlitPlane s := by
    by_cases h : t.im = 0 ∧ t.re ≤ 0
    · have hs : s = true := decide_eq_true h
      rw [hs]; simp only [f1SlitPlane, ↓reduceIte, not_and]
      intro _ hr; exact ht (Complex.ext (le_antisymm h.2 hr) h.1)
    · have hs : s = false := decide_eq_false h
      rw [hs]; simp only [f1SlitPlane, Bool.false_eq_true, ↓reduceIte]; exact h
  have hCone : z ∈ f1SkyConeSet := by
    rcases σ with ⟨a, b⟩; cases a <;> cases b <;> refine ⟨fun h => ht ?_, by simp [z, f1SkyConeChartInv]; ring⟩
    · simpa [z, f1SkyConeChartInv] using congrArg Prod.fst h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.1) h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.2.1) h
    · simpa [z, f1SkyConeChartInv] using congrArg (fun p : F1QuadricPt => p.2.2.2) h
  have hSlot : f1SkyConeSlot σ z = t := by rcases σ with ⟨a, b⟩; cases a <;> cases b <;> simp [z, f1SkyConeSlot, f1SkyConeChartInv]
  have hMark : h1RootOpMarkV1 I z = (q, t) := by
    rcases σ with ⟨a, b⟩; cases a <;> cases b <;>
      simp [I, z, h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, f1SkyConeChartInv, mul_div_cancel_right₀ _ ht, mul_assoc]
  exact ⟨I, z, rfl, ⟨hCone, hSlot.symm ▸ ht_slit⟩, hMark⟩

private lemma s912_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s912_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s912_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private def s912_retag_window {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k k' : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (hk : k R.P.i R.P.j = k' R.P.i R.P.j) :
    H4RootedPhysicalSliceWindowV1 (h := h) (k := k') Cs Ct :=
  { P :=
      { i := R.P.i, j := R.P.j, center := R.P.center, center_dom := R.P.center_dom, radius := R.P.radius,
        source := R.P.source, forward := R.P.forward, reverse := R.P.reverse, angle := R.P.angle, angleInv := R.P.angleInv,
        lam := R.P.lam, J := R.P.J, phi1 := R.P.phi1, phi1Inv := R.P.phi1Inv, phi2 := R.P.phi2, phi2Inv := R.P.phi2Inv,
        phase := R.P.phase, iso1 := R.P.iso1, iso1Inv := R.P.iso1Inv, iso2 := R.P.iso2, iso2Inv := R.P.iso2Inv,
        transport := R.P.transport, transportInv := R.P.transportInv,
        spec := by simpa only [hk] using R.P.spec }
    s := R.s, t := R.t, source_index := R.source_index, target_index := R.target_index,
    source_base := R.source_base, target_base := R.target_base, center := R.center, radius := R.radius,
    positive_radius := R.positive_radius, in_parent := R.in_parent, in_target := R.in_target, in_source := R.in_source }

private theorem s912_rooted_real_scaling_reject
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hSkyCov : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hConjInd : ∀ {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 (star Lam) (conjOpTuple O))
    {Λ : ℝ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {J_aff : CalibratedAffineHom ι ι} {chartSwap : ι → ι}
    {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym}
    {jMod : ι → OpModSec → OpModSec} {comp : OpPhysicalComparison ι ι}
    {rbar r : MPt → ι → H3ModQ → Prop}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r)
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O)
    (hC_std : h4RootSliceStandardAtV1 C)
    (hReal : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C)
    (hAff : comp.affHom = conjCalibratedAffineHom J_aff)
    (hKF : ∀ i, comp.kOp i (chartSwap i) = JOp i ∧ comp.FMod i (chartSwap i) = jMod i)
    (hComp : IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi comp Cbar
      (congrArg (fun f : CalibratedAffineHom ι ι => f.base 0) hAff.symm ▸ C))
    (s : ℂ) (hs : s ≠ 1)
    (hRealS : IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp
      (fun i v => opModSmul s (jMod i v)) Cbar C) : False := by
  rcases comp with ⟨affHom, spin, kOp, TOp_c, FMod⟩
  dsimp only at hAff hKF hComp
  subst hAff
  let Obar := conjOpTuple O
  let J_rev := conjCalibratedAffineHom J_aff
  have hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) Obar := by simpa using hConjInd hO
  have hJ := hReal.1
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hLocO : h4HasLocalSkyModuleDataV1 O (J_rev.base 0) := by
    rw [hBase0]; exact (hSkyCov.1 O hO).self_of_nhds
  have hSlitAll := (hSlitProp hObar hO hLocO hComp).1
  have hhF := hReal.2.2.2.2.2.2.2.2.2.2.1
  have hModO : OpIsLocallyStandardModuleAtV2 O 0 :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  have hModB : OpIsLocallyStandardModuleAtV2 Obar 0 :=
    hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hObar.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
  obtain ⟨cover_s, hPair_s, hCov_s, hSlit_s⟩ := hRealS.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R', hR'in, w, _, hw⟩ := hCov_s false false (0, 0)
  have hEq : R'.P.j = chartSwap R'.P.i := hPair_s R' hR'in
  let R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := kOp) Cbar C :=
    s912_retag_window R' (by simp only [hEq, (hKF R'.P.i).1])
  have hS_orig := hSlitAll R
  have hS_sc := hSlit_s R' hR'in
  obtain ⟨Vs, Vt, Us, Ut, hVso, hVto, hqa, hqw, hVs_sub, hVt_sub, hMapA, hMapI, hLs, hLt⟩ := hS_sc.1 ![w.1, w.2] hw
  obtain ⟨Is, zs, _, hzs, hMs⟩ := s912_exists_slit_pt (Obar.modPatch R'.P.i) (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1) one_ne_zero
  obtain ⟨It, zt, _, hzt, hMt⟩ := s912_exists_slit_pt (O.modPatch R'.P.j) w one_ne_zero
  have hqa_vec : (![R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1] : H3ModQ) = R'.P.angle ![w.1, w.2] := by
    funext a; fin_cases a <;> rfl
  have hps_in : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cbar.V R'.s) := by
    rw [hMs]; exact ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using (hVs_sub hqa).2, one_ne_zero⟩
  obtain ⟨rep, hRep⟩ := Quot.exists_rep (((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).symm 1)
  have hRep1 : (Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in (Quot.mk _ rep) = 1 := by
    rw [hRep]; exact ((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).apply_symm_apply 1
  have hRepW1_o : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ rep.W} :=
    rep.lift.2.2.2.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
  let Vs' : Set H3ModQ := Vs ∩ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ rep.W}
  let Vt' : Set H3ModQ := {q ∈ Vt | R'.P.angle q ∈ Vs'}
  have hVs'o : IsOpen Vs' := hVso.inter hRepW1_o
  have hVt'o : IsOpen Vt' := isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
    filter_upwards [hVto.mem_nhds hq1, (R'.P.spec.2.2.2.2.2.1 q (R'.in_parent (hVt_sub hq1))).continuousAt.eventually (hVs'o.mem_nhds hq2)] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hqa' : R'.P.angle ![w.1, w.2] ∈ Vs' := ⟨hqa, by simpa [hMs] using rep.at_point⟩
  have hqw' : ![w.1, w.2] ∈ Vt' := ⟨hqw, hqa'⟩
  have hps_Vs' : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs' := by
    rw [hMs]; exact ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using hqa', one_ne_zero⟩
  have hpt_Vt' : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt' := by
    rw [hMt]; exact ⟨hqw', one_ne_zero⟩
  have hpt_Ct : h1RootOpMarkV1 It zt ∈ h1SymbolCone (C.V R'.t) := by
    rw [hMt]; exact ⟨R'.in_target (hVt_sub hqw'.1), one_ne_zero⟩
  have hMapA' : Set.MapsTo R'.P.angle Vt' Vs' := fun _ h => h.2
  have hMapI' : Set.MapsTo R'.P.angleInv Vs' Vt' := fun q hq =>
    ⟨hMapI hq.1, by rwa [(R'.P.spec.2.2.2.2.2.2.2.2.1 q (hVs_sub hq.1).1).2]⟩
  have hLs' : OpModDomLiftsInto Obar 0 R'.P.i (Us ∩ rep.U) (h1SymbolCone Vs') :=
    ⟨hLs.1.inter rep.lift.1, fun _ h c hc => ⟨hLs.2.1 _ h.1 c hc, rep.lift.2.1 _ h.2 c hc⟩, fun _ h => hLs.2.2.1 h.1,
      s912_cone_open hVs'o, s912_cone_conic, fun _ h => hLs.2.2.2.2.2.1 ⟨h.1.1, h.2⟩,
      fun pt hpt => ⟨(hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).1, (hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).2,
        by have h1 := (rep.lift.2.2.2.2.2.2 pt (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hpt.1.2).2 pt.2 hpt.2)).2
           simpa [R'.source_index] using h1⟩⟩
  have hLt' : OpModDomLiftsInto O (J_rev.base 0) R'.P.j Ut (h1SymbolCone Vt') :=
    ⟨hLt.1, hLt.2.1, hLt.2.2.1, s912_cone_open hVt'o, s912_cone_conic, fun _ h => hLt.2.2.2.2.2.1 ⟨h.1.1, h.2⟩, fun _ h => hLt.2.2.2.2.2.2 _ ⟨h.1.1, h.2⟩⟩
  have hv_an : opModIsAnalytic 0 (h1SymbolCone Vs') rep.rep.val :=
    s912_opMod_mono (s912_cone_open hVs'o) s912_cone_conic (fun ⟨q, t⟩ ⟨hq, ht⟩ => by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht) rep.rep.property
  obtain ⟨hf_orig, hEq_orig, _⟩ := hS_orig.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
    hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]; rfl) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
  obtain ⟨hf_sc, hEq_sc, _⟩ := hS_sc.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
    hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
  have hFModEq : FMod R'.P.i R'.P.j = jMod R'.P.i := by rw [hEq, (hKF R'.P.i).2]
  have hf_sc' : opModIsAnalytic 0 (h1SymbolCone Vt') (opModSmul s (FMod R'.P.i R'.P.j rep.rep.val)) := by
    simpa only [hFModEq] using hf_sc
  have hTargetSc : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
      hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), hf_sc'⟩⟩) =
      s * h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) := by
    unfold h1GermSlitReadV1 h1GermAngularReadV1
    have hM1 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
      hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), hf_sc'⟩⟩
      (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
    have hM2 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
      hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩
      (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
    have hSm := (hC_std R'.t R'.target_base Vt' hVt'o (fun _ h => R'.in_target (hVt_sub h.1))).2 s (FMod R'.P.i R'.P.j rep.rep.val) hf_orig 0 (w, 1) ⟨hqw', one_ne_zero⟩
    rw [hM1, hM2]; simp only [h4SingleRootSliceLineV1, hMt, opModPrincipal]
    rw [hSm]; simp only [opModSmul, ← smul_eq_mul, LinearEquiv.map_smul]; ring
  have hSourceNe : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
      (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) ≠ 0 := by
    have hCast : ∀ {j0 : ι} (hj : j0 = R'.P.i) (r0 : H1RootGermRepV1 Obar 0 j0 (h1RootOpMarkV1 Is zs)),
        (hj ▸ r0).U = r0.U ∧ (hj ▸ r0).W = r0.W ∧ (hj ▸ r0).rep.val = r0.rep.val := by
      rintro _ rfl _; exact ⟨rfl, rfl, rfl⟩
    have hC_rep := hCast R'.source_index rep
    have hQ_same : (Quot.mk (H1RootGermRelV1 (O := Obar) (x := 0) (i := R'.P.i) (p := h1RootOpMarkV1 Is zs))
        ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩ : H1RootGermV1 Obar 0 R'.P.i (h1RootOpMarkV1 Is zs)) =
        Quot.mk _ (R'.source_index ▸ rep) :=
      Quot.sound ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', Set.Subset.rfl, fun _ h => hC_rep.1.symm ▸ h.2,
        Set.Subset.rfl, fun ⟨q, t⟩ ⟨hq, ht⟩ => hC_rep.2.1.symm ▸ (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht),
        ⟨rep.rep.val, hv_an⟩, ⟨rep.rep.val, hv_an⟩, s912_modEq_refl _, by rw [hC_rep.2.2]; exact s912_modEq_refl _, rfl⟩
    rw [hQ_same]; unfold h1GermSlitReadV1 h1GermAngularReadV1
    have hFl : h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs ≠ 0 :=
      div_ne_zero ((Cbar.flat_iso 0 ⟨R'.s, R'.source_base⟩).2.1 Is zs hzs)
        ((Cbar.flat_iso 0 ⟨R'.s, R'.source_base⟩).2.1 ((false, false), false) f1CalibratedConePt
          ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
    have hMod1Aux : ∀ (j0 : ι) (hj : Cbar.index R'.s = j0),
        (h4SingleRootSliceLineV1 Cbar R'.source_base hj).model 0 (Set.mem_singleton _) (h1RootOpMarkV1 Is zs) hps_in (Quot.mk _ (hj ▸ rep)) = 1 := by
      rintro _ rfl; exact hRep1
    rw [hMod1Aux R'.P.i R'.source_index]
    exact mul_ne_zero (((h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index).frame.line _).map_ne_zero_iff.mpr one_ne_zero) hFl
  have hRHS_ne : ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R'.contactFactor ![w.1, w.2]) *
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
        (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) *
      h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt ≠ 0 := by
    have hConeO : O.coneFrame (J_rev.base 0) ≠ 0 := (mem_of_mem_nhds hhF.choose_spec).2.1
    have hConeB : Obar.coneFrame 0 ≠ 0 := (mem_of_mem_nhds hhF.choose_spec).1
    have hCF_ne : R'.contactFactor ![w.1, w.2] ≠ 0 := by
      unfold H4RootedPhysicalSliceWindowV1.contactFactor
      have hT : (w, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 R'.P.i R'.P.j :=
        R'.P.spec.2.2.2.2.1 ⟨R'.in_parent hw, one_ne_zero⟩
      have hS : ((R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1), (1 : ℂ)) ∈ h4ModSrcAtV1 Obar O J_rev 0 R'.P.i R'.P.j :=
        R'.P.spec.2.2.2.1 ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using (R'.P.spec.2.2.2.2.2.2.2.1 _ (R'.in_parent hw)).1, one_ne_zero⟩
      have hM := (R'.P.spec.2.2.2.2.2.2.2.1 _ (R'.in_parent hw)).2.2
      have hu_in : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch R'.P.i).1 (Obar.modPatch R'.P.i).2 (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1)) R'.P.i ∈ J_rev.Vsrc R'.P.i := hS.1.2.2.1
      obtain ⟨p0, hp0S, hp0V, hp0I⟩ := hM
      have hInJ : AtlasInChart O.OY (J_rev.f (R'.P.i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch R'.P.i).1 (Obar.modPatch R'.P.i).2 (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1)) R'.P.i)) R'.P.j :=
        (s912_atlasSame_trans hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 (hJ.2.1.2.2.2.2.2.1.1 _ p0 hu_in hp0V (s912_atlasSame_trans hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 (s912_atlasSame_symm hObar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 (s912_atlasSame_chart (phiA := Obar.phiY) hS.1.2.1)) hp0S))
          (s912_atlasSame_trans hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1 hp0I (s912_atlasSame_chart (phiA := O.phiY) hT.1.2.1))).1
      exact div_ne_zero (mul_ne_zero (inv_ne_zero (hJ.2.1.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hu_in hInJ).1)
        (by rw [hBase0]; exact (hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.j (w, 1) (by have h := hT.1.1; rwa [hBase0] at h)).2))
        ((hModB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.i _ hS.1.1).2)
    have hNut_ne : h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt ≠ 0 :=
      div_ne_zero ((C.flat_iso (J_rev.base 0) ⟨R'.t, R'.target_base⟩).2.1 It zt hzt)
        ((C.flat_iso (J_rev.base 0) ⟨R'.t, R'.target_base⟩).2.1 ((false, false), false) f1CalibratedConePt
          ⟨⟨by simp [f1CalibratedConePt], by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hConeO hConeB) hCF_ne) hSourceNe) hNut_ne
  have hEq_both : s * (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
      hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
      h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs) =
      1 * (h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
      hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
      h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs) := by
    rw [← mul_assoc, ← hTargetSc, one_mul]
    have hSc' : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), hf_sc'⟩⟩) *
        h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs =
        ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R'.contactFactor ![w.1, w.2]) *
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
          (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) *
        h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt := by
      simpa only [hFModEq] using hEq_sc
    exact hSc'.trans hEq_orig.symm
  have hTgt_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
      hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
      h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs ≠ 0 :=
    hEq_orig.symm ▸ hRHS_ne
  exact hs (mul_right_cancel₀ hTgt_ne hEq_both)

private theorem s912_ex3_map {α₁ : Sort*} {α₂ : α₁ → Sort*} {α₃ : ∀ a₁, α₂ a₁ → Sort*}
    {P Q : ∀ a₁ a₂, α₃ a₁ a₂ → Prop}
    (h : ∃ a₁ a₂ a₃, P a₁ a₂ a₃)
    (f : ∀ a₁ a₂ a₃, P a₁ a₂ a₃ → Q a₁ a₂ a₃) :
    ∃ a₁ a₂ a₃, Q a₁ a₂ a₃ :=
  let ⟨a₁, a₂, a₃, hp⟩ := h; ⟨a₁, a₂, a₃, f a₁ a₂ a₃ hp⟩

private theorem s912_ex4_map {α₁ : Sort*} {α₂ : α₁ → Sort*} {α₃ : ∀ a₁, α₂ a₁ → Sort*}
    {α₄ : ∀ a₁ a₂, α₃ a₁ a₂ → Sort*}
    {P Q : ∀ a₁ a₂ a₃, α₄ a₁ a₂ a₃ → Prop}
    (h : ∃ a₁ a₂ a₃ a₄, P a₁ a₂ a₃ a₄)
    (f : ∀ a₁ a₂ a₃ a₄, P a₁ a₂ a₃ a₄ → Q a₁ a₂ a₃ a₄) :
    ∃ a₁ a₂ a₃ a₄, Q a₁ a₂ a₃ a₄ :=
  let ⟨a₁, a₂, a₃, a₄, hp⟩ := h; ⟨a₁, a₂, a₃, a₄, f a₁ a₂ a₃ a₄ hp⟩

private theorem s912_ex6_map {α₁ : Sort*} {α₂ : α₁ → Sort*} {α₃ : ∀ a₁, α₂ a₁ → Sort*}
    {α₄ : ∀ a₁ a₂, α₃ a₁ a₂ → Sort*} {α₅ : ∀ a₁ a₂ a₃, α₄ a₁ a₂ a₃ → Sort*}
    {α₆ : ∀ a₁ a₂ a₃ a₄, α₅ a₁ a₂ a₃ a₄ → Sort*}
    {P Q : ∀ a₁ a₂ a₃ a₄ a₅, α₆ a₁ a₂ a₃ a₄ a₅ → Prop}
    (h : ∃ a₁ a₂ a₃ a₄ a₅ a₆, P a₁ a₂ a₃ a₄ a₅ a₆)
    (f : ∀ a₁ a₂ a₃ a₄ a₅ a₆, P a₁ a₂ a₃ a₄ a₅ a₆ → Q a₁ a₂ a₃ a₄ a₅ a₆) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆, Q a₁ a₂ a₃ a₄ a₅ a₆ :=
  let ⟨a₁, a₂, a₃, a₄, a₅, a₆, hp⟩ := h; ⟨a₁, a₂, a₃, a₄, a₅, a₆, f a₁ a₂ a₃ a₄ a₅ a₆ hp⟩

private theorem s912_ex8_map {α₁ : Sort*} {α₂ : α₁ → Sort*} {α₃ : ∀ a₁, α₂ a₁ → Sort*}
    {α₄ : ∀ a₁ a₂, α₃ a₁ a₂ → Sort*} {α₅ : ∀ a₁ a₂ a₃, α₄ a₁ a₂ a₃ → Sort*}
    {α₆ : ∀ a₁ a₂ a₃ a₄, α₅ a₁ a₂ a₃ a₄ → Sort*}
    {α₇ : ∀ a₁ a₂ a₃ a₄ a₅, α₆ a₁ a₂ a₃ a₄ a₅ → Sort*}
    {α₈ : ∀ a₁ a₂ a₃ a₄ a₅ a₆, α₇ a₁ a₂ a₃ a₄ a₅ a₆ → Sort*}
    {P Q : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇, α₈ a₁ a₂ a₃ a₄ a₅ a₆ a₇ → Prop}
    (h : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈)
    (f : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈, P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ → Q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈, Q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ :=
  let ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, hp⟩ := h
  ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hp⟩

private theorem s912_and4_map {P₁ P₂ P₃ P₄ Q R : Prop} (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ Q) (f : Q → R) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, f h.2.2.2.2⟩

/-- Proof of Theorem 9.12 (`T_9_12_main_correspondence_v1`) from 44 closed theorem cards on ONE
shared presentation `P` and ONE shared rooted source selection `pick`. -/
theorem S_9_12_main_correspondence_v1_v1
    (hJ6 : T_j_6_simultaneous_diagram_comparisons_v1)
    (hJ6d : T_j_6d_lorentz_real_instantiation_and_2iso_v1)
    (hJ1 : T_j_1_normal_spin_transport_and_defect_v1)
    (hJ2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hJ4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hJ5 : T_j_5_source_obstruction_six_modes_v1)
    (hJ7 : T_j_7_lorentz_antilinear_duality_v1)
    (hI4 : T_i_4_operator_infinity_point_comparisons_v1)
    (hI1 : T_i_1_preadmission_reduction_v1)
    (hH3Fam : T_h_3_family_moving_three_edges_jets_v1)
    (hArtin : T_d_1_artin_sky_constancy_v1)
    (hPois : T_5_9_poisson_ideal_filtration_v1)
    (hRepLift : T_5_9_repair_lift_filtration_v1)
    (hSpin : T_6_3_radial_spin_frame_lift_v1)
    (hShared : T_9_10_single_P_shared_generation_and_roundtrip_v1)
    (hUnit : T_9_10_original_unit_for_same_generated_source_v1)
    (hArbitrary : T_9_10_arbitrary_rooted_source_counit_v1)
    (hRootInput : T_9_10_retained_original_operator_root_input_v1)
    (hGeom : T_h_1_fixed_geometric_root_to_angular_v1)
    (hSupply : T_h_1_fixed_angular_calibration_root_supply_v1)
    (hRelFam : T_9_10_relative_family_records_sheaf_counit_v1)
    (hDiag : T_2_1_single_P_conditioned_diagrams_v1)
    (hRealChiral : T_2_1_single_P_real_and_chiral_families_v1)
    (hRayClass : T_2_4_ray_record_classification)
    (hProp81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hProp73 : T_7_3_ordinary_registration)
    (hT74 : T_7_4_ordinary_counits_and_cross_inverses)
    (hT83RayAff : T_8_3_ray_affine_physical_hom_v1)
    (hT83Ord : T_8_3_ordinary_physical_arrows_v1)
    (hChiralCore : T_8_2_chiral_limits_core_v1)
    (hCurvedCot : T_8_2_curved_chiral_cotangent_atlas_v1)
    (hRealSpin : T_8_4_real_spin_arrows_v1)
    (hRayAffReal : T_8_4_ray_affine_reality_v1)
    (hT84Ord : T_8_4_ordinary_coupled_reality_v1)
    (hRayEx : T_4_2_b_ray_object_exists)
    (hMetric : T_2_4_metric_level)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hH4Faith : T_h_4c2c_rooted_faithfulness_v1)
    (h1D2b : T_h_4c2c_common_refinement_and_hom_bijection_v1)
    (hH4RealEq : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hH4RealLift : T_h_4c2d_rooted_real_structure_existence_lift_v1)
    (hH4Anch : T_h_4c2d_anchored_real_structure_lift_v1)
    (hSkyCov : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1) :
    T_9_12_main_correspondence_v1 := by
  -- Unpack ONE SINGLE shared (P, src, pick) and bind projected components ONCE via `have`
  obtain ⟨P, src, hP, hRT⟩ := hShared
  let pick : SameRootedSourceSelection P := sameRootedSourceSelection src
  have hCond : HasSinglePConditionedDiagramCommonDomain P := hDiag P hP hRT
  have hRC := hRealChiral P hP hRT hCond
  have hUnitAll : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha := fun a ha => hUnit src a ha
  have hIndep : HasSameRootedIndependentCounit P pick := hArbitrary src hP.1
  have hRetained : HasSameRootedRetainedIndependentCounit P pick := by
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites B u hu Q Λ s x
    obtain ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame⟩ := hRootInput B u hu
    exact ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame,
      hIndep Λ ι α Q x _ hO hx hActual hCover hFrame⟩
  have hRel := hRelFam P pick hUnitAll hIndep hRetained
  have hRel3a := hRel.2.2.1
  have hRel3b := hRel.2.2.2.1
  have hRel3c := hRel.2.2.2.2
  have hI4_2 := hI4.2.1
  have hI4_2b := hI4_2.2.1
  have hI4_2c_ring := hI4_2.2.2.2.1
  have hI4_3 := hI4.2.2
  have hRep := hRepLift P hP
  have hJ6_2 := hJ6.2
  have hJ6_diag := hJ6_2.1.2.1
  have hJ6_beta := hJ6_2.1.2.2.2.1
  have hJ6_nat := hJ6_2.2.1.1
  have hJ6_alpha := hJ6_2.2.2.1.2
  have hJ6d_21 := hJ6d.2.1
  have hJ6d_unp := hJ6d_21.1
  have hJ6d_beta := hJ6d_21.2.1
  have hJ6d_alpha := hJ6d_21.2.2.1
  have hJ6d_nat := hJ6d_21.2.2.2
  have hJ6d_off := hJ6d.2.2
  -- Single-P Theorem 2.4 pillars on the EXACT same P
  have hT74P : HasThm74OrdinaryCounitsAndCrossInverses P :=
    ⟨hT74.1, hT74.2.1, hT74.2.2.1, hT74.2.2.2.1, hT74.2.2.2.2 P hP hRT⟩
  have hT83OrdP : HasThm83OrdinaryPhysicalArrowsAndCalibration P :=
    ⟨hT83Ord.1,
      ⟨hT83Ord.2.1.1,
       fun Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ =>
         ⟨(hT74P.2.2.2.2.1 Λ ι₁ W₁ hW₁).1,
          (hT74P.2.2.2.2.1 Λ ι₂ W₂ hW₂).1,
          hT83Ord.2.1.2.1 P hP hRT Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂⟩,
       hT83Ord.2.1.2.2⟩,
      hT83Ord.2.2.1, hT83Ord.2.2.2⟩
  have hT84OrdP : HasProp84OrdinaryCoupledReality P :=
    ⟨hT84Ord.1,
      ⟨hT84Ord.2.1.1,
       fun Λ ι W hW =>
         ⟨(hT74P.2.2.2.2.1 (Λ : ℂ) ι W hW).1,
          hT84Ord.2.1.2.1 P hP hRT Λ ι W hW⟩,
       hT84Ord.2.1.2.2.1, hT84Ord.2.1.2.2.2⟩,
      hT84Ord.2.2⟩
  -- Preserve all 15 top-level `let` definitions of T_9_12 as local FVars in the proof term
  unfold T_9_12_main_correspondence_v1
  intro _g3Semi _SkyCoversOp _SkyCoversIso _SkyCoversOv _ι_ray
    _CurvedLorentzRealPackage _UnpackedCounitRoundtrip _UnpackedCounitLeg
    _UnpackedBeta2Iso _UnpackedAlpha2Iso _UnpackedNatSquare2Iso
    _OffOriginMovingFlagPencilCov _UnpackedCounitNatDiag _UnpackedCounitNatLeg
    RealizesWithAlphaVia
  -- Assemble all five assertions on ONE shared (P, pick)
  refine ⟨P, pick, hP, ?_, ?_, ?_, ?_, ?_⟩
  -- =========================================================================
  -- ASSERTION (1)
  -- =========================================================================
  · refine ⟨hI4.1, ?_, ?_, ?_⟩
    -- (1b) Six flat scale normalizations, order-(N+1) Λ-normalization, §5 trial J.1/D.9/H.5,
    --      unconditional square-zero correction, Lemma I.1, & single-P filtration
    · refine ⟨hJ5.1, hJ5.2.1, hJ5.2.2, hJ6_2.2.2.1.1.2.2.1,
        ⟨hI4_2c_ring.1, ?_, hI1.2.2.2.1.1, hI4_2c_ring.2⟩, ⟨hPois, hRep.1, hRep.2⟩⟩
      intro R Zi Zj Zk _ phi psi si sj sk Bij Bjk Bik cij cjk z
      dsimp only
      intro hComp hd1 hd2 hdet1 hdet2
      exact hI1.2.2.1 R Zi Zj Zk phi psi si sj sk Bij Bjk Bik cij cjk z hComp hd1 hd2 hdet1 hdet2
    -- (1c) Convergent prescribed representatives & radial spin-frame lift of Theorem 6.3
    · refine ⟨hRT, hSpin.2.2.1, hSpin.2.2.2.1, ?_⟩
      intro Λ g F Sp Sm γ A rSpin r T D Y normalized hSp hr hrS
      dsimp only
      intro hHit hEv
      have h := hSpin.2.2.2.2 P Λ g F Sp Sm γ A rSpin r T D Y normalized hSp hr hrS hHit hEv
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    -- (1d) Directly wired α_A = Can(η_A) ∘ β_{𝒮_op A} on O_A = pick.operator ...
    · refine ⟨?_, ?_⟩
      · intro k a ha u v p hp
        let out := pick.operator a ha u v p hp
        obtain ⟨hInd, hSky, _, _, hRecAll⟩ := s912_pick_spec hUnitAll a ha u v p hp
        obtain ⟨g_beta, hBeta⟩ := hJ6_beta (a.label p) (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root hInd hSky
        refine ⟨hInd, hSky, ⟨g_beta, hBeta.1, hBeta, hJ6d_beta (a.label p) out.tuple (fun _ => 0) out.root g_beta hBeta⟩, ?_⟩
        intro g_A hEinA hPA hMA
        obtain ⟨g_read, hAlpha⟩ := hJ6_alpha (a.label p) (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root g_A hInd hSky hEinA
          (fun g_r hg_r => ⟨(hRecAll g_r hg_r).1.trans hPA.symm, (hRecAll g_r hg_r).2.trans hMA.symm⟩)
        exact ⟨g_read, hAlpha, hJ6d_alpha (a.label p) out.tuple (fun _ => 0) out.root g_read g_A hAlpha⟩
      · intro Λ ι α _ O_A x_s rs Cs g_A hInd hSky hEinA hRecEq
        obtain ⟨g_read, hAlpha⟩ := hJ6_alpha Λ ι α O_A x_s Cs g_A hInd hSky hEinA hRecEq
        exact ⟨g_read, hAlpha, hJ6d_alpha Λ O_A x_s Cs g_read g_A hAlpha⟩
  -- =========================================================================
  -- ASSERTION (2)
  -- =========================================================================
  · refine ⟨?_, ?_, ?_⟩
    -- (2a) Complete compact point-module family (H.3 / D.1 / G.4)
    · exact ⟨⟨fun O hO => ⟨(hI4_3.1.1 O hO).1, (hI4_3.1.1 O hO).2.1⟩, hH3Fam.2.2⟩, hI4_3.2.1, hI4_3.2.2.1, hArtin⟩
    -- (2b) Prop J.1 + Thm J.2 raywise 𝒯_{LT,ray} & flag + 𝒫(O) / β_O + moving-frame ODE & off-origin B i w
    · refine ⟨hJ1, ⟨hJ2.1, hJ2.2.1⟩, ⟨hJ6_2.1.1, hJ6_diag, ?_, hJ6_2.1.2.2.2.2.2, hJ6_2.2.1.2.1, hJ6d_off⟩⟩
      intro Λ ι α _ O x_s rs Cs hInd hSky
      obtain ⟨gE, hBeta⟩ := hJ6_beta Λ ι α O x_s Cs hInd hSky
      exact ⟨gE, hBeta, hJ6d_beta Λ O x_s Cs gE hBeta⟩
    -- (2c) Optical two-plane V_γ, exterior-square matrices, optical point planes, & projective pencil over R / JetAlgebra M
    · exact ⟨hJ4.1, hJ4.2.2.1, hJ4.2.2.2.1⟩
  -- =========================================================================
  -- ASSERTION (3)
  -- =========================================================================
  · refine ⟨?_, ?_, ?_⟩
    -- (3a) Genuine pre-admission equivalence on J2IsRegularAffineDomain + Prop I.3 converse/round-trip/12C
    · exact ⟨⟨hJ2.2.2.1.1, hJ2.2.2.1.2.1, hJ6_2.1.2.2.1, hJ2.2.2.1.2.2.2⟩,
        ⟨hI4_2b.1, hI4_2b.2.1, hI4_2b.2.2.2.1⟩⟩
    -- (3b) Same torsor/root-selected infinity pair (incl. Λ = 0 rank-2 & JetAlgebra M) + ActualSpinConnection
    · exact ⟨hJ2.2.2.2.1, hI4_2.1.2.2.1⟩
    -- (3c) Optical evaluation, Wronskian, affine slice, compact evaluation X/σ ↔ ε/σ, & finite jets
    · exact ⟨hJ4.2.1, hJ4.2.2.2.2⟩
  -- =========================================================================
  -- ASSERTION (4)
  -- =========================================================================
  · refine ⟨?_, ?_, ?_, ?_⟩
    -- (4a) Full Theorem 2.4 single-P pillars + Theorem 9.10 two-sided inverses on ONE shared (P, pick)
    · refine ⟨⟨hRayClass, hProp81, hProp73, hT74P, hT83RayAff, hT83OrdP,
          hChiralCore, hCurvedCot, hRC.2, hCond, hRC.1,
          hRealSpin, hRayAffReal, hT84OrdP⟩,
        ⟨hUnitAll, fun Λ a ha => hUnitAll (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha),
          hIndep, hRetained, ?_⟩⟩
      intro ι Λ Q G
      obtain ⟨A, hBasis, hSquare, hBase⟩ := hGeom G
      obtain ⟨anchor, hAnchor, α, R, hStd, hCover, hFlat, hAngular, hSlit⟩ := hSupply A
      exact ⟨A, anchor, α, R, hBasis, hSquare, hBase, hAnchor, hFlat, hAngular, hSlit,
        hIndep Λ ι α Q (fun _ => 0) R A.original rfl hStd hCover hFlat⟩
    -- (4b) DIRECTLY WIRED actual counit 𝒮_op 𝒟_op Q ≃ Q fed into T_j_6 Part III & T_j_6d Part 2d / Part 3
    · refine ⟨?_, ?_, hJ6d_unp, hJ6d_beta, hJ6d_alpha, hJ6d_nat⟩
      · intro Λ ι α Q x R_old hIndQ hx0 hOldStr hOldCov hOldFlat
        obtain ⟨Froot, _, g, δ, ρ, hRecQ, hEinG, _, ha, hGenP, hGenM, _,
          _, _, _, _, _, hForRadii⟩ := hIndep Λ ι α Q x R_old hIndQ hx0 hOldStr hOldCov hOldFlat
        have h12 : (1 : ℝ) < 2 := by norm_num
        have h23 : (2 : ℝ) < 3 := by norm_num
        have h34 : (3 : ℝ) < 4 := by norm_num
        obtain ⟨_, W, hW, hAn⟩ := hForRadii 2 3 4 h12 h23 h34
        let a₀ := singleGenerationInput Λ (germInput Λ g δ ρ)
        let ha₀ := sameRootedSingleInput Λ (germInput Λ g δ ρ) ha
        let u : SameSourceAnalyticRequest P a₀ := ⟨2, 3, 4, h12, h23, h34, W, hW⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, v, hp, _, _,
          hIndNew, hIXV, hStd, _, hFlat, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, h, hInv, _, _,
          _, _, _, _, _, _, _, _, hCounitSel, _⟩ := hAn
        let out := pick.operator a₀ ha₀ u v 0 hp
        obtain ⟨hSkyNew, _, _⟩ := out_root_props out hIndNew hIXV hStd hFlat
        obtain ⟨_, _, _, _, hRecAllNew⟩ := s912_pick_spec hUnitAll a₀ ha₀ u v 0 hp
        obtain ⟨g_read, hAlphaNew⟩ := hJ6_alpha Λ (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root g
          hIndNew hSkyNew hEinG
          (fun g_r hg_r => ⟨(hRecAllNew g_r hg_r).1.trans hGenP, (hRecAllNew g_r hg_r).2.trans hGenM⟩)
        have hUnp := hJ6d_unp Λ out.tuple Q h hInv (fun _ => 0) x out.root
          (h1LocalSlitFiniteRestrictionV1 R_old Froot) hIndNew hIndQ hCounitSel
        refine ⟨Froot, g, δ, ρ, ha, hRecQ, hEinG, u, v, hp, h, hInv, g_read,
          hIndNew, hSkyNew, hAlphaNew, hCounitSel, ?_⟩
        exact s912_ex8_map hUnp fun _ _ _ _ _ _ R₁ R₂ h1 =>
          s912_and4_map h1 fun h2 =>
          s912_ex8_map h2 fun _ _ _ _ _ _ R1 R2 h3 =>
          s912_ex4_map h3 fun _ _ fγ' fδ' h4 =>
          s912_ex6_map h4 fun N1 N2 cTo cFrom hTo0 hFrom0 h5 => by
            let _ := fγ'
            let _ := fδ'
            rcases h5 with ⟨hRef1, hRef2, hStd1, hStd2, hcToSp, hcFromSp, hcToBase, hcFromBase,
              hCalTo, hCalFrom, hGermTo, hGermFrom, hRT12, hRT21, hCompTo, hCompFrom, hRt⟩
            refine ⟨R1.independent, R2.independent, R₁.finite, hRef1, R₂.finite, hRef2,
              hStd1, hStd2, hcToSp, hcFromSp, hcToBase, hcFromBase,
              hCalTo, hCalFrom, hGermTo, hGermFrom, hRT12, hRT21, hCompTo, hCompFrom, hRt, ?_⟩
            obtain ⟨g₁, hDiag₁⟩ := hJ6_diag Λ _ R1.object R1.independent
            obtain ⟨g₂, hDiag₂⟩ := hJ6_diag Λ _ R2.object R2.independent
            have hRec₁ : CalibratedAffineRecovers (opToCalibratedAffine R1.object) g₁ := hDiag₁.2.2.2.2.1
            have hEin₁ : IsMarkedEinsteinGerm Λ g₁ := hDiag₁.2.2.2.2.2.2.1
            have hRec₂ : CalibratedAffineRecovers (opToCalibratedAffine R2.object) g₂ := hDiag₂.2.2.2.2.1
            have hEin₂ : IsMarkedEinsteinGerm Λ g₂ := hDiag₂.2.2.2.2.2.2.1
            obtain ⟨κ₁', fκ₁', S₁, hS₁, hRecS₁, _⟩ := hRayEx Λ g₁ hEin₁
            obtain ⟨κ₂', fκ₂', S₂, hS₂, hRecS₂, _⟩ := hRayEx Λ g₂ hEin₂
            obtain ⟨hN₁, ρ₁, E₁, φ₁, ψ₁, hAdm₁⟩ := (hT83RayAff.2.1 Λ κ₁' fκ₁' S₁ hS₁ g₁ hRecS₁).1
            obtain ⟨hN₂, ρ₂, E₂, φ₂, ψ₂, hAdm₂⟩ := (hT83RayAff.2.1 Λ κ₂' fκ₂' S₂ hS₂ g₂ hRecS₂).1
            obtain ⟨ρ₂', hρ₂'pos, hρ₂'le, hNatTo⟩ :=
              hJ6_nat Λ _ κ₂' fκ₂' R2.object S₂ g₂ R2.independent hRec₂ hS₂ hRecS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂
            obtain ⟨ρ₁', hρ₁'pos, hρ₁'le, hNatFrom⟩ :=
              hJ6_nat Λ _ κ₁' fκ₁' R1.object S₁ g₁ R1.independent hRec₁ hS₁ hRecS₁ hN₁ ρ₁ E₁ φ₁ ψ₁ hAdm₁
            have hChart₁' := canonicalNormalChart_shrink hAdm₁.1 hρ₁'pos hρ₁'le
            have hChart₂' := canonicalNormalChart_shrink hAdm₂.1 hρ₂'pos hρ₂'le
            have hCompTo' := fixed_mark_retag_normal_chart hCompTo hTo0 hAdm₂.1 hρ₂'pos
            have hCompFrom' := fixed_mark_retag_normal_chart hCompFrom hFrom0 hAdm₁.1 hρ₁'pos
            have hJ6NatTo := hNatTo _ _ _ R1.object g₁ R1.independent hRec₁ ρ₂' hρ₂'pos le_rfl cTo N1 _ hCompTo'
            have hJ6NatFrom := hNatFrom _ _ _ R2.object g₂ R2.independent hRec₂ ρ₁' hρ₁'pos le_rfl cFrom N2 _ hCompFrom'
            exact ⟨g₁, g₂, hN₁, hN₂, ρ₁', ρ₂', E₁, E₂, φ₁, ψ₁, φ₂, ψ₂,
              hChart₁', hChart₂', hCompTo', hCompFrom', hDiag₁, hDiag₂, hJ6NatTo, hJ6NatFrom,
              hJ6d_nat Λ R1.object R2.object g₁ g₂ ρ₂' E₂ φ₂ ψ₂ cTo R1.independent R2.independent hJ6NatTo,
              hJ6d_nat Λ R2.object R1.object g₂ g₁ ρ₁' E₁ φ₁ ψ₁ cFrom R2.independent R1.independent hJ6NatFrom,
              hJ6d_off Λ R1.object R2.object g₁ g₂ ρ₂' E₂ φ₂ ψ₂ cTo hJ6NatTo,
              hJ6d_off Λ R2.object R1.object g₂ g₁ ρ₁' E₁ φ₁ ψ₁ cFrom hJ6NatFrom⟩
      · intro Λ κ κ' fκ' O₂ S₂ g₂ hInd₂ hRec₂ hS₂ hRecS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂
        obtain ⟨ρ₂', hρ₂'pos, hρ₂'le, hNat⟩ :=
          hJ6_nat Λ κ κ' fκ' O₂ S₂ g₂ hInd₂ hRec₂ hS₂ hRecS₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂
        refine ⟨ρ₂', hρ₂'pos, hρ₂'le, fun ι α β _ _ O₁ g₁ hInd₁ hRec₁ ρ' hρ'pos hρ'le comp rs rt Cs Ct hComp => ?_⟩
        have hJ6N := hNat ι α β O₁ g₁ hInd₁ hRec₁ ρ' hρ'pos hρ'le comp Cs Ct hComp
        exact ⟨hJ6N, hJ6d_nat Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp hInd₁ hInd₂ hJ6N,
          hJ6d_off Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp hJ6N⟩
    -- (4c) Exact actual operator/module comparison equations retaining C^s/C^t & 2-iso identity shadow
    · exact ⟨hJ6.1, hJ6_2.2.1.2.2.1⟩
    -- (4d) Physical point/full-spin Hom classes (assembly, faithfulness, full H.4 Card 1D2b,
    --      & central Spin Lc = -1_4 algebra)
    · exact ⟨hI4_3.2.2.2.1.1, hH4Faith, h1D2b, hJ2.2.2.2.2.2.2⟩
  -- =========================================================================
  -- ASSERTION (5) — SIMULTANEOUS FOOTER
  -- =========================================================================
  · refine ⟨?_, ?_, ?_⟩
    -- (5a) Every marked Einstein germ, all Weyl/Petrov types, & Λ = 0 Minkowski limit realized with wired α_A
    · have hMkRealize : ∀ (Λ : ℂ) (h : MetricField) (δ ρ_in : ℝ)
          (ha : IsOriginalInput (germInput Λ h δ ρ_in))
          (u : SameSourceAnalyticRequest P (singleGenerationInput Λ (germInput Λ h δ ρ_in)))
          (v : SameSourceOverlapRequest u.Tc)
          (h0 : (0 : GenerationParam 0) ∈ pick.domain (singleGenerationInput Λ (germInput Λ h δ ρ_in))
            (sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha) u v)
          (g : MetricField),
          IsMarkedEinsteinGerm Λ h →
          IsIndependentOperatorObjectV2 Λ (pick.operator _ _ u v 0 h0).tuple →
          CalibratedAffineRecovers (opToCalibratedAffine (pick.operator _ _ u v 0 h0).tuple) g →
          IsMarkedEinsteinGerm Λ g → normalProlongationLambda g (fun _ => 1) 0 = Λ →
          germPlusRecord Λ g = germPlusRecord Λ h → germMinusRecord Λ g = germMinusRecord Λ h →
          FixedMarkIsometric g h → FixedMarkIsometric h g →
          RealizesWithAlphaVia P pick Λ h δ ρ_in := by
        intro Λ h δ ρ_in ha u v h0 g hEinH hInd hRec hEinG hLamG hPg hMg hIso1 hIso2
        let a₀ := singleGenerationInput Λ (germInput Λ h δ ρ_in)
        let ha₀ := sameRootedSingleInput Λ (germInput Λ h δ ρ_in) ha
        let out := pick.operator a₀ ha₀ u v 0 h0
        obtain ⟨_, hSky, _, _, hRecAll⟩ := s912_pick_spec hUnitAll a₀ ha₀ u v 0 h0
        obtain ⟨hGenP, hGenM⟩ := hBridge.2 Λ h hEinH δ ρ_in ha
        obtain ⟨g_read, hAlpha⟩ := hJ6_alpha Λ (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root h hInd hSky hEinH
          (fun g_r hg_r => ⟨(hRecAll g_r hg_r).1.trans hGenP, (hRecAll g_r hg_r).2.trans hGenM⟩)
        exact ⟨ha, u, v, h0, hInd, hSky, g, g_read, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2,
          hAlpha.1.2.2.2.2.2.1 g hRec, hAlpha, hJ6d_alpha Λ out.tuple (fun _ => 0) out.root g_read h hAlpha⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro Λ h hEinH
        obtain ⟨_, _, δ, ρ_in, ha⟩ := (hMetric Λ).2.1 h hEinH
        obtain ⟨hGenP, hGenM⟩ := hBridge.2 Λ h hEinH δ ρ_in ha
        obtain ⟨u, v, h0, hInd, _, _, g, hRec, hEinG, hLamG, hPg, hMg, _⟩ :=
          hRel3a Λ (germInput Λ h δ ρ_in) ha
        have hPgEq : germPlusRecord Λ g = germPlusRecord Λ h := hPg.trans hGenP
        have hMgEq : germMinusRecord Λ g = germMinusRecord Λ h := hMg.trans hGenM
        have hInEq : germInput Λ g δ ρ_in = germInput Λ h δ ρ_in := by
          simp [germInput, hPgEq, hMgEq]
        have haG : IsOriginalInput (germInput Λ g δ ρ_in) := hInEq.symm ▸ ha
        have hRefl := originalInputEquiv_refl (germInput Λ h δ ρ_in) ha
        exact ⟨δ, ρ_in, hMkRealize Λ h δ ρ_in ha u v h0 g hEinH hInd hRec hEinG hLamG hPgEq hMgEq
          ((hMetric Λ).2.2.1 g h hEinG hEinH δ ρ_in δ ρ_in haG ha (by rw [hInEq]; exact hRefl))
          ((hMetric Λ).2.2.1 h g hEinH hEinG δ ρ_in δ ρ_in ha haG (by rw [hInEq]; exact hRefl))⟩
      · intro Λ a ha
        obtain ⟨u, v, h0, hInd, _, hCal, g, hRec, hEinG, hLamG, hPg, hMg, hEq⟩ := hRel3a Λ a ha
        let a₀ := singleGenerationInput Λ a
        let ha₀ := sameRootedSingleInput Λ a ha
        let out := pick.operator a₀ ha₀ u v 0 h0
        obtain ⟨_, hSky, _, _, hRecAll⟩ := s912_pick_spec hUnitAll a₀ ha₀ u v 0 h0
        obtain ⟨g_read, hAlpha⟩ := hJ6_alpha Λ (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root g hInd hSky hEinG
          (fun g_r hg_r => ⟨(hRecAll g_r hg_r).1.trans hPg.symm, (hRecAll g_r hg_r).2.trans hMg.symm⟩)
        exact ⟨u, v, h0, hInd, hCal, hSky, g, g_read, hRec, hEinG, hLamG, hPg, hMg,
          hAlpha.1.2.2.2.2.2.1 g hRec, hAlpha, hEq⟩
      · intro Λ U₀ V₀
        obtain ⟨hSD, hASD, hMix⟩ := hRel3b Λ U₀ V₀
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hUr, hPure, hSDW, hWeyl, ha, hPureIn,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, _, hPg, hMg, hIso1, hIso2⟩ := hSD
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hUr, hPure, hSDW, hPureIn, hWeyl,
            hMkRealize Λ h δ ρ_in ha u v h0 g hEin hInd hRec hEinG hLamG hPg hMg hIso1 hIso2⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hV0, hVr, hPure, hASDW, hWeyl, ha, hPureIn,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, _, hPg, hMg, hIso1, hIso2⟩ := hASD
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hV0, hVr, hPure, hASDW, hPureIn, hWeyl,
            hMkRealize Λ h δ ρ_in ha u v h0 g hEin hInd hRec hEinG hLamG hPg hMg hIso1 hIso2⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hV0, hWeylP, hWeylM, ha,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2⟩ := hMix
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hV0, hWeylP, hWeylM,
            hMkRealize Λ h δ ρ_in ha u v h0 g hEin hInd hRec hEinG hLamG hPg hMg hIso1 hIso2⟩
      · obtain ⟨δ, ρ_in, ha, hDCZ, u, v, h0, hInd, _, g, hRec, hEinG, hLamG, hPP, hPN, hIso1, hIso2⟩ := hRel3c
        let a₀ := singleGenerationInput 0 (germInput 0 flatMetricField δ ρ_in)
        let ha₀ := sameRootedSingleInput 0 (germInput 0 flatMetricField δ ρ_in) ha
        let out := pick.operator a₀ ha₀ u v 0 h0
        obtain ⟨_, hSky, _, _, hRecAll⟩ := s912_pick_spec hUnitAll a₀ ha₀ u v 0 h0
        have hEinFlat : IsMarkedEinsteinGerm 0 flatMetricField := by
          have h0 := (hI4_2b.2.2.2.1.1 0).2.2.2.2
          have hEqF : normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity 0 y)⁻¹) = flatMetricField := by
            funext x; simp [normalRescaledMetric, i3FlatMetric, i3FlatTestDensity, flatMetricField]
          simpa [hEqF] using h0
        obtain ⟨hGenP, hGenM⟩ := hBridge.2 0 flatMetricField hEinFlat δ ρ_in ha
        obtain ⟨g_read, hAlpha⟩ := hJ6_alpha 0 (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root flatMetricField hInd hSky hEinFlat
          (fun g_r hg_r => ⟨(hRecAll g_r hg_r).1.trans hGenP, (hRecAll g_r hg_r).2.trans hGenM⟩)
        exact ⟨δ, ρ_in, ha, hDCZ, u, v, h0, hInd, hSky, g, g_read, hRec, hEinG, hLamG, hPP, hPN,
          hIso1, hIso2, hAlpha.1.2.2.2.2.2.1 g hRec, hAlpha⟩
    -- (5b) Typed coupled Lorentz restriction
    · refine ⟨⟨⟨hJ7.1, hJ7.2.1, hJ7.2.2.1, hJ7.2.2.2.1, hJ7.2.2.2.2.1⟩,
          hJ6d.1, ⟨hJ6_2.2.2.2.2.1,
            ⟨⟨hSlitProp, fun Cbar C hO hC_std hReal hAff hKF hComp s hs hRealS =>
              s912_rooted_real_scaling_reject hSlitProp hSkyCov hH4RealLift.2.1.1
                Cbar C hO hC_std hReal hAff hKF hComp s hs hRealS⟩,
             hJ6_2.2.2.2.2.2.2.2⟩⟩⟩,
        ⟨hI4_3.2.2.2.2.1,
          ⟨hH4RealEq.1, hH4RealEq.2.2.1.1, hH4RealEq.2.2.1.2.1⟩,
          ⟨hH4RealLift.1, hH4RealLift.2.1.1, hH4Anch.1, hH4Anch.2.2⟩,
          ?_⟩⟩
      -- Simultaneous Lorentz source-to-curved-duality & operator-real-structure lift on (P, pick)
      intro Λ a ha hLorIn
      obtain ⟨u, v, h0, hInd, _, _, g, hRec, hEinG, _, hPg, hMg, _⟩ := hRel3a (Λ : ℂ) a ha
      let a₀ := singleGenerationInput (Λ : ℂ) a
      let ha₀ := sameRootedSingleInput (Λ : ℂ) a ha
      let out := pick.operator a₀ ha₀ u v 0 h0
      obtain ⟨_, hSky, hSlStd, hP1Cov, hRecAll⟩ := s912_pick_spec hUnitAll a₀ ha₀ u v 0 h0
      have hLorG : IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) := by
        rw [hPg, hMg]; exact hLorIn
      obtain ⟨h, hEinH, hLorH, hIso1, hIso2, hCurvPkg⟩ := hJ6d.1.2.2 Λ g hEinG hLorG
      obtain ⟨hEqP, hEqM⟩ := (hMetric (Λ : ℂ)).2.2.2 g h hEinG hEinH hIso1
      obtain ⟨g_read, hAlpha⟩ := hJ6_alpha (Λ : ℂ) (Fin out.n) (Fin out.n) out.tuple (fun _ => 0) out.root h hInd hSky hEinH
        (fun g_r hg_r => ⟨(hRecAll g_r hg_r).1.trans (hPg.symm.trans hEqP),
          (hRecAll g_r hg_r).2.trans (hMg.symm.trans hEqM)⟩)
      obtain ⟨J_aff, hJ_aff, _, _⟩ := hH4RealLift.2.1.2.2.2.2 hInd hRec hLorG
      refine ⟨u, v, h0, hInd, g, g_read, h, J_aff, hRec, hEinG, hEinH, hLorH, hIso1, hIso2,
        hAlpha.1.2.2.2.2.2.1 g hRec, hAlpha, hCurvPkg, hJ_aff, ?_⟩
      exact s912_ex8_map (hH4Anch.1 out.root hInd hJ_aff hSlStd hP1Cov) fun _ _ _ _ _ _ _ _ h1 =>
        s912_ex6_map h1 fun _ _ _ _ _ _ h2 =>
        s912_ex3_map h2 fun _ _ _ h3 =>
        s912_and4_map h3 fun h4 =>
        s912_and4_map h4 fun h5 =>
        s912_and4_map h5 fun h6 =>
        s912_and4_map h6 fun h7 =>
          ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.2.1 hSky.2.2.2, h7.2.2.2.2.2⟩
    -- (5c) Bounded holomorphic families, complete holomorphic curvature records, fiberwise 𝒫(O),
    --      & prescribed-root sheaf lift to fibre counits on (P, pick)
    · refine ⟨?_, hRel.2.1⟩
      intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites R
      obtain ⟨P_open, hPopen, hPCsub, hPsub, hRelCoord, Ω, r, G, Cbd, R₀,
        hΩopen, hKsub, hComp, hrpos, hProdSub, hGan, hGnd, hLan, hGrec, hCbd, hR0,
        hNormBd, hCompAn, _, hCech, hFib⟩ := hRel.1 a Tin Rrad D L O sites R
      refine ⟨P_open, hPopen, hPCsub, hPsub, hRelCoord, Ω, r, G, Cbd, R₀,
        hΩopen, hKsub, hComp, hrpos, hProdSub, hGan, hGnd, hLan, hGrec, hCbd, hR0,
        hNormBd, hCompAn, hCech, fun u hu => ?_⟩
      obtain ⟨hCore, hInd, hLam, K_ep, hKeep, _, _, _, hCounit, hRec⟩ := hFib u hu
      obtain ⟨g_diag, hDiag⟩ := hJ6_diag (L u.1 u.2) ι (O u.1 u.2) hInd
      exact ⟨hCore, hInd, hLam, ⟨g_diag, hDiag, (hRec g_diag hDiag.2.2.2.2.1).1⟩, K_ep, hKeep, hCounit, hRec⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
