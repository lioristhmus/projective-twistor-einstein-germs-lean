module
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_recovery_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_chart_triangle_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_analytic_physical_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_cover_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_prescribed_origin_single_simple_v6


@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 4800
namespace ProjectiveTwistorEinsteinGerms.Cards


open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private def given17 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasGeneratedProjectiveReturnV4 src →
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (S : D → RawCentralContactSeed ι)
    (A : ∀ b, H3InitialSimpleV4 (S b)), S 0 = s.central → (A 0).Valid →
    ∀ Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
        (
          Q 0 = s.sky ∧
          (∀ᶠ ρ in 𝓝 (0 : D), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
            (s.c ρ) (fun x => Q (ρ,x))) ∧
          (∀ᶠ t in 𝓝 (0 : D × MPt), t.1 ∈ s.V ∧
            IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
            (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
                (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
                  (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
              (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
              (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
                ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
              ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
              ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
                (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
                (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
                  ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
                ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
                  (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
                  (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
                    ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
                  Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
                  ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
            ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
              s.HolAt Q a b t z i ∧
              let f := fun p : (D × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
              let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
              let derivFamily := fderiv ℂ (fun p : (D × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
              Function.Surjective d ∧ Function.Surjective derivFamily ∧
              Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
              Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
          let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
          (∀ᶠ t in 𝓝 (0 : (D × MPt) × MPt),
            (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
              (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set D) (L : D → ℂ)
      (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun p : D × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
      {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O₀ := fun b => { J b with tau := lift b }
    (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O₀ b))) →
    let O := fun b => O₀ (Ω.indicator id b)
    ∀ (P : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
      IsOpen P → 0 ∈ P → (∀ μ ∈ P, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ μ ∈ P, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
        AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
          (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
      let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
        AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
      let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
        (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
      (∀ μ ∈ P, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
        AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
        f i j μ σ w ≠ 0) →
      (∀ μ ∈ P, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
      (∀ μ ∈ P, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
        f i j μ σ w * f j k μ σ w = f i k μ σ w) →
      (∀ μ ∈ P, ∀ i j σ σ' (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        inChart μ σ w i → inChart μ σ w j →
        f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
    ∀ (back : D → ι → ι → F1ZSym → F1ZSym), H3PassiveInvertibleEdgesV5 Ω O back →
      (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
        OpIsLocallyStandardModuleAtV2 (O₀ b) 0 ∧ H3OriginAlgebraV4 (L b) (O₀ b)) ∧
      ∃ (G W : Set (D × MPt)) (V₀ : Set D),
        IsOpen G ∧ 0 ∈ G ∧ G ⊆ P ∧
        (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2) ∧
          O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ ∧
          (O μ.1).coneLocSys μ.2 = (A μ.1).coneLocSys ∧
          (O μ.1).coneFrame μ.2 = (A μ.1).coneFrame ∧
          (O μ.1).coneFrame μ.2 ≠ 0) ∧
        (AnalyticOnNhd ℂ (fun b => (A b).coneFrame) Ω →
          AnalyticOnNhd ℂ (fun p => (O p.1).coneFrame p.2) G) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ P ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧
        ∀ B : Set D, IsCompact B →
          (∀ b ∈ B, (b,(0 : MPt)) ∈ W ∩ G ∧ b ∈ V₀) →
          ∃ (β E : Type) (_ : Fintype β) (_ : Fintype E)
            (H : H3OriginAtlasV6 D ι β E) (r η t : ℝ),
            (∀ e, H.liveEdge O e) ∧ H.liveTriangles O ∧ H.valid O R G B r η t



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private lemma shiftSimple {ι : Type} {s t : RawCentralContactSeed ι} (e : s = t)
    (A : H3InitialSimpleV4 s) (h : A.Valid) : (e ▸ A : H3InitialSimpleV4 t).Valid := by
  subst t
  exact h

private lemma simpleFrame {ι : Type} {s : RawCentralContactSeed ι}
    (A : H3InitialSimpleV4 s) (h : A.Valid) : A.coneFrame ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,nz⟩ := h
  exact nz

private lemma monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private lemma frameUnits {α : Type} {c w : ℂ} (hc : c ≠ 0) (hw : w ≠ 0)
    {o : α} {b f : α → ℂ} (ef : f o * c = w)
    (ratio : ∀ i, f i = (f o / (w / c)) * b i) : f = b := by
  have hfo : f o = w / c := (eq_div_iff hc).mpr ef
  funext i
  rw [ratio i,hfo,div_self (div_ne_zero hw hc),one_mul]

/- Use the normalization at height one from the joint single-edge construction.
Here both the angular test and several phase tests must hold on one product. -/
private lemma h3tr_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3tr_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3tr_tube_mono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma h3tr_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma h3tr_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {μ0 : E} {q0 : H3ModQ}
    (Q : E → H3ModQ → Prop) (P : E → F1PhasePt → Prop)
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hμ0 : μ0 ∈ Ω) (hq0 : q0 ∈ V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hQ : ∀ᶠ x : E × H3ModQ in 𝓝 (μ0,q0), Q x.1 x.2)
    (hP : ∀ᶠ x : E × F1PhasePt in 𝓝 (μ0, (![0,q0 0,q0 1], ![1,0,0])), P x.1 x.2)
    (hc : ∀ μ ∈ Ω, ∀ x ∈ h3Tube V rZ rTh, P μ x → ∀ c : ℂ, c ≠ 0 → P μ (x.1,c • x.2)) :
    ∃ (Ω' : Set E) (ρ : ℝ), IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ rZ ∧ ρ ≤ rTh ∧
      ball q0 ρ ⊆ V ∧ ∀ μ ∈ Ω',
        (∀ q ∈ ball q0 ρ, Q μ q) ∧ (∀ x ∈ h3Tube (ball q0 ρ) ρ ρ, P μ x) := by
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨ρV, hρV_p, hρV_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩ.prod hOV).mem_nhds (show (μ0,q0) ∈ Ω ×ˢ V from ⟨hμ0,hq0⟩)) hQ)
  let ρ : ℝ := min (min δ ρV) (min rZ rTh)
  have hρ_p : 0 < ρ := lt_min (lt_min hδ_p hρV_p) (lt_min hrZ hrTh)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_V : ρ ≤ ρV := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z : ρ ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Th : ρ ≤ rTh := (min_le_right _ _).trans (min_le_right _ _)
  have hmem (μ) (hμ : μ ∈ ball μ0 ρ) (q) (hq : q ∈ ball q0 ρ) :
      (μ,q) ∈ Ω ×ˢ V ∧ Q μ q := by
    apply hρV_sub
    rw [mem_ball, Prod.dist_eq]
    exact (max_lt (mem_ball.mp hμ) (mem_ball.mp hq)).trans_le hρ_V
  have hv : ball q0 ρ ⊆ V := fun q hq => (hmem μ0 (mem_ball_self hρ_p) q hq).1.2
  have hb : ball μ0 ρ ⊆ Ω := fun μ hμ => (hmem μ hμ q0 (mem_ball_self hρ_p)).1.1
  refine ⟨ball μ0 ρ, ρ, isOpen_ball, mem_ball_self hρ_p, hb, hρ_p, hρ_Z, hρ_Th, hv,
    fun μ hμ => ⟨fun q hq => (hmem μ hμ q hq).2, fun pt hpt => ?_⟩⟩
  set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt'_dist : dist pt' pt0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
  have hFpt' : P μ pt' := by
    refine hδ_sub (show (μ, pt') ∈ ball (μ0,pt0) δ from ?_)
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hμ).trans_le hρ_δ) hpt'_dist
  have hpt'_mem : pt' ∈ h3Tube V rZ rTh :=
    h3tr_isConic_h3Tube V rZ rTh pt
      (h3tr_tube_mono hv hρ_Z hρ_Th hpt) (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  rw [hpt_eq]
  exact hc μ (hb hμ) pt' hpt'_mem hFpt' (pt.2 0) hpt.1

private lemma h3tr_angle (a b c : Bool) (x : ℂ) :
    p1FactorCoord b c (p1FactorCoord a b x) = p1FactorCoord a c x := by
  cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]

private lemma h3tr_image {p : OpenPartialHomeomorph F1PhasePt F1PhasePt}
    {U D M : Set F1PhasePt} (o : IsOpen U) (c : f1IsConic U) (sub : U ⊆ D)
    (h : D ⊆ p.source ∧ MapsTo p D M ∧
      ∀ x ∈ D, ∀ t : ℂ, t ≠ 0 → p (x.1, t • x.2) = ((p x).1, t • (p x).2)) :
    IsOpen (p '' U) ∧ f1IsConic (p '' U) ∧ p '' U ⊆ M ∧ p '' U ⊆ p.target ∧
    MapsTo p U (p '' U) ∧ MapsTo p.symm (p '' U) U := by
  refine ⟨p.isOpen_image_of_subset_source o (sub.trans h.1), ?_, ?_, ?_,
    fun x hx => ⟨x,hx,rfl⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ t ht
    exact ⟨_,c x hx t ht,h.2.2 x (sub hx) t ht⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact h.2.1 (sub hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact p.map_source (h.1 (sub hx))
  rintro _ ⟨x,hx,rfl⟩
  rwa [p.left_inv (h.1 (sub hx))]

/-- Choose each closing triangle inside the prescribed angular and
phase neighbourhoods. Only the original, fixed tile systems are used. -/

private theorem part17
    (transport : T_h_3_origin_action_v6)
    (recover : T_h_3_origin_recovery_v6)
    (triangle : T_h_3_original_chart_triangle_v5)
    (supply : T_h_3_prescribed_analytic_physical_family_v6) :
    given17 := by
  classical
  intro pres src pick unit ret D ι _ _ _ seed S A init hA Q geom
  have old := @supply pres src (@unit) ret
  obtain ⟨_,data,_⟩ := old.2.2.1 seed _ (shiftSimple init _ hA) Q geom
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang back hback
  have first := (old.2.2.2 seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).1
  obtain ⟨old₀,_,follow⟩ :=
    data Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang
  obtain ⟨G,W,V₀,oG,zG,gp,sky,ow,zw,wp,oV₀,zV₀,γ,lab,N,real,H⟩ := follow back hback
  have eq (p : D × MPt) (m : p ∈ G) : O p.1 = O₀ p.1 := (old₀ p (gp m)).2.1
  have frame (p : D × MPt) (m : p ∈ G) : (O p.1).coneFrame p.2 = (A p.1).coneFrame := by
    rw [eq p m]
    rfl
  have nz (p : D × MPt) (m : p ∈ G) : (O p.1).coneFrame p.2 ≠ 0 :=
    (frame p m).symm ▸ simpleFrame _ (ha _ (subP _ (gp m)).1).1
  refine ⟨fun b mb => ⟨(first b mb).1,(first b mb).2.1,(first b mb).2.2.1⟩,
    G,W,V₀,oG,zG,gp,?_,?_,ow,zw,wp,oV₀,zV₀,?_⟩
  · intro p m
    exact ⟨sky p m,eq p m,(old₀ p (gp m)).2.2,by rw [eq p m]; rfl,frame p m,nz p m⟩
  · intro analytic p m
    have h : AnalyticAt ℂ (fun p : D × MPt => (A p.1).coneFrame) p :=
      (analytic _ (subP _ (gp m)).1).comp analyticAt_fst
    exact h.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨G,oG.mem_nhds m,fun y hy => (frame y hy).symm⟩)
  intro B cb hb
  obtain ⟨n,slot,_,_,r,hr,_,_,_,_,_,_,_,_,S₁,Z,V,g,hnext⟩ := H B cb hb
  obtain ⟨local₀,_,hg,rule,_,M,index,angle,core,η,hη,hC,hh,_,fnext⟩ := hnext
  let β := Σ a, ↥(S₁ a)
  let U := fun a : β => Z a ×ˢ V a
  let N' := fun a : β => N (slot a.1)
  let ref := fun a : β => lab (slot a.1)
  have vr (a : β) : H3VertexRealizesV5 O (ref a) (N' a) := real (slot a.1)
  obtain ⟨I,i,k,E,Vs,Vt,zs,ts,zt,tt,_,base,h,ch,tnext⟩ := fnext
  obtain ⟨J₁,fJ,l,L',t,keep,atlas,ht,_,good,cover,law,joint,physical,_,coincide,shaft,_⟩ := tnext
  let _ : Fintype J₁ := fJ
  let Λ := Σ e, ↥(keep e)
  let T : Λ → H3OriginTileV6 D := fun u =>
    let z := atlas u.1 u.2.val
    ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,
      z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2.2⟩
  let H₀ : H3OriginAtlasV6 D ι β Λ :=
    ⟨ref,N',U,g,M,index,angle,core,fun u => i (l u.1),fun u => k (l u.1),T⟩
  let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
    let s := (O μ.1).modPatch (ref a)
    let t := (O μ.1).modPatch (ref b)
    let u := p1p1Coord s t (q 0, q 1)
    (![u.1, u.2] : H3ModQ)
  let Φ := fun e (μ : D × MPt) z => (N' (k e)).r μ
    (f1ContactSymplect ((O μ.1).phiY (ref (i e)) (ref (k e))) ((O μ.1).cY (ref (i e)) (ref (k e))) ((N' (i e)).f μ z))
  let ΦInv := fun e (μ : D × MPt) z => (N' (i e)).r μ
    (f1ContactSymplect ((O μ.1).phiY (ref (k e)) (ref (i e))) ((O μ.1).cY (ref (k e)) (ref (i e))) ((N' (k e)).f μ z))
  let χInv := fun e => move (k e) (i e)
  let scale := fun e μ (q : H3ModQ) => (Φ e μ (![0,q 0,q 1], ![1,0,0])).2 0
  have phases : ∀ e, (∀ μ ∈ (E e), ∀ q ∈ (Vt e),
       (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
     (∀ μ ∈ (E e),
       Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
       (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
       (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
         (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
       (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
         ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
           ∑ a : Fin 3, pt.2 a * v.1 a) ∧
       (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
         (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) := by
     intro e
     have fact242 := h e
     have mv := fact242.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
     have pΞ := fact242.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
     exact ⟨mv,pΞ⟩
  have live : H₀.liveTriangles O := by
    rintro ⟨e,a,ha'⟩ ⟨e₁,b,hb'⟩ ⟨e₂,c',hc'⟩ α₁ α₂ α₃ _z _z₁ _z₂ _i _j _k
      μ₀ m m₁ m₂ q₀ q0 q1 qj qk q2
    let z := atlas e a
    let z₁ := atlas e₁ b
    let z₂ := atlas e₂ c'
    let j := k (l e₁)
    let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
    change i (l e₁) = i (l e) at α₁
    change i (l e₂) = k (l e₁) at α₂
    change k (l e₂) = k (l e) at α₃
    have eq : move j (k (l e)) μ₀ qj = qk :=
      (joint e e₁ e₂ a b c' ha' hb' hc' α₁ α₂ α₃ μ₀ m m₁ m₂ q₀ q0 q1 q2).1
    refine ⟨eq,?_⟩
    intro δ pd
    let Di : Set F1PhasePt := univ
    let Dj := Di
    let Dk := Di
    have oi : IsOpen Di := isOpen_univ
    have ci : f1IsConic Di := fun _ _ _ _ => mem_univ _
    have xi : ax q₀ ∈ Di := mem_univ _
    have oj : IsOpen Dj := isOpen_univ
    have cj : f1IsConic Dj := ci
    have xj : ax qj ∈ Dj := mem_univ _
    have ok : IsOpen Dk := isOpen_univ
    have ck : f1IsConic Dk := ci
    have xk : ax qk ∈ Dk := mem_univ _
    have fact271 := good e a ha'
    have oz := fact271.1
    have bz := fact271.2.2.1
    have ot := fact271.2.2.2.1
    have st := fact271.2.2.2.2.2.2.1
    have os := fact271.2.2.2.2.2.2.2.1
    have ss := fact271.2.2.2.2.2.2.2.2.2.2.1
    have pt := fact271.2.2.2.2.2.2.2.2.2.2.2.1
    have lt := fact271.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pt' := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lt' := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ps := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ls := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ps' := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ls' := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have inner := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have nz := fact271.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fact273 := good e₁ b hb'
    have oz₁ := fact273.1
    have bz₁ := fact273.2.2.1
    have ot₁ := fact273.2.2.2.1
    have st₁ := fact273.2.2.2.2.2.2.1
    have o₁ := fact273.2.2.2.2.2.2.2.1
    have s₁ := fact273.2.2.2.2.2.2.2.2.2.2.1
    have pt₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.1
    have lt₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pt₁' := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lt₁' := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pu₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lu₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pv₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lv₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have inner₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have nz₁ := fact273.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fact275 := good e₂ c' hc'
    have oz₂ := fact275.1
    have bz₂ := fact275.2.2.1
    have ot₂ := fact275.2.2.2.1
    have st₂ := fact275.2.2.2.2.2.2.1
    have o₂ := fact275.2.2.2.2.2.2.2.1
    have s₂ := fact275.2.2.2.2.2.2.2.2.2.2.1
    have pt₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.1
    have lt₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pt₂' := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lt₂' := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pu₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lu₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pv₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lv₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have inner₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have nz₂ := fact275.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fact277 := h (l e)
    have af := fact277.2.2.2.2.2.2.2.2.2.1
    have ab := fact277.2.2.2.2.2.2.2.2.2.2.1
    have ag := fact277.2.2.2.2.2.2.2.2.2.2.2.1
    have ar := fact277.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨base₀,phase₀⟩ := phases (l e)
    have fact279 := h (l e₁)
    have af₁ := fact279.2.2.2.2.2.2.2.2.2.1
    have ag₁ := fact279.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨base₁,phase₁⟩ := phases (l e₁)
    have fact281 := h (l e₂)
    have af₂ := fact281.2.2.2.2.2.2.2.2.2.1
    have ag₂ := fact281.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨base₂,phase₂⟩ := phases (l e₂)
    rw [α₁] at ag₁ base₁ phase₁
    rw [α₂,α₃] at ag₂ base₂ phase₂
    let N₀ := z.1 ∩ z₁.1 ∩ z₂.1
    have nopen : IsOpen N₀ := (oz.inter oz₁).inter oz₂
    have nmem : μ₀ ∈ N₀ := ⟨⟨m,m₁⟩,m₂⟩
    have w := st (inner q0)
    have w₁ := st₁ (inner₁ q1)
    have w₂ := st₂ (inner₂ q2)
    have k0 : qk ∈ z.2.2.1 := (nz μ₀ m).2.2.2.2.1 q0
    have chi1 := (nz₁ μ₀ m₁).2.2.2.2.1 q1
    have chi2 := (nz₂ μ₀ m₂).2.2.2.2.1 q2
    change move (i (l e₁)) (k (l e₁)) μ₀ q₀ ∈ z₁.2.2.1 at chi1
    change move (i (l e₂)) (k (l e₂)) μ₀ qj ∈ z₂.2.2.1 at chi2
    rw [α₁] at chi1
    rw [α₂,α₃] at chi2
    have j1 : qj ∈ z₁.2.2.1 := chi1
    have k2 : qk ∈ z₂.2.2.1 := eq ▸ chi2
    have a₀ := h3tr_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') one_ne_zero
    have a₁ := h3tr_axis_mem w₁ (pt₁.trans_le lt₁) (pt₁'.trans_le lt₁') one_ne_zero
    have a₂ := h3tr_axis_mem w₂ (pt₂.trans_le lt₂) (pt₂'.trans_le lt₂') one_ne_zero
    have a₃ := h3tr_axis_mem (ss k0) (ps.trans_le ls) (ps'.trans_le ls') one_ne_zero
    have f₀ := (af (μ₀,ax q₀) ⟨bz m,a₀⟩).continuousAt
    have f₁ := (af₁ (μ₀,ax q₀) ⟨bz₁ m₁,a₁⟩).continuousAt
    have f₂ := (af₂ (μ₀,ax qj) ⟨bz₂ m₂,a₂⟩).continuousAt
    have f₃ := (ab (μ₀,ax qk) ⟨bz m,a₃⟩).continuousAt
    have g₀ := (ag (μ₀,q₀) ⟨bz m,w⟩).continuousAt
    have g₁ := (ag₁ (μ₀,q₀) ⟨bz₁ m₁,w₁⟩).continuousAt
    have g₂ := (ag₂ (μ₀,qj) ⟨bz₂ m₂,w₂⟩).continuousAt
    have g₃ := (ar (μ₀,qk) ⟨bz m,ss k0⟩).continuousAt
    have fk {r : ℝ} (hr : 0 < r) :
        Φ (l e) μ₀ (ax q₀) ∈ h3Tube (ball qk r) r r := by
      unfold ax
      rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w 1 one_ne_zero, mul_one]
      exact h3tr_axis_mem (mem_ball_self hr) hr hr (base₀ μ₀ (bz m) _ w).2.2
    obtain ⟨Nk,rk,_,mk,_,pk,kl,kl',vk,kk⟩ :=
      h3tr_step (fun _ _ => True) (fun _ x => x ∈ Dk)
        nopen (os.inter o₂) nmem (show qk ∈ z.2.2.1 ∩ z₂.2.2.1 from ⟨k0,k2⟩)
        (lt_min (lt_min ps pu₂) pd) (lt_min ps' pv₂) (Eventually.of_forall fun _ => trivial)
        (continuous_snd.continuousAt.eventually (ok.eventually_mem xk))
        (fun _ _ x _ hx => ck x hx)
    obtain ⟨kl,dk⟩ := le_min_iff.mp kl
    let Vk := ball qk rk
    let Uk := h3Tube Vk rk rk
    have ouk := h3tr_isOpen_h3Tube (V := Vk) isOpen_ball rk rk
    have cuk := h3tr_isConic_h3Tube Vk rk rk
    have fjk : Φ (l e₂) μ₀ (ax qj) ∈ Uk := by
      unfold ax
      rw [(phase₂ μ₀ (bz₂ m₂)).2.2.2.2 qj w₂ 1 one_ne_zero, mul_one,
        show move (k (l e₁)) (k (l e)) μ₀ qj = qk from eq]
      exact h3tr_axis_mem (mem_ball_self pk) pk pk (base₂ μ₀ (bz₂ m₂) _ w₂).2.2
    obtain ⟨Nj,rj,onj,mj,_,pj,jl,jl',vj,jj⟩ :=
      h3tr_step (fun μ q => move j (k (l e)) μ q ∈ Vk)
        (fun μ x => x ∈ Dj ∧ Φ (l e₂) μ x ∈ Uk)
        nopen (ot₂.inter o₁) nmem (show qj ∈ z₂.2.1 ∩ z₁.2.2.1 from ⟨inner₂ q2,j1⟩)
        (lt_min (lt_min pt₂ pu₁) pd) (lt_min pt₂' pv₁)
        (g₂.eventually (isOpen_ball.eventually_mem (show move j (k (l e)) μ₀ qj ∈ Vk by
          rw [eq]; exact mem_ball_self pk)))
        ((continuous_snd.continuousAt.eventually (oj.eventually_mem xj)).and
          (f₂.eventually (ouk.eventually_mem fjk))) (by
          intro μ hμ x hx hi u hu
          have hx' := h3tr_tube_mono (inter_subset_left.trans st₂)
            (((min_le_left _ _).trans (min_le_left _ _)).trans lt₂) ((min_le_left _ _).trans lt₂') hx
          refine ⟨cj x hi.1 u hu,?_⟩
          rw [(phase₂ μ (bz₂ hμ.2)).2.2.1 x hx' u hu]
          exact cuk _ hi.2 u hu)
    obtain ⟨jl,dj⟩ := le_min_iff.mp jl
    let Vj := ball qj rj
    let Uj := h3Tube Vj rj rj
    have ouj := h3tr_isOpen_h3Tube (V := Vj) isOpen_ball rj rj
    have cuj := h3tr_isConic_h3Tube Vj rj rj
    have fij : Φ (l e₁) μ₀ (ax q₀) ∈ Uj := by
      unfold ax
      rw [(phase₁ μ₀ (bz₁ m₁)).2.2.2.2 q₀ w₁ 1 one_ne_zero, mul_one]
      exact h3tr_axis_mem (mem_ball_self pj) pj pj (base₁ μ₀ (bz₁ m₁) _ w₁).2.2
    obtain ⟨Ni,ri,oni,mi,_,pi,il,il',vi,ii⟩ :=
      h3tr_step (fun μ q => move (i (l e)) j μ q ∈ Vj ∧ move (i (l e)) (k (l e)) μ q ∈ Vk)
        (fun μ x => x ∈ Di ∧ Φ (l e₁) μ x ∈ Uj ∧ Φ (l e) μ x ∈ Uk)
        nopen (ot.inter ot₁) nmem (show q₀ ∈ z.2.1 ∩ z₁.2.1 from ⟨inner q0,inner₁ q1⟩)
        (lt_min (lt_min pt pt₁) pd) (lt_min pt' pt₁')
        ((g₁.eventually (isOpen_ball.eventually_mem (mem_ball_self pj))).and
          (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk))))
        ((continuous_snd.continuousAt.eventually (oi.eventually_mem xi)).and
          ((f₁.eventually (ouj.eventually_mem fij)).and (f₀.eventually (ouk.eventually_mem (fk pk)))))
        (by
          intro μ hμ x hx hi u hu
          have hx₀ := h3tr_tube_mono (inter_subset_left.trans st)
            (((min_le_left _ _).trans (min_le_left _ _)).trans lt) ((min_le_left _ _).trans lt') hx
          have hx₁ := h3tr_tube_mono (inter_subset_right.trans st₁)
            (((min_le_left _ _).trans (min_le_right _ _)).trans lt₁) ((min_le_right _ _).trans lt₁') hx
          refine ⟨ci x hi.1 u hu,?_,?_⟩
          · rw [(phase₁ μ (bz₁ hμ.1.2)).2.2.1 x hx₁ u hu]
            exact cuj _ hi.2.1 u hu
          rw [(phase₀ μ (bz hμ.1.1)).2.2.1 x hx₀ u hu]
          exact cuk _ hi.2.2 u hu)
    obtain ⟨il,di⟩ := le_min_iff.mp il
    let Vi := ball q₀ ri
    let Ui := h3Tube Vi ri ri
    have oui := h3tr_isOpen_h3Tube (V := Vi) isOpen_ball ri ri
    have cui := h3tr_isConic_h3Tube Vi ri ri
    have fki : ΦInv (l e) μ₀ (ax qk) ∈ Ui := by
      let u := scale (l e) μ₀ q₀
      have un : u ≠ 0 := (base₀ μ₀ (bz m) _ w).2.2
      have hax : Φ (l e) μ₀ (![0,q₀ 0,q₀ 1], ![u⁻¹,0,0]) = ax qk := by
        rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w u⁻¹ (inv_ne_zero un),
          show scale (l e) μ₀ q₀ * u⁻¹ = 1 from mul_inv_cancel₀ un]
        rfl
      rw [← hax,(phase₀ μ₀ (bz m)).2.1 _
        (h3tr_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') (inv_ne_zero un))]
      exact h3tr_axis_mem (mem_ball_self pi) pi pi (inv_ne_zero un)
    have inv0 : χInv (l e) μ₀ qk ∈ Vi := by
      rw [show χInv (l e) μ₀ qk = q₀ from (base₀ μ₀ (bz m) _ w).2.1]
      exact mem_ball_self pi
    obtain ⟨Nb,rk₀,onb,mb,_,pk₀,lk₀,_,vb,bb⟩ :=
      h3tr_step (fun μ q => χInv (l e) μ q ∈ Vi) (fun μ x => ΦInv (l e) μ x ∈ Ui)
        nopen isOpen_ball nmem (show qk ∈ Vk from mem_ball_self pk) pk pk
        (g₃.eventually (isOpen_ball.eventually_mem inv0)) (f₃.eventually (oui.eventually_mem fki))
        (by
          intro μ hμ x hx hi u hu
          have hxs := h3tr_tube_mono (vk.trans inter_subset_left)
            (le_min_iff.mp kl).1 (le_min_iff.mp kl').1 hx
          have htgt := (nz μ hμ.1.1).2.2.1 hxs
          have him : Φ (l e) μ (ΦInv (l e) μ x) = x := (nz μ hμ.1.1).2.2.2.1 x hxs
          have htgt' := h3tr_tube_mono st lt lt' htgt
          have phase := phase₀ μ (bz hμ.1.1)
          have hom := phase.2.2.1 (ΦInv (l e) μ x) htgt' u hu
          rw [him] at hom
          have left := phase.2.1 ((ΦInv (l e) μ x).1,u • (ΦInv (l e) μ x).2) (h3tr_isConic_h3Tube _ _ _ _ htgt' u hu)
          rw [hom] at left
          rw [left]
          exact cui _ hi u hu)
    let Vk₀ := ball qk rk₀
    let Uk₀ := h3Tube Vk₀ rk₀ rk₀
    have oub := h3tr_isOpen_h3Tube (V := Vk₀) isOpen_ball rk₀ rk₀
    have cub := h3tr_isConic_h3Tube Vk₀ rk₀ rk₀
    obtain ⟨Na,ri₀,ona,ma,na,pi₀,li₀,_,va,aa⟩ :=
      h3tr_step (fun μ q => move (i (l e)) (k (l e)) μ q ∈ Vk₀)
        (fun μ x => Φ (l e) μ x ∈ Uk₀)
        nopen isOpen_ball nmem (show q₀ ∈ Vi from mem_ball_self pi) pi pi
        (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk₀)))
        (f₀.eventually (oub.eventually_mem (fk pk₀))) (by
          intro μ hμ x hx hi u hu
          have hx₀ := h3tr_tube_mono ((vi.trans inter_subset_left).trans st)
            ((le_min_iff.mp il).1.trans lt) ((le_min_iff.mp il').1.trans lt') hx
          rw [(phase₀ μ (bz hμ.1.1)).2.2.1 x hx₀ u hu]
          exact cub _ hi u hu)
    let Vi₀ := ball q₀ ri₀
    have vi0 := vi.trans inter_subset_left
    have vi1 := vi.trans inter_subset_right
    have vj2 := vj.trans inter_subset_left
    have vj1 := vj.trans inter_subset_right
    have vk0 := vk.trans inter_subset_left
    have vk2 := vk.trans inter_subset_right
    obtain ⟨iz,iz₁⟩ := le_min_iff.mp il
    obtain ⟨it,it₁⟩ := le_min_iff.mp il'
    obtain ⟨jz₂,jz₁⟩ := le_min_iff.mp jl
    obtain ⟨jt₂,jt₁⟩ := le_min_iff.mp jl'
    obtain ⟨kz,kz₂⟩ := le_min_iff.mp kl
    obtain ⟨kt,kt₂⟩ := le_min_iff.mp kl'
    refine ⟨Na ∩ Nb ∩ Ni ∩ Nj,ri₀,ri,rj,rk,((ona.inter onb).inter oni).inter onj,
      ⟨⟨⟨ma,mb⟩,mi⟩,mj⟩,fun _ hμ => na hμ.1.1.1,pi₀,li₀,pi,pj,pk,
      vi0,vi1,vj2,vk0,vj1,vk2,di,dj,dk,iz,it,iz₁,it₁,jz₂,jt₂,jz₁,jt₁,kz,kt,kz₂,kt₂,?_⟩
    intro μ hμ _C
    let Y := O μ.1
    let ia := ref (i (l e))
    let jb := ref j
    let ik := ref (k (l e))
    obtain ⟨angI,phI⟩ := ii μ hμ.1.2
    obtain ⟨angJ,phJ⟩ := jj μ hμ.2
    obtain ⟨angA,phA⟩ := aa μ hμ.1.1.1
    obtain ⟨angB,phB⟩ := bb μ hμ.1.1.2
    have mu := na hμ.1.1.1
    have fij' : MapsTo (Φ (l e₁) μ) Ui Uj := fun x hx => (phI x hx).2.1
    have fjk' : MapsTo (Φ (l e₂) μ) Uj Uk := fun x hx => (phJ x hx).2
    have fik' : MapsTo (Φ (l e) μ) Ui Uk := fun x hx => (phI x hx).2.2
    refine ⟨fun x hx => (angI x hx).1,fun x hx => angJ x hx,fun x hx => (angI x hx).2,
      ?_,?_,fik',?_⟩
    · change MapsTo (fun x => (N' j).r μ (f1ContactSymplect
        (Y.phiY ia jb) (Y.cY ia jb) ((N' (i (l e))).f μ x))) Ui Uj
      unfold Φ at fij'
      rw [α₁] at fij'
      exact fij'
    · change MapsTo (fun x => (N' (k (l e))).r μ (f1ContactSymplect
        (Y.phiY jb ik) (Y.cY jb ik) ((N' j).f μ x))) Uj Uk
      unfold Φ at fjk'
      rw [α₂,α₃] at fjk'
      exact fjk'
    have ke := mu
    have me := (good e a ha').2.2.1 ke.1.1
    have me₁ := (good e₁ b hb').2.2.1 ke.1.2
    have me₂ := (good e₂ c' hc').2.2.1 ke.2
    have fi := (ch (l e)).2.2 μ me
    have fj := (ch (l e₁)).2.2 μ me₁
    have fk := (ch (l e₂)).2.2 μ me₂
    have eb : i (l e₁) = i (l e) := α₁
    have ec : i (l e₂) = j := α₂
    have ed : k (l e₂) = k (l e) := α₃
    have hhj := (ch (l e₂)).1
    have fj' := fj.2.2
    have fk' := fk.2.2
    rw [eb] at fj'
    rw [ec,ed] at fk'
    rw [ec] at hhj
    have hg₀ := (base _ me)
    have p₀ := (subP μ (gp hg₀)).1
    have eO : O μ.1 = O₀ μ.1 := (old₀ μ (gp hg₀)).2.1
    have holo := (hcal μ.1 p₀).1.1
    rw [← eO] at holo
    have v₀ := (ha μ.1 p₀).1
    have sub₀ : ∀ i j, Y.OOp i j ⊆ Y.UOp i := by
      dsimp only [Y]
      rw [eO]
      exact fun i j => (v₀.1.2.1 i j).2.2
    have top₀ : ∀ i, Y.UOp i ⊆ f1ConicSector := by
      dsimp only [Y]
      rw [eO]
      exact fun i => (v₀.2.2.2.2.1 i).1
    have pr₀ : ∀ i j, MapsTo f1PhaseToContact (Y.OOp i j) (Y.OY i j) := by
      dsimp only [Y]
      rw [eO]
      exact fun i j => (v₀.2.2.2.2.2.1 i j).1
    have cv₀ : ∀ y : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart Y.OY y ia →
        AtlasInChart Y.OY y jb → AtlasInChart Y.OY y ik →
        f1ContactToPhase (atlasCoord Y.phiY y ia) t ∈ Y.O3Op ia jb ik := by
      dsimp only [Y]
      rw [eO]
      exact fun y t hn => (v₀.2.2.2.2.2.2.2.2.1 y t hn).2.2.1 ia jb ik
    have xa := h3tr_axis_mem (mem_ball_self pi : q₀ ∈ Vi) pi pi one_ne_zero
    have xb := h3tr_axis_mem (mem_ball_self pj : qj ∈ Vj) pj pj one_ne_zero
    have xc := h3tr_axis_mem (mem_ball_self pk : qk ∈ Vk) pk pk one_ne_zero
    have iae := monoTube (vi0.trans st) (iz.trans lt) (it.trans lt')
    have iaf := monoTube (vi1.trans st₁) (iz₁.trans lt₁) (it₁.trans lt₁')
    have ibg := monoTube (vj2.trans st₂) (jz₂.trans lt₂) (jt₂.trans lt₂')
    have ice := monoTube (vk0.trans ss) (kz.trans ls) (kt.trans ls')
    obtain ⟨pa,pb,pc,ca,cb',cc,ab',bc',ac',la,rb,lb,rc,cancel⟩ :=
      triangle O μ ia jb ik (N' (i (l e))) (N' j) (N' (k (l e))) Ui Uj Uk
        (ax q₀) (ax qj) (ax qk) (Φ (l e₁) μ) (Φ (l e₂) μ) (Φ (l e) μ)
        sub₀ top₀ pr₀ holo cv₀ (vr _) (vr _) (vr _) fi.1 fj.2.1 fi.2.1
        xa xb xc (iae.trans (ch _).1) (ibg.trans hhj) (ice.trans (ch _).2.1)
        (fun x hx => fj' x (iaf hx)) (fun x hx => fk' x (ibg hx)) (fun x hx => fi.2.2 x (iae hx))
    have fact522 := h3tr_image (p := pa) oui cui Subset.rfl ca
    have oa := fact522.1
    have coa := fact522.2.1
    have sa := fact522.2.2.1
    have sta := fact522.2.2.2.1
    have mpa := fact522.2.2.2.2.1
    have fact523 := h3tr_image (p := pb) ouj cuj Subset.rfl cb'
    have ob := fact523.1
    have cob := fact523.2.1
    have sb := fact523.2.2.1
    have stb := fact523.2.2.2.1
    have mpb := fact523.2.2.2.2.1
    have mrb := fact523.2.2.2.2.2
    have fact524 := h3tr_image (p := pc) ouk cuk Subset.rfl cc
    have oc := fact524.1
    have coc' := fact524.2.1
    have sc := fact524.2.2.1
    have stc := fact524.2.2.2.1
    have mpc := fact524.2.2.2.2.1
    have mrc := fact524.2.2.2.2.2
    have hab : MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) (pa '' Ui) (pb '' Uj) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,fij' hx,(ab' x hx (fij' hx)).symm⟩
    have hbc : MapsTo (f1ContactSymplect (Y.phiY jb ik) (Y.cY jb ik)) (pb '' Uj) (pc '' Uk) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,fjk' hx,(bc' x hx (fjk' hx)).symm⟩
    have hac : MapsTo (f1ContactSymplect (Y.phiY ia ik) (Y.cY ia ik)) (pa '' Ui) (pc '' Uk) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,fik' hx,(ac' x hx (fik' hx)).symm⟩
    have l₁ := la _ _ oa coa sta oui cui Subset.rfl mpa
    have l₂ := rb _ _ ouj cuj Subset.rfl ob cob stb mrb
    have l₃ := lb _ _ ob cob stb ouj cuj Subset.rfl mpb
    have l₄ := rc _ _ ouk cuk Subset.rfl oc coc' stc mrc
    have can := cancel _ _ ob cob stb ouj cuj Subset.rfl mpb mrb
    have result (q) (hq : q ∈ Vi₀) :=
      law e e₁ e₂ a b c' ha' hb' hc' α₁ α₂ α₃ μ mu.1.1 mu.1.2 mu.2
        Vi₀ Vi Vk₀ Vk Vj ri₀ ri₀ ri ri rk₀ rk₀ rk rk rj rj q
        (pa '' Ui) (pb '' Uj) (pc '' Uk) pa pb.symm pb pc.symm
        vi0 (vb.trans vk0) (vk0.trans ss) hq iz it (lk₀.trans kz) (lk₀.trans kt)
        (kz.trans ls) (kt.trans ls') (fun x hx => (angI x hx).2) (fun x hx => angB x hx)
        (fun x hx => angA x hx) (fun x hx => phA x hx) pi₀ pi₀ (li₀.trans iz) (li₀.trans it)
        isOpen_ball va isOpen_ball isOpen_ball (convex_ball qk rk₀).isPreconnected
        ⟨qk,mem_ball_self pk₀⟩ vb isOpen_ball pi pi pk₀ pk₀ lk₀ lk₀ fik' (fun x hx => phB x hx)
        vi1 iz₁ it₁ (vj1.trans s₁) (jz₁.trans lu₁) (jt₁.trans lv₁) vj2 jz₂ jt₂ (vk2.trans s₂) (kz₂.trans lu₂) (kt₂.trans lv₂) isOpen_ball pj pj
        (fun x hx => (angI x hx).1) (fun x hx => angJ x hx) fij' fjk'
        oa coa sa ob cob sb oc coc' sc hab hbc hac mpa l₁ l₂ l₃ l₄ can
    have center := result q₀ (mem_ball_self pi₀)
    exact ⟨center.1,fun q hq => (result q hq).2.1,center.2.2⟩
  refine ⟨β,Λ,inferInstance,inferInstance,H₀,r,η,t,?_,live,hr,hη,ht,shaft,?_,hC,hh,?_,?_,?_,?_,?_⟩
  · rintro ⟨e,x,hx⟩
    have fact555 := good e x hx
    have sub := fact555.2.2.1
    have st := fact555.2.2.2.2.2.2.1
    have ss := fact555.2.2.2.2.2.2.2.2.2.2.1
    have lz := fact555.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lt := fact555.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lu := fact555.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lv := fact555.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fact556 := h (l e)
    have mv := fact556.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pΞ := fact556.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have inc := monoTube st lz lt
    have es := ch (l e)
    refine ⟨inc.trans es.1,(monoTube ss lu lv).trans es.2.1,?_⟩
    intro p mp
    refine ⟨fun y my => (es.2.2 p (sub mp)).2.2 y (inc my),?_⟩
    intro y my
    exact ⟨scale (l e) p y,(mv p (sub mp) y (st my)).2.2,(pΞ p (sub mp)).2.2.2.2 y (st my)⟩
  · intro a
    obtain ⟨u,v,_,_,s⟩ := local₀ a
    refine ⟨vr a,(transport O _ _ (vr a)).1,u.prod v,(hg a).1,?_⟩
    intro y hy
    have m := (s hy).2
    exact ⟨m.2.1,m.1.1,m.1.2,(hg a).2 y hy⟩
  · intro a b y hy v hv same
    obtain ⟨e,he,ke,_,x,hx,w⟩ := cover a b y ⟨hy,v,hv,same⟩
    exact ⟨⟨e,x,hx⟩,he,ke,w⟩
  · rintro ⟨e,x,hx⟩
    have fact574 := good e x hx
    have ow' := fact574.1
    have sub := fact574.2.2.1
    have ot := fact574.2.2.2.1
    have st := fact574.2.2.2.2.2.2.1
    have os := fact574.2.2.2.2.2.2.2.1
    have ss := fact574.2.2.2.2.2.2.2.2.2.2.1
    have pz := fact574.2.2.2.2.2.2.2.2.2.2.2.1
    have lz := fact574.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pt := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lt := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pu := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lu := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pv := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have lv := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ox := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have sx := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have pr := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have rz := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have rt := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dat := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have send := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have rev := fact574.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have fact576 := h (l e)
    have ac := fact576.2.2.2.2.2.2.2.2.2.2.2.1
    have su := fact576.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have mv := fact576.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ov := fact576.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have rule' := rule (i (l e)) (k (l e)) _ su mv ov ac
    have inc := Set.prod_mono sub st
    refine ⟨ow',sub.trans (base _),ot,os,ox,sx,pz,pt,pu,pv,pr,rz,rt,
      inc.trans su,fun _ m => mv (inc m),rule'.1.mono inc,?_,send,rev,?_⟩
    · intro p mp
      have es := ch (l e)
      obtain ⟨pa,pb,hit⟩ := es.2.2 p (sub mp)
      have fact584 := dat p mp
      have maps := fact584.2.2.2.2.1
      have phase := fact584.2.2.2.2.2.1
      have symbol := fact584.2.2.2.2.2.2.1
      have left := fact584.2.2.2.2.2.2.2.1
      have right := fact584.2.2.2.2.2.2.2.2.1
      have semi := fact584.2.2.2.2.2.2.2.2.2.1
      refine ⟨pa,pb,fun q mq => rule'.2 (p,q) (inc ⟨mp,mq⟩),symbol,maps,phase,left,right,?_⟩
      intro V' L z t' u v ov' sv ol sl pz' lz' pt' lt' pu' lu' pv' lv' mχ mΦ
      have sem := semi L V' u v z t' ol (sl.trans ss) ov' sv pu' (lu'.trans lu)
        pv' (lv'.trans lv) pz' lz' pt' lt' mχ mΦ
      have ia := vr (i (l e))
      have jb := vr (k (l e))
      have ia' := monoTube (sv.trans st) (lz'.trans lz) (lt'.trans lt)
      have jb' := (monoTube (sl.trans ss) (lu'.trans lu) (lv'.trans lv)).trans es.2.1
      have sheaf := (old₀ p (gp (base (l e) (sub mp)))).1.2.1 (ref (i (l e))) (ref (k (l e)))
      refine ⟨(transport O _ _ ia).2 O _ _ jb p pa p pb V' L z t' u v _ _ _ _ _
        ov' pz' pt' (ia'.trans es.1) ol pu' pv' jb'
        (fun z hz => (hit z (ia' hz)).1)
        (fun _ hz => jb.subset p pb (jb.maps p pb (jb' hz))) ?_ sheaf sem,sem⟩
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,mΦ hz,(hit z (ia' hz)).2.symm⟩
    · intro C oc sc V' L z t' u v ov' sv ol sl pz' lz' pt' lt' pu' lu' pv' lv'
      exact (small C oc sc L V' u v z t' ol sl ov' sv pu' (lu'.trans lu)
        pv' (lv'.trans lv) pz' lz' pt' lt').1
  · intro e f' g' h₁ h₂ h₃ Z' F' L' i' j' k' p p₁ p₂ p₃ q q₁ q₂ y w q₃
    obtain ⟨xy,N₀,r₀,r₁,r₂,_,r₃,on',mn,sn,pr,lr,pr₁,pr₂,_,_,pr₃,vi,vf,vj,_,vk,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,win⟩ :=
      joint e.1 f'.1 g'.1 e.2.val f'.2.val g'.2.val e.2.property f'.2.property g'.2.property
        h₁ h₂ h₃ p p₁ p₂ p₃ q q₁ q₂ q₃
    refine ⟨xy,N₀,r₀,r₁,r₂,r₃,on',mn,sn,pr,lr,pr₁,pr₂,pr₃,vi,vf,vj,vk,?_⟩
    intro μ hμ
    have fact610 := win μ hμ
    have ij := fact610.1
    have jk := fact610.2.1
    have ik := fact610.2.2.1
    have unitary := fact610.2.2.2.2.2.2.2.2.2.2.1
    have principal := fact610.2.2.2.2.2.2.2.2.2.2.2.1
    have act := fact610.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨ij,jk,ik,unitary,principal,act⟩
  · intro e f'
    exact coincide e.1 f'.1 e.2.val e.2.property f'.2.val f'.2.property
  intro s ms
  let p : D × MPt := (s,0)
  have mg := (hb s ms).1.2
  have std : OpIsLocallyStandardModuleAtV2 (O s) 0 := by
    rw [show O s = O₀ s from eq p mg]
    exact (first s (subP p (gp mg)).1).2.1
  have nc : (O s).coneFrame 0 ≠ 0 := nz p mg
  obtain ⟨edges,_,α,fα,ix,F,Z',fits,all,move,_,_,_,rat,normalize⟩ := physical s ms
  have mark : f1CalibratedConePt ∈ f1SkyConeSet :=
    ⟨fun h => one_ne_zero (congrArg Prod.fst h),by simp [f1CalibratedConePt]⟩
  obtain ⟨o,mo⟩ := all _ mark
  refine ⟨α,fα,ix,F,Z',o,mo,fits,all,move,rat,?_⟩
  intro target ht'
  obtain ⟨b,bo,bn,sol,unique,square⟩ := normalize o _ (div_ne_zero ht' nc)
  have recov (a : α) := recover O p std _ _ _ _ (fits a).1 (bn a)
  refine ⟨b,(eq_div_iff nc).mp bo,bn,sol,fun f' hf' he => frameUnits nc ht' he (unique f' hf'),
    fun a => (recov a).1,?_⟩
  intro a d z mz e ea ed mp mq X₀ V₀ ox mx ov mv
  have edge := edges (ix a) (ix d) _ ((T e).send p)
    ⟨e.1,e.2.val,e.2.property,ea,ed,mp,mq,rfl⟩
  have me := move a d z mz
  obtain ⟨X,L'',ox',mx',sx,ol',ml',sl,hij,hji,anQ,eqQ⟩ :=
    square a d z mz _ edge X₀ V₀ ox mx ov (me.symm ▸ mv)
  exact ⟨X,L'',ox',mx',sx,ol',me ▸ ml',sl,hij,hji,
    (recov a).2 _ _ _ _ (fits d).1 (bn d) _ X L'' ox' (sx.trans inter_subset_right)
      ol' (sl.trans inter_subset_right) hij anQ eqQ⟩



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c2_f1ContactToPhase_phaseToContact_triplePhase {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_continuousOn_f1PhaseToContact_triplePhase :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma openTriple {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D) (O : D → IndependentOperatorTuple ι)
    (op : IsOpen Ω) (sv : Ω ⊆ s.V)
    (geo : ∀ p ∈ Ω, (O p).UY = s.U p ∧ (O p).OY = s.O p ∧ (O p).phiY = s.phi p)
    (L : D → ℂ) (alg : ∀ p ∈ Ω, H3OriginAlgebraV4 (L p) (O p))
    (cv : ∀ p ∈ Ω, ∀ y : ι × P9Pt, ∀ u : ℂ, u ≠ 0 → ∀ i j k,
      AtlasInChart (O p).OY y i → AtlasInChart (O p).OY y j → AtlasInChart (O p).OY y k →
      f1ContactToPhase (atlasCoord (O p).phiY y i) u ∈ (O p).O3Op i j k)
    (i j k : ι) : IsOpen {x : D × F1PhasePt | x.1 ∈ Ω ∧ x.2 ∈ (O x.1).O3Op i j k} := by
  have sector : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨p,a⟩ ⟨mp,ma⟩
  have H := alg p mp
  have ab := (H.1.2.2.1 i j k).2.2.1 ma
  have ac := (H.1.2.2.1 i j k).2.2.2 ma
  have sc := (H.2.2.2.2.1 i).1 ((H.1.2.1 i j).2.2 ab)
  have cont : ContinuousAt (fun x : D × F1PhasePt => (x.1,f1PhaseToContact x.2)) (p,a) :=
    by
      have hp : ContinuousAt f1PhaseToContact (p,a).2 :=
        (h4c2_continuousOn_f1PhaseToContact_triplePhase a sc).continuousAt (sector.mem_nhds sc)
      have hd : ContinuousAt (@Prod.snd D F1PhasePt) (p,a) := continuousAt_snd
      exact continuousAt_fst.prodMk (hp.comp hd)
  have ne {l} (b : a ∈ (O p).OOp i l) :
      ∀ᶠ x : D × F1PhasePt in 𝓝 (p,a), f1PhaseToContact x.2 ∈ s.O x.1 i l := by
    have m := (H.2.2.2.2.2.1 i l).1 b
    rw [(geo p mp).2.1] at m
    exact (cont.eventually ((s.overlap i l).eventually_mem ⟨sv mp,m⟩)).mono fun _ h => h.2
  filter_upwards [continuousAt_fst.eventually (op.eventually_mem mp),
    continuousAt_snd.eventually (sector.eventually_mem sc),ne ab,ne ac] with x h1 h2 h3 h4
  refine ⟨h1,?_⟩
  let u := f1PhaseToContact x.2
  have ah : IsHoloAtlas 5 (O x.1).UY (O x.1).OY (O x.1).phiY := by
    obtain ⟨m,n,t⟩ := geo x.1 h1
    rw [m,n,t]
    exact s.atlas _ (sv h1)
  have hij : u ∈ (O x.1).OY i j := by rw [(geo _ h1).2.1]; exact h3
  have hik : u ∈ (O x.1).OY i k := by rw [(geo _ h1).2.1]; exact h4
  have ou := (ah.2.1 i j).2 hij
  have ii : u ∈ (O x.1).OY i i := by rw [(ah.2.2.1 i).1]; exact ou
  have h := cv _ h1 (i,u) (x.2.2 0) h2 i j k ii hij hik
  have ee : atlasCoord (O x.1).phiY (i,u) i = u := (ah.2.2.1 i).2 _ ou
  rw [ee,h4c2_f1ContactToPhase_phaseToContact_triplePhase (q := x.2) h2] at h
  exact h

theorem S_h_4_prescribed_origin_single_simple_v6_v1
    (hyp0 : T_h_3_origin_action_v6)
    (hyp1 : T_h_3_origin_recovery_v6)
    (hyp2 : T_h_3_original_chart_triangle_v5)
    (hyp3 : T_h_3_prescribed_analytic_physical_family_v6)
    (hyp4 : T_h_4_origin_cover_v6) :
    T_h_4_prescribed_origin_single_simple_v6 := by
  have live : given17 := (part17 hyp0 hyp1 hyp2 hyp3)
  have cover : T_h_4_origin_cover_v6 := hyp4
  intro pres src pick unit ret D ι _ _ _ seed S A init hA Q geom
  have data := @live pres src (@unit) ret D ι _ _ _ seed S A init hA Q geom
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang back hback
  obtain ⟨first,G,W,V₀,oG,zG,gp,sky,frm,ow,zw,wp,oV₀,zV₀,further⟩ :=
    data Ω L τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang back hback
  have eq (p) (m : p ∈ Ω) : O p = O₀ p := by dsimp only [O]; rw [Set.indicator_of_mem m]; rfl
  have geo (p) (m : p ∈ Ω) : (O p).UY = seed.U p ∧ (O p).OY = seed.O p ∧
      (O p).phiY = seed.phi p ∧ (O p).alphaY = seed.alpha p ∧ (O p).cY = seed.c p := by
    rw [eq p m]
    exact ⟨(hs p m).1,(hs p m).2.1,(hs p m).2.2.1,(hs p m).2.2.2.1,(hs p m).2.2.2.2.1⟩
  have alg (p) (m : p ∈ Ω) : H3OriginAlgebraV4 (L p) (O p) := by
    rw [eq p m]
    exact (first p m).2.2
  have cv (p) (m : p ∈ Ω) : ∀ y : ι × P9Pt, ∀ u : ℂ, u ≠ 0 → ∀ i j k,
      AtlasInChart (O p).OY y i → AtlasInChart (O p).OY y j → AtlasInChart (O p).OY y k →
      f1ContactToPhase (atlasCoord (O p).phiY y i) u ∈ (O p).O3Op i j k := by
    rw [eq p m]
    exact fun y t hn => ((ha p m).1.2.2.2.2.2.2.2.2.1 y t hn).2.2.1
  have o3 := openTriple seed Ω O hΩ hsub
    (fun p m => ⟨(geo p m).1,(geo p m).2.1,(geo p m).2.2.1⟩) L alg cv
  refine ⟨first,G,W,V₀,oG,zG,gp,sky,frm,ow,zw,wp,oV₀,zV₀,?_⟩
  intro B cb hb
  obtain ⟨β,E,fb,fe,H,r,η,t,le,tri,val⟩ := further B cb hb
  have pg := fun p (m : p ∈ G) => (subP _ (gp m)).1
  refine ⟨β,E,fb,fe,H,r,η,t,le,tri,val,
    cover seed Ω hΩ hsub L O back geo alg hback o3 R G H B r η t val le tri pg ?_⟩
  intro p m
  refine ⟨?_,(sky p m).1,cv _ (pg p m)⟩
  rw [(geo _ (pg p m)).1,(geo _ (pg p m)).2.1,(geo _ (pg p m)).2.2.1]
  exact seed.atlas _ (hsub (pg p m))

end ProjectiveTwistorEinsteinGerms.Cards

end
