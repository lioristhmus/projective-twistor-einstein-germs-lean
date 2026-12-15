module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_atlas_and_flat_real_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_mod_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_slit_propagation_and_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_actual_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d2_flat_op_obj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d1_flat_cal_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_root_germ_coordinate_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

section Primitives

private def h4elSwapA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private def h4elSwapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
private def h4elConjQ (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]
private abbrev h4el_sheaf_comp (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.1
private abbrev h4el_opModConst_an (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) := hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4el_swapA_det : h4elSwapA.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [h4elSwapA]
private lemma h4el_swapM_mul : h4elSwapM * h4elSwapM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapM, Matrix.mul_apply, Fin.sum_univ_three]
private lemma h4el_swapM_inv : h4elSwapM⁻¹ = h4elSwapM := Matrix.inv_eq_right_inv h4el_swapM_mul
private lemma h4el_swapM_trans : h4elSwapM.transpose = h4elSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapM]
private lemma h4el_swapM_block :
    (Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, h4elSwapA 0 0, h4elSwapA 0 1], ![0, h4elSwapA 1 0, h4elSwapA 1 1]]) = h4elSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h4elSwapA, h4elSwapM]
private lemma h4el_swapPhase_apply (q : F1PhasePt) :
    h4LinearBasePhase h4elSwapM q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := by
  rw [h4LinearBasePhase, h4el_swapM_inv, h4el_swapM_trans]
  refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;>
    simp [h4elSwapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
private lemma h4el_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma h4el_conjQ_invol (q : H3ModQ) : h4elConjQ (h4elConjQ q) = q := by funext k; fin_cases k <;> simp [h4elConjQ]
private abbrev h4el_castAtlasBase {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x1 x2 : MPt} {r : MPt → ι → H3ModQ → Prop} (hx : x1 = x2)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x1) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r :=
  Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r) C hx
private lemma h4el_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun a => by fin_cases a <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)
private lemma h4el_cone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
private lemma h4el_modEq_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v := fun _ _ _ => rfl
private lemma h4el_opMod_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW2o : IsOpen W2) (hW2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hs : W2 ⊆ W1) (hv : opModIsAnalytic d W1 v) : opModIsAnalytic d W2 v := by
  have hSub : opModToH3Set W2 ⊆ opModToH3Set W1 := fun _ h => hs h
  have hO2 : IsOpen (opModToH3Set W2) :=
    hW2o.preimage (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hs hpt), hO2,
    fun qt hqt c hc => (hW2c _ hqt).2 c hc, fun qt hqt => (hW2c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSub)⟩
private lemma h4el_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h4el_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)
private lemma h4el_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, mul_assoc])
private lemma h4el_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
private lemma h4el_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private lemma h4el_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h4el_cont_f1PhaseToContact : ContinuousOn f1PhaseToContact f1ConicSector :=
  continuousOn_pi.mpr fun a => by
    fin_cases a
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h4el_cont_f1ContactToPhase : Continuous (fun xt : P9Pt × ℂ => f1ContactToPhase xt.1 xt.2) :=
  (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop)).prodMk
    (continuous_pi fun a => by fin_cases a <;> (dsimp [f1ContactToPhase]; fun_prop))
private abbrev h4el_cont_phaseToContact := h4el_cont_f1PhaseToContact
private abbrev h4el_cont_contactToPhase := h4el_cont_f1ContactToPhase
private lemma h4el_exists_slit_pt (σ : P1P1Chart) (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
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

end Primitives
section AtlasAndRigidity

private lemma h4el_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h4el_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4el_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) : AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1); exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma h4el_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private lemma h4el_comp_to_physArrow {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hMat : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by
      unfold ActualNonlinearMetricPullback.jacobian; rw [fderiv_id]; exact LinearMap.toMatrix'_id
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one, Matrix.toLin'_one]; rfl
  exact ⟨hc.1, by simp [hc.2.1], rfl, hMat.symm ▸ hc.2.2.1, hc.2.2.2.1, hc.2.1.symm ▸ hc.2.2.2.2.1,
    hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩

end AtlasAndRigidity
/-- Retag a rooted slice window `R` between two operator quantizers `k, k'` that agree on `(R.P.i, R.P.j)`. -/
private def h4el_retag_window {ι κ α β : Type} [Fintype α] [Fintype β]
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

/-- Extract a finite sky-covering `Finset` of paired chart-swapped rooted slice windows from `hProdWin`. -/
private lemma h4el_real_paired_cover {ι γ : Type} [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym}
    {rbar r : MPt → ι → H3ModQ → Prop}
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r)
    (hProdWin : ∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i j →
      ∃ P : H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := k) Cbar C, P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])
    (hPairCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
      let σ := O.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i)) :
    ∃ cover : Finset (H4RootedPhysicalSliceWindowV1 (h := conjCalibratedAffineHom J_aff) (k := fun i _ => k i (chartSwap i)) Cbar C),
      (∀ R ∈ cover, R.P.j = chartSwap R.P.i) ∧
      (∀ a b (z : ℂ × ℂ), ∃ R ∈ cover, ∃ w : ℂ × ℂ,
        P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window) := by
  let J_rev := conjCalibratedAffineHom J_aff
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChartCov : ∀ a b : Bool, ∃ s : Finset (H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => k i (chartSwap i)) Cbar C),
      (∀ R ∈ s, R.P.j = chartSwap R.P.i) ∧
      ∀ z ∈ K, ∃ R ∈ s, ∃ w : ℂ × ℂ, P1P1Same a b z (O.modPatch R.P.j).1 (O.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window := by
    intro a b
    let pick : ℂ × ℂ → H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => k i (chartSwap i)) Cbar C := fun z =>
      let i := (hPairCov a b z).choose
      let hi := (hPairCov a b z).choose_spec
      let R0 := (hProdWin i (chartSwap i) (p1p1Coord (a, b) (O.modPatch (chartSwap i)) z) hi.2.2).choose
      let hR0 := (hProdWin i (chartSwap i) (p1p1Coord (a, b) (O.modPatch (chartSwap i)) z) hi.2.2).choose_spec
      h4el_retag_window R0 (by rw [hR0.1, hR0.2.1])
    let U : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 =>
      let R := pick z0; let σ := O.modPatch R.P.j
      {z : ℂ × ℂ | (a ≠ σ.1 → z.1 ≠ 0) ∧ (b ≠ σ.2 → z.2 ≠ 0) ∧ (![(p1p1Coord (a, b) σ z).1, (p1p1Coord (a, b) σ z).2] : H3ModQ) ∈ R.window}
    have hUo : ∀ z0, IsOpen (U z0) := fun z0 => isOpen_iff_mem_nhds.mpr fun z ⟨h1, h2, h3⟩ => by
      let σ := O.modPatch (pick z0).P.j
      have hc1 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord a σ.1 w.1) z := by
        by_cases h : a = σ.1
        · simp [p1FactorCoord, h]; exact continuous_fst.continuousAt
        · simp [p1FactorCoord, h]; exact continuous_fst.continuousAt.inv₀ (h1 h)
      have hc2 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord b σ.2 w.2) z := by
        by_cases h : b = σ.2
        · simp [p1FactorCoord, h]; exact continuous_snd.continuousAt
        · simp [p1FactorCoord, h]; exact continuous_snd.continuousAt.inv₀ (h2 h)
      have hCont : ContinuousAt (fun w : ℂ × ℂ => (![(p1p1Coord (a, b) σ w).1, (p1p1Coord (a, b) σ w).2] : H3ModQ)) z :=
        continuousAt_pi.mpr fun k' => by fin_cases k' <;> [exact hc1; exact hc2]
      have hN1 : ∀ᶠ w in 𝓝 z, a ≠ σ.1 → w.1 ≠ 0 := by
        by_cases h : a = σ.1
        · exact Filter.Eventually.of_forall fun _ hc => (hc h).elim
        · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (h1 h)] with w hw _; exact hw
      have hN2 : ∀ᶠ w in 𝓝 z, b ≠ σ.2 → w.2 ≠ 0 := by
        by_cases h : b = σ.2
        · exact Filter.Eventually.of_forall fun _ hc => (hc h).elim
        · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds (h2 h)] with w hw _; exact hw
      filter_upwards [hN1, hN2, hCont.eventually (Metric.isOpen_ball.mem_nhds h3)] with w hw1 hw2 hw3; exact ⟨hw1, hw2, hw3⟩
    have hMem : ∀ z0, z0 ∈ U z0 := fun z0 => by
      have hi := (hPairCov a b z0).choose_spec
      have hR0 := (hProdWin _ _ _ hi.2.2).choose_spec
      refine ⟨by simpa [pick, h4el_retag_window, hR0.2.1] using hi.1, by simpa [pick, h4el_retag_window, hR0.2.1] using hi.2.1, ?_⟩
      change (![_, _] : H3ModQ) ∈ Metric.ball (pick z0).center (pick z0).radius
      have hSelf : (pick z0).center ∈ Metric.ball (pick z0).center (pick z0).radius := Metric.mem_ball_self (pick z0).positive_radius
      simpa [pick, h4el_retag_window, hR0.2.1, hR0.2.2] using hSelf
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo fun z _ => Set.mem_iUnion.mpr ⟨z, hMem z⟩
    refine ⟨t.image pick, fun R hR => by
        obtain ⟨z0, _, rfl⟩ := Finset.mem_image.mp hR
        have hR0 := (hProdWin _ _ _ (hPairCov a b z0).choose_spec.2.2).choose_spec
        simp [pick, h4el_retag_window, hR0.1, hR0.2.1],
      fun z hz => by
        obtain ⟨z0, hz0, hzu⟩ := Set.mem_iUnion₂.mp (ht hz)
        refine ⟨pick z0, Finset.mem_image_of_mem pick hz0, p1p1Coord (a, b) (O.modPatch (pick z0).P.j) z, ?_, hzu.2.2⟩
        exact ⟨by by_cases h : a = (O.modPatch (pick z0).P.j).1 <;> [exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩;
              exact Or.inr ⟨h, hzu.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩],
          by by_cases h : b = (O.modPatch (pick z0).P.j).2 <;> [exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩;
              exact Or.inr ⟨h, hzu.2.1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩]⟩⟩
  refine ⟨Finset.univ.biUnion (fun ab : Bool × Bool => (hChartCov ab.1 ab.2).choose),
    fun R hR => by obtain ⟨ab, _, hRab⟩ := Finset.mem_biUnion.mp hR; exact (hChartCov ab.1 ab.2).choose_spec.1 R hRab,
    fun a b z => ?_⟩
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have hz1K : z1' ∈ Metric.closedBall (0 : ℂ) 1 := by
    by_cases h : ‖z.1‖ ≤ 1
    · simp [z1', h]
    · simp only [z1', h, ↓reduceIte, Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hz2K : z2' ∈ Metric.closedBall (0 : ℂ) 1 := by
    by_cases h : ‖z.2‖ ≤ 1
    · simp [z2', h]
    · simp only [z2', h, ↓reduceIte, Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hz'K : (z1', z2') ∈ K := ⟨hz1K, hz2K⟩
  obtain ⟨R, hRs, w, hSame, hw⟩ := (hChartCov a' b').choose_spec.2 (z1', z2') hz'K
  refine ⟨R, Finset.mem_biUnion.mpr ⟨(a', b'), Finset.mem_univ _, hRs⟩, w, ?_, hw⟩
  have hP1 : ∀ (c1 c2 c3 : Bool) (u1 u2 u3 : ℂ), P1Same c1 u1 c2 u2 → P1Same c2 u2 c3 u3 → P1Same c1 u1 c3 u3 := by
    intro c1 c2 c3 u1 u2 u3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨h12, hu1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨h23, _, rfl⟩
      · exact Or.inr ⟨h12, hu1, rfl⟩
      · exact Or.inl ⟨by cases c1 <;> cases c2 <;> cases c3 <;> simp_all, (inv_inv u1).symm⟩
  have hS1 : P1Same a z.1 a' z1' := by
    by_cases h : ‖z.1‖ ≤ 1
    · exact Or.inl ⟨by simp [a', h], by simp [z1', h]⟩
    · exact Or.inr ⟨by cases a <;> simp [a', h], fun h0 => h (by simp [h0]), by simp [z1', h]⟩
  have hS2 : P1Same b z.2 b' z2' := by
    by_cases h : ‖z.2‖ ≤ 1
    · exact Or.inl ⟨by simp [b', h], by simp [z2', h]⟩
    · exact Or.inr ⟨by cases b <;> simp [b', h], fun h0 => h (by simp [h0]), by simp [z2', h]⟩
  exact ⟨hP1 _ _ _ _ _ _ hS1 hSame.1, hP1 _ _ _ _ _ _ hS2 hSame.2⟩


private lemma h4el_assemble_rooted_real
    (hModSqThm : T_h_4c2d_real_mod_square_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hAssem : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hCov : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    {Λ : ℝ} {ι γ : Type} [Fintype ι] [Fintype γ]
    {O : IndependentOperatorTuple ι} {J_aff : CalibratedAffineHom ι ι}
    {chartSwap : ι → ι} {k : ι → ι → F1ZSym → F1ZSym} {TOp_full : ι → ι → ι → ι → F1ZSym}
    (hO : IsIndependentOperatorObjectV2 (Λ : ℂ) O) (hObar : IsIndependentOperatorObjectV2 (Λ : ℂ) (conjOpTuple O))
    (hJ : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff)
    (hSwap : ∀ i, chartSwap (chartSwap i) = i)
    (hQuant : h4c2cIsQuantizedOperatorArrow (conjOpTuple O) O 1 (fun _ => 1) id id (conjCalibratedAffineHom J_aff) 1 k)
    (hOv : h4c2cHasOperatorOverlapUnits (conjOpTuple O) O (conjCalibratedAffineHom J_aff) k TOp_full)
    (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
    (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (hCbar_std : h4RootSliceStandardAtV1 Cbar) (hC0_std : h4RootSliceStandardAtV1 C0)
    (hCbar_flat : Cbar.flat 0 ((false, false), false) f1CalibratedConePt = (conjOpTuple O).coneFrame 0)
    (hC0_flat : C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0)
    (hC_conj_flat : ∀ I z, Cbar.flat 0 I z = star (C0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z)))
    (hC_conj_read : ∀ (a : γ) (s : MPt) (hs : s ∈ Cbar.X a) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (Cbar.V a)) (v : H1RootGermRepV1 (conjOpTuple O) 0 (Cbar.index a) p),
      v.W ⊆ h1SymbolCone (Cbar.V a) →
      h1GermAngularReadV1 (Cbar.line a) s hs p hp (Quot.mk _ v) =
        star ((C0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 p) 1), star ((h1ProjectiveAngleV1 p) 0)]) 1 *
          opModPrincipal 0 (C0.standard a 0 (opModSecConj v.rep.val)) (conjAngular p.1) (star p.2)))
    (hC_idx : ∀ a, Cbar.index a = C0.index a ∧ Cbar.X a = Set.univ ∧ C0.X a = Set.univ ∧
      Cbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C0.V a})
    (hDsqCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∃ i : ι, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧ f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ opRealDsqV2 O J_aff chartSwap i)
    (hPairCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
      let σ := O.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple O) O (conjCalibratedAffineHom J_aff) 0 i (chartSwap i)) :
    let Obar := conjOpTuple O; let J_rev := conjCalibratedAffineHom J_aff
    let C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => J_rev.base 0)
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i) := h4el_castAtlasBase (hJ.2.1.2.1 : J_rev.base 0 = 0).symm C0
    ∃ (ZOp : ι → F1ZSym) (jMod : ι → OpModSec → OpModSec) (comp : OpPhysicalComparison ι ι),
      IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
        (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp jMod Cbar C ∧
      comp.affHom = J_rev ∧ comp.spin = 1 ∧
      (∀ i, comp.kOp i (chartSwap i) = k i (chartSwap i) ∧ comp.FMod i (chartSwap i) = jMod i) ∧
      (∀ i j, comp.TOp i j (chartSwap i) (chartSwap j) = TOp_full i j (chartSwap i) (chartSwap j)) ∧
      (∀ h_eq : comp.affHom.base 0 = J_rev.base 0, IsRootedOpPhysicalComparisonV1 Obar O 1 (fun _ => 1) id id comp Cbar (h_eq.symm ▸ C)) ∧
      (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
        (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp (fun i v => opModSmul s (jMod i v)) Cbar C) := by
  intro Obar J_rev C
  have hBase0 : J_rev.base 0 = 0 := hJ.2.1.2.1
  have hC_std : h4RootSliceStandardAtV1 C := by
    have : ∀ (x0 : MPt) (hx : x0 = 0), h4RootSliceStandardAtV1 (h4el_castAtlasBase hx.symm C0) := by
      rintro _ rfl; exact hC0_std
    exact this _ hBase0
  have hC_flat : C.flat (J_rev.base 0) ((false, false), false) f1CalibratedConePt = O.coneFrame (J_rev.base 0) := by
    have : ∀ (x0 : MPt) (hx : x0 = 0), (h4el_castAtlasBase hx.symm C0).flat x0 ((false, false), false) f1CalibratedConePt = O.coneFrame x0 := by
      rintro _ rfl; exact hC0_flat
    exact this _ hBase0
  have hLocO : h4HasLocalSkyModuleDataV1 O 0 := (hCov.1 O hO).self_of_nhds
  have hLocObar : h4HasLocalSkyModuleDataV1 Obar 0 := (hCov.1 Obar hObar).self_of_nhds
  have hM : h4HasSliceGluedModuleMapsV1 Obar O J_rev k TOp_full Cbar C :=
    hGlue Obar O J_rev 1 k hObar hO hQuant.1 hQuant.2.2.2.2.2 hJ.2.1.1.continuousAt
      hJ.2.1.2.2.2.2.2.2.2.2.2.2.2.2 hLocObar (hBase0.symm ▸ hLocO)
      (by intro a b z; obtain ⟨i, h1, h2, h3⟩ := (h4el_modAt0 hObar).2.2.2.1 a b z; exact ⟨i, h1, h2, h3, hQuant.2.1 _ _ _ i h3⟩)
      (by intro a b z; obtain ⟨j, h1, h2, h3⟩ := (h4el_modAt0 hO).2.2.2.1 a b z; exact ⟨j, h1, h2, hBase0.symm ▸ h3, hQuant.2.2.1 _ _ _ j (hBase0.symm ▸ h3)⟩)
      TOp_full hOv.1 Cbar C hCbar_std hC_std
      (fun _ _ _ h => by simpa using h.1.1)
      (fun _ _ _ h => by simpa [hBase0] using h.1.1) hCbar_flat hC_flat
  have hhF := hModSqThm.1 hO hJ
  set FMod := Classical.choose (Classical.choose_spec hM)
  let comp : OpPhysicalComparison ι ι := ⟨J_rev, 1, k, TOp_full, FMod⟩
  have hComp : IsRootedOpPhysicalComparisonV1 Obar O 1 (fun _ => 1) id id comp Cbar C :=
    hAssem.1 hObar hO hQuant hOv hLocObar (hBase0.symm ▸ hLocO) hhF hM
  obtain ⟨ZOp, hZOp⟩ := hModSqThm.2.1 hO hObar hJ hSwap hQuant
  obtain ⟨_, hM_body⟩ := Classical.choose_spec (Classical.choose_spec hM)
  have hProdWin := hM_body.2.1
  have hModSq := hModSqThm.2.2 Cbar C0 C hO hObar hJ hSwap hQuant hLocO hC0_std (fun _ => rfl) hC_conj_flat hC_conj_read hC_idx hComp hProdWin
    (fun i => ⟨⟨(hZOp i).1, (hZOp i).2.1, (hZOp i).2.2.1, (hZOp i).2.2.2.1⟩,
      fun Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP => by simpa only [hSwap i] using (hZOp i).2.2.2.2.1 Vs Vt h1 h2 h3 h4 h5 h6 h7 m P hP⟩)
  obtain ⟨cover_p, hPair_p, hCov_p⟩ := h4el_real_paired_cover Cbar C hProdWin hPairCov
  have hSlitAll := (hSlitProp hObar hO (hBase0.symm ▸ hLocO) hComp).1
  refine ⟨ZOp, fun i => FMod i (chartSwap i), comp, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => hComp, ?_⟩
  · refine ⟨hJ, hSwap, hQuant.2.1, fun a b z j hj => hBase0 ▸ hQuant.2.2.1 a b z j (hBase0.symm ▸ hj), hDsqCov,
      fun i => ⟨hQuant.2.2.2.2.2 i (chartSwap i), (hZOp i).1, (hZOp i).2.1, (hZOp i).2.2.1, (hZOp i).2.2.2.1, (hZOp i).2.2.2.2.1, (hZOp i).2.2.2.2.2⟩,
      fun i j => hOv.1 i j (chartSwap i) (chartSwap j),
      fun i j k => hOv.2 i j k (chartSwap i) (chartSwap j) (chartSwap k),
      fun i => ⟨(hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).1, (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).2.1,
        by simpa only [comp, hBase0] using (hComp.2.2.2.2.2.2.2.1 i (chartSwap i)).2.2,
        fun W_sq hW hSub d v hv => by simpa [hSwap i] using hModSq i W_sq hW hSub d v hv⟩,
      fun i j W_s W_ov hWs hWss hWo hWos hMap d v hv => by
        simpa only [comp, hBase0] using hComp.2.2.2.2.2.2.2.2.1 i j (chartSwap i) (chartSwap j) W_s W_ov hWs hWss hWo hWos
          (fun pt hpt q1 hM1 => hMap pt hpt q1 (by simpa only [comp, hBase0] using hM1)) d v hv,
      hhF, ⟨cover_p, hPair_p, hCov_p, fun R hR => ?_⟩⟩
    have hEq := hPair_p R hR
    have hS := hSlitAll (h4el_retag_window R (by simp only [hEq]; rfl))
    refine ⟨hS.1, fun q hq Vs Vt hVso hVs hVto hVt hMa hMi Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    have h := hS.2 q hq Vs Vt hVso hVs hVto hVt hMa hMi Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v
    have hF : (fun i _ => FMod i (chartSwap i)) R.P.i R.P.j = comp.FMod R.P.i R.P.j := by
      simp only [comp, hEq]
    change ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) ((fun i _ => FMod i (chartSwap i)) R.P.i R.P.j v.val), _
    rw [hF]
    exact h
  · -- Strict `s ≠ 1` scaling rejection via `hSlitAll` on any paired window from `cover_s`!
    intro s hs hRealS
    obtain ⟨cover_s, hPair_s, hCov_s, hSlit_s⟩ := hRealS.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨R', hR'in, w, _, hw⟩ := hCov_s false false (0, 0)
    have hEq := hPair_s R' hR'in
    let R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := k) Cbar C := h4el_retag_window R' (by simp only [hEq])
    have hS_orig := hSlitAll R
    have hS_sc := hSlit_s R' hR'in
    obtain ⟨Vs, Vt, Us, Ut, hVso, hVto, hqa, hqw, hVs_sub, hVt_sub, hMapA, hMapI, hLs, hLt⟩ := hS_sc.1 ![w.1, w.2] hw
    obtain ⟨Is, zs, _, hzs, hMs⟩ := h4el_exists_slit_pt (Obar.modPatch R'.P.i) (R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1) one_ne_zero
    obtain ⟨It, zt, _, hzt, hMt⟩ := h4el_exists_slit_pt (O.modPatch R'.P.j) w one_ne_zero
    have hqa_vec : (![R'.P.angle ![w.1, w.2] 0, R'.P.angle ![w.1, w.2] 1] : H3ModQ) = R'.P.angle ![w.1, w.2] := by
      funext a; fin_cases a <;> rfl
    have hps_in : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cbar.V R'.s) := by
      rw [hMs]; exact ⟨by simpa [h1ProjectiveAngleV1, hqa_vec] using (hVs_sub hqa).2, one_ne_zero⟩
    -- Obtain a germ representative `rep` with `(Cbar.line R'.s).model ... (Quot.mk _ rep) = 1 ≠ 0`!
    obtain ⟨rep, hRep⟩ := Quot.exists_rep (((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).symm 1)
    have hRep1 : (Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in (Quot.mk _ rep) = 1 := by
      rw [hRep]; exact ((Cbar.line R'.s).model 0 R'.source_base (h1RootOpMarkV1 Is zs) hps_in).apply_symm_apply 1
    -- Shrink `Vs, Vt` inside `rep.W` so `rep.rep.val` is analytic on `h1SymbolCone Vs'`!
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
        h4el_cone_open hVs'o, h4el_cone_conic, fun _ h => hLs.2.2.2.2.2.1 ⟨h.1.1, h.2⟩,
        fun pt hpt => ⟨(hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).1, (hLs.2.2.2.2.2.2 pt ⟨hpt.1.1, hpt.2⟩).2,
          by have h1 := (rep.lift.2.2.2.2.2.2 pt (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hpt.1.2).2 pt.2 hpt.2)).2
             simpa [R'.source_index] using h1⟩⟩
    have hLt' : OpModDomLiftsInto O (J_rev.base 0) R'.P.j Ut (h1SymbolCone Vt') :=
      ⟨hLt.1, hLt.2.1, hLt.2.2.1, h4el_cone_open hVt'o, h4el_cone_conic, fun _ h => hLt.2.2.2.2.2.1 ⟨h.1.1, h.2⟩, fun _ h => hLt.2.2.2.2.2.2 _ ⟨h.1.1, h.2⟩⟩
    have hv_an : opModIsAnalytic 0 (h1SymbolCone Vs') rep.rep.val :=
      h4el_opMod_mono (h4el_cone_open hVs'o) h4el_cone_conic (fun ⟨q, t⟩ ⟨hq, ht⟩ => by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht) rep.rep.property
    obtain ⟨hf_orig, hEq_orig, _⟩ := hS_orig.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
      hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]; rfl) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
    obtain ⟨hf_sc, hEq_sc, _⟩ := hS_sc.2 ![w.1, w.2] hw Vs' Vt' hVs'o (fun _ h => hVs_sub h.1) hVt'o (fun _ h => hVt_sub h.1)
      hMapA' hMapI' (Us ∩ rep.U) Ut hLs' hLt' Is It zs zt hzs hzt (by rw [hMs]) (by rw [hMt]; rfl) hps_Vs' hpt_Vt' ⟨rep.rep.val, hv_an⟩
    -- Target reading of `opModSmul s (jMod R'.P.i rep.rep.val)` equals `s * target reading of (jMod R'.P.i rep.rep.val)`!
    have hTargetSc : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩) =
        s * h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
          hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) := by
      unfold h1GermSlitReadV1 h1GermAngularReadV1
      have hM1 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
        hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩
        (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
      have hM2 := (h4SingleRootSliceLineV1 C R'.target_base R'.target_index).model_reads (J_rev.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 It zt)
        hpt_Ct ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩
        (fun _ h => ⟨R'.in_target (hVt_sub h.1.1), h.2⟩)
      have hSm := (hC_std R'.t R'.target_base Vt' hVt'o (fun _ h => R'.in_target (hVt_sub h.1))).2 s (FMod R'.P.i R'.P.j rep.rep.val) hf_orig 0 (w, 1) ⟨hqw', one_ne_zero⟩
      rw [hM1, hM2]; simp only [h4SingleRootSliceLineV1, hMt, opModPrincipal]
      rw [hSm]; simp only [opModSmul, ← smul_eq_mul, LinearEquiv.map_smul]; ring
    -- Show `target * νs ≠ 0`, hence `s = 1`, contradicting `hs`!
    have hSourceNe : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
        (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) ≠ 0 := by
      have hCast : ∀ {j0 : ι} (hj : j0 = R'.P.i) (r : H1RootGermRepV1 Obar 0 j0 (h1RootOpMarkV1 Is zs)),
          (hj ▸ r).U = r.U ∧ (hj ▸ r).W = r.W ∧ (hj ▸ r).rep.val = r.rep.val := by
        rintro _ rfl _; exact ⟨rfl, rfl, rfl⟩
      have hC_rep := hCast R'.source_index rep
      have hQ_same : (Quot.mk (H1RootGermRelV1 (O := Obar) (x := 0) (i := R'.P.i) (p := h1RootOpMarkV1 Is zs))
          ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩ : H1RootGermV1 Obar 0 R'.P.i (h1RootOpMarkV1 Is zs)) =
          Quot.mk _ (R'.source_index ▸ rep) :=
        Quot.sound ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', Set.Subset.rfl, fun _ h => hC_rep.1.symm ▸ h.2,
          Set.Subset.rfl, fun ⟨q, t⟩ ⟨hq, ht⟩ => hC_rep.2.1.symm ▸ (by simpa [mul_one] using (rep.lift.2.2.2.2.1 _ hq.2).2 t ht),
          ⟨rep.rep.val, hv_an⟩, ⟨rep.rep.val, hv_an⟩, h4el_modEq_refl _, by rw [hC_rep.2.2]; exact h4el_modEq_refl _, rfl⟩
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
          (h4el_atlasSame_trans (h4el_calObj hO).1.1 (hJ.2.1.2.2.2.2.2.1.1 _ p0 hu_in hp0V (h4el_atlasSame_trans (h4el_calObj hObar).1.1 (h4el_atlasSame_symm (h4el_calObj hObar).1.1 (h4el_atlasSame_chart (phiA := Obar.phiY) hS.1.2.1)) hp0S))
            (h4el_atlasSame_trans (h4el_calObj hO).1.1 hp0I (h4el_atlasSame_chart (phiA := O.phiY) hT.1.2.1))).1
        exact div_ne_zero (mul_ne_zero (inv_ne_zero (hJ.2.1.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hu_in hInJ).1)
          (by rw [hBase0]; exact ((h4el_modAt0 hO).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.j (w, 1) (by have h := hT.1.1; rwa [hBase0] at h)).2))
          (((h4el_modAt0 hObar).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R'.P.i _ hS.1.1).2)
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
          hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨opModSmul s (FMod R'.P.i R'.P.j rep.rep.val), by simpa [hEq] using hf_sc⟩⟩) *
          h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs =
          ((O.coneFrame (J_rev.base 0) / Obar.coneFrame 0) * R'.contactFactor ![w.1, w.2]) *
          h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cbar R'.source_base R'.source_index) 0 (Set.mem_singleton _) (Cbar.flat 0) Is zs hps_in
            (Quot.mk _ ⟨Us ∩ rep.U, h1SymbolCone Vs', hLs', hps_Vs', ⟨rep.rep.val, hv_an⟩⟩) *
          h1ProjectiveFlatReadV1 (C.flat (J_rev.base 0)) It zt := by
        simpa only [hEq] using hEq_sc
      exact hSc'.trans hEq_orig.symm
    have hTgt_ne : h1GermSlitReadV1 (h4SingleRootSliceLineV1 C R'.target_base R'.target_index) (J_rev.base 0) (Set.mem_singleton _) (C.flat (J_rev.base 0)) It zt
        hpt_Ct (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_Vt', ⟨FMod R'.P.i R'.P.j rep.rep.val, hf_orig⟩⟩) *
        h1ProjectiveFlatReadV1 (Cbar.flat 0) Is zs ≠ 0 :=
      hEq_orig.symm ▸ hRHS_ne
    exact hs (mul_right_cancel₀ hTgt_ne hEq_both)

/-! ### 5. Block (1): Constructive Inhabitation of `IsRootedOpRealStructureV1` on `O_flat` (`Λ = 0`) -/

section FlatInhabitation

private abbrev h4elFlatUY : P1P1Chart → Set P9Pt := fun _ => {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}
private abbrev h4elFlatSwapContact : P9Pt → P9Pt := fun y => ![y 0, y 4, y 3, y 2, y 1]
private abbrev h4elFlatPhi1 : P9Pt → P9Pt := fun y => ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]
private abbrev h4elFlatPhi2 : P9Pt → P9Pt := fun y => ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]
private abbrev h4elFlatPhiY : P1P1Chart → P1P1Chart → P9Pt → P9Pt :=
  fun σ τ y => (if σ.2 = τ.2 then id else h4elFlatPhi2) ((if σ.1 = τ.1 then id else h4elFlatPhi1) y)
private abbrev h4elFlatCY : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
  fun σ τ y => (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)
private abbrev h4elFlatSgn : P1P1Chart → ℂ := fun σ => (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)
private abbrev h4elFlatA : P1P1Chart → P1P1Chart → P9Pt → ℂ := fun σ τ y =>
  if σ.1 = τ.1 then (if σ.2 = τ.2 then 0 else h4elFlatSgn σ * y 2)
  else (if σ.2 = τ.2 then h4elFlatSgn σ * y 3 else h4elFlatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3))
private abbrev h4elFlatJAff : CalibratedAffineHom P1P1Chart P1P1Chart :=
  { base := id, Vsrc := h4elFlatUY, Vtgt := h4elFlatUY, f := fun p => ((p.1.2, p.1.1), h4elFlatSwapContact p.2),
    fInv := fun p => ((p.1.2, p.1.1), h4elFlatSwapContact p.2), unit := fun σ τ y => h4elFlatCY σ (τ.2, τ.1) y,
    shift := fun σ τ y => h4elFlatA σ (τ.2, τ.1) y }
private abbrev h4elFlatOY : P1P1Chart → P1P1Chart → Set P9Pt := fun σ τ =>
  {y ∈ h4elFlatUY σ | (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧ (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}
private abbrev h4elFlatSpin : Bool → ℂ → Fin 2 → ℂ := fun a z => if a then ![z, 1] else ![1, z]
private abbrev h4elFlatSpinDeriv : Bool → Fin 2 → ℂ := fun a => if a then ![1, 0] else ![0, 1]
private abbrev h4elFlatSkyF : MPt → P1P1Chart → ℂ × ℂ → ℂ := fun x σ q => rayKodModel (h4elFlatSpin σ.1 q.1) (h4elFlatSpin σ.2 q.2) x
private abbrev h4elFlatSkyD1 : MPt → P1P1Chart → ℂ × ℂ → ℂ := fun x σ q => rayKodModel (h4elFlatSpinDeriv σ.1) (h4elFlatSpin σ.2 q.2) x
private abbrev h4elFlatSkyD2 : MPt → P1P1Chart → ℂ × ℂ → ℂ := fun x σ q => rayKodModel (h4elFlatSpin σ.1 q.1) (h4elFlatSpinDeriv σ.2) x
private abbrev h4elFlatSkyPt : MPt → P1P1Chart → ℂ × ℂ → P9Pt := fun x σ q => ![h4elFlatSkyF x σ q, q.1, -h4elFlatSkyD1 x σ q, -h4elFlatSkyD2 x σ q, q.2]
private abbrev h4elFlatQ : MPt → Bool → Bool → ℂ × ℂ → P1P1Chart × P9Pt := fun x a b z =>
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  ((a', b'), h4elFlatSkyPt x (a', b') (q1, q2))
private abbrev h4elFlatPhase1 : Bool → ℂ := fun a => if a then Complex.I else 1
private abbrev h4elFlatPhase2 : Bool → ℂ := fun b => if b then -Complex.I else 1
private abbrev h4elFlatRootZero : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ := fun σ τ q =>
  (if σ.1 = τ.1 then 1 else (h4elFlatPhase1 σ.1 / h4elFlatPhase1 τ.1) * (q.1)⁻¹) *
  (if σ.2 = τ.2 then 1 else (h4elFlatPhase2 σ.2 / h4elFlatPhase2 τ.2) * (q.2)⁻¹)
private abbrev h4elVflat : Set H3ModQ := {q : H3ModQ | ‖q 0‖ < 2 ∧ ‖q 1‖ < 2}

private lemma h4el_block1_flat_C0
    (hFlat2 : T_h_4b2d2_flat_op_obj_v1)
    (hFlat1 : T_h_4b2d1_flat_cal_aff_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hGenCoord : T_h_1_generated_root_germ_coordinate_v1) :
    ∃ (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
      (O_flat : IndependentOperatorTuple P1P1Chart)
      (C0_flat : H1SlitProjectiveCalibrationAtlasV1 (B := MPt) (α := P1P1Chart) (fun _ => O_flat) (fun _ => (0 : MPt))
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i)),
      (∀ i j, f1IsSheafLocalOpMap f1ConicSector
        {q ∈ f1ConicSector |
          (i.1 = j.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
          (i.2 = j.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}
        (flatPhiOp i j) (f1ContactSymplect (h4elFlatPhiY i j) (h4elFlatCY i j))) ∧
      IsIndependentOperatorObjectV2 0 O_flat ∧
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_flat) h4elFlatJAff ∧
      O_flat.UOp = (fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ h4elFlatUY i}) ∧
      O_flat.UY = h4elFlatUY ∧
      O_flat.OY = h4elFlatOY ∧
      O_flat.phiY = h4elFlatPhiY ∧
      O_flat.Q = h4elFlatQ ∧
      O_flat.modPatch = id ∧
      O_flat.modDom = (fun _ _ => {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0}) ∧
      O_flat.coneFrame = (fun _ => 1) ∧
      h4RootSliceStandardAtV1 C0_flat ∧
      (∀ a : P1P1Chart, C0_flat.index a = a ∧ C0_flat.X a = Set.univ ∧ C0_flat.V a = h4elVflat) ∧
      (∀ I z, C0_flat.flat 0 I z = 1) ∧
      (∀ a s v, C0_flat.standard a s v = v) := by
  obtain ⟨flatPhiOp, _, O_flat, hOeq, hPhiSh, _, _, _, _,
    _, _, _, _, hO_adm, _, _, hO_stdAll, hO_ord0All⟩ := hFlat2
  have hFlatReal := hFlat1.2.2.2.2.2.2.2.2.2.2
  have hFlatSkyCoord := hFlat1.2.2.2.2.2.2.1
  have hJ_aff : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_flat) h4elFlatJAff := by rw [hOeq]; exact hFlatReal
  have hO_UOp : O_flat.UOp = fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ h4elFlatUY i} := congrArg IndependentOperatorTuple.UOp hOeq
  have hO_OOp : O_flat.OOp = fun i j => {q ∈ f1ConicSector | f1PhaseToContact q ∈ h4elFlatOY i j} := congrArg IndependentOperatorTuple.OOp hOeq
  have hO_UY : O_flat.UY = h4elFlatUY := congrArg IndependentOperatorTuple.UY hOeq
  have hO_OY : O_flat.OY = h4elFlatOY := congrArg IndependentOperatorTuple.OY hOeq
  have hO_phiY : O_flat.phiY = h4elFlatPhiY := congrArg IndependentOperatorTuple.phiY hOeq
  have hO_cY : O_flat.cY = h4elFlatCY := congrArg IndependentOperatorTuple.cY hOeq
  have hO_Q : O_flat.Q = h4elFlatQ := congrArg IndependentOperatorTuple.Q hOeq
  have hO_modPatch : O_flat.modPatch = id := congrArg IndependentOperatorTuple.modPatch hOeq
  have hO_modDom : O_flat.modDom = fun _ _ => {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0} := congrArg IndependentOperatorTuple.modDom hOeq
  have hO_tauMod : O_flat.tauMod = fun _ σ τ v =>
      h4GermStdModAct (flatPhiOp σ τ (fun d y p => v d (y 1, y 2) (p 0)))
        (fun d q _ => if d = 0 then h4elFlatRootZero σ τ q else 0) := congrArg IndependentOperatorTuple.tauMod hOeq
  have hO_rootTrans : O_flat.rootTrans = fun σ τ _ a b p => h4elFlatRootZero σ τ (p1p1Coord (a, b) σ p) := congrArg IndependentOperatorTuple.rootTrans hOeq
  have hO_rootSq : O_flat.rootSquareId = fun σ τ _ a b p => (h4elFlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2 := congrArg IndependentOperatorTuple.rootSquareId hOeq
  have hO_baseCanon : O_flat.baseCanonFactor = fun _ _ _ => 1 := congrArg IndependentOperatorTuple.baseCanonFactor hOeq
  have hO_totalCanon : O_flat.totalCanonCocycle = fun σ τ _ a b p => (h4elFlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2 := congrArg IndependentOperatorTuple.totalCanonCocycle hOeq
  have hO_coneLocSys : O_flat.coneLocSys = fun _ => f1TrivialConeLocalSystem := congrArg IndependentOperatorTuple.coneLocSys hOeq
  have hO_coneFrame : O_flat.coneFrame = fun _ => 1 := congrArg IndependentOperatorTuple.coneFrame hOeq
  clear hOeq
  let hFlatAngL : F1PhasePt →L[ℂ] ℂ × ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
  have hGen : ∀ σ : P1P1Chart, ∀ p ∈ O_flat.modDom 0 σ, ∃ E : H1RootGermV1 O_flat 0 σ p ≃ ℂ,
      ∀ v : H1RootGermRepV1 O_flat 0 σ p, E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2 := fun σ =>
    (hGenCoord O_flat 0 σ (fun w => (w.1 1, w.1 2)) (hO_adm.1.1 σ).1 (hO_adm.1.1 σ).2
      (fun w _ => hFlatAngL.analyticAt w)
      (fun _ _ _ _ => rfl)
      (fun p hp => by
        have hIn := ((hO_stdAll 0).2.1 σ p.1 p.2).mp hp |>.2
        rw [hO_OY, hO_Q, hO_modPatch] at hIn
        have hC := hFlatSkyCoord 0 σ.1 σ.2 p.1 σ hIn
        change atlasCoord h4elFlatPhiY (h4elFlatQ 0 σ.1 σ.2 p.1) σ = _ at hC
        have hC' : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch σ).1 (O_flat.modPatch σ).2 p.1) σ = ![0, p.1.1, 0, 0, p.1.2] := by
          rw [hO_phiY, hO_Q, hO_modPatch]; simpa [p1p1Coord, p1FactorCoord, rayKodModel] using hC
        rw [h1SymbolSkyLift, hC']; simp [f1ContactToPhase])
      (hO_stdAll 0) (hO_ord0All 0)).2
  have hVflat_o : IsOpen h4elVflat := (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)
  have hConeEq : ∀ σ : P1P1Chart, h1SymbolCone h4elVflat = O_flat.modDom 0 σ := fun σ => by
    ext ⟨q, t⟩; simp [h1SymbolCone, h4elVflat, hO_modDom]; tauto
  let C0_flat : H1SlitProjectiveCalibrationAtlasV1 (B := MPt) (α := P1P1Chart) (fun _ => O_flat) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i) :=
    { index := id, X := fun _ => (Set.univ : Set MPt), V := fun _ => h4elVflat, open_base := fun _ => isOpen_univ, open_angle := fun _ => hVflat_o,
      standard := fun _ _ => id,
      line := fun σ =>
        { frame := ⟨fun _ => LinearEquiv.refl ℂ ℂ, fun _ _ => analyticAt_const, fun _ => 1, fun _ _ => analyticAt_const,
            fun _ _ => one_ne_zero, fun _ => 1, fun _ _ => analyticAt_const, fun _ _ => one_ne_zero⟩
          model := fun _ _ p hp => (hGen σ p (by rwa [← hConeEq σ])).choose
          model_reads := fun _ _ p hp v _ => (hGen σ p (by rwa [← hConeEq σ])).choose_spec v },
      lift := fun σ _ _ => ⟨O_flat.UOp σ, (hO_adm.1.1 σ).1, (hO_adm.1.1 σ).2, Set.Subset.rfl,
        h4el_cone_open hVflat_o, h4el_cone_conic, by rw [hConeEq σ]; exact Set.Subset.rfl,
        fun pt hpt => ⟨((hO_stdAll 0).2.1 σ pt.1 pt.2).mp (hConeEq σ ▸ hpt) |>.2, (hO_stdAll 0).2.2.1 σ pt (hConeEq σ ▸ hpt)⟩⟩,
      cover := fun _ σ q hq => ⟨σ, rfl, Set.mem_univ _, by simpa [hO_modDom, h4elVflat] using hq⟩,
      flat := fun _ _ _ => 1,
      flat_iso := fun _ _ => ⟨fun _ _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp [hO_coneLocSys, f1TrivialConeLocalSystem]⟩,
      square := fun σ τ _ _ p hp _ _ => by
        have hJac : (O_flat.rootTrans σ τ 0 σ.1 σ.2 p.1) ^ 2 = h1RootRelJacV1 σ τ p.1 := by
          have h1 : σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by have h := hp.2.1; rwa [hO_modPatch] at h
          have h2 : σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by have h := hp.2.2.1; rwa [hO_modPatch] at h
          have hEqR : O_flat.rootTrans σ τ 0 σ.1 σ.2 p.1 =
              (if σ.1 = τ.1 then 1 else ((if σ.1 then Complex.I else 1) / (if τ.1 then Complex.I else 1)) * (p.1.1)⁻¹) *
              (if σ.2 = τ.2 then 1 else ((if σ.2 then -Complex.I else 1) / (if τ.2 then -Complex.I else 1)) * (p.1.2)⁻¹) := by
            rw [hO_rootTrans]; simp [h4elFlatRootZero, h4elFlatPhase1, h4elFlatPhase2, p1p1Coord, p1FactorCoord]
          have hd1 : HasDerivAt (fun z => p1FactorCoord σ.1 τ.1 z) (if σ.1 = τ.1 then 1 else -(p.1.1 ^ 2)⁻¹) p.1.1 := by
            by_cases h : σ.1 = τ.1
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact hasDerivAt_id _
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact hasDerivAt_inv (h1 h)
          have hd2 : HasDerivAt (fun z => p1FactorCoord σ.2 τ.2 z) (if σ.2 = τ.2 then 1 else -(p.1.2 ^ 2)⁻¹) p.1.2 := by
            by_cases h : σ.2 = τ.2
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact hasDerivAt_id _
            · simp only [p1FactorCoord, h, ↓reduceIte]; exact hasDerivAt_inv (h2 h)
          have hd : HasFDerivAt (p1p1Coord σ τ) ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℂ ℂ ℂ) (if σ.1 = τ.1 then 1 else -(p.1.1 ^ 2)⁻¹)).prod
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℂ ℂ ℂ) (if σ.2 = τ.2 then 1 else -(p.1.2 ^ 2)⁻¹))) p.1 :=
            (hd1.hasFDerivAt.comp p.1 hasFDerivAt_fst).prodMk (hd2.hasFDerivAt.comp p.1 hasFDerivAt_snd)
          have hD1 : fderiv ℂ (p1p1Coord σ τ) p.1 (1, 0) = (if σ.1 = τ.1 then 1 else -(p.1.1 ^ 2)⁻¹, 0) := by rw [hd.fderiv]; simp
          have hD2 : fderiv ℂ (p1p1Coord σ τ) p.1 (0, 1) = (0, if σ.2 = τ.2 then 1 else -(p.1.2 ^ 2)⁻¹) := by rw [hd.fderiv]; simp
          dsimp only [h1RootRelJacV1]; rw [hEqR, hD1, hD2]
          rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
          cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp [mul_pow, Complex.I_sq, inv_pow]
        exact ⟨by simp [hO_rootSq, hO_rootTrans, hO_modPatch], by simpa [hO_rootSq, hO_rootTrans, hO_modPatch] using hJac,
          by simp [hO_baseCanon], by simp [hO_totalCanon, hO_baseCanon, hO_rootSq, hO_modPatch]⟩,
      angular := fun σ τ _ _ _ Ua Ub Wa Wb hOv La Lb _ _ pa pb hCoord ha hb _ _ v hv => by
        have hM1 := (hGen σ pa (La.2.2.2.2.2.1 ha)).choose_spec ⟨Ua, Wa, La, ha, ⟨O_flat.tauMod 0 σ τ v.val, hv⟩⟩
        have hM2 := (hGen τ pb (Lb.2.2.2.2.2.1 hb)).choose_spec ⟨Ub, Wb, Lb, hb, v⟩
        dsimp only [h1GermAngularReadV1, LinearEquiv.refl_apply, id_eq]
        rw [hM1, hM2]
        -- Evaluate `opModPrincipal 0 (O_flat.tauMod 0 σ τ v.val) pa.1 pa.2` via `hB2a.2.2.1`!
        let U_s : Set F1PhasePt := {q ∈ f1ConicSector | ((q.1 1, q.1 2), q.2 0) ∈ Wb}
        let U_t : Set F1PhasePt := {q ∈ f1ConicSector | ((q.1 1, q.1 2), q.2 0) ∈ Wa ∧ q ∈ O_flat.OOp σ τ}
        have hUs_o : IsOpen U_s := (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter
          (Lb.2.2.2.1.preimage ((((continuous_apply 1).comp continuous_fst).prodMk ((continuous_apply 2).comp continuous_fst)).prodMk ((continuous_apply 0).comp continuous_snd)))
        have hUs_c : f1IsConic U_s := fun q ⟨hp0, hqW⟩ c hc => ⟨mul_ne_zero hc hp0, by simpa [Pi.smul_apply, smul_eq_mul] using (Lb.2.2.2.2.1 _ hqW).2 c hc⟩
        have hUt_o : IsOpen U_t := (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter
          ((La.2.2.2.1.preimage ((((continuous_apply 1).comp continuous_fst).prodMk ((continuous_apply 2).comp continuous_fst)).prodMk ((continuous_apply 0).comp continuous_snd))).inter (hO_adm.1.2.1 σ τ).1)
        have hUt_c : f1IsConic U_t := fun q ⟨hp0, hqW, hqO⟩ c hc =>
          ⟨mul_ne_zero hc hp0, by simpa [Pi.smul_apply, smul_eq_mul] using (La.2.2.2.2.1 _ hqW).2 c hc, (hO_adm.1.2.1 σ τ).2.1 q hqO c hc⟩
        have hV_an : f1ZIsAnalytic 0 U_s (fun d y p => v.val d (y 1, y 2) (p 0)) := by
          let fKL : F1PhasePt →L[ℂ] H3ModPt :=
            (ContinuousLinearMap.pi fun k' : Fin 2 => match k' with
              | 0 => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
              | 1 => (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
              ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
          have hPieceEq : ∀ r : ℕ, f1Piece (f1ToDrop 0 (fun d y p => v.val d (y 1, y 2) (p 0))) r =
              fun q => h3ModPiece (opModToH3Form 0 v.val) r (fKL q) := fun r => by
            funext q; simp [f1Piece, f1ToDrop, h3ModPiece, opModToH3Form, fKL]
          refine ⟨fun k hk q hq => v.property.1 k hk _ hq.2, hUs_o, hUs_c, fun r => ⟨fun q hq => ?_, fun q hq c hc => ?_⟩, fun K hKc hK => ?_⟩
          · rw [hPieceEq r]
            exact ((v.property.2.2.2.2.1 r).1 (fKL q) hq.2).comp (fKL.analyticAt q)
          · rw [hPieceEq r]; dsimp only
            have hSm : fKL (q.1, c • q.2) = ((fKL q).1, c * (fKL q).2) :=
              Prod.ext (by funext k'; fin_cases k' <;> rfl) (by simp [fKL, smul_eq_mul])
            rw [hSm]
            exact (v.property.2.2.2.2.1 r).2 (fKL q) hq.2 c hc
          · obtain ⟨M, A, hM, hA, hG⟩ := v.property.2.2.2.2.2 (fKL '' K) (hKc.image fKL.continuous) (Set.image_subset_iff.mpr fun q hq => (hK hq).2)
            exact ⟨M, A, hM, hA, fun r q hq => by simpa [f1ToDrop, opModToH3Form, fKL] using hG r _ ⟨q, hq, rfl⟩⟩
        have hpa_Ut : (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) ∈ U_t := by
          refine ⟨(La.2.2.2.2.1 pa ha).1, ha, ?_⟩
          have h1 := (hOv.2.2.2.2.2.1 ha).2.2.2.2.2.1
          have hIn := (hOv.2.2.2.2.2.1 ha).2.2.2.1
          rw [hO_OY, hO_Q, hO_modPatch] at hIn
          have hC := hFlatSkyCoord 0 σ.1 σ.2 pa.1 σ hIn
          change atlasCoord h4elFlatPhiY (h4elFlatQ 0 σ.1 σ.2 pa.1) σ = _ at hC
          have hC' : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch σ).1 (O_flat.modPatch σ).2 pa.1) σ = ![0, pa.1.1, 0, 0, pa.1.2] := by
            rw [hO_phiY, hO_Q, hO_modPatch]; simpa [p1p1Coord, p1FactorCoord, rayKodModel] using hC
          have hEqP : f1ContactToPhase ![0, pa.1.1, 0, 0, pa.1.2] pa.2 = (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) :=
            Prod.ext (funext fun k => by fin_cases k <;> simp [f1ContactToPhase]) (funext fun k => by fin_cases k <;> simp [f1ContactToPhase])
          dsimp only [id_eq] at h1
          rwa [hC', hEqP] at h1
        have hCY_ne : ∀ q ∈ U_t, h4elFlatCY σ τ (f1PhaseToContact q) ≠ 0 := fun q hq => by
          have hO := hq.2.2; rw [hO_OOp] at hO
          refine mul_ne_zero ?_ ?_
          · split_ifs with h1; exact one_ne_zero; exact inv_ne_zero (norm_pos_iff.mp (lt_trans (by norm_num) (hO.2.2.1 h1)))
          · split_ifs with h2; exact one_ne_zero; exact inv_ne_zero (norm_pos_iff.mp (lt_trans (by norm_num) (hO.2.2.2 h2)))
        have hPhiCont : ContinuousOn (f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ)) U_t := fun q hq => by
          have hO : f1PhaseToContact q ∈ O_flat.OY σ τ := by rw [hO_OY]; have hq' := hq.2.2; rw [hO_OOp] at hq'; exact hq'.2
          have hPc := h4el_cont_phaseToContact.continuousAt ((isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).mem_nhds hq.1)
          have hPhiC := ((h4el_calObj hO_adm).1.1.2.2.2.1 σ τ).continuousOn.continuousAt (((h4el_calObj hO_adm).1.1.2.1 σ τ).1.mem_nhds hO) |>.comp hPc
          have hCc := ((h4el_calObj hO_adm).1.2.1.1.1 σ τ).continuousOn.continuousAt (((h4el_calObj hO_adm).1.1.2.1 σ τ).1.mem_nhds hO) |>.comp hPc
          have hCc' : ContinuousAt (fun z => h4elFlatCY σ τ (f1PhaseToContact z)) q := by
            change ContinuousAt (O_flat.cY σ τ ∘ f1PhaseToContact) q at hCc; rw [hO_cY] at hCc; exact hCc
          have hPhiC' : ContinuousAt (fun z => h4elFlatPhiY σ τ (f1PhaseToContact z)) q := by
            change ContinuousAt (O_flat.phiY σ τ ∘ f1PhaseToContact) q at hPhiC; rw [hO_phiY] at hPhiC; exact hPhiC
          have hSc : ContinuousAt (fun z : F1PhasePt => (h4elFlatCY σ τ (f1PhaseToContact z))⁻¹ * z.2 0) q :=
            (hCc'.inv₀ (hCY_ne q hq)).mul ((continuous_apply 0).comp continuous_snd).continuousAt
          exact (h4el_cont_contactToPhase.continuousAt.comp (hPhiC'.prodMk hSc)).continuousWithinAt
        let Ut0 : Set F1PhasePt := {q ∈ U_t | f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) q ∈ U_s}
        have hUt0_o : IsOpen Ut0 := isOpen_iff_mem_nhds.mpr fun q ⟨hq1, hq2⟩ => by
          filter_upwards [hUt_o.mem_nhds hq1, (hPhiCont.continuousAt (hUt_o.mem_nhds hq1)).eventually (hUs_o.mem_nhds hq2)] with z hz1 hz2
          exact ⟨hz1, hz2⟩
        have hUt0_c : f1IsConic Ut0 := fun q ⟨hq1, hq2⟩ c hc => by
          refine ⟨hUt_c q hq1 c hc, ?_⟩
          have hEq : f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) (q.1, c • q.2) =
              ((f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) q).1, c • (f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) q).2) := by
            simp only [f1ContactSymplect, h4el_phaseToContact_smul _ hc, Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, mul_comm _ c, mul_assoc, h4el_contactToPhase_smul]
          rw [hEq]; exact hUs_c _ hq2 c hc
        have hpa_img : f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) =
            (![0, pb.1.1, pb.1.2], ![(h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2, 0, 0]) := by
          have hPC : f1PhaseToContact (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) = ![0, pa.1.1, 0, 0, pa.1.2] := by
            funext k; fin_cases k <;> simp [f1PhaseToContact]
          have hPhi0 : h4elFlatPhiY σ τ ![0, pa.1.1, 0, 0, pa.1.2] = ![0, pb.1.1, 0, 0, pb.1.2] := by
            have hCoord' : p1p1Coord σ τ pa.1 = pb.1 := by simpa [hO_modPatch] using hCoord
            have h1 : (p1p1Coord σ τ pa.1).1 = pb.1.1 := congrArg Prod.fst hCoord'
            have h2 : (p1p1Coord σ τ pa.1).2 = pb.1.2 := congrArg Prod.snd hCoord'
            rw [← h1, ← h2]
            rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
            funext k; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> fin_cases k <;>
              simp [h4elFlatPhiY, h4elFlatPhi1, h4elFlatPhi2, p1p1Coord, p1FactorCoord]
          simp only [f1ContactSymplect, hPC, hPhi0, f1ContactToPhase, Matrix.cons_val_zero]
          exact Prod.ext (by funext k; fin_cases k <;> simp) (by funext k; fin_cases k <;> simp)
        have hpa_Ut0 : (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) ∈ Ut0 := by
          refine ⟨hpa_Ut, ?_⟩
          rw [hpa_img]
          have ht_ne : (h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2 ≠ 0 := by
            have hPC : f1PhaseToContact (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) = ![0, pa.1.1, 0, 0, pa.1.2] := by
              funext k; fin_cases k <;> simp [f1PhaseToContact]
            exact mul_ne_zero (inv_ne_zero (hPC ▸ hCY_ne _ hpa_Ut)) (La.2.2.2.2.1 pa ha).1
          refine ⟨ht_ne, ?_⟩
          simpa [mul_assoc, inv_mul_cancel₀ (Lb.2.2.2.2.1 pb hb).1] using
            (Lb.2.2.2.2.1 pb hb).2 ((h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2 * pb.2⁻¹) (mul_ne_zero ht_ne (inv_ne_zero (Lb.2.2.2.2.1 pb hb).1))
        let Wa0 : Set ((ℂ × ℂ) × ℂ) := {pt ∈ Wa | (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ Ut0}
        have hWa0_o : IsOpen Wa0 := La.2.2.2.1.inter (hUt0_o.preimage
          ((continuous_pi fun k => by fin_cases k <;> [exact continuous_const; exact (continuous_fst.comp continuous_fst); exact (continuous_snd.comp continuous_fst)]).prodMk
            (continuous_pi fun k => by fin_cases k <;> [exact continuous_snd; exact continuous_const; exact continuous_const])))
        have hWa0_c : ∀ pt ∈ Wa0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wa0 := fun pt ⟨h1, h2⟩ =>
          ⟨(La.2.2.2.2.1 pt h1).1, fun c hc => ⟨(La.2.2.2.2.1 pt h1).2 c hc, by
            have hSm : ((![0, pt.1.1, pt.1.2], c • ![pt.2, 0, 0]) : F1PhasePt) = (![0, pt.1.1, pt.1.2], ![c * pt.2, 0, 0]) :=
              Prod.ext rfl (funext fun k => by fin_cases k <;> simp [Pi.smul_apply, smul_eq_mul])
            rw [← hSm]; exact hUt0_c _ h2 c hc⟩⟩
        have hUt0_dom : Ut0 ⊆ {q ∈ f1ConicSector |
            (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
            (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))} := fun q hq => by
          have hO := hq.1.2.2; rw [hO_OOp] at hO; simp only [f1PhaseToContact] at hO
          exact ⟨hq.1.1, by by_cases h1 : σ.1 = τ.1; exact Or.inl h1; exact Or.inr ⟨hO.2.2.1 h1, hO.2.1.1⟩,
            by by_cases h2 : σ.2 = τ.2; exact Or.inl h2; exact Or.inr ⟨hO.2.2.2 h2, hO.2.1.2⟩⟩
        have hSh0 := hPhiSh σ τ U_s Ut0 hUs_o hUs_c (fun _ h => h.1) hUt0_o hUt0_c hUt0_dom (fun _ h => h.2)
        have hPhiV_an := (hSh0.2.2.2.2.1 0 _ hV_an).1
        have hPhiV_pr := (hSh0.2.2.2.2.1 0 _ hV_an).2 _ hpa_Ut0
        let fRoot : ℂ × ℂ → ℂ := fun q =>
          (if σ.1 = τ.1 then 1 else ((if σ.1 then Complex.I else 1) / (if τ.1 then Complex.I else 1)) * (q.1)⁻¹) *
          (if σ.2 = τ.2 then 1 else ((if σ.2 then -Complex.I else 1) / (if τ.2 then -Complex.I else 1)) * (q.2)⁻¹)
        have hRoot_an : opModIsAnalytic 0 Wa0 (fun d q _ => if d = 0 then fRoot q else 0) :=
          h4el_opModConst_an hB2a Wa0 fRoot hWa0_o hWa0_c fun pt hpt => by
            have hO := hpt.2.1.2.2; rw [hO_OOp] at hO; simp only [f1PhaseToContact] at hO
            have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.1 = τ.1 then 1 else ((if σ.1 then Complex.I else 1) / (if τ.1 then Complex.I else 1)) * (q.1)⁻¹) pt.1 := by
              by_cases hs1 : σ.1 = τ.1
              · simp only [hs1, ↓reduceIte]; exact analyticAt_const
              · simp only [hs1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv (norm_pos_iff.mp (lt_trans (by norm_num) (hO.2.2.1 hs1))))
            have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.2 = τ.2 then 1 else ((if σ.2 then -Complex.I else 1) / (if τ.2 then -Complex.I else 1)) * (q.2)⁻¹) pt.1 := by
              by_cases hs2 : σ.2 = τ.2
              · simp only [hs2, ↓reduceIte]; exact analyticAt_const
              · simp only [hs2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv (norm_pos_iff.mp (lt_trans (by norm_num) (hO.2.2.2 hs2))))
            exact h1.mul h2
        have hPr := (hB2a.2.2.1 Ut0 Wa0 hUt0_o hUt0_c hWa0_o hWa0_c (fun _ h => h.2)).2.2.2.2.2.2.2.2
          (flatPhiOp σ τ (fun d y p => v.val d (y 1, y 2) (p 0))) (fun d q _ => if d = 0 then fRoot q else 0)
          hPhiV_an hRoot_an pa ⟨ha, hpa_Ut0⟩
        have hHomV : v.val 0 pb.1 ((h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2) = v.val 0 pb.1 pb.2 := by
          have ht_ne : (h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2 ≠ 0 := by
            have hPC : f1PhaseToContact (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0]) = ![0, pa.1.1, 0, 0, pa.1.2] := by
              funext k; fin_cases k <;> simp [f1PhaseToContact]
            exact mul_ne_zero (inv_ne_zero (hPC ▸ hCY_ne _ hpa_Ut)) (La.2.2.2.2.1 pa ha).1
          have h := (v.property.2.2.2.2.1 0).2 (![pb.1.1, pb.1.2], pb.2) hb
            ((h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2 * pb.2⁻¹) (mul_ne_zero ht_ne (inv_ne_zero (Lb.2.2.2.2.1 pb hb).1))
          simpa [h3ModPiece, opModToH3Form, mul_assoc, inv_mul_cancel₀ (Lb.2.2.2.2.1 pb hb).1] using h
        have hRootEq : O_flat.rootTrans σ τ 0 σ.1 σ.2 pa.1 = fRoot pa.1 := by
          rw [hO_rootTrans]; simp [h4elFlatRootZero, h4elFlatPhase1, h4elFlatPhase2, fRoot, p1p1Coord, p1FactorCoord]
        dsimp only
        rw [hO_tauMod, hO_modPatch]; dsimp only [id_eq]; rw [hRootEq]
        change opModPrincipal 0 (h4GermStdModAct (flatPhiOp σ τ (fun d y p => v.val d (y 1, y 2) (p 0)))
          (fun d q _ => if d = 0 then fRoot q else 0)) pa.1 pa.2 = fRoot pa.1 * opModPrincipal 0 v.val pb.1 pb.2
        rw [hPr, hPhiV_pr]
        change f1Principal 0 (fun d y p => v.val d (y 1, y 2) (p 0))
            (f1ContactSymplect (h4elFlatPhiY σ τ) (h4elFlatCY σ τ) (![0, pa.1.1, pa.1.2], ![pa.2, 0, 0])) *
          opModPrincipal 0 (fun d q _ => if d = 0 then fRoot q else 0) pa.1 pa.2 = fRoot pa.1 * opModPrincipal 0 v.val pb.1 pb.2
        rw [hpa_img]; simp only [f1Principal, opModPrincipal]
        change v.val 0 pb.1 ((h4elFlatCY σ τ ![0, pa.1.1, 0, 0, pa.1.2])⁻¹ * pa.2) * fRoot pa.1 = fRoot pa.1 * v.val 0 pb.1 pb.2
        rw [hHomV, mul_comm] }
  exact ⟨flatPhiOp, O_flat, C0_flat, hPhiSh, hO_adm, hJ_aff, hO_UOp, hO_UY, hO_OY, hO_phiY, hO_Q, hO_modPatch, hO_modDom, hO_coneFrame,
    fun _ _ _ _ _ => ⟨fun _ h => h, fun _ _ _ => h4el_modEq_refl _⟩,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩

private lemma h4el_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext k; simp [LorentzWavePair.sigma]
private lemma h4el_atlasCoord_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    atlasCoord phiA p i ∈ U i := (hA.2.1 i p.1).2 (hA.2.2.2.2.1 p.1 i h)
private def h4el_castAtlasKeep {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {r1 r2 : B → ι → H3ModQ → Prop}
    (himp : ∀ b i q, r2 b i q → r1 b i q)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x r1) :
    H1SlitProjectiveCalibrationAtlasV1 (α := α) O x r2 :=
  { C with cover := fun b i q hq => C.cover b i q (himp b i q hq) }

private lemma h4el_block1_flat_quant
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hPhiSh : ∀ i j, f1IsSheafLocalOpMap f1ConicSector
      {q ∈ f1ConicSector |
        (i.1 = j.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
        (i.2 = j.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}
      (flatPhiOp i j) (f1ContactSymplect (h4elFlatPhiY i j) (h4elFlatCY i j)))
    (hO_adm : IsIndependentOperatorObjectV2 0 O_flat)
    (hObar_adm : IsIndependentOperatorObjectV2 0 (conjOpTuple O_flat))
    (hJ_aff : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_flat) h4elFlatJAff)
    (hO_UOp : O_flat.UOp = fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ h4elFlatUY i})
    (hO_UY : O_flat.UY = h4elFlatUY)
    (hO_OY : O_flat.OY = h4elFlatOY)
    (hO_phiY : O_flat.phiY = h4elFlatPhiY) :
    let Obar := conjOpTuple O_flat
    let J_rev := conjCalibratedAffineHom h4elFlatJAff
    let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
    let k_flat : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym := fun σ τ P => flatPhiOp τ (σ.2, σ.1) (h4LinearBaseOp h4elSwapM P)
    h4c2cIsQuantizedOperatorArrow Obar O_flat 1 (fun _ => 1) id id J_rev 1 k_flat ∧
    (∀ σ : P1P1Chart, ∀ q ∈ O_flat.UOp σ, q ∈ opCompDtgt Obar O_flat J_rev (chartSwap σ) σ ∧
      opCompPhaseMap Obar J_rev (chartSwap σ) σ q = h4LinearBasePhase h4elSwapM q) ∧
    (∀ σ : P1P1Chart, O_flat.UOp σ ⊆ opRealDsqV2 O_flat h4elFlatJAff chartSwap σ) := by
  intro Obar J_rev chartSwap k_flat
  have hSwapPhi : ∀ σ τ y, h4elFlatPhiY (τ.2, τ.1) σ (h4elFlatSwapContact y) = h4elFlatSwapContact (h4elFlatPhiY τ (σ.2, σ.1) y) := fun σ τ y => by
    rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
    funext k; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> fin_cases k <;>
      simp [h4elFlatPhiY, h4elFlatPhi1, h4elFlatPhi2, h4elFlatSwapContact] <;> ring
  have hConjPhi : ∀ σ τ y, Obar.phiY σ τ y = h4elFlatPhiY σ τ y := fun σ τ y => by
    rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
    funext k; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> fin_cases k <;>
      simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, hO_phiY, h4elFlatPhiY, h4elFlatPhi1, h4elFlatPhi2, conjVec]
  have hSwapPhase : ∀ σ τ q, q ∈ opCompDtgt Obar O_flat J_rev σ τ →
      (q ∈ f1ConicSector ∧
        (τ.1 = σ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
        (τ.2 = σ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))) ∧
      f1ContactSymplect (h4elFlatPhiY τ (σ.2, σ.1)) (h4elFlatCY τ (σ.2, σ.1)) q ∈ f1ConicSector ∧
      opCompPhaseMap Obar J_rev σ τ q = h4LinearBasePhase h4elSwapM (f1ContactSymplect (h4elFlatPhiY τ (σ.2, σ.1)) (h4elFlatCY τ (σ.2, σ.1)) q) := by
    intro σ τ q hq
    have hU : q ∈ f1ConicSector ∧ ‖(f1PhaseToContact q) 1‖ < 2 ∧ ‖(f1PhaseToContact q) 4‖ < 2 := by
      have h := hq.1; rw [hO_UOp] at h; exact ⟨h.1, h.2.1, h.2.2⟩
    have hF : J_rev.fInv (τ, f1PhaseToContact q) = ((τ.2, τ.1), h4elFlatSwapContact (f1PhaseToContact q)) :=
      Prod.ext rfl (funext fun k => by fin_cases k <;> simp [J_rev, conjCalibratedAffineHom, conjAtlasPt, h4elFlatSwapContact, conjVec])
    have hIn : h4elFlatSwapContact (f1PhaseToContact q) ∈ h4elFlatOY (τ.2, τ.1) σ := by
      have h := hq.2.2.1
      change AtlasInChart Obar.OY (J_rev.fInv (τ, f1PhaseToContact q)) σ at h
      rw [hF] at h
      change conjVec (h4elFlatSwapContact (f1PhaseToContact q)) ∈ O_flat.OY (τ.2, τ.1) σ at h
      rw [hO_OY] at h
      simpa [h4elFlatOY, h4elFlatUY, conjVec] using h
    have h1_lt : τ.1 ≠ σ.2 → (1 / 2 : ℝ) < ‖q.1 1‖ := fun hne => by
      have h := hIn.2.2 (by simpa using hne); simpa [h4elFlatSwapContact, f1PhaseToContact] using h
    have h2_lt : τ.2 ≠ σ.1 → (1 / 2 : ℝ) < ‖q.1 2‖ := fun hne => by
      have h := hIn.2.1 (by simpa using hne); simpa [h4elFlatSwapContact, f1PhaseToContact] using h
    have hDom : q ∈ f1ConicSector ∧
        (τ.1 = σ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
        (τ.2 = σ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2)) :=
      ⟨hU.1, by by_cases h : τ.1 = σ.2; exact Or.inl h; exact Or.inr ⟨h1_lt h, by simpa [f1PhaseToContact] using hU.2.1⟩,
        by by_cases h : τ.2 = σ.1; exact Or.inl h; exact Or.inr ⟨h2_lt h, by simpa [f1PhaseToContact] using hU.2.2⟩⟩
    have hCY_ne : h4elFlatCY τ (σ.2, σ.1) (f1PhaseToContact q) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · split_ifs with h1; exact one_ne_zero
        exact inv_ne_zero (by simpa [f1PhaseToContact] using norm_pos_iff.mp (lt_trans (by norm_num) (h1_lt h1)))
      · split_ifs with h2; exact one_ne_zero
        exact inv_ne_zero (by simpa [f1PhaseToContact] using norm_pos_iff.mp (lt_trans (by norm_num) (h2_lt h2)))
    have hCoordEq : atlasCoord Obar.phiY (J_rev.fInv (τ, f1PhaseToContact q)) σ =
        h4elFlatSwapContact (h4elFlatPhiY τ (σ.2, σ.1) (f1PhaseToContact q)) := by
      rw [hF]; change Obar.phiY (τ.2, τ.1) σ (h4elFlatSwapContact (f1PhaseToContact q)) = _
      rw [hConjPhi, hSwapPhi]
    have hUnitEq : J_rev.unit σ τ (atlasCoord Obar.phiY (J_rev.fInv (τ, f1PhaseToContact q)) σ) =
        (h4elFlatCY τ (σ.2, σ.1) (f1PhaseToContact q))⁻¹ := by
      rw [hCoordEq]
      have hUconj : ∀ w, J_rev.unit σ τ w = h4elFlatCY σ (τ.2, τ.1) w := fun w => by
        rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
        cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp [J_rev, conjCalibratedAffineHom, h4elFlatCY, conjVec]
      rw [hUconj]
      rcases σ with ⟨a1, b1⟩; rcases τ with ⟨a2, b2⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
        simp [h4elFlatCY, h4elFlatSwapContact, h4elFlatPhiY, h4elFlatPhi1, h4elFlatPhi2, mul_comm]
    have hEqP : opCompPhaseMap Obar J_rev σ τ q =
        h4LinearBasePhase h4elSwapM (f1ContactSymplect (h4elFlatPhiY τ (σ.2, σ.1)) (h4elFlatCY τ (σ.2, σ.1)) q) := by
      unfold opCompPhaseMap f1ContactSymplect; dsimp only
      rw [hUnitEq, hCoordEq, h4el_swapPhase_apply]
      refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [f1ContactToPhase, h4elFlatSwapContact])
    exact ⟨hDom, by simp only [f1ContactSymplect, f1ContactToPhase, f1ConicSector, Set.mem_ofPred_eq, Matrix.cons_val_zero]; exact mul_ne_zero (inv_ne_zero hCY_ne) hU.1, hEqP⟩
  have hUbar_eq : ∀ i, Obar.UY i = J_rev.Vsrc i := fun i => by
    ext y; simp [Obar, J_rev, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjCalibratedAffineHom, conjAtlasSets, hO_UY]
  have hU_eq : ∀ i, O_flat.UY i = J_rev.Vtgt i := fun i => by
    ext y; simp [J_rev, conjCalibratedAffineHom, conjAtlasSets, hO_UY, h4elFlatUY, conjVec]
  have hQuant_flat : h4c2cIsQuantizedOperatorArrow Obar O_flat 1 (fun _ => 1) id id J_rev 1 k_flat := by
    have hAbar := (h4el_calObj hObar_adm).1.1; have hA := (h4el_calObj hO_adm).1.1
    refine ⟨h4el_comp_to_physArrow hJ_aff.2.1,
      fun _ _ _ i hi => hUbar_eq i ▸ h4el_atlasCoord_mem_U hAbar hi,
      fun _ _ _ j hj => hU_eq j ▸ h4el_atlasCoord_mem_U hA hj,
      fun i1 i2 y y' _ hS => by
        have hU : Obar.phiY i1 i2 y ∈ Obar.UY i2 := h4el_atlasCoord_mem_U hAbar hS.1
        have hEq : Obar.phiY i1 i2 y = y' := hS.2
        rw [hEq, hUbar_eq i2] at hU; exact hU,
      fun i _ _ hq => hUbar_eq i ▸ h4el_atlasCoord_mem_U hAbar hq.2.2.1,
      fun σ τ => ?_⟩
    have hSwapSh := (hB2a.1.1 h4elSwapA 1 1 h4el_swapA_det one_ne_zero one_ne_zero).1; rw [h4el_swapM_block] at hSwapSh
    have hComp := h4el_sheaf_comp hB2a f1ConicSector f1ConicSector (opCompDtgt Obar O_flat J_rev σ τ)
      (h4LinearBaseOp h4elSwapM) (flatPhiOp τ (σ.2, σ.1)) (h4LinearBasePhase h4elSwapM) (f1ContactSymplect (h4elFlatPhiY τ (σ.2, σ.1)) (h4elFlatCY τ (σ.2, σ.1)))
      (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (fun _ h _ hc => mul_ne_zero hc h)
      (by have hEq : h4LinearBasePhase h4elSwapM = fun q => (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := funext h4el_swapPhase_apply
          rw [hEq]
          exact ((continuous_pi fun k' => by
              fin_cases k'
              · change Continuous fun q : F1PhasePt => q.1 0; exact (continuous_apply 0).comp continuous_fst
              · change Continuous fun q : F1PhasePt => q.1 2; exact (continuous_apply 2).comp continuous_fst
              · change Continuous fun q : F1PhasePt => q.1 1; exact (continuous_apply 1).comp continuous_fst).prodMk
            (continuous_pi fun k' => by
              fin_cases k'
              · change Continuous fun q : F1PhasePt => q.2 0; exact (continuous_apply 0).comp continuous_snd
              · change Continuous fun q : F1PhasePt => q.2 2; exact (continuous_apply 2).comp continuous_snd
              · change Continuous fun q : F1PhasePt => q.2 1; exact (continuous_apply 1).comp continuous_snd)).continuousOn)
      (fun q _ c hc => by rw [h4el_swapPhase_apply, h4el_swapPhase_apply]; exact Prod.ext rfl (funext fun k' => by fin_cases k' <;> simp [Pi.smul_apply, smul_eq_mul]))
      (fun q hq => (hSwapPhase σ τ q hq).2.1)
      hSwapSh (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hM => hPhiSh τ (σ.2, σ.1) Vs Vt hVso hVsc hVs hVto hVtc (fun q hq => (hSwapPhase σ τ q (hVt hq)).1) hM)
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hM
    have hM' : Set.MapsTo (fun q => h4LinearBasePhase h4elSwapM (f1ContactSymplect (h4elFlatPhiY τ (σ.2, σ.1)) (h4elFlatCY τ (σ.2, σ.1)) q)) Vt Vs :=
      fun q hq => by dsimp only; rw [← (hSwapPhase σ τ q (hVt hq)).2.2]; exact hM hq
    have hC := hComp Vs Vt hVso hVsc (hVs.trans (hObar_adm.2.2.2.2.1 σ).1) hVto hVtc hVt hM'
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1,
      fun m P hP => ⟨(hC.2.2.2.2.1 m P hP).1,
        fun q hq => ((hC.2.2.2.2.1 m P hP).2 q hq).trans (by dsimp only; rw [(hSwapPhase σ τ q (hVt hq)).2.2])⟩,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  have hFlatDtgt : ∀ σ : P1P1Chart, ∀ q ∈ O_flat.UOp σ, q ∈ opCompDtgt Obar O_flat J_rev (chartSwap σ) σ ∧
      opCompPhaseMap Obar J_rev (chartSwap σ) σ q = h4LinearBasePhase h4elSwapM q := by
    intro σ q hq
    have hU : q ∈ f1ConicSector ∧ ‖(f1PhaseToContact q) 1‖ < 2 ∧ ‖(f1PhaseToContact q) 4‖ < 2 := by
      have h := hq; rw [hO_UOp] at h; exact ⟨h.1, h.2.1, h.2.2⟩
    have hSwapIn : h4elFlatSwapContact (f1PhaseToContact q) ∈ h4elFlatUY (chartSwap σ) := ⟨hU.2.2, hU.2.1⟩
    have hF : J_rev.fInv (σ, f1PhaseToContact q) = (chartSwap σ, h4elFlatSwapContact (f1PhaseToContact q)) :=
      Prod.ext rfl (funext fun k => by fin_cases k <;> simp [J_rev, conjCalibratedAffineHom, conjAtlasPt, h4elFlatSwapContact, conjVec])
    have hDt : q ∈ opCompDtgt Obar O_flat J_rev (chartSwap σ) σ := by
      refine ⟨hq, ?_, ?_, ?_⟩
      · change conjVec (f1PhaseToContact q) ∈ h4elFlatUY σ
        simpa [h4elFlatUY, conjVec] using hU.2
      · rw [hF]; change conjVec (h4elFlatSwapContact (f1PhaseToContact q)) ∈ O_flat.OY (chartSwap σ) (chartSwap σ)
        rw [hO_OY]; simpa [h4elFlatOY, h4elFlatUY, conjVec] using hSwapIn
      · have hEq : opCompPhaseMap Obar J_rev (chartSwap σ) σ q = h4LinearBasePhase h4elSwapM q := by
          have hPhiId0 : atlasCoord Obar.phiY (J_rev.fInv (σ, f1PhaseToContact q)) (chartSwap σ) = h4elFlatSwapContact (f1PhaseToContact q) := by
            rw [hF]; change Obar.phiY (chartSwap σ) (chartSwap σ) (h4elFlatSwapContact (f1PhaseToContact q)) = _
            rw [hConjPhi]; simp [h4elFlatPhiY]
          have hU1 : J_rev.unit (chartSwap σ) σ (h4elFlatSwapContact (f1PhaseToContact q)) = 1 := by
            simp [J_rev, conjCalibratedAffineHom, h4elFlatCY, chartSwap]
          unfold opCompPhaseMap; dsimp only
          rw [hPhiId0, hU1, one_mul, h4el_swapPhase_apply]
          have hq20 : q.2 0 ≠ 0 := hU.1
          refine Prod.ext (funext fun k => by fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, h4elFlatSwapContact])
            (funext fun k => by
              fin_cases k
              · simp [f1ContactToPhase, f1PhaseToContact, h4elFlatSwapContact]
              · simp [f1ContactToPhase, f1PhaseToContact, h4elFlatSwapContact, mul_div_cancel₀ _ hq20]
              · simp [f1ContactToPhase, f1PhaseToContact, h4elFlatSwapContact, mul_div_cancel₀ _ hq20])
        rw [hEq]; change g5ConjPhasePt (h4LinearBasePhase h4elSwapM q) ∈ O_flat.UOp (chartSwap σ)
        rw [hO_UOp]
        refine ⟨by simpa [f1ConicSector, g5ConjPhasePt, h4el_swapPhase_apply, conjVec] using hU.1, ?_, ?_⟩
        · simpa [g5ConjPhasePt, h4el_swapPhase_apply, f1PhaseToContact, conjVec] using hU.2.2
        · simpa [g5ConjPhasePt, h4el_swapPhase_apply, f1PhaseToContact, conjVec] using hU.2.1
    exact ⟨hDt, by simpa [chartSwap, h4elFlatPhiY, h4elFlatCY, f1ContactSymplect, h4el_contactToPhase_phaseToContact hU.1] using (hSwapPhase (chartSwap σ) σ q hDt).2.2⟩
  have hUOp_sub_Dsq : ∀ σ : P1P1Chart, O_flat.UOp σ ⊆ opRealDsqV2 O_flat h4elFlatJAff chartSwap σ := fun σ =>
    interior_maximal (fun q hq => by
      obtain ⟨hDt1, hEq1⟩ := hFlatDtgt σ q hq
      have hq' : g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap σ) σ q) ∈ O_flat.UOp (chartSwap σ) := by
        rw [hEq1, hO_UOp]; have hU : q ∈ f1ConicSector ∧ ‖(f1PhaseToContact q) 1‖ < 2 ∧ ‖(f1PhaseToContact q) 4‖ < 2 := by
          have h := hq; rw [hO_UOp] at h; exact ⟨h.1, h.2.1, h.2.2⟩
        refine ⟨by simpa [f1ConicSector, g5ConjPhasePt, h4el_swapPhase_apply, conjVec] using hU.1, ?_, ?_⟩
        · simpa [g5ConjPhasePt, h4el_swapPhase_apply, f1PhaseToContact, conjVec] using hU.2.2
        · simpa [g5ConjPhasePt, h4el_swapPhase_apply, f1PhaseToContact, conjVec] using hU.2.1
      obtain ⟨hDt2, hEq2⟩ := hFlatDtgt (chartSwap σ) _ hq'
      have hSw : chartSwap (chartSwap σ) = σ := rfl
      refine ⟨hDt1, hSw ▸ hDt2, ?_⟩
      change opCompPhaseMap Obar J_rev σ (chartSwap σ) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap σ) σ q)) = g5ConjPhasePt q
      have hEq2' : opCompPhaseMap Obar J_rev σ (chartSwap σ) (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap σ) σ q)) =
          h4LinearBasePhase h4elSwapM (g5ConjPhasePt (opCompPhaseMap Obar J_rev (chartSwap σ) σ q)) := hSw ▸ hEq2
      rw [hEq2', hEq1]; refine Prod.ext ?_ ?_ <;> (funext k; fin_cases k <;> simp [g5ConjPhasePt, h4el_swapPhase_apply, conjVec])) (hO_adm.1.1 σ).1
  exact ⟨hQuant_flat, hFlatDtgt, hUOp_sub_Dsq⟩

private lemma h4el_block1_flat_cov
    (hFlat1 : T_h_4b2d1_flat_cal_aff_v1)
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hO_adm : IsIndependentOperatorObjectV2 0 O_flat)
    (hObar_adm : IsIndependentOperatorObjectV2 0 (conjOpTuple O_flat))
    (hJ_aff : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_flat) h4elFlatJAff)
    (hO_UOp : O_flat.UOp = fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ h4elFlatUY i})
    (hO_OY : O_flat.OY = h4elFlatOY)
    (hO_phiY : O_flat.phiY = h4elFlatPhiY)
    (hO_Q : O_flat.Q = h4elFlatQ)
    (hO_modPatch : O_flat.modPatch = id)
    (hO_modDom : O_flat.modDom = fun _ _ => {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0})
    (hFlatDtgt : ∀ σ : P1P1Chart, ∀ q ∈ O_flat.UOp σ, q ∈ opCompDtgt (conjOpTuple O_flat) O_flat (conjCalibratedAffineHom h4elFlatJAff) (σ.2, σ.1) σ ∧
      opCompPhaseMap (conjOpTuple O_flat) (conjCalibratedAffineHom h4elFlatJAff) (σ.2, σ.1) σ q = h4LinearBasePhase h4elSwapM q)
    (hUOp_sub_Dsq : ∀ σ : P1P1Chart, O_flat.UOp σ ⊆ opRealDsqV2 O_flat h4elFlatJAff (fun p => (p.2, p.1)) σ) :
    let Obar := conjOpTuple O_flat
    let J_rev := conjCalibratedAffineHom h4elFlatJAff
    let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      ∃ i : P1P1Chart, AtlasInChart O_flat.OY (O_flat.Q 0 ab1 ab2 z) i ∧
        f1ContactToPhase (atlasCoord O_flat.phiY (O_flat.Q 0 ab1 ab2 z) i) t ∈ opRealDsqV2 O_flat h4elFlatJAff chartSwap i) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : P1P1Chart,
      let σ := O_flat.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O_flat J_rev 0 i (chartSwap i)) := by
  intro Obar J_rev chartSwap
  have hFlatSkyIn := hFlat1.2.2.2.2.2.1
  have hFlatSkyCoord := hFlat1.2.2.2.2.2.2.1
  have hBase0 : J_rev.base 0 = 0 := hJ_aff.2.1.2.1
  constructor
  · intro ab1 ab2 z t ht
    let σ : P1P1Chart := (if ‖z.1‖ ≤ 1 then ab1 else !ab1, if ‖z.2‖ ≤ 1 then ab2 else !ab2)
    have hIn : AtlasInChart O_flat.OY (O_flat.Q 0 ab1 ab2 z) σ := by
      rw [hO_OY, hO_Q, hFlatSkyIn]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · by_cases h1 : ‖z.1‖ ≤ 1
        · exfalso; exact h (by simp [σ, h1])
        · linarith [not_le.mp h1]
      · by_cases h1 : ‖z.1‖ ≤ 1
        · linarith
        · exfalso; cases ab1 <;> simp [σ, h1] at h
      · by_cases h2 : ‖z.2‖ ≤ 1
        · exfalso; exact h (by simp [σ, h2])
        · linarith [not_le.mp h2]
      · by_cases h2 : ‖z.2‖ ≤ 1
        · linarith
        · exfalso; cases ab2 <;> simp [σ, h2] at h
    refine ⟨σ, hIn, hUOp_sub_Dsq σ ?_⟩
    have hC := hFlatSkyCoord 0 ab1 ab2 z σ (by rw [hO_OY, hO_Q] at hIn; exact hIn)
    change atlasCoord h4elFlatPhiY (h4elFlatQ 0 ab1 ab2 z) σ = _ at hC
    have hNorm1 : ‖(p1p1Coord (ab1, ab2) σ z).1‖ < 2 := by
      by_cases h1 : ‖z.1‖ ≤ 1
      · simp [p1p1Coord, p1FactorCoord, σ, h1]; linarith
      · have hgt : 1 < ‖z.1‖ := not_le.mp h1
        have hne : ab1 ≠ σ.1 := by cases ab1 <;> simp [σ, h1]
        simp only [p1p1Coord, p1FactorCoord, hne, ↓reduceIte, norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ hgt) (by norm_num)
    have hNorm2 : ‖(p1p1Coord (ab1, ab2) σ z).2‖ < 2 := by
      by_cases h2 : ‖z.2‖ ≤ 1
      · simp [p1p1Coord, p1FactorCoord, σ, h2]; linarith
      · have hgt : 1 < ‖z.2‖ := not_le.mp h2
        have hne : ab2 ≠ σ.2 := by cases ab2 <;> simp [σ, h2]
        simp only [p1p1Coord, p1FactorCoord, hne, ↓reduceIte, norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ hgt) (by norm_num)
    rw [hO_UOp, hO_phiY, hO_Q]; change f1ContactToPhase (atlasCoord h4elFlatPhiY (h4elFlatQ 0 ab1 ab2 z) σ) t ∈ _
    rw [hC]
    refine ⟨by simpa [f1ConicSector, f1ContactToPhase] using ht, ?_, ?_⟩
    · simpa [f1PhaseToContact, f1ContactToPhase, ht] using hNorm1
    · simpa [f1PhaseToContact, f1ContactToPhase, ht] using hNorm2
  · intro ab1 ab2 z
    let σ : P1P1Chart := (if ‖z.1‖ ≤ 1 then ab1 else !ab1, if ‖z.2‖ ≤ 1 then ab2 else !ab2)
    let i : P1P1Chart := chartSwap σ
    have hNorm1 : ‖(p1p1Coord (ab1, ab2) σ z).1‖ < 2 := by
      by_cases h1 : ‖z.1‖ ≤ 1
      · simp [p1p1Coord, p1FactorCoord, σ, h1]; linarith
      · have hgt : 1 < ‖z.1‖ := not_le.mp h1
        have hne : ab1 ≠ σ.1 := by cases ab1 <;> simp [σ, h1]
        simp only [p1p1Coord, p1FactorCoord, hne, ↓reduceIte, norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ hgt) (by norm_num)
    have hNorm2 : ‖(p1p1Coord (ab1, ab2) σ z).2‖ < 2 := by
      by_cases h2 : ‖z.2‖ ≤ 1
      · simp [p1p1Coord, p1FactorCoord, σ, h2]; linarith
      · have hgt : 1 < ‖z.2‖ := not_le.mp h2
        have hne : ab2 ≠ σ.2 := by cases ab2 <;> simp [σ, h2]
        simp only [p1p1Coord, p1FactorCoord, hne, ↓reduceIte, norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ hgt) (by norm_num)
    have hMod : (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ O_flat.modDom 0 σ := by
      rw [hO_modDom]; exact ⟨hNorm1, hNorm2, one_ne_zero⟩
    have hIn : AtlasInChart O_flat.OY (O_flat.Q 0 σ.1 σ.2 (p1p1Coord (ab1, ab2) σ z)) σ := by
      have h := ((h4el_modAt0 hO_adm).2.1 σ _ 1).mp hMod |>.2; rwa [hO_modPatch] at h
    have hUOp : f1ContactToPhase (atlasCoord O_flat.phiY (O_flat.Q 0 σ.1 σ.2 (p1p1Coord (ab1, ab2) σ z)) σ) 1 ∈ O_flat.UOp σ := by
      have h := (h4el_modAt0 hO_adm).2.2.1 σ _ hMod; rwa [hO_modPatch] at h
    have hDt : f1ContactToPhase (atlasCoord O_flat.phiY (O_flat.Q 0 σ.1 σ.2 (p1p1Coord (ab1, ab2) σ z)) σ) 1 ∈ opCompDtgt Obar O_flat J_rev i (chartSwap i) :=
      (hFlatDtgt σ _ hUOp).1
    refine ⟨i, fun h1 => ?_, fun h2 => ?_, ?_⟩
    · by_cases h : ‖z.1‖ ≤ 1
      · exfalso; exact h1 (by simp [i, chartSwap, σ, hO_modPatch, h])
      · exact norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h))
    · by_cases h : ‖z.2‖ ≤ 1
      · exfalso; exact h2 (by simp [i, chartSwap, σ, hO_modPatch, h])
      · exact norm_pos_iff.mp (lt_trans zero_lt_one (not_le.mp h))
    · set q0 := p1p1Coord (ab1, ab2) σ z
      have hMod_s : (q0, (1 : ℂ)) ∈ Obar.modDom 0 i := by
        simp only [Obar, conjOpTuple, opConjModDom, conjAngular, hO_modDom, Set.mem_ofPred_eq, norm_star, star_one]
        exact ⟨hNorm2, hNorm1, one_ne_zero⟩
      have hIn_s : AtlasInChart Obar.OY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i :=
        ((h4el_modAt0 hObar_adm).2.1 i q0 1).mp hMod_s |>.2
      have hYs : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i = ![0, q0.2, 0, 0, q0.1] := by
        have hIn_c : AtlasInChart O_flat.OY (O_flat.Q 0 i.1 i.2 (conjAngular q0)) i := by
          simpa [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, hO_OY, hO_Q, hO_modPatch, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hIn_s
        have hC := hFlatSkyCoord 0 i.1 i.2 (conjAngular q0) i (by rw [hO_OY, hO_Q] at hIn_c; exact hIn_c)
        change atlasCoord h4elFlatPhiY (h4elFlatQ 0 i.1 i.2 (conjAngular q0)) i = _ at hC
        have hEqQ : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i =
            conjVec (atlasCoord O_flat.phiY (O_flat.Q 0 i.1 i.2 (conjAngular q0)) i) := by
          simp [Obar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, h4el_sigma_zero, hO_phiY, hO_Q, hO_modPatch, atlasCoord, conjAtlasPt, h4el_conjVec_invol]
        rw [hEqQ, hO_phiY, hO_Q, hC]
        funext k; fin_cases k <;> simp [conjVec, conjAngular, p1p1Coord, p1FactorCoord, rayKodModel]
      have hYt : atlasCoord O_flat.phiY (O_flat.Q 0 σ.1 σ.2 q0) σ = ![0, q0.1, 0, 0, q0.2] := by
        have hC := hFlatSkyCoord 0 σ.1 σ.2 q0 σ (by rw [hO_OY, hO_Q] at hIn; exact hIn)
        change atlasCoord h4elFlatPhiY (h4elFlatQ 0 σ.1 σ.2 q0) σ = _ at hC
        rw [hO_phiY, hO_Q]; simpa [p1p1Coord, p1FactorCoord, rayKodModel] using hC
      have hVsrc_s : atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i ∈ J_rev.Vsrc i := by
        rw [hYs]; simp [J_rev, conjCalibratedAffineHom, conjAtlasSets, h4elFlatUY, conjVec, hNorm1, hNorm2]
      have hF_img : J_rev.f (i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i) =
          (σ, atlasCoord O_flat.phiY (O_flat.Q 0 σ.1 σ.2 q0) σ) := by
        rw [hYs, hYt]; refine Prod.ext (by simp [J_rev, conjCalibratedAffineHom, conjAtlasPt, i, chartSwap]) ?_
        funext k; fin_cases k <;> simp [J_rev, conjCalibratedAffineHom, conjAtlasPt, h4elFlatSwapContact, conjVec]
      have hIn_f : AtlasInChart O_flat.OY (J_rev.f (i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i)) (chartSwap i) := by
        rw [hF_img, hYt]; simpa [i, chartSwap, hO_OY, h4elFlatOY, AtlasInChart, h4elFlatUY] using ⟨hNorm1, hNorm2⟩
      have hCoord_f : atlasCoord O_flat.phiY (J_rev.f (i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i)) (chartSwap i) =
          atlasCoord O_flat.phiY (O_flat.Q 0 σ.1 σ.2 q0) σ := by
        rw [hF_img]; change O_flat.phiY σ (chartSwap i) _ = _; simp [i, chartSwap, hO_phiY, h4elFlatPhiY]
      have hUnit1 : J_rev.unit i (chartSwap i) (atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i) = 1 := by
        simp [J_rev, conjCalibratedAffineHom, h4elFlatCY, i, chartSwap]
      have hSame_f : AtlasSame O_flat.OY O_flat.phiY (J_rev.f (i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i))
          (O_flat.Q 0 σ.1 σ.2 q0) := by
        rw [hF_img]
        have hA := (h4el_calObj hO_adm).1.1
        have h1 : O_flat.phiY (O_flat.Q 0 σ.1 σ.2 q0).1 σ (O_flat.Q 0 σ.1 σ.2 q0).2 ∈ O_flat.OY σ (O_flat.Q 0 σ.1 σ.2 q0).1 :=
          hA.2.2.2.2.1 _ _ hIn
        exact ⟨h1, hA.2.2.2.2.2.1 _ _ _ hIn⟩
      refine ⟨⟨by simpa [hBase0, i, chartSwap, hO_modPatch] using hMod, by simpa [hBase0, i, chartSwap, hO_modPatch] using hIn,
          by simpa [hBase0, i, chartSwap, hO_modPatch] using hDt⟩,
        q0, ⟨hMod_s, hIn_s, hVsrc_s, hIn_f, by simpa [hCoord_f, hUnit1, i, chartSwap] using hDt⟩,
        ⟨(i, atlasCoord Obar.phiY (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q0) i), h4el_atlasSame_chart (phiA := Obar.phiY) hIn_s, hVsrc_s,
          by simpa [hBase0, i, chartSwap, hO_modPatch] using hSame_f⟩⟩

private lemma h4el_block1_flat
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hModSqThm : T_h_4c2d_real_mod_square_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hAssem : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hOvU : T_h_4c2c_independent_actual_overlap_units_v1)
    (hCov : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hFlat2 : T_h_4b2d2_flat_op_obj_v1)
    (hFlat1 : T_h_4b2d1_flat_cal_aff_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hGenCoord : T_h_1_generated_root_germ_coordinate_v1) :
    (∃ (O_flat : IndependentOperatorTuple P1P1Chart)
      (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart)
      (JOp : P1P1Chart → F1ZSym → F1ZSym)
      (TOp : P1P1Chart → P1P1Chart → F1ZSym)
      (ZOp : P1P1Chart → F1ZSym)
      (jMod : P1P1Chart → OpModSec → OpModSec)
      (comp_flat : OpPhysicalComparison P1P1Chart P1P1Chart),
      let Obar := conjOpTuple O_flat
      let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
      let keep : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_flat.modDom 0 i
      let keepBar : MPt → P1P1Chart → H3ModQ → Prop := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Obar.modDom 0 i
      ∃ (Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => Obar) (fun _ => (0 : MPt)) keepBar)
        (C_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => O_flat) (fun _ => (conjCalibratedAffineHom J_aff).base 0) keep),
        (conjCalibratedAffineHom J_aff).base 0 = 0 ∧
        IsIndependentOperatorObjectV2 0 O_flat ∧ IsIndependentOperatorObjectV2 0 Obar ∧
        h4RootSliceStandardAtV1 Cbar_flat ∧ h4RootSliceStandardAtV1 C_flat ∧
        (∀ a : P1P1Chart, Cbar_flat.index a = a ∧ C_flat.index a = a ∧ Cbar_flat.X a = Set.univ ∧ C_flat.X a = Set.univ ∧
          Cbar_flat.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_flat.V a}) ∧
        Cbar_flat.flat 0 ((false, false), false) f1CalibratedConePt = Obar.coneFrame 0 ∧
        C_flat.flat 0 ((false, false), false) f1CalibratedConePt = O_flat.coneFrame 0 ∧
        (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar_flat.flat 0 I z = star (C_flat.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
        (∀ (a : P1P1Chart) (q : H3ModQ), (Cbar_flat.line a).frame.line (0, q) 1 = star ((C_flat.line a).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
        (∀ (a : P1P1Chart) (s : MPt) (v : OpModSec), Cbar_flat.standard a s v = opModSecConj (C_flat.standard a 0 (opModSecConj v))) ∧
        IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp jMod Cbar_flat C_flat ∧
        comp_flat.affHom = conjCalibratedAffineHom J_aff ∧ comp_flat.spin = 1 ∧
        (∀ i, comp_flat.kOp i (chartSwap i) = JOp i ∧ comp_flat.FMod i (chartSwap i) = jMod i) ∧
        (∀ i j, comp_flat.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
        (∀ h_eq : comp_flat.affHom.base 0 = (conjCalibratedAffineHom J_aff).base 0,
          IsRootedOpPhysicalComparisonV1 Obar O_flat 1 (fun _ => 1) id id comp_flat Cbar_flat (h_eq.symm ▸ C_flat)) ∧
        (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 O_flat J_aff chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar_flat C_flat)) := by
  obtain ⟨flatPhiOp, O_flat, C0_flat, hPhiSh, hO_adm, hJ_aff, hO_UOp, hO_UY, hO_OY, hO_phiY, hO_Q, hO_modPatch, hO_modDom, hO_coneFrame,
    hC0_std, hC0_idx, hC0_flat1, hC0_stdId⟩ := h4el_block1_flat_C0 hFlat2 hFlat1 hB2a hGenCoord
  let Obar := conjOpTuple O_flat; let J_rev := conjCalibratedAffineHom h4elFlatJAff
  let chartSwap : P1P1Chart → P1P1Chart := fun p => (p.2, p.1)
  let k_flat : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym := fun σ τ P => flatPhiOp τ (σ.2, σ.1) (h4LinearBaseOp h4elSwapM P)
  have hObar_adm : IsIndependentOperatorObjectV2 (0 : ℂ) Obar := by simpa using hConj.1 hO_adm
  have hBase0 : J_rev.base 0 = 0 := hJ_aff.2.1.2.1
  obtain ⟨Cbar_flat0, hCbar_std, hCbar_idx, hCbar_flat_conj, hCbar_flat0, hCbar_line, hCbar_std_eq, hCbar_read⟩ :=
    hConj.2 C0_flat hC0_std (fun a => (hC0_idx a).2.1.symm ▸ Set.mem_univ _)
  let Cbar_flat : H1SlitProjectiveCalibrationAtlasV1 (α := P1P1Chart) (fun _ => Obar) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Obar.modDom 0 i) :=
    h4el_castAtlasKeep (fun _ i q hq => by simpa [Obar, conjOpTuple, opConjModDom, conjAngular, h4el_sigma_zero] using hq) Cbar_flat0
  obtain ⟨hQuant_flat, hFlatDtgt, hUOp_sub_Dsq⟩ :=
    h4el_block1_flat_quant hB2a hPhiSh hO_adm hObar_adm hJ_aff hO_UOp hO_UY hO_OY hO_phiY
  obtain ⟨TOp_full_flat, hOv_flat⟩ := hOvU 0 P1P1Chart P1P1Chart Obar O_flat 1 (fun _ => 1) id id J_rev 1 k_flat hObar_adm hO_adm hQuant_flat
  obtain ⟨hDsqCov, hPairCov⟩ :=
    h4el_block1_flat_cov hFlat1 hO_adm hObar_adm hJ_aff hO_UOp hO_OY hO_phiY hO_Q hO_modPatch hO_modDom hFlatDtgt hUOp_sub_Dsq
  obtain ⟨ZOp, jMod, comp_flat, hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩ :=
    h4el_assemble_rooted_real hModSqThm hSlitProp hAssem hGlue hCov hO_adm hObar_adm hJ_aff (fun ⟨_, _⟩ => rfl)
      hQuant_flat hOv_flat Cbar_flat C0_flat hCbar_std hC0_std
      (hCbar_flat0 (by rw [hC0_flat1, hO_coneFrame])) (by rw [hC0_flat1, hO_coneFrame]) hCbar_flat_conj hCbar_read
      (fun a => ⟨(hCbar_idx a).1, (hCbar_idx a).2.1, (hC0_idx a).2.1, (hCbar_idx a).2.2⟩)
      hDsqCov hPairCov
  have hCastC0 : ∀ (x0 : MPt) (hx : x0 = 0),
      let C' := h4el_castAtlasBase hx.symm C0_flat
      h4RootSliceStandardAtV1 C' ∧
      (∀ a, C'.index a = a ∧ C'.X a = Set.univ ∧ C'.V a = h4elVflat) ∧
      C'.flat 0 ((false, false), false) f1CalibratedConePt = 1 ∧
      (∀ I z, C'.flat 0 I z = C0_flat.flat 0 I z) ∧
      (∀ a q, (C'.line a).frame.line (0, q) 1 = (C0_flat.line a).frame.line (0, q) 1) ∧
      (∀ a s v, C'.standard a s v = C0_flat.standard a 0 v) := by
    rintro _ rfl; exact ⟨hC0_std, hC0_idx, hC0_flat1 _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by rw [hC0_stdId, hC0_stdId]⟩
  have hC0F := hCastC0 (J_rev.base 0) hBase0
  refine ⟨O_flat, h4elFlatJAff, fun i => k_flat i (chartSwap i), fun i j => TOp_full_flat i j (chartSwap i) (chartSwap j), ZOp, jMod, comp_flat,
    Cbar_flat, h4el_castAtlasBase hBase0.symm C0_flat, hBase0, hO_adm, hObar_adm, hCbar_std, hC0F.1,
    fun a => ⟨(hCbar_idx a).1.trans (hC0_idx a).1, (hC0F.2.1 a).1, (hCbar_idx a).2.1, (hC0F.2.1 a).2.1, by rw [(hC0F.2.1 a).2.2, ← (hC0_idx a).2.2]; exact (hCbar_idx a).2.2⟩,
    hCbar_flat0 (by rw [hC0_flat1, hO_coneFrame]), by rw [hC0F.2.2.1, hO_coneFrame],
    fun I z => by rw [hC0F.2.2.2.1]; exact hCbar_flat_conj I z,
    fun a q => by rw [hC0F.2.2.2.2.1]; exact hCbar_line a q,
    fun a s v => by rw [hC0F.2.2.2.2.2]; exact hCbar_std_eq a s v,
    hReal, hAff, hSpin, hKF, hT, hComp, hScale⟩

end FlatInhabitation

theorem S_h_4c2d_conj_atlas_and_flat_real_v1_v1
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hModSqThm : T_h_4c2d_real_mod_square_v1)
    (hSlitProp : T_h_4c2c_rooted_slit_propagation_and_scaling_v1)
    (hAssem : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hGlue : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hOvU : T_h_4c2c_independent_actual_overlap_units_v1)
    (hCov : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    (hFlat2 : T_h_4b2d2_flat_op_obj_v1)
    (hFlat1 : T_h_4b2d1_flat_cal_aff_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hGenCoord : T_h_1_generated_root_germ_coordinate_v1) :
    T_h_4c2d_conj_atlas_and_flat_real_v1 := by
  refine ⟨hConj.1, hConj.2, ?_,
    h4el_block1_flat hConj hModSqThm hSlitProp hAssem hGlue hOvU hCov hFlat2 hFlat1 hB2a hGenCoord⟩
  intro Λ ι γ _ _ O J_aff chartSwap k TOp_full Cbar C0 C hO hObar hJ hSwap hQuant hOv
    hCbar_std hC0_std hCC0 hCbar_flat hC0_flat hC_conj_flat hC_conj_read hC_idx hDsqCov hPairCov
  have hCeq : h4el_castAtlasBase (hJ.2.1.2.1 : (conjCalibratedAffineHom J_aff).base 0 = 0).symm C0 = C := hCC0 hJ.2.1.2.1
  subst hCeq
  exact h4el_assemble_rooted_real hModSqThm hSlitProp hAssem hGlue hCov hO hObar hJ hSwap hQuant hOv
    Cbar C0 hCbar_std hC0_std hCbar_flat hC0_flat hC_conj_flat hC_conj_read hC_idx hDsqCov hPairCov

end ProjectiveTwistorEinsteinGerms.Cards
