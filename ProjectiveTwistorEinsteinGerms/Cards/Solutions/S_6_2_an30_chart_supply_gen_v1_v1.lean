module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an30_chart_supply_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an30_selection_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an12_readout_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an12_sky_target_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an24_contact_radius_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_overlap_gap_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

/-!
# Proof card: chart-side supply with domain margins and uniform evaluation ball (Section 6.2, AN30)

Proves `T_6_2_an30_chart_supply_v2` (`AN30ChartSupply`) from `T_6_2_an30_selection_v2`,
`T_6_2_an12_readout_v2`, `T_6_2_an12_sky_target_v2`, `T_6_2_an24_contact_radius_v2`,
`T_6_2_an26_overlap_gap`, and `T_6_2_moser_overlap_atlas_same`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1247, L1249–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

private theorem an30c_launchTube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem an30c_launchCompactModelSky_mem_tube {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {z : P9Pt} (hz : CompactModelSky z) : z ∈ k5Tube δ R := by
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz
  refine ⟨?_, ?_, ?_, h2.trans_lt hR, h4.trans_lt hR⟩
  · rw [h0, norm_zero]
    exact hδ
  · rw [h1, norm_zero]
    exact hδ
  · rw [h3, norm_zero]
    exact hδ

private theorem an30c_launchMoserFields_forward {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (i : K5Chart) (z : P9Pt) :
    storedMoser (launchMoserFields M J μ φ₀ rest p) i false z = M i (p, z) := by
  funext q
  rfl

private theorem an30c_launchMoserFields_inverse {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (i : K5Chart) (w : P9Pt) :
    storedMoser (launchMoserFields M J μ φ₀ rest p) i true w = J i (p, w) := by
  funext q
  rfl

section GraphHelpers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
  {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ}
  {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}

private theorem an30c_rawReads (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) (hz : z ∈ charts.rawGraphDomain) :
    (z.1, z.2.1, charts.rawAngle i z) ∈ materialSkyDomain Ω R ∧
      (z.1, charts.rawPhysicalHit i z) ∈ (charts.moser i).target ∧
      (z.1, charts.rawNormalizedHit i z) ∈ O i ∧
      M i (z.1, charts.rawNormalizedHit i z) = charts.rawPhysicalHit i z ∧
      (charts.rawNormalizedHit i z 2, charts.rawNormalizedHit i z 4) = (z.2.2 0, z.2.2 1) :=
  (charts.chart i).readsHit z.1 (charts.baseWithin i hz.1) z.2.1
    (charts.pointsWithin i hz.2.1) (z.2.2 0, z.2.2 1) (charts.anglesWithin i hz.2.2)

private theorem an30c_rawAngle_analytic (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (i : K5Chart) :
    AnalyticOnNhd ℂ (charts.rawAngle i) charts.rawGraphDomain := by
  intro z hz
  let r := fun w : MaterialGraphInput E => (w.1, w.2.1, (w.2.2 0, w.2.2 1))
  have ax : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.1) z :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have aq : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.2) z :=
    analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
  have c (j : Fin 2) : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.2 j) z :=
    analyticAt_pi_iff.mp aq j
  exact ((charts.chart i).analytic (r z) ⟨charts.baseWithin i hz.1, charts.pointsWithin i hz.2.1,
    charts.anglesWithin i hz.2.2⟩).comp (f := r) (analyticAt_fst.prod (ax.prod ((c 0).prod (c 1))))

private theorem an30c_rawNormalizedHit_analytic (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (i : K5Chart)
    (joint : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R)) :
    AnalyticOnNhd ℂ (charts.rawNormalizedHit i) charts.rawGraphDomain := by
  intro z hz
  let t := fun w : MaterialGraphInput E => (w.1, w.2.1, charts.rawAngle i w)
  let hit := materialSkyBranch F Γ T R (P.physicalChart i)
  have ax : AnalyticAt ℂ (fun w : MaterialGraphInput E => w.2.1) z :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have atT : AnalyticAt ℂ t z := analyticAt_fst.prod (ax.prod (an30c_rawAngle_analytic charts i z hz))
  have raw := an30c_rawReads charts i z hz
  have hitHol : AnalyticAt ℂ (charts.rawPhysicalHit i) z :=
    analyticAt_fst.comp (f := hit ∘ t) ((joint _ raw.1).comp (f := t) atT)
  exact ((charts.moser i).analytic _ raw.2.1).comp
    (f := fun w : MaterialGraphInput E => (w.1, charts.rawPhysicalHit i w))
    (analyticAt_fst.prod hitHol)

private theorem an30c_rawScalar_analytic (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (i : K5Chart)
    (joint : AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R)) :
    AnalyticOnNhd ℂ (charts.rawScalar i) charts.rawGraphDomain := by
  intro z hz
  have a := analyticAt_pi_iff.mp (an30c_rawNormalizedHit_analytic charts i joint z hz)
  exact (a 0).fun_add ((a 2).fun_mul (a 1))

private def an30c_launchGraphFields (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (I : E × MPt → MPt) (dens : E × MPt → ℂ) (rest : StoredRayTuple ℂ) (p : E) :
    StoredRayTuple ℂ
  | .graph i => fun z => charts.rawScalar i (p, I (p, z.1), z.2)
  | .graphBeforeEvaluation i => fun z => charts.rawScalar i (p, z.1, z.2)
  | .graphDirectionInverse i s => fun z =>
      ![(charts.rawAngle i (p, I (p, z.1), z.2)).1, (charts.rawAngle i (p, I (p, z.1), z.2)).2] s
  | .evaluation false s => fun x => charts.evaluate (p, x) s
  | .evaluation true s => fun x => I (p, x) s
  | .density false => fun x => dens (p, x)
  | .density true => fun x => (dens (p, x))⁻¹
  | s => rest s

private def an30c_launchStoredTuple (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (I : E × MPt → MPt) (dens : E × MPt → ℂ) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E) :
    StoredRayTuple ℂ :=
  launchMoserFields M (fun i => (charts.moser i).pull) μ φ₀
    (an30c_launchGraphFields charts I dens rest p) p

private theorem an30c_launchGraphFields_identities (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (I : E × MPt → MPt) (dens : E × MPt → ℂ) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E) :
    let Y := an30c_launchStoredTuple charts I dens μ φ₀ rest p
    (∀ i z, storedMoser Y i false z = M i (p, z)) ∧
    (∀ i z, storedMoser Y i true z = (charts.moser i).pull (p, z)) ∧
    (∀ y, storedEval Y true y = I (p, y)) ∧
    (∀ x, storedEval Y false x = charts.evaluate (p, x)) ∧
    (∀ x, storedEval Y false x =
      generationEvaluation (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q))) ∧
    (∀ y i (q : K5Dir),
      (Y (.graphDirectionInverse i 0) (y, q), Y (.graphDirectionInverse i 1) (y, q)) =
        charts.rawAngle i (p, storedEval Y true y, q)) ∧
    (∀ y i q', Y (.graph i) (y, q') = charts.rawScalar i (p, storedEval Y true y, q')) ∧
    (∀ y i q, Y (.graph i) (y, q) = Y (.graphBeforeEvaluation i) (storedEval Y true y, q)) := by
  intro Y
  refine ⟨fun i z => an30c_launchMoserFields_forward M _ μ φ₀ _ p i z,
    fun i z => an30c_launchMoserFields_inverse M _ μ φ₀ _ p i z,
    fun y => rfl, fun x => rfl, fun x => rfl, fun y i q => rfl, fun y i q' => rfl,
    fun y i q => rfl⟩

private theorem an30c_launchGraphFields_density (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (I : E × MPt → MPt) (dens : E × MPt → ℂ) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E) (x : MPt)
    (h : dens (p, x) ≠ 0) :
    an30c_launchStoredTuple charts I dens μ φ₀ rest p (.density false) x *
      an30c_launchStoredTuple charts I dens μ φ₀ rest p (.density true) x = 1 :=
  mul_inv_cancel₀ h

private theorem an30c_launchGraphFields_centralDirection
    (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (I : E × MPt → MPt) (dens : E × MPt → ℂ) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) {p : E}
    (hp : p ∈ charts.base) (hI : I (p, 0) = 0) :
    CentralDirectionStorage (an30c_launchStoredTuple charts I dens μ φ₀ rest p) := by
  intro i s
  have hc : p ∈ (charts.chart i).base := charts.baseWithin i hp
  have core : ((0 : K5Dir) 0, (0 : K5Dir) 1) ∈ materialSkyAngleCore :=
    mem_closedBall_zero_iff.mpr (by simp)
  have e : charts.rawAngle i (p, I (p, 0), 0) = 0 := by
    rw [hI]
    exact ((charts.chart i).mark p hc _ core).trans (by simp)
  show ![(charts.rawAngle i (p, I (p, 0), 0)).1, (charts.rawAngle i (p, I (p, 0), 0)).2] s = 0
  rw [e]
  fin_cases s <;> simp

end GraphHelpers

private theorem an30c_launchConjugate_atlasSame_iff (atlasSame : T_6_2_moser_overlap_atlas_same)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (left : ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z)
    (v w : K5Chart × P9Pt) (hv : v.2 ∈ V v.1) (hw : w.2 ∈ V w.1) :
    AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀) v w ↔
      AtlasSame O₀ φ₀ (v.1, storedMoser Y v.1 false v.2) (w.1, storedMoser Y w.1 false w.2) :=
  atlasSame K5Chart V O₀ φ₀ (fun i => storedMoser Y i false)
    (fun i => storedMoser Y i true) left v w hv hw

private theorem an30c_launchConjugate_atlasSame_of_point
    (atlasSame : T_6_2_moser_overlap_atlas_same)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (left : ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z)
    (old : K5Chart × P9Pt) (i : K5Chart) (hin : AtlasInChart O₀ old i)
    (hsrc : ∃ v ∈ V old.1, storedMoser Y old.1 false v = old.2)
    (htgt : ∃ v ∈ V i, storedMoser Y i false v = atlasCoord φ₀ old i) :
    AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2)
      (i, storedMoser Y i true (atlasCoord φ₀ old i)) := by
  obtain ⟨v, hv, hMv⟩ := hsrc
  obtain ⟨v', hv', hMv'⟩ := htgt
  have e1 : storedMoser Y old.1 true old.2 = v := by
    rw [← hMv]
    exact left old.1 v hv
  have e2 : storedMoser Y i true (atlasCoord φ₀ old i) = v' := by
    rw [← hMv']
    exact left i v' hv'
  rw [e1, e2]
  refine (an30c_launchConjugate_atlasSame_iff atlasSame Y V O₀ φ₀ left
    (old.1, v) (i, v') hv hv').2 ⟨?_, ?_⟩
  · change storedMoser Y old.1 false v ∈ O₀ old.1 i
    rw [hMv]
    exact hin
  · change φ₀ old.1 i (storedMoser Y old.1 false v) = storedMoser Y i false v'
    rw [hMv, hMv']
    rfl

private theorem an30c_launchPulledSky_launchLabel {P : GenerationPresentation}
    (present : IsGenerationPresentation P) (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (i : K5Chart) (x : MPt) (q : K5Dir) :
    launchPulledSky Y Q₀ x i.2 i.1 (generationLaunchLabel Y i x q) =
      ((launchOldPoint P Y Q₀ i x q).1,
        storedMoser Y (launchOldPoint P Y Q₀ i x q).1 true (launchOldPoint P Y Q₀ i x q).2) := by
  simp only [launchPulledSky, generationLaunchLabel, launchOldPoint, neg_neg,
    present.2.2.2.1 i]

private theorem an30c_launchGraphAtlasSame_of_conjugate
    (atlasSame : T_6_2_moser_overlap_atlas_same) {P : GenerationPresentation}
    (present : IsGenerationPresentation P) (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (left : ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z)
    (x : MPt) (i : K5Chart) (q : K5Dir)
    (hin : AtlasInChart O₀ (launchOldPoint P Y Q₀ i x q) i)
    (hsrc : ∃ v ∈ V (launchOldPoint P Y Q₀ i x q).1,
      storedMoser Y (launchOldPoint P Y Q₀ i x q).1 false v = (launchOldPoint P Y Q₀ i x q).2)
    (htgt : ∃ v ∈ V i, storedMoser Y i false v = atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i) :
    AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (launchPulledSky Y Q₀ x i.2 i.1 (generationLaunchLabel Y i x q))
      (i, storedMoser Y i true (atlasCoord φ₀ (launchOldPoint P Y Q₀ i x q) i)) := by
  rw [an30c_launchPulledSky_launchLabel present Y Q₀ i x q]
  exact an30c_launchConjugate_atlasSame_of_point atlasSame Y V O₀ φ₀ left _ i hin hsrc htgt

private theorem an12_pointRadius {E : Type} [TopologicalSpace E] {C : Set E}
    (compact : IsCompact C) {W : Set (E × MPt)} (openW : IsOpen W)
    (hC : ∀ p ∈ C, (p, (0 : MPt)) ∈ W) {bound : ℝ} (hb : 0 < bound) :
    ∃ (A : Set E) (r : ℝ), IsOpen A ∧ C ⊆ A ∧ 0 < r ∧ r < bound ∧
      ∀ p ∈ A, ∀ x ∈ ball (0 : MPt) r, (p, x) ∈ W := by
  have sub : C ×ˢ ({0} : Set MPt) ⊆ W := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hx0 : x = 0 := hx
    subst hx0
    exact hC p hp
  obtain ⟨u, v, hu, hv, hCu, h0v, huv⟩ :=
    generalized_tube_lemma compact isCompact_singleton openW sub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v (Set.mem_singleton 0))
  refine ⟨u, min r (bound / 2), hu, hCu, lt_min hr (half_pos hb),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb), fun p hp x hx => ?_⟩
  exact huv (Set.mk_mem_prod hp (hball (ball_subset_ball (min_le_left _ _) hx)))

section EvalBlock

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
  {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt}
  {O : K5Chart → Set (E × P9Pt)}

private theorem an12_evaluationBlock (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    {U V : Set (E × MPt)} {inverse : E × MPt → MPt}
    (hUsub : U ⊆ charts.base ×ˢ charts.points) (hinv : AnalyticOnNhd ℂ inverse V)
    (hleft : ∀ z ∈ U, inverse (z.1, charts.evaluate z) = z.2)
    (hright : ∀ z ∈ V, charts.evaluate (z.1, inverse z) = z.2)
    (hzero : ∀ p ∈ charts.base, charts.evaluate (p, 0) = 0)
    (hderiv : ∀ p ∈ charts.base,
      HasFDerivAt (fun x => charts.evaluate (p, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    {p : E} {r : ℝ} (hr : 0 < r) (hball : ∀ x ∈ ball (0 : MPt) r, (p, x) ∈ U ∩ V)
    (dens : E × MPt → ℂ) (hdens : ∀ x, dens (p, x) ≠ 0) (hd0 : dens (p, 0) = 1)
    (μ : K5Chart → E × P9Pt → ℂ) (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (δ Rd rg aff δ₁ R₁ η m : ℝ) :
    AN12EvaluationBlock (an11Domains δ Rd r rg aff δ₁ R₁ η m)
      (an30c_launchStoredTuple charts inverse dens μ φ₀ 0 p) := by
  have h0 : (p, (0 : MPt)) ∈ U ∩ V := hball 0 (mem_ball_self hr)
  have hpb : p ∈ charts.base := (hUsub h0.1).1
  have hI0 : inverse (p, 0) = 0 := by
    have h := hleft (p, 0) h0.1
    rw [hzero p hpb] at h
    exact h
  let g : MPt → MPt := fun x => inverse (p, x)
  have hgd : DifferentiableAt ℂ g 0 :=
    (hinv (p, 0) h0.2).differentiableAt.comp (0 : MPt)
      ((differentiableAt_const p).prodMk differentiableAt_id)
  have hg : HasFDerivAt g (fderiv ℂ g 0) 0 := hgd.hasFDerivAt
  have hE : HasFDerivAt (fun x => charts.evaluate (p, x)) (ContinuousLinearMap.id ℂ MPt)
      (g 0) := by
    show HasFDerivAt (fun x => charts.evaluate (p, x)) (ContinuousLinearMap.id ℂ MPt)
      (inverse (p, 0))
    rw [hI0]
    exact hderiv p hpb
  have hcomp := hE.comp (0 : MPt) hg
  have hev : (id : MPt → MPt) =ᶠ[𝓝 (0 : MPt)] ((fun x => charts.evaluate (p, x)) ∘ g) := by
    filter_upwards [ball_mem_nhds (0 : MPt) hr] with x hx
    exact (hright (p, x) (hball x hx).2).symm
  have hid : HasFDerivAt (id : MPt → MPt)
      ((ContinuousLinearMap.id ℂ MPt).comp (fderiv ℂ g 0)) 0 :=
    hcomp.congr_of_eventuallyEq hev
  have hD : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ MPt := by
    have u := hid.unique (hasFDerivAt_id (0 : MPt))
    rwa [ContinuousLinearMap.id_comp] at u
  rw [hD] at hg
  unfold AN12EvaluationBlock
  refine ⟨fun x hx => ⟨hright (p, x) (hball x hx).2, rfl,
    an30c_launchGraphFields_density charts inverse dens μ φ₀ 0 p x (hdens x), ?_⟩,
    ⟨hzero p hpb, hI0, hderiv p hpb, hg⟩,
    an30c_launchGraphFields_centralDirection charts inverse dens μ φ₀ 0 hpb hI0⟩
  rintro rfl
  exact hd0

end EvalBlock

private theorem an12_graphPart (atlasSame : T_6_2_moser_overlap_atlas_same)
    {k : ℕ} (P : GenerationPresentation)
    (present : IsGenerationPresentation P) (W : CartanGenerationWitness k)
    {Ω C : Set (GenerationParam k × ℂ)} {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {O : K5Chart → Set ((GenerationParam k × ℂ) × P9Pt)}
    (charts : JointFourSkyCharts Ω C P
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.chartRadius W.timeRadius M O)
    (p : GenerationParam k × ℂ) {X X₁ : Set MPt} {δ Rd r rg aff δ₁ R₁ η m : ℝ} (hm : 0 < m)
    (moserDom : ∀ i, ∀ z ∈ k5Tube δ Rd,
      (p, z) ∈ (charts.moser i).source ∧ (p, M i (p, z)) ∈ (charts.moser i).target)
    (tubes : ∀ x ∈ X,
      (∀ i (q : K5Dir), ‖q‖ < Rd → (p, x, q) ∈ charts.rawGraphDomain ∧
        charts.rawNormalizedHit i (p, x, q) ∈ k5Tube δ Rd) ∧
      ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
        (charts.moser i).pull
          (p, (materialSkyBranch
            (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
            (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
            W.timeRadius W.chartRadius (P.physicalChart i) (p, x, u)).1) ∈ k5Tube δ Rd)
    (phys : ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd), M i (p, z) ∈ launchPhysicalTube δ₁ R₁)
    (into : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart W.chartRadius c)
    (read : ∀ x ∈ X₁, AN12PointReadout charts p x)
    {inverse : (GenerationParam k × ℂ) × MPt → MPt}
    (hinvX : ∀ y ∈ ball (0 : MPt) r,
      inverse (p, y) ∈ X ∧ inverse (p, y) ∈ X₁ ∧ inverse (p, y) ∈ ball (0 : MPt) rg)
    (dens : (GenerationParam k × ℂ) × MPt → ℂ)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
    (φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt) :
    AN12GraphPart P W p.1 p.2 (an11Domains δ Rd r rg aff δ₁ R₁ η m)
      (an30c_launchStoredTuple charts inverse dens μ φ₀ 0 p) := by
  let Y := an30c_launchStoredTuple charts inverse dens μ φ₀ 0 p
  obtain ⟨hM, hJ, -, -, -, hw, -, -⟩ :=
    an30c_launchGraphFields_identities charts inverse dens μ φ₀ 0 p
  have core : ∀ y ∈ ball (0 : MPt) r, ∀ i (q : K5Dir), ‖q‖ < Rd →
      ∃ (a : K5Chart) (b u : P9Pt),
        launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius P.physicalChart) i y q = (a, M a (p, b)) ∧
        b ∈ k5Tube δ Rd ∧
        M a (p, b) ∈ hitOverlap (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius (P.physicalChart a) (P.physicalChart i) ∧
        u ∈ k5Tube δ Rd ∧
        M i (p, u) = hitTransition (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius P.physicalChart a i (M a (p, b)) ∧
        (charts.moser i).pull (p, hitTransition (W.frame p.1 p.2) (W.geodesic p.1 p.2)
          W.timeRadius W.chartRadius P.physicalChart a i (M a (p, b))) =
          k5Jet1 (fun v => charts.rawScalar i (p, inverse (p, y), v)) q := by
    intro y hy i q hq
    obtain ⟨hX, hX₁, -⟩ := hinvX y hy
    obtain ⟨tq, tu⟩ := tubes _ hX
    obtain ⟨dom, tin⟩ := tq i q hq
    obtain ⟨jet, a, b, u, hs, ⟨w, hw1, hw2, hbr⟩, hbS, -, hmid, huS, -, hue, hnat⟩ :=
      read _ hX₁ i q dom
    have hold : launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2)
        W.timeRadius W.chartRadius P.physicalChart) i y q = (a, M a (p, b)) := by
      unfold launchOldPoint
      rw [hw y i q]
      exact hs
    have hb : b ∈ k5Tube δ Rd := by
      have e : (charts.moser a).pull (p, M a (p, b)) = b := (charts.moser a).left (p, b) hbS
      rw [hbr] at e
      rw [← e]
      exact tu a w hw1 hw2
    have hu : u ∈ k5Tube δ Rd := by
      have e : (charts.moser i).pull (p, M i (p, u)) = u := (charts.moser i).left (p, u) huS
      rw [hue, hnat, ← jet] at e
      rw [← e]
      exact tin
    exact ⟨a, b, u, hold, hb, hmid, hu, hue, hnat⟩
  refine ⟨?_, ?_⟩
  · intro y hy i q hq
    obtain ⟨a, b, u, hold, hb, hmid, hu, hue, hnat⟩ := core y hy i q hq
    have left : ∀ j, ∀ z ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart j,
        storedMoser Y j true (storedMoser Y j false z) = z := by
      intro j z hz
      rw [hM, hJ]
      exact (charts.moser j).left (p, z) (moserDom j z hz).1
    have hin : AtlasInChart (fun i j => hitOverlap (W.frame p.1 p.2) (W.geodesic p.1 p.2)
        W.timeRadius W.chartRadius (P.physicalChart i) (P.physicalChart j))
        (launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius P.physicalChart) i y q) i := by
      rw [hold]
      exact hmid
    have hsrc : ∃ v ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
        (launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius P.physicalChart) i y q).1,
        storedMoser Y (launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2)
          W.timeRadius W.chartRadius P.physicalChart) i y q).1 false v =
        (launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
          W.chartRadius P.physicalChart) i y q).2 := by
      rw [hold]
      exact ⟨b, hb, hM a b⟩
    have htgt : ∃ v ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart i,
        storedMoser Y i false v = atlasCoord (hitTransition (W.frame p.1 p.2)
          (W.geodesic p.1 p.2) W.timeRadius W.chartRadius P.physicalChart)
          (launchOldPoint P Y (skyFamily (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
            W.chartRadius P.physicalChart) i y q) i := by
      rw [hold]
      exact ⟨u, hu, (hM i u).trans hue⟩
    refine ⟨hin, an30c_launchGraphAtlasSame_of_conjugate atlasSame present Y _ _ _ _ left y i q
      hin hsrc htgt, ?_⟩
    rw [hold, hJ]
    exact hnat
  · intro y hy i q hq
    obtain ⟨a, b, u, hold, -, -, hu, hue, -⟩ := core y hy i q hq
    have hphys : M i (p, u) ∈ launchPhysicalTube δ₁ R₁ :=
      phys i u (self_subset_thickening hm _ hu)
    have h2 : atlasCoord (hitTransition (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
        W.chartRadius P.physicalChart) (a, M a (p, b)) i = M i (p, u) := hue.symm
    refine ⟨?_, fun s => ?_, ⟨(hinvX y hy).2.2, mem_ball_zero_iff.mpr hq⟩, rfl⟩
    · rw [hold, h2]
      exact into _ hphys
    · rw [hold, h2]
      exact hphys

private theorem an12_skyBlock {k : ℕ} (P : GenerationPresentation)
    (W : CartanGenerationWitness k)
    {Ω C : Set (GenerationParam k × ℂ)} {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {O : K5Chart → Set ((GenerationParam k × ℂ) × P9Pt)}
    (charts : JointFourSkyCharts Ω C P
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.chartRadius W.timeRadius M O)
    (p : GenerationParam k × ℂ) {X X₂ : Set MPt} {δ Rd r rg aff δ₁ R₁ η m : ℝ}
    (tubes : ∀ x ∈ X, ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
        (charts.moser i).pull
          (p, (materialSkyBranch
            (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
            (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
            W.timeRadius W.chartRadius (P.physicalChart i) (p, x, u)).1) ∈ k5Tube δ Rd)
    (tgt : ∀ x ∈ X₂, ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
        (p, (materialSkyBranch
            (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
            (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
            W.timeRadius W.chartRadius (P.physicalChart i) (p, x, u)).1) ∈
          (charts.moser i).target)
    {inverse : (GenerationParam k × ℂ) × MPt → MPt}
    (hinvX : ∀ y ∈ ball (0 : MPt) r, inverse (p, y) ∈ X ∧ inverse (p, y) ∈ X₂)
    (dens : (GenerationParam k × ℂ) × MPt → ℂ)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
    (φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt) :
    AN12SkyBlock P W p.1 p.2 (an11Domains δ Rd r rg aff δ₁ R₁ η m)
      (an30c_launchStoredTuple charts inverse dens μ φ₀ 0 p) := by
  obtain ⟨hM, -, -, -, -, -, -, -⟩ :=
    an30c_launchGraphFields_identities charts inverse dens μ φ₀ 0 p
  intro y hy c u h1 h2
  have hs := tubes _ (hinvX y hy).1 (P.physicalChart.symm c) u h1 h2
  have ht := tgt _ (hinvX y hy).2 (P.physicalChart.symm c) u h1 h2
  have hc : P.physicalChart (P.physicalChart.symm c) = c := Equiv.apply_symm_apply _ c
  have eb : materialSkyBranch
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.timeRadius W.chartRadius (P.physicalChart (P.physicalChart.symm c)) (p, inverse (p, y), u) =
      skyBranch (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius W.chartRadius
        (inverse (p, y)) c u := by
    rw [hc]
    rfl
  rw [eb] at hs ht
  exact ⟨_, hs, (hM _ _).trans ((charts.moser (P.physicalChart.symm c)).right _ ht)⟩

private theorem an15_evaluationBallAux {E X : Type} [TopologicalSpace E] [NormedAddCommGroup X]
    {C : Set E} (compact : IsCompact C) (E4 inverse : E × X → X) {U V : Set (E × X)}
    (hU : IsOpen U) (hV : IsOpen V) (hCU : C ×ˢ ({0} : Set X) ⊆ U)
    (hCV : C ×ˢ ({0} : Set X) ⊆ V) (hE : ContinuousOn E4 U) (hE0 : ∀ p ∈ C, E4 (p, 0) = 0)
    (left : ∀ z ∈ U, inverse (z.1, E4 z) = z.2)
    (right : ∀ z ∈ V, (z.1, inverse z) ∈ U ∧ E4 (z.1, inverse z) = z.2) :
    ∃ (A : Set E) (ρE : ℝ), IsOpen A ∧ C ⊆ A ∧ 0 < ρE ∧
      A ×ˢ ball (0 : X) ρE ⊆ U ∧ A ×ˢ ball (0 : X) ρE ⊆ V ∧
      ∀ p ∈ A, ∀ y ∈ ball (0 : X) ρE,
        (p, E4 (p, y)) ∈ V ∧ inverse (p, E4 (p, y)) = y ∧
        (p, inverse (p, y)) ∈ U ∧ E4 (p, inverse (p, y)) = y := by
  have hcont : ContinuousOn (fun z : E × X => (z.1, E4 z)) U :=
    continuous_fst.continuousOn.prodMk hE
  have hopen : IsOpen ((U ∩ (fun z : E × X => (z.1, E4 z)) ⁻¹' V) ∩ V) :=
    (hcont.isOpen_inter_preimage hU hV).inter hV
  have hsub : C ×ˢ ({0} : Set X) ⊆ (U ∩ (fun z : E × X => (z.1, E4 z)) ⁻¹' V) ∩ V := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    refine ⟨⟨hCU ⟨hp, rfl⟩, ?_⟩, hCV ⟨hp, rfl⟩⟩
    show (p, E4 (p, 0)) ∈ V
    rw [hE0 p hp]
    exact hCV ⟨hp, rfl⟩
  obtain ⟨A, W, hA, hW, hCA, h0W, hAW⟩ :=
    generalized_tube_lemma compact isCompact_singleton hopen hsub
  obtain ⟨ρE, hρ, hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W (mem_singleton 0))
  have hin : A ×ˢ ball (0 : X) ρE ⊆ (U ∩ (fun z : E × X => (z.1, E4 z)) ⁻¹' V) ∩ V :=
    fun z hz => hAW ⟨hz.1, hball hz.2⟩
  refine ⟨A, ρE, hA, hCA, hρ, fun z hz => (hin hz).1.1, fun z hz => (hin hz).2, ?_⟩
  intro p hp y hy
  have h := hin (show (p, y) ∈ A ×ˢ ball (0 : X) ρE from ⟨hp, hy⟩)
  exact ⟨h.1.2, left (p, y) h.1.1, (right (p, y) h.2).1, (right (p, y) h.2).2⟩

private theorem an15_tube_hitBase {δ₁ R₁ : ℝ} (hδ₁ : 0 < δ₁) (c : Bool × Bool)
    {w : Fin 5 → ℂ} (hw : w ∈ launchPhysicalTube δ₁ R₁) : ‖hitBase c w‖ < δ₁ := by
  obtain ⟨h0, h1, h2, -, -⟩ := hw
  refine (pi_norm_lt_iff hδ₁).2 fun p => ?_
  simp only [hitBase]
  split_ifs
  · simpa using hδ₁
  · exact h0
  · exact h1
  · exact h2

private def an30SkyPt (q : ℂ × ℂ) : P9Pt := ![0, 0, q.1, 0, q.2]

private def an30PhysPt (q : ℂ × ℂ) : P9Pt := ![0, 0, 0, q.1, q.2]

private def an30FlipPt (q : ℂ × ℂ) : P9Pt := ![0, 0, -q.1, 0, -q.2]

private def an30SkySet (b : ℝ) : Set P9Pt :=
  an30SkyPt '' (closedBall (0 : ℂ) b ×ˢ closedBall (0 : ℂ) b)

private def an30PhysSet : Set P9Pt :=
  an30PhysPt '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)

private theorem an30_skyPt_continuous : Continuous an30SkyPt := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [an30SkyPt] <;> fun_prop

private theorem an30_physPt_continuous : Continuous an30PhysPt := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [an30PhysPt] <;> fun_prop

private theorem an30_skySet_compact (b : ℝ) : IsCompact (an30SkySet b) := by
  unfold an30SkySet
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image an30_skyPt_continuous

private theorem an30_physSet_compact : IsCompact an30PhysSet := by
  unfold an30PhysSet
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image an30_physPt_continuous

private theorem an30_mem_skySet {b : ℝ} {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ b) (h2 : ‖q.2‖ ≤ b) :
    an30SkyPt q ∈ an30SkySet b := by
  unfold an30SkySet
  exact ⟨q, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩

private theorem an30_mem_physSet {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) :
    an30PhysPt q ∈ an30PhysSet := by
  unfold an30PhysSet
  exact ⟨q, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩

private theorem an30_skySet_elim {b : ℝ} {z : P9Pt} (hz : z ∈ an30SkySet b) :
    ∃ q : ℂ × ℂ, ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b ∧ z = an30SkyPt q := by
  unfold an30SkySet at hz
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hz
  exact ⟨q, mem_closedBall_zero_iff.mp h1, mem_closedBall_zero_iff.mp h2, rfl⟩

private theorem an30_physSet_elim {y : P9Pt} (hy : y ∈ an30PhysSet) :
    ∃ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ y = an30PhysPt q := by
  unfold an30PhysSet at hy
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hy
  exact ⟨q, mem_closedBall_zero_iff.mp h1, mem_closedBall_zero_iff.mp h2, rfl⟩

private theorem an30_flat_flip (q : ℂ × ℂ) :
    generationFlatToPhysical (an30FlipPt q) = an30PhysPt q := by
  funext k
  fin_cases k <;> simp [generationFlatToPhysical, an30FlipPt, an30PhysPt]

private theorem an30_flip_compact {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) :
    CompactModelSky (an30FlipPt q) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · show ‖-q.1‖ ≤ 1
    rwa [norm_neg]
  · show ‖-q.2‖ ≤ 1
    rwa [norm_neg]

private theorem an30_dist_skyPt {ε : ℝ} (hε : 0 < ε) (z : P9Pt) (h0 : ‖z 0‖ < ε)
    (h1 : ‖z 1‖ < ε) (h3 : ‖z 3‖ < ε) : dist z (an30SkyPt (z 2, z 4)) < ε := by
  refine (dist_pi_lt_iff hε).2 fun k => ?_
  fin_cases k
  · show dist (z 0) 0 < ε
    rwa [dist_zero_right]
  · show dist (z 1) 0 < ε
    rwa [dist_zero_right]
  · show dist (z 2) (z 2) < ε
    rwa [dist_self]
  · show dist (z 3) 0 < ε
    rwa [dist_zero_right]
  · show dist (z 4) (z 4) < ε
    rwa [dist_self]

private theorem an30_dist_physPt {ε : ℝ} (hε : 0 < ε) (y : P9Pt) (h0 : ‖y 0‖ < ε)
    (h1 : ‖y 1‖ < ε) (h2 : ‖y 2‖ < ε) : dist y (an30PhysPt (y 3, y 4)) < ε := by
  refine (dist_pi_lt_iff hε).2 fun k => ?_
  fin_cases k
  · show dist (y 0) 0 < ε
    rwa [dist_zero_right]
  · show dist (y 1) 0 < ε
    rwa [dist_zero_right]
  · show dist (y 2) 0 < ε
    rwa [dist_zero_right]
  · show dist (y 3) (y 3) < ε
    rwa [dist_self]
  · show dist (y 4) (y 4) < ε
    rwa [dist_self]

private theorem an30_thick_coord {m : ℝ} {S : Set P9Pt} {z : P9Pt} (hz : z ∈ thickening m S) :
    ∃ y ∈ S, ∀ k : Fin 5, ‖z k‖ < ‖y k‖ + m ∧ ‖y k‖ < ‖z k‖ + m := by
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
  refine ⟨y, hy, fun k => ?_⟩
  rw [dist_eq_norm] at hzy
  have h1 : ‖z k - y k‖ < m := lt_of_le_of_lt (norm_le_pi_norm (z - y) k) hzy
  have h2 := norm_sub_norm_le (z k) (y k)
  have h3 := norm_sub_norm_le (y k) (z k)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

private theorem an30_tubeThick {E : Type} [TopologicalSpace E] {C : Set E} (hC : IsCompact C)
    {K : Set P9Pt} (hK : IsCompact K) {W : Set (E × P9Pt)} (hW : IsOpen W)
    (hCW : C ×ˢ K ⊆ W) :
    ∃ (u : Set E) (ε₀ : ℝ), IsOpen u ∧ C ⊆ u ∧ 0 < ε₀ ∧
      ∀ p ∈ u, ∀ z y : P9Pt, y ∈ K → dist z y < ε₀ → (p, z) ∈ W := by
  obtain ⟨u, v, hu, hv, hCu, hKv, huv⟩ := generalized_tube_lemma hC hK hW hCW
  obtain ⟨ε₀, hε₀, hthick⟩ := hK.exists_thickening_subset_open hv hKv
  exact ⟨u, ε₀, hu, hCu, hε₀, fun p hp z y hy hzy =>
    huv ⟨hp, hthick (mem_thickening_iff.mpr ⟨y, hy, hzy⟩)⟩⟩

private def an30MarginSet {E : Type} (Ω : Set E) (nR dR : ℝ) (M : K5Chart → E × P9Pt → P9Pt)
    (μ : K5Chart → E × P9Pt → ℂ) (c : ℝ) : Set (E × P9Pt) :=
  ⋂ i : K5Chart,
    ((Ω ×ˢ k5Tube nR dR) ∩ (fun w => ‖M i w 3 + w.2 2‖) ⁻¹' Iio (1 / 4)) ∩
    ((Ω ×ˢ k5Tube nR dR) ∩ (fun w => ‖M i w 4 + w.2 4‖) ⁻¹' Iio (1 / 4)) ∩
    ((Ω ×ˢ k5Tube nR dR) ∩ (fun w => ‖μ i w‖) ⁻¹' Ioi c)

private theorem an30_marginSet_open {E : Type} [TopologicalSpace E] {Ω : Set E} (hΩ : IsOpen Ω)
    {nR dR : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {μ : K5Chart → E × P9Pt → ℂ}
    (hM : ∀ i, ContinuousOn (M i) (Ω ×ˢ k5Tube nR dR))
    (hμ : ∀ i, ContinuousOn (μ i) (Ω ×ˢ k5Tube nR dR)) (c : ℝ) :
    IsOpen (an30MarginSet Ω nR dR M μ c) := by
  have hO : IsOpen (Ω ×ˢ k5Tube nR dR) := hΩ.prod (an30c_launchTube_isOpen nR dR)
  unfold an30MarginSet
  refine isOpen_iInter_of_finite fun i =>
    ((ContinuousOn.isOpen_inter_preimage ?_ hO isOpen_Iio).inter
      (ContinuousOn.isOpen_inter_preimage ?_ hO isOpen_Iio)).inter
      (ContinuousOn.isOpen_inter_preimage ?_ hO isOpen_Ioi)
  · exact (((continuous_apply (3 : Fin 5)).comp_continuousOn (hM i)).add
      ((continuous_apply (2 : Fin 5)).comp continuous_snd).continuousOn).norm
  · exact (((continuous_apply (4 : Fin 5)).comp_continuousOn (hM i)).add
      ((continuous_apply (4 : Fin 5)).comp continuous_snd).continuousOn).norm
  · exact (hμ i).norm

private theorem an30_marginSet_mem {E : Type} {Ω : Set E} {nR dR : ℝ}
    {M : K5Chart → E × P9Pt → P9Pt} {μ : K5Chart → E × P9Pt → ℂ} {c : ℝ} {p : E} {z : P9Pt}
    (hw : (p, z) ∈ an30MarginSet Ω nR dR M μ c) (i : K5Chart) :
    ‖M i (p, z) 3 + z 2‖ < 1 / 4 ∧ ‖M i (p, z) 4 + z 4‖ < 1 / 4 ∧ c < ‖μ i (p, z)‖ := by
  unfold an30MarginSet at hw
  have h := mem_iInter.1 hw i
  exact ⟨h.1.1.2, h.1.2.2, h.2.2⟩

/-- Proof of `T_6_2_an30_chart_supply_v2` (`AN30ChartSupply`). -/
theorem S_6_2_an30_chart_supply_gen_v1_v1
    (sel : T_6_2_an30_selection_v2)
    (read : T_6_2_an12_readout_v2)
    (sky : T_6_2_an12_sky_target_v2)
    (contactRadius : T_6_2_an24_contact_radius_v2)
    (gap : T_6_2_an26_overlap_gap_gen_v1)
    (atlasSame : T_6_2_moser_overlap_atlas_same) :
    T_6_2_an30_chart_supply_gen_v1 := by
  intro Tm Tb Tin h1Tm hTmTb hTbTin P present k a input W hW hTb hTin flowData joint hgeo Ω nR dR M μ hΩ hretΩ hΩsub hn hd hM flat
    contact hμc
  have compact : IsCompact (a.retained ×ˢ closedBall (0 : ℂ) Tm) :=
    input.2.1.prod (isCompact_closedBall _ _)
  have data : ∀ p ∈ Ω, IsHitFlowData (W.metric p.1 p.2) (fun y => W.frame p.1 p.2 y)
      (fun x v t => W.geodesic p.1 p.2 x v t)
      W.radius W.chartRadius W.velocityBound W.timeRadius :=
    fun p hp => (flowData p (hΩsub hp)).1
  have transition : ∀ p ∈ Ω, IsHitTransition (fun y => W.frame p.1 p.2 y)
      (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius W.chartRadius P.physicalChart
      (hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
        W.timeRadius W.chartRadius P.physicalChart) :=
    fun p hp => (flowData p (hΩsub hp)).2
  have jointΩ : ∀ i, AnalyticOnNhd ℂ (materialSkyBranch
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.timeRadius W.chartRadius (P.physicalChart i)) (materialSkyDomain Ω W.chartRadius) :=
    fun i => (joint i).mono (fun q hq => ⟨hΩsub hq.1, hq.2⟩)
  have hR : 0 < W.chartRadius := by
    obtain ⟨p0, hp0⟩ := input.2.2.1
    exact (flowData (p0, 0) ⟨input.2.2.2.1 hp0, mem_ball_self (by linarith)⟩).1.1
  obtain ⟨charts, hev4, hsel⟩ :=
    sel Ω (a.retained ×ˢ closedBall (0 : ℂ) Tm) hΩ compact hretΩ P present
      (fun p => W.metric p.1 p.2)
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.radius W.chartRadius W.velocityBound W.timeRadius data transition jointΩ M nR dR hn hd
      hM flat hR
  have first : ∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z :=
    fun i p hp z hz => (flat i p hp z
      ⟨an30c_launchCompactModelSky_mem_tube hn hd hz, hz.1⟩).1
  obtain ⟨Ac, ρcc, hAc, hCAc, -, hρcc, hgate⟩ :=
    contactRadius P present Ω (a.retained ×ˢ closedBall (0 : ℂ) Tm) hΩ hretΩ compact
      (fun p => W.metric p.1 p.2)
      (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
      (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      W.radius W.chartRadius W.velocityBound W.timeRadius
      (fun p hp => ⟨data p hp, transition p hp⟩) jointΩ M (fun _ => Ω ×ˢ k5Tube nR dR)
      (fun i => (charts.moser i).target) (fun _ => hΩ.prod (an30c_launchTube_isOpen nR dR))
      (fun i => (charts.moser i).openTarget) hM
      (fun i p hp z hz => ⟨⟨hretΩ hp, an30c_launchCompactModelSky_mem_tube hn hd hz⟩,
        first i p (hretΩ hp) z hz⟩)
      (fun i p hp z hz => by
        have h := (charts.moser i).markedTarget p ((charts.moser i).containsParams hp) z hz
        rwa [first i p (hretΩ hp) z hz] at h)
  obtain ⟨Ug, hUgo, hCUg, -, hgapU⟩ := gap Tm Tb Tin h1Tm hTmTb hTbTin P present k a input W hW hTb hTin hgeo Ω nR dR M hΩ hretΩ
    hΩsub hn hd hM (fun i p hp z hz => (flat i p hp z hz).1)
  let ρs : ℝ := min (min (1 / 4 : ℝ) ((dR - 1) / 2)) ρcc
  have hρs : 0 < ρs := lt_min (lt_min (by norm_num) (by linarith)) hρcc
  have hs1 : ρs ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hs2' : ρs ≤ (dR - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hs2 : ρs ≤ dR - 1 := by linarith
  have hs3 : ρs ≤ ρcc := min_le_right _ _
  obtain ⟨δh, hδh, hgapδ⟩ := hgapU ρs hρs (hs1.trans (by norm_num)) hs2
  have hKsub : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 + ρs → ‖q.2‖ ≤ 1 + ρs →
      an30SkyPt q ∈ k5Tube nR dR ∩ k5Sky := by
    intro q h1 h2
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · show ‖(0 : ℂ)‖ < nR
      rw [norm_zero]
      exact hn
    · show ‖(0 : ℂ)‖ < nR
      rw [norm_zero]
      exact hn
    · show ‖(0 : ℂ)‖ < nR
      rw [norm_zero]
      exact hn
    · show ‖q.1‖ < dR
      linarith
    · show ‖q.2‖ < dR
      linarith
  have hCK : (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ an30SkySet (1 + ρs) ⊆
      Ω ×ˢ k5Tube nR dR := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨q, h1, h2, rfl⟩ := an30_skySet_elim hz
    exact ⟨hretΩ hp, (hKsub q h1 h2).1⟩
  have hbd : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ w ∈ (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ
      an30SkySet (1 + ρs), ‖(μ i w)⁻¹‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (compact.prod (an30_skySet_compact (1 + ρs))).exists_bound_of_continuousOn
      (((hμc i).mono hCK).inv₀ fun w hw => (contact i w (hCK hw)).1)
    exact ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun w hw => (hB w hw).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbd
  have hBi : ∀ i, B i ≤ ∑ j, B j := fun i =>
    Finset.single_le_sum (fun j _ => (hB0 j).le) (Finset.mem_univ i)
  have hBs : 0 < ∑ j, B j := lt_of_lt_of_le (hB0 (false, false)) (hBi _)
  have hlam : ∀ i, ∀ w ∈ (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ an30SkySet (1 + ρs),
      1 / (2 * ∑ j, B j) < ‖μ i w‖ := by
    intro i w hw
    have hne := (contact i w (hCK hw)).1
    have hpos : 0 < ‖μ i w‖ := norm_pos_iff.mpr hne
    have h1 : ‖μ i w‖⁻¹ ≤ ∑ j, B j := by
      rw [← norm_inv]
      exact (hB i w hw).trans (hBi i)
    have h3 : 1 ≤ ‖μ i w‖ * ∑ j, B j := by
      have h := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at h
    rw [div_lt_iff₀ (by linarith)]
    have e : ‖μ i w‖ * (2 * ∑ j, B j) = 2 * (‖μ i w‖ * ∑ j, B j) := by ring
    rw [e]
    linarith
  have hCWd : (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ an30SkySet (1 + ρs) ⊆
      an30MarginSet Ω nR dR M μ (1 / (2 * ∑ j, B j)) := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨q, h1, h2, rfl⟩ := an30_skySet_elim hz
    have hmem : (p, an30SkyPt q) ∈ (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ
        an30SkySet (1 + ρs) := ⟨hp, an30_mem_skySet h1 h2⟩
    have hO' := hCK hmem
    unfold an30MarginSet
    refine mem_iInter.2 fun i => ⟨⟨⟨hO', ?_⟩, ⟨hO', ?_⟩⟩, ⟨hO', hlam i _ hmem⟩⟩
    · have e := (flat i p (hretΩ hp) (an30SkyPt q) (hKsub q h1 h2)).1
      show ‖M i (p, an30SkyPt q) 3 + an30SkyPt q 2‖ < 1 / 4
      rw [e]
      show ‖-an30SkyPt q 2 + an30SkyPt q 2‖ < 1 / 4
      rw [neg_add_cancel, norm_zero]
      norm_num
    · have e := (flat i p (hretΩ hp) (an30SkyPt q) (hKsub q h1 h2)).1
      show ‖M i (p, an30SkyPt q) 4 + an30SkyPt q 4‖ < 1 / 4
      rw [e]
      show ‖-an30SkyPt q 4 + an30SkyPt q 4‖ < 1 / 4
      rw [neg_add_cancel, norm_zero]
      norm_num
  obtain ⟨u, ε₀, hu, hCu, hε₀, hWu⟩ := an30_tubeThick compact (an30_skySet_compact (1 + ρs))
    (an30_marginSet_open hΩ (fun i => (hM i).continuousOn) hμc (1 / (2 * ∑ j, B j))) hCWd
  obtain ⟨hE4, hE0, U, V, inverse, hU, hV, hCU, hCV, hUsub, hinv, -, hleft, hright⟩ := hev4
  obtain ⟨A₀, ρE, hA₀, hCA₀, hρE, hUball, hVball, hpair⟩ :=
    an15_evaluationBallAux compact charts.evaluate inverse hU hV hCU hCV
      (hE4.continuousOn.mono hUsub)
      (fun p hp => (hE0 p (hUsub (hCU (Set.mk_mem_prod hp (Set.mem_singleton 0)))).1).1)
      hleft hright
  refine ⟨A₀, inverse, charts.evaluate, ρE, hA₀, hCA₀, hρE, ?_, ?_⟩
  · intro p hp y hy
    have hq := hpair p hp y hy
    have hyV : (p, y) ∈ V := hVball ⟨hp, hy⟩
    exact ⟨hinv (p, y) hyV, hE4 (p, y) (hUsub (hUball ⟨hp, hy⟩)), hinv _ hq.1,
      hE4 _ (hUsub hq.2.2.1), hq.2.1, hq.2.2.2⟩
  intro cap hcap
  have hcap₁ : 0 < min (min cap (ρE / 12)) W.chartRadius :=
    lt_min (lt_min hcap (by linarith)) hR
  have hρg : 0 < min (nR / 2) (ε₀ / 2) := lt_min (half_pos hn) (half_pos hε₀)
  have hδc0 : 0 < min (min (nR / 2) δh) (ε₀ / 2) :=
    lt_min (lt_min (half_pos hn) hδh) (half_pos hε₀)
  obtain ⟨A, X, δ, Rd, δ₁, R₁, η, m, into, hδcap, hδ₁cap, hηeq, hRdρ, hA, hCA, hX, h0X, hδ,
    hRd1, -, hδ₁, hR₁, hm, hη1, hηm, h3c, h2c, -, hη0, hmρ, moserDom, tubes, hsubΩ, htarget, phys,
    hraw, hR₁cap⟩ :=
    hsel ρs (min (nR / 2) (ε₀ / 2)) (min (min (nR / 2) δh) (ε₀ / 2))
      (min (min cap (ρE / 12)) W.chartRadius) hρs (hs1.trans (by norm_num)) hρg hδc0 hcap₁
  have hδn2 : δ ≤ nR / 2 := hδcap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδn : δ ≤ nR := by linarith
  have hδδh : δ ≤ δh := hδcap.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδε : δ ≤ ε₀ / 2 := hδcap.trans (min_le_right _ _)
  have hmn : m < nR / 2 := hmρ.trans_le (min_le_left _ _)
  have hmε : m < ε₀ / 2 := hmρ.trans_le (min_le_right _ _)
  have hη34 : 3 / 4 < η - m := by linarith
  have hR₁c : R₁ ≤ 1 + cap := by
    have h := (min_le_left (min cap (ρE / 12)) W.chartRadius).trans (min_le_left cap (ρE / 12))
    linarith
  have hzW : ∀ p ∈ u, ∀ z y : P9Pt, y ∈ k5Tube δ Rd →
      (∀ k : Fin 5, ‖z k‖ < ‖y k‖ + m ∧ ‖y k‖ < ‖z k‖ + m) →
      (p, z) ∈ an30MarginSet Ω nR dR M μ (1 / (2 * ∑ j, B j)) := by
    intro p hp z y hy hk
    obtain ⟨y0, y1, y3, y2, y4⟩ := hy
    have a0 := (hk 0).1
    have a1 := (hk 1).1
    have a2 := (hk 2).1
    have a3 := (hk 3).1
    have a4 := (hk 4).1
    exact hWu p hp z (an30SkyPt (z 2, z 4))
      (an30_mem_skySet (show ‖z 2‖ ≤ 1 + ρs by linarith) (show ‖z 4‖ ≤ 1 + ρs by linarith))
      (an30_dist_skyPt hε₀ z (by linarith) (by linarith) (by linarith))
  have hδ₁c : δ₁ ≤ cap := hδ₁cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₁E : 12 * δ₁ ≤ ρE := by
    have h := hδ₁cap.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hδ₁R : δ₁ ≤ W.chartRadius := hδ₁cap.trans (min_le_right _ _)
  have tubeChart : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c := fun c w hw =>
    ⟨an15_tube_hitBase hδ₁ c hw, (into c hw).2.1, (into c hw).2.2⟩
  have hWi : IsOpen (⋂ i : K5Chart,
      (charts.moser i).target ∩ (charts.moser i).pull ⁻¹' k5Tube δ Rd) :=
    isOpen_iInter_of_finite fun i =>
      (charts.moser i).analytic.continuousOn.isOpen_inter_preimage (charts.moser i).openTarget
        (an30c_launchTube_isOpen δ Rd)
  have hCWi : (a.retained ×ˢ closedBall (0 : ℂ) Tm) ×ˢ an30PhysSet ⊆
      ⋂ i : K5Chart, (charts.moser i).target ∩ (charts.moser i).pull ⁻¹' k5Tube δ Rd := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    obtain ⟨q, h1, h2, rfl⟩ := an30_physSet_elim hy
    have hz := an30_flip_compact h1 h2
    refine mem_iInter.2 fun i => ?_
    have hMz : M i (p, an30FlipPt q) = an30PhysPt q :=
      (first i p (hretΩ hp) _ hz).trans (an30_flat_flip q)
    have hbase := (charts.moser i).containsParams hp
    have ht : (p, M i (p, an30FlipPt q)) ∈ (charts.moser i).target :=
      (charts.moser i).markedTarget p hbase _ hz
    have hl : (charts.moser i).pull (p, M i (p, an30FlipPt q)) = an30FlipPt q :=
      (charts.moser i).left (p, an30FlipPt q) ((charts.moser i).markedSource p hbase _ hz)
    rw [hMz] at ht hl
    refine ⟨ht, ?_⟩
    show (charts.moser i).pull (p, an30PhysPt q) ∈ k5Tube δ Rd
    rw [hl]
    exact an30c_launchCompactModelSky_mem_tube hδ hRd1 hz
  obtain ⟨u₂, ε₂, hu₂, hCu₂, hε₂, hWu₂⟩ := an30_tubeThick compact an30_physSet_compact hWi hCWi
  obtain ⟨B₁, X₁, hB₁, hCB₁, -, hX₁, h0X₁, hread⟩ :=
    read charts compact present (fun p => W.metric p.1 p.2) data transition jointΩ hM μ contact
  obtain ⟨B₂, X₂, hB₂, hCB₂, hX₂, h0X₂, hsky⟩ :=
    sky charts compact (fun p => W.metric p.1 p.2) data first jointΩ
  obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.1 (hX.inter (hX₁.inter hX₂)) 0 ⟨h0X, h0X₁, h0X₂⟩
  have hWopen : IsOpen ((U ∩ V) ∩ inverse ⁻¹' ball (0 : MPt) (ρ / 2)) :=
    (hinv.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hU.inter hV) isOpen_ball
  have hC0 : ∀ p ∈ a.retained ×ˢ closedBall (0 : ℂ) Tm,
      (p, (0 : MPt)) ∈ (U ∩ V) ∩ inverse ⁻¹' ball (0 : MPt) (ρ / 2) := by
    intro p hp
    have hU0 : (p, (0 : MPt)) ∈ U := hCU (Set.mk_mem_prod hp (Set.mem_singleton 0))
    have hV0 : (p, (0 : MPt)) ∈ V := hCV (Set.mk_mem_prod hp (Set.mem_singleton 0))
    refine ⟨⟨hU0, hV0⟩, ?_⟩
    have h : inverse (p, charts.evaluate (p, 0)) = 0 := hleft (p, 0) hU0
    have hz : charts.evaluate (p, 0) = 0 := (hE0 p (hUsub hU0).1).1
    rw [hz] at h
    show inverse (p, 0) ∈ ball (0 : MPt) (ρ / 2)
    rw [h]
    exact mem_ball_self (half_pos hρ)
  obtain ⟨A', r, hA', hCA', hr, hrρ, hpt⟩ := an12_pointRadius compact hWopen hC0 (half_pos hρ)
  refine ⟨A ∩ (A' ∩ (B₁ ∩ (B₂ ∩ (Ω ∩ (A₀ ∩ (Ac ∩ (Ug ∩ (u ∩ u₂)))))))), δ, Rd, r, ρ / 2, 1, δ₁,
    R₁, η, m,
    fun i => (charts.moser i).pull, fun dens p => an30c_launchGraphFields charts inverse dens 0 p,
    fun x hx => hx.2.2.2.2.2.1, hδ₁c, hδ₁E, hδ₁R, tubeChart, fun _ _ _ => ⟨rfl, rfl⟩,
    hA.inter (hA'.inter (hB₁.inter (hB₂.inter (hΩ.inter (hA₀.inter (hAc.inter
      (hUgo.inter (hu.inter hu₂)))))))),
    fun x hx => ⟨hCA hx, hCA' hx, hCB₁ hx, hCB₂ hx, hretΩ hx, hCA₀ hx, hCAc hx, hCUg hx, hCu hx,
      hCu₂ hx⟩,
    fun x hx => hx.2.2.2.2.1, hδ, hδn, hRd1, ?_, ?_, hr, hrρ.le, one_pos, hm, hδ₁, hR₁, hη1,
    hη34, fun _ _ _ => ⟨rfl, rfl⟩, into, hR₁c, by linarith, by linarith,
    ⟨1 / (2 * ∑ j, B j), div_pos one_pos (by linarith), ?_⟩, ?_, ?_,
    ⟨min ε₂ δ₁, lt_min hε₂ hδ₁, min_le_right _ _, ?_⟩, ?_⟩
  · linarith
  · linarith
  · intro p hp i z hz
    obtain ⟨y, hy, hk⟩ := an30_thick_coord hz
    exact (an30_marginSet_mem (hzW p hp.2.2.2.2.2.2.2.2.1 z y hy hk) i).2.2
  · intro p hp i j z hz
    obtain ⟨y, hy, hk⟩ := an30_thick_coord hz
    obtain ⟨h3, h4, -⟩ := an30_marginSet_mem (hzW p hp.2.2.2.2.2.2.2.2.1 z y hy.1 hk) i
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · have hy2 := hy.2.1 hij
      have hz2 := (hk 2).2
      have e : z 2 = (M i (p, z) 3 + z 2) - M i (p, z) 3 := by ring
      have hn3 := norm_sub_le (M i (p, z) 3 + z 2) (M i (p, z) 3)
      rw [← e] at hn3
      linarith
    · have hy4 := hy.2.2 hij
      have hz4 := (hk 4).2
      have e : z 4 = (M i (p, z) 4 + z 4) - M i (p, z) 4 := by ring
      have hn4 := norm_sub_le (M i (p, z) 4 + z 4) (M i (p, z) 4)
      rw [← e] at hn4
      linarith
  · intro p hp i j z hz
    obtain ⟨-, -, hTg, -, -⟩ := hgate δ Rd η m hη0 hRd1 (by linarith) (by linarith)
      (by linarith) i j p hp.2.2.2.2.2.2.1 z hz
    exact (charts.moser j).right _ hTg
  · intro p hp i y hy0 hy1 hy2 hy3 hy4
    have hδ'ε : min ε₂ δ₁ ≤ ε₂ := min_le_left _ _
    have hw := mem_iInter.1 (hWu₂ p hp.2.2.2.2.2.2.2.2.2 y (an30PhysPt (y 3, y 4))
      (an30_mem_physSet hy3 hy4)
      (an30_dist_physPt hε₂ y (hy0.trans_le hδ'ε) (hy1.trans_le hδ'ε) (hy2.trans_le hδ'ε))) i
    exact ⟨(charts.moser i).pull (p, y), hw.2, (charts.moser i).right (p, y) hw.1, rfl⟩
  intro p hp
  have hpA := hp.1
  have hpA' := hp.2.1
  have hpts : ∀ x ∈ X, x ∈ charts.points := fun x hx =>
    (show (p, x, (0 : K5Dir)) ∈ charts.base ×ˢ (charts.points ×ˢ charts.angleCoordinates) from
      ((tubes p hpA x hx).1 (false, false) 0 (by rw [norm_zero]; linarith)).1).2.1
  have hinner : ∀ x ∈ ball (0 : MPt) r, ∀ q : K5Dir,
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        (w.1, inverse (w.1, w.2.1), w.2.2)) (p, (x, q)) := by
    intro x hx q
    have hI : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        inverse (w.1, w.2.1)) (p, (x, q)) :=
      (hinv (p, x) (hpt p hpA' x hx).1.2).comp
        (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) => (w.1, w.2.1))
        (analyticAt_fst.prod (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd))
    exact analyticAt_fst.prod (hI.prod (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd))
  have hmemI : ∀ x ∈ ball (0 : MPt) r, ∀ q : K5Dir, ‖q‖ < Rd + m →
      (p, inverse (p, x), q) ∈ charts.rawGraphDomain := fun x hx q hq =>
    hraw p hpA _ (hpts _ (hballρ (ball_subset_ball (half_le_self hρ.le) (hpt p hpA' x hx).2)).1)
      q hq
  refine ⟨⟨fun z hz => hsubΩ (false, false) p hpA z hz,
    fun i w hw => (charts.moser i).analytic _ (htarget i p hpA w hw),
    fun dens i x hx q hq => ⟨?_, fun s => ?_⟩, fun dens i x hx q hq => ?_,
    fun _ _ _ _ _ => rfl, fun i j z hz => ?_⟩,
    fun i z hz => (charts.moser i).left (p, z) (moserDom i p hpA z hz).1,
    fun i z hz => phys i p hpA z hz,
    fun Y hY i j => hgapδ δ Rd η hδδh hRdρ hηeq.le Y hY p
      hp.2.2.2.2.2.2.2.1 i j, ?_⟩
  · exact (an30c_rawScalar_analytic charts i (jointΩ i) _ (hmemI x hx q hq)).comp
      (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        (w.1, inverse (w.1, w.2.1), w.2.2)) (hinner x hx q)
  · have hA := (an30c_rawAngle_analytic charts i _ (hmemI x hx q hq)).comp
      (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        (w.1, inverse (w.1, w.2.1), w.2.2)) (hinner x hx q)
    fin_cases s
    · exact analyticAt_fst.comp
        (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
          charts.rawAngle i (w.1, inverse (w.1, w.2.1), w.2.2)) hA
    · exact analyticAt_snd.comp
        (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
          charts.rawAngle i (w.1, inverse (w.1, w.2.1), w.2.2)) hA
  · have hxρ : x ∈ ball (0 : MPt) ρ := by
      rw [mem_ball_zero_iff] at hx ⊢
      linarith
    exact AnalyticAt.comp (x := (p, (x, q))) (an30c_rawScalar_analytic charts i (jointΩ i) _
      (hraw p hpA x (hpts x (hballρ hxρ).1) q hq))
      (f := fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) => (w.1, w.2.1, w.2.2))
      (analyticAt_fst.prod ((analyticAt_fst.comp (f := Prod.snd) analyticAt_snd).prod
        (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)))
  · obtain ⟨-, hland, hTg, hsc, hne⟩ := hgate δ Rd η m hη0 hRd1 (by linarith) (by linarith)
      (by linarith) i j p hp.2.2.2.2.2.2.1 z hz
    exact ⟨((charts.moser j).analytic _ hTg).comp
        (f := fun w : (GenerationParam k × ℂ) × P9Pt => (w.1, hitTransition
          (fun y => W.frame w.1.1 w.1.2 y) (fun x v t => W.geodesic w.1.1 w.1.2 x v t)
          W.timeRadius W.chartRadius P.physicalChart i j (M i w))) (analyticAt_fst.prod hland),
      (charts.moser j).sourceWithin ((charts.moser j).pullMaps hTg), hsc, hne⟩
  refine ⟨fun dens y hy => ⟨hinv (p, y) (hpt p hpA' y hy).1.2,
      hE4 (p, y) (hUsub (hpt p hpA' y hy).1.1), (hright (p, y) (hpt p hpA' y hy).1.2).2⟩, ?_⟩
  intro r' hr' hr'r m' hm' hm'm dens hdens hd0 μ' φ₀
  have hpt' : ∀ y ∈ ball (0 : MPt) r',
      (p, y) ∈ U ∩ V ∧ inverse (p, y) ∈ ball (0 : MPt) (ρ / 2) :=
    fun y hy => hpt p hpA' y (ball_subset_ball hr'r hy)
  have hinvX : ∀ y ∈ ball (0 : MPt) r',
      inverse (p, y) ∈ X ∧ inverse (p, y) ∈ X₁ ∧ inverse (p, y) ∈ X₂ ∧
        inverse (p, y) ∈ ball (0 : MPt) (ρ / 2) := by
    intro y hy
    have h := (hpt' y hy).2
    have h' := hballρ (ball_subset_ball (half_le_self hρ.le) h)
    exact ⟨h'.1, h'.2.1, h'.2.2, h⟩
  refine ⟨an12_evaluationBlock charts hUsub hinv hleft (fun z hz => (hright z hz).2)
      (fun p hp => (hE0 p hp).1) (fun p hp => (hE0 p hp).2) hr'
      (fun y hy => (hpt' y hy).1) dens hdens hd0 μ' φ₀ δ Rd (ρ / 2) 1 δ₁ R₁ η m',
    an12_graphPart atlasSame P present W charts p hm' (moserDom · p hpA) (tubes p hpA)
      (fun i z hz => phys i p hpA z (thickening_mono hm'm _ hz)) into (hread p hp.2.2.1)
      (fun y hy => ⟨(hinvX y hy).1, (hinvX y hy).2.1, (hinvX y hy).2.2.2⟩) dens μ' φ₀,
    an12_skyBlock P W charts p (fun x hx => (tubes p hpA x hx).2) (hsky p hp.2.2.2.1)
      (fun y hy => ⟨(hinvX y hy).1, (hinvX y hy).2.2.1⟩) dens μ' φ₀⟩

end ProjectiveTwistorEinsteinGerms.Cards
