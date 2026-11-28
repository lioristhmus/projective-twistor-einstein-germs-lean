module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_quotient_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_flow_classes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_hausdorff_quotient_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_transverse_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_cone_closed_test
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_local_chart_descent
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_1_family_short_quotient_charts_v1` (Card 12, Block E-3)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology Metric WithLp
open scoped BigOperators

private theorem fqc_analyticAt_det {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ
    (fun i _ => h (σ i) i))

private theorem fqc_analyticAt_adjugate {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  apply fqc_analyticAt_det
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha, ite_true]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_apply, ha, ite_false] using h a b

private theorem fqc_analyticAt_inv_comp {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hx : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((fqc_analyticAt_det M h).fun_inv hx).fun_mul (fqc_analyticAt_adjugate M h i j)

private theorem fqc_sectionSpin (nr : T_4_2_null_readout)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (R r : ℝ)
    (hF : IsRadialFrameOn g R F) (hr : r ≤ R) (q : ShortNullCone g r) :
    ∃ (c : Bool × Bool) (Z : ShortNullCone g r → ℂ × ℂ),
      ∀ᶠ v in 𝓝 q, ContinuousAt Z v ∧ ‖Z v‖ < 5 / 4 ∧
        ∃ a : ℂˣ, v.val.2 = (a : ℂ) • (F v.val.1).mulVec (nullDir c (Z v)) := by
  classical
  let W := fun v : ShortNullCone g r => ((F v.val.1)⁻¹).mulVec v.val.2
  have hball (v : ShortNullCone g r) : v.val.1 ∈ ball (0 : Point) R := by
    have hb : ‖v.val.1‖ ≤ ‖(toLp 2 v.val.1 : EuclideanSpace ℂ Index)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i => PiLp.norm_apply_le (toLp 2 v.val.1 : EuclideanSpace ℂ Index) i)
    exact mem_ball_zero_iff.mpr ((hb.trans_lt v.property.1).trans_le hr)
  have hdet (v : ShortNullCone g r) : (F v.val.1).det ≠ 0 := by
    intro hzero
    have h := congrArg Matrix.det (hF.2 v.val.1 (hball v)).2.1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hzero, zero_mul, zero_mul] at h
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero h.symm
  have hvel (v : ShortNullCone g r) : (F v.val.1).mulVec (W v) = v.val.2 := by
    simp only [W, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet v)),
      Matrix.one_mulVec]
  have hnull (v : ShortNullCone g r) : metricPair metric (W v) (W v) = 0 := by
    rw [← (hF.2 v.val.1 (hball v)).2.1]
    unfold metricPair
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hvel]
    exact v.property.2.2
  have hW (q : ShortNullCone g r) (i : Index) : ContinuousAt (fun v => W v i) q := by
    change ContinuousAt (fun v : ShortNullCone g r => ∑ j, (F v.val.1)⁻¹ i j * v.val.2 j) q
    apply tendsto_finsetSum Finset.univ
    intro j _
    have hbase : ContinuousAt (fun u : ShortNullCone g r => u.val.1) q :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hentry : ContinuousAt (fun x => (F x)⁻¹ i j) q.val.1 :=
      (fqc_analyticAt_inv_comp F (hF.2 _ (hball q)).1 (hdet q) i j).continuousAt
    have hcoord : ContinuousAt (fun u : ShortNullCone g r => u.val.2 j) q :=
      ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    have hcomp : ContinuousAt (fun u : ShortNullCone g r => (F u.val.1)⁻¹ i j) q :=
      Filter.Tendsto.comp hentry.tendsto hbase.tendsto
    exact hcomp.mul hcoord
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖W q i‖) Finset.univ_nonempty
  have hp : W q p ≠ 0 := by
    intro h
    have hz : W q = 0 := by
      ext i
      simpa [h] using hmax i (Finset.mem_univ i)
    exact q.property.2.1 (by simpa [hz] using (hvel q).symm)
  let c : Bool × Bool := (decide (p.1 = 1), decide (p.2 = 1))
  have hc : (p1Hat c.1, p1Hat c.2) = p := by
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> decide
  let Z := fun v : ShortNullCone g r =>
    (W v (p1Other c.1, p1Hat c.2) / W v p, W v (p1Hat c.1, p1Other c.2) / W v p)
  have hz : ContinuousAt Z q := ((hW q _).div (hW q p) hp).prodMk ((hW q _).div (hW q p) hp)
  have bound (i : Index) : ‖W q i / W q p‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hp)]
    exact hmax i (Finset.mem_univ i)
  have hnorm : ‖Z q‖ ≤ 1 := norm_prod_le_iff.mpr ⟨bound _, bound _⟩
  refine ⟨c, Z, ?_⟩
  filter_upwards [(hW q p).eventually_ne hp, hz.norm.eventually_lt continuousAt_const
    (show ‖Z q‖ < 5 / 4 by linarith)] with v hv hb
  refine ⟨((hW v _).div (hW v p) hv).prodMk ((hW v _).div (hW v p) hv), hb, Units.mk0 (W v p) hv, ?_⟩
  have hdir := nr.2 c (W v) (hnull v) (hc ▸ hv)
  rw [hc] at hdir
  calc v.val.2 = (F v.val.1).mulVec (W v) := (hvel v).symm
    _ = _ := by
      conv_lhs => rw [hdir]
      rw [Matrix.mulVec_smul]
      rfl

theorem S_6_1_family_short_quotient_charts_v1_v1
    (flowClasses : T_6_1_family_short_flow_classes_v1)
    (haus : T_6_1_family_short_hausdorff_quotient_v1)
    (slice : T_4_2_short_open_slice)
    (sep : T_4_2_short_time_separation)
    (unique : T_4_2_short_transverse_uniqueness)
    (nr : T_4_2_null_readout)
    (branches : T_4_2_sky_branch)
    (parent : T_4_2_short_free_parent)
    (back : T_4_2_short_open_hit_return)
    (cone : T_4_2_short_cone_closed_test)
    (descend : T_4_2_short_local_chart_descent) :
    T_6_1_family_short_quotient_charts_v1 := by
  classical
  intro ρ₀ R K T hR hRT hRρ
  dsimp only
  let d := T / 32
  let C := 4 * ρ₀ / d ^ 2
  let δ := min (min d R) ((1 / 72) / (C + 1))
  obtain ⟨hδ, hδR, hδT, _, _, hFam⟩ := flowClasses ρ₀ R K T hR hRT hRρ
  have hT : 0 < T := by linarith
  intro g F γ hf r hr hrr A
  obtain ⟨hChart, _, _, _⟩ := hFam g F γ hf
  have hOpenQ : IsOpenQuotientMap (Quotient.mk (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))) :=
    (haus ρ₀ R K T hR hRT hRρ g F γ hf r hr hrr).2.1
  have enlarge (c : Bool × Bool) (w : Fin 5 → ℂ) (h : w ∈ canonChart δ c) : w ∈ canonChart R c :=
    ⟨h.1.trans_le hδR, h.2⟩
  have hparent (c : Bool × Bool) : IsOpen (canonChart δ c) := by
    have hb : Continuous (hitBase c) := by
      apply continuous_pi
      intro i
      unfold hitBase
      split_ifs <;> first | exact continuous_const | exact continuous_apply _
    exact (isOpen_lt hb.norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
       (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))
  have hmember (c : Bool × Bool) (b : Fin 5 → ℂ) (hb : b ∈ canonChart δ c) (θ : ℂ → ℂ)
      (hinv : ∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧
        γ (hitBase c b) (canonDir F c b) (θ u) (p1Hat c.1, p1Hat c.2) = u)
      (S : ShortDirection g r) (u : ℂ) (hu : ‖u‖ < T / 2)
      (hsrep : shortRep S (γ (hitBase c b) (canonDir F c b) u)
        (deriv (γ (hitBase c b) (canonDir F c b)) u)) :
      S ∈ shortGraphPlaque g r δ (γ (hitBase c b) (canonDir F c b)) θ := by
    let f := γ (hitBase c b) (canonDir F c b)
    let p := (p1Hat c.1, p1Hat c.2)
    obtain ⟨q, _, hx, _⟩ := id hsrep
    have hball := q.property.1
    rw [hx] at hball
    have hc := (PiLp.norm_apply_le (toLp 2 (f u) : EuclideanSpace ℂ Index) p).trans_lt hball
    change ‖f u p‖ < r at hc
    have hcδ : f u p ∈ ball 0 δ := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨hθ, he⟩ := hinv _ hcδ
    have bound := (sep g F γ ρ₀ R K T hf c b (enlarge c _ hb) (θ (f u p)) u
      (by linarith) (by linarith)).1
    change ‖u - θ (f u p)‖ ≤ 2 * ‖f u p - f (θ (f u p)) p‖ at bound
    change f (θ (f u p)) p = f u p at he
    rw [he, sub_self, norm_zero, mul_zero] at bound
    have eq := sub_eq_zero.mp (norm_le_zero_iff.mp bound)
    refine ⟨_, hcδ, ?_⟩
    rw [← eq]
    exact hsrep
  have hMap (c : Bool × Bool) :
      let D := shortTransverseDomain g F γ r R K T δ c
      let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
      IsOpen D ∧ ∃ chart : D → Quotient L, Continuous chart ∧
        ∀ (w : D) (B : Quotient L), chart w = B ↔ shortChartIncidence g F γ r R K T c w.val B := by
    let D := shortTransverseDomain g F γ r R K T δ c
    let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
    let Q := Quotient.mk L
    let I := shortChartIncidence g F γ r R K T c
    have uniqueness (w : Fin 5 → ℂ) (hw : w ∈ canonChart δ c) (A' B' : Quotient L)
        (hA' : I w A') (hB' : I w B') : A' = B' := by
      obtain ⟨t, P, ht, hP, rfl⟩ := hA'
      obtain ⟨s, P', hs, hP', rfl⟩ := hB'
      obtain ⟨θ, _, hinv, cl⟩ := hChart c w hw
      exact Quotient.sound
        ((cl r hr hrr _ (hmember c w hw θ hinv P t ht hP) _).mpr
          (hmember c w hw θ hinv P' s hs hP'))
    have transport (O : Set (Quotient L)) (ho : IsOpen O) (w : Fin 5 → ℂ)
        (hw : w ∈ canonChart δ c) (A' : Quotient L) (hA' : A' ∈ O) (hi : I w A') :
        ∀ᶠ w' in 𝓝 w, w' ∈ canonChart δ c ∧ ∃ B ∈ O, I w' B := by
      obtain ⟨t, P, ht, hP, rfl⟩ := hi
      have hop : IsOpen (Q ⁻¹' O) := ho.preimage continuous_quotient_mk'
      have h := slice g F γ ρ₀ R K T r hf c w t (enlarge c _ hw) (by linarith)
        (Q ⁻¹' O) P hA' hop hP
      filter_upwards [(hparent c).mem_nhds hw, h] with w' hw' h'
      obtain ⟨P', hP'O, hrep⟩ := h'
      exact ⟨hw', Q P', hP'O, t, P', ht, hrep, rfl⟩
    let chart : D → Quotient L := fun w => Classical.choose w.property.2
    have spec (w : D) : I w.val (chart w) := Classical.choose_spec w.property.2
    refine ⟨isOpen_iff_mem_nhds.mpr ?_, chart, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwc, A', hA'⟩ := hw
      exact (transport univ isOpen_univ w hwc A' (mem_univ _) hA').mono fun v hv =>
        ⟨hv.1, hv.2.choose, hv.2.choose_spec.2⟩
    · apply continuous_def.mpr
      intro O ho
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      have h := transport O ho w.val w.property.1 (chart w) hw (spec w)
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually h] with w' hw'
      obtain ⟨B, hB, hIB⟩ := hw'.2
      change chart w' ∈ O
      rw [uniqueness w'.val w'.property.1 (chart w') B (spec w') hIB]
      exact hB
    · intro w B
      exact ⟨fun he => he ▸ spec w, uniqueness w.val w.property.1 (chart w) B (spec w)⟩
  have hSep (c : Bool × Bool) (w z : Fin 5 → ℂ) (hw : w ∈ canonChart δ c) (hz : z ∈ canonChart δ c)
      (B : Quotient (Relation.EqvGen.setoid (shortFlowStep g γ r R K T)))
      (hA' : shortChartIncidence g F γ r R K T c w B)
      (hB' : shortChartIncidence g F γ r R K T c z B) : w = z := by
    obtain ⟨t, P, ht, hP, eP⟩ := hA'
    obtain ⟨s, Q, hs, hQ, eQ⟩ := hB'
    have related : shortFlowRelated g γ r R K T P Q := Quotient.exact (eP.trans eQ.symm)
    obtain ⟨θ, dθ, iθ, cθ⟩ := hChart c w hw
    obtain ⟨η, dη, iη, cη⟩ := hChart c z hz
    have hmP := hmember c w hw θ iθ P t ht hP
    have hmQ := hmember c z hz η iη Q s hs hQ
    apply unique g F γ ρ₀ R K T hf δ r c w z θ η hδ (enlarge c _ hw) (enlarge c _ hz)
      dθ dη iθ iη ⟨P, hmP⟩
    intro S hS
    have hPS := (cθ r hr hrr P hmP S).mpr hS
    exact (cη r hr hrr Q hmQ S).mp (.trans _ _ _ (.symm _ _ related) hPS)
  have hSec (q : ShortNullCone g r) :
      ∃ (c : Bool × Bool) (W : ShortNullCone g r → Fin 5 → ℂ),
        ∀ᶠ v in 𝓝 q, ContinuousAt W v ∧ W v ∈ shortTransverseDomain g F γ r R K T δ c ∧
          shortChartIncidence g F γ r R K T c (W v) (Quotient.mk _ (Quotient.mk _ v)) := by
    obtain ⟨c, Z, hinfo⟩ := fqc_sectionSpin nr g F R r hf.2.2.2.2.2.1 (by linarith) q
    let Amap := fun v : ShortNullCone g r => (v.val.1, Z v)
    let Bmap := fun v : ShortNullCone g r => skyBranch F γ T δ v.val.1 c (Z v)
    let W := fun v : ShortNullCone g r => (Bmap v).1
    have h3δ : 3 * δ ≤ T := by linarith
    obtain ⟨hbranch, hdiff⟩ := branches g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl
    have hbase (v : ShortNullCone g r) : ‖v.val.1‖ < δ / 5 :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (toLp 2 v.val.1 : EuclideanSpace ℂ Index))).2
        (fun i => PiLp.norm_apply_le (toLp 2 v.val.1 : EuclideanSpace ℂ Index) i)).trans_lt
        (v.property.1.trans_le hrr)
    have hopen : IsOpen {y : Point × (ℂ × ℂ) | ‖y.1‖ < δ / 5 ∧ ‖y.2.1‖ < 5 / 4 ∧ ‖y.2.2‖ < 5 / 4} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
         (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    refine ⟨c, W, ?_⟩
    filter_upwards [hinfo] with v hv
    obtain ⟨hZ, hz, a, hk⟩ := hv
    obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
    have hA' : ContinuousAt Amap v := (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk hZ
    have hB' : ContinuousAt Bmap v :=
      (((hdiff c (Amap v) ⟨hbase v, hz₁, hz₂⟩).differentiableAt
        (hopen.mem_nhds ⟨hbase v, hz₁, hz₂⟩)).continuousAt).comp hA'
    have hits := (hbranch v.val.1 c (Z v) (hbase v) hz₁ hz₂).1
    have hwR : W v ∈ canonChart R c := ⟨hits.1.1.trans_le hδR, hits.1.2⟩
    obtain ⟨θ, _, _, full⟩ := parent g F γ ρ₀ R K T hf c (W v) hwR
    have invθ (u : ℂ) (hu : u ∈ ball 0 δ) :
        ‖θ u‖ < T / 2 ∧ γ (hitBase c (W v)) (canonDir F c (W v)) (θ u) (p1Hat c.1, p1Hat c.2) = u := by
      have h := full u (ball_subset_ball (by linarith : δ ≤ T / 8) hu)
      exact ⟨h.2.1, h.2.2.1⟩
    let x := v.val.1
    let f := γ (hitBase c (W v)) (canonDir F c (W v))
    let u := x (p1Hat c.1, p1Hat c.2)
    have hu := back g F γ ρ₀ R K T hf δ r hδ hδR hrr x c (Z v) v.property.1 hz₁ hz₂
      (W v) (Bmap v).2.1 (Bmap v).2.2 hits θ invθ
    let speed := deriv f (θ u)
    let scale : ℂˣ := a * Units.mk0 (Bmap v).2.1 hits.2.1
    have hvs : v.val.2 = (scale : ℂ) • speed := by
      rw [hk, ← hu.2.2.2.1, smul_smul]
      rfl
    have hs : speed ≠ 0 := fun h => v.property.2.1 (by simpa [h] using hvs)
    have hn : metricPair (g x) speed speed = 0 := by
      have h := v.property.2.2
      rw [hvs] at h
      simpa [metricPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, scale.ne_zero] using h
    let v' : ShortNullCone g r := ⟨(x, speed), v.property.1, hs, hn⟩
    have hp : shortRep (Quotient.mk _ v) (f (θ u)) speed := by
      refine ⟨v', Quotient.sound ?_, hu.2.2.1.symm, rfl⟩
      exact ⟨rfl, scale, hvs⟩
    have inc : shortChartIncidence g F γ r R K T c (W v) (Quotient.mk _ (Quotient.mk _ v)) :=
      ⟨θ u, Quotient.mk _ v, (invθ u hu.1).1, hp, rfl⟩
    exact ⟨continuous_fst.continuousAt.comp hB', ⟨hits.1, _, inc⟩, inc⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep A
  obtain ⟨q, rfl⟩ := Quotient.exists_rep p
  let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
  let π : ShortNullCone g r → Quotient L := fun v => Quotient.mk L (Quotient.mk _ v)
  obtain ⟨c, W, hW⟩ := hSec q
  obtain ⟨openD, a, ha, graph⟩ := hMap c
  let D := shortTransverseDomain g F γ r R K T δ c
  have inject : Function.Injective a := by
    intro u v eq
    apply Subtype.ext
    exact hSep c u.val v.val u.property.1 v.property.1 (a v)
      ((graph u _).mp eq) ((graph v _).mp rfl)
  have openπ : IsOpenMap π := hOpenQ.isOpenMap.comp (cone g r).1.isOpenMap
  obtain ⟨V, hV, emb, hit⟩ := descend _ _ _ π D a q W openπ openD ha inject (by
    filter_upwards [hW] with v hv
    exact ⟨hv.1, hv.2.1, (graph _ _).mpr hv.2.2⟩)
  let U : Set (Fin 5 → ℂ) := Subtype.val '' V
  have inD (w : U) : w.val ∈ D := by
    obtain ⟨b, _, e⟩ := w.property
    exact e ▸ b.property
  let rep (w : U) : D := ⟨w.val, inD w⟩
  have inV (w : U) : rep w ∈ V := by
    obtain ⟨b, hb, e⟩ := w.property
    exact (show b = rep w from Subtype.ext e) ▸ hb
  let h : U ≃ₜ V :=
    { toFun := fun w => ⟨rep w, inV w⟩
      invFun := fun b => ⟨b.val.val, b.val, b.property, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨c, U, (fun w => a (h w).val), openD.isOpenMap_subtype_val _ hV,
    fun w hw => inD ⟨w, hw⟩, emb.comp h.isOpenEmbedding, ?_, fun w B => graph (rep w) B⟩
  obtain ⟨b, hb⟩ := hit
  exact ⟨h.symm b, (congrArg (fun z : V => a z.val) (h.apply_symm_apply b)).trans hb⟩

end ProjectiveTwistorEinsteinGerms.Cards
