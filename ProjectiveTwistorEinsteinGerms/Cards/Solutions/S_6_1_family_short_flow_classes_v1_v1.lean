module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_flow_classes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_family_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_invariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_step
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_core_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_spin_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_hit_return
import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_1_family_short_flow_classes_v1` (Card 10, Block E-1)
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set Topology Filter
open scoped Matrix

theorem S_6_1_family_short_flow_classes_v1_v1
    (graphs : T_4_2_short_family_graph)
    (parent : T_4_2_short_free_parent)
    (est : T_4_2_hit_estimates)
    (spin : T_4_2_null_readout)
    (inv : T_4_2_short_plaque_invariance)
    (step : T_4_2_short_plaque_step)
    (covering : T_4_2_short_core_cover)
    (back : T_4_2_short_hit_return)
    (branches : T_4_2_sky_branch)
    (openSpin : T_4_2_short_open_spin_chart)
    (openBack : T_4_2_short_open_hit_return) :
    T_6_1_family_short_flow_classes_v1 := by
  intro ρ₀ R K T hR hRT hRρ
  let d := T / 32
  let C := 4 * ρ₀ / d ^ 2
  let δ := min (min d R) ((1 / 72) / (C + 1))
  obtain ⟨hδ, hδR, _, _, hall⟩ := graphs ρ₀ R K T hR hRT hRρ
  have hδT : δ ≤ T / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ5 : 0 < δ / 5 := by linarith
  have hδ5T : δ / 5 ≤ T / 32 := by linarith
  have hT : 0 < T := by linarith
  refine ⟨hδ, hδR, hδT, hδ5, hδ5T, ?_⟩
  intro g F γ hf
  have hChart : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δ c →
      let p := (p1Hat c.1, p1Hat c.2)
      let f := γ (hitBase c w) (canonDir F c w)
      ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 δ) ∧
        (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) p = u) ∧
        ∀ r : ℝ, 0 < r → r ≤ δ / 5 →
          ∀ P ∈ shortGraphPlaque g r δ f θ, ∀ Q : ShortDirection g r,
            shortFlowRelated g γ r R K T P Q ↔ Q ∈ shortGraphPlaque g r δ f θ := by
    intro c w hw
    let x := hitBase c w
    let k := canonDir F c w
    let p := (p1Hat c.1, p1Hat c.2)
    let f := γ x k
    obtain ⟨θ, _, hd, hi, _, hsub⟩ := hall g F γ hf c w hw
    have hx : ‖x‖ < R := hw.1.trans_le hδR
    have hwR : w ∈ canonChart R c := ⟨hx, hw.2⟩
    obtain ⟨_, hnear, hk⟩ := (est g F γ ρ₀ R K T hf).1 c w hx hw.2.1 hw.2.2
    have hp : 1 / 50 < ‖k p‖ := by
      have h := norm_sub_le (k p) (k p - 1)
      rw [sub_sub_cancel, norm_one] at h
      change ‖k p - 1‖ ≤ _ at hnear
      linarith
    have hnull : metricPair (g x) k k = 0 := by
      let v := nullDir c (hitDir w)
      have he : metricPair (((F x)ᵀ * g x) * F x) v v = metricPair (g x) k k := by
        unfold metricPair
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
        rfl
      rw [← he, (hf.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr hx)).2.1]
      exact spin.1 c (hitDir w)
    obtain ⟨θ₀, _, _, hparent⟩ := parent g F γ ρ₀ R K T hf c w hwR
    have htime (u : ℂ) (hu : u ∈ ball 0 δ) : ‖θ u‖ ≤ 4 * ‖u‖ ∧ f (θ u) p = u := by
      obtain ⟨ht, hproj⟩ := hi u hu
      refine ⟨?_, hproj⟩
      by_cases small : ‖u‖ < T / 8
      · obtain ⟨hb, _, _, huniq⟩ := hparent u (mem_ball_zero_iff.mpr small)
        rw [huniq (θ u) (by linarith) hproj]
        exact hb
      · linarith [le_of_not_gt small]
    refine ⟨θ, hd, hi, ?_⟩
    intro r hr hrδ P hP Q
    have hrT : r ≤ T / 32 := hrδ.trans hδ5T
    constructor
    · intro rel
      exact (inv g F γ ρ₀ R K T hf x k p hx hk hp δ r θ (by linarith) (by linarith)
        hi P Q rel).mp hP
    · intro hQ
      exact Relation.EqvGen.rel _ _ (step g F γ ρ₀ R K T hf x k p hx hk hp hnull
        δ r θ hrT hd.continuousOn htime (hsub r hr).1.isPreconnected P Q hP hQ)
  have hClasses : ∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ P : ShortDirection g r,
      ∃ (x k : Point) (c : Bool × Bool) (z : ℂ × ℂ) (a : ℂˣ)
        (w : Fin 5 → ℂ) (s τ : ℂ) (θ : ℂ → ℂ),
        shortRep P x k ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
        k = (a : ℂ) • (F x).mulVec (nullDir c z) ∧ skyHits F γ T δ x c z w s τ ∧
        DifferentiableOn ℂ θ (ball 0 δ) ∧
        let f := γ (hitBase c w) (canonDir F c w)
        (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) (p1Hat c.1, p1Hat c.2) = u) ∧
        ∀ Q : ShortDirection g r, shortFlowRelated g γ r R K T P Q ↔
          Q ∈ shortGraphPlaque g r δ f θ := by
    intro r hr hrδ P
    obtain ⟨q, rfl⟩ := Quotient.exists_rep P
    let x := q.val.1
    let k := q.val.2
    have hx : ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r := q.property.1
    obtain ⟨c, z, a, hz₁, hz₂, hk, hits, _, _, _⟩ :=
      covering g F γ ρ₀ R K T hf δ hδ hδR x k (hx.trans_le hrδ) q.property.2.1 q.property.2.2
    let b := skyBranch F γ T δ x c z
    let w := b.1
    let s := b.2.1
    let τ := b.2.2
    change skyHits F γ T δ x c z w s τ at hits
    obtain ⟨θ, hd, ht, classes⟩ := hChart c w hits.1
    let f := γ (hitBase c w) (canonDir F c w)
    let u := x (p1Hat c.1, p1Hat c.2)
    obtain ⟨hu, _, hpos, hvel, _⟩ :=
      back g F γ ρ₀ R K T hf δ r hδ hδR hrδ x c z hx hz₁ hz₂ w s τ hits θ ht
    let v := deriv f (θ u)
    let scale : ℂˣ := a * Units.mk0 s hits.2.1
    have hkv : k = (scale : ℂ) • v := by
      rw [hk, ← hvel, smul_smul]
      rfl
    have vne : v ≠ 0 := by
      intro hv
      exact q.property.2.1 (by simpa [hv] using hkv)
    have nullv : metricPair (g x) v v = 0 := by
      have h : metricPair (g x) k k = 0 := q.property.2.2
      rw [hkv] at h
      simpa [metricPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, scale.ne_zero] using h
    let q' : ShortNullCone g r := ⟨(x, v), hx, vne, nullv⟩
    have hrep : shortRep (Quotient.mk _ q) (f (θ u)) v := by
      refine ⟨q', Quotient.sound ?_, hpos.symm, rfl⟩
      exact ⟨rfl, scale, hkv⟩
    refine ⟨x, k, c, z, a, w, s, τ, θ, ⟨q, rfl, rfl, rfl⟩, hz₁, hz₂, hk, hits, hd, ht, ?_⟩
    exact classes r hr hrδ _ ⟨u, hu, hrep⟩
  have hCore : ∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ (q : ShortNullCone g r) (Q : ShortDirection g r),
      shortFlowRelated g γ r R K T (Quotient.mk _ q) Q →
      ∃ (c : Bool × Bool) (z s : ℂ × ℂ), ‖z‖ ≤ 1 ∧ ‖s‖ ≤ T / 2 ∧
        let w := (skyBranch F γ T δ q.val.1 c z).1
        let f := γ (hitBase c w) (canonDir F c w)
        shortRep (Quotient.mk _ q) (f s.1) (deriv f s.1) ∧
        shortRep Q (f s.2) (deriv f s.2) := by
    intro r hr hrr q Q rel
    obtain ⟨x, k, c, z, a, w, b, τ, θ, hrep, hz₁, hz₂, _, hit, _, invθ, iffClass⟩ :=
      hClasses r hr hrr (Quotient.mk _ q)
    obtain ⟨q', hqq, hx, _⟩ := hrep
    have hxq : q'.val.1 = q.val.1 := (Quotient.exact hqq).1
    have hxbase : x = q.val.1 := hx.symm.trans hxq
    rw [hxbase] at hit
    have hn : ‖q.val.1‖ < δ / 5 := ((pi_norm_le_iff_of_nonneg (norm_nonneg
      (toLp 2 q.val.1 : EuclideanSpace ℂ Index))).2
        (fun i => PiLp.norm_apply_le (toLp 2 q.val.1 : EuclideanSpace ℂ Index) i)).trans_lt
        (q.property.1.trans_le hrr)
    have branch := (branches g F γ ρ₀ R K T δ T hf hδ hδR (by linarith) le_rfl).1
      q.val.1 c z hn (by linarith) (by linarith)
    have hw := (branch.2 w b τ hit).1
    obtain ⟨u, hu, hP⟩ := (iffClass _).mp (Relation.EqvGen.refl _)
    obtain ⟨v, hv, hQ⟩ := (iffClass _).mp rel
    refine ⟨c, z, (θ u, θ v), norm_prod_le_iff.mpr ⟨hz₁, hz₂⟩,
      norm_prod_le_iff.mpr ⟨(invθ u hu).1.le, (invθ v hv).1.le⟩, ?_⟩
    dsimp only
    rw [← hw]
    exact ⟨hP, hQ⟩
  have hOpenHit : ∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ q : ShortNullCone g r,
      ∃ (c : Bool × Bool) (W : ShortNullCone g r → Fin 5 → ℂ), ContinuousAt W q ∧
      ∀ᶠ v in 𝓝 q, W v ∈ canonChart δ c ∧
        let f := γ (hitBase c (W v)) (canonDir F c (W v))
        ∃ θ : ℂ → ℂ,
          (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) (p1Hat c.1, p1Hat c.2) = u) ∧
          ∀ P : ShortDirection g r, shortFlowRelated g γ r R K T (Quotient.mk _ v) P ↔
            P ∈ shortGraphPlaque g r δ f θ := by
    intro r hr hrδ q
    obtain ⟨c, Z, _, hZ, hinfo⟩ := openSpin g F R r hf.2.2.2.2.2.1 (by linarith) q
    let A := fun v : ShortNullCone g r => (v.val.1, Z v)
    let B := fun v : ShortNullCone g r => skyBranch F γ T δ v.val.1 c (Z v)
    let W := fun v : ShortNullCone g r => (B v).1
    have h3δ : 3 * δ ≤ T := by linarith
    obtain ⟨hbranch, hdiff⟩ := branches g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl
    have hbase (v : ShortNullCone g r) : ‖v.val.1‖ < δ / 5 :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (toLp 2 v.val.1 : EuclideanSpace ℂ Index))).2
        (fun i => PiLp.norm_apply_le (toLp 2 v.val.1 : EuclideanSpace ℂ Index) i)).trans_lt
        (v.property.1.trans_le hrδ)
    have hopen : IsOpen {y : Point × (ℂ × ℂ) | ‖y.1‖ < δ / 5 ∧ ‖y.2.1‖ < 5 / 4 ∧ ‖y.2.2‖ < 5 / 4} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
         (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have hA : ContinuousAt A q := (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk hZ
    have zq := max_lt_iff.mp hinfo.self_of_nhds.1
    have hB : ContinuousAt B q :=
      (((hdiff c (A q) ⟨hbase q, zq⟩).differentiableAt (hopen.mem_nhds ⟨hbase q, zq⟩)).continuousAt).comp hA
    refine ⟨c, W, continuous_fst.continuousAt.comp hB, ?_⟩
    filter_upwards [hinfo] with v hv
    obtain ⟨hz, a, hk⟩ := hv
    obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
    have hits := (hbranch v.val.1 c (Z v) (hbase v) hz₁ hz₂).1
    obtain ⟨θ, _, invθ, cls⟩ := hChart c (W v) hits.1
    refine ⟨hits.1, θ, invθ, ?_⟩
    let x := v.val.1
    let f := γ (hitBase c (W v)) (canonDir F c (W v))
    let u := x (p1Hat c.1, p1Hat c.2)
    have hu := openBack g F γ ρ₀ R K T hf δ r hδ hδR hrδ x c (Z v) v.property.1 hz₁ hz₂
      (W v) (B v).2.1 (B v).2.2 hits θ invθ
    let speed := deriv f (θ u)
    let scale : ℂˣ := a * Units.mk0 (B v).2.1 hits.2.1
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
    exact cls r hr hrδ _ ⟨u, hu.1, hp⟩
  exact ⟨hChart, hClasses, hCore, hOpenHit⟩

end ProjectiveTwistorEinsteinGerms.Cards
