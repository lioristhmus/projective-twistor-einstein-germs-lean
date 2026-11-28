module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_holomorphic_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_flow_classes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_quotient_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_affine_meeting
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_normalized_spinor_scale
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_footprint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_1_family_short_holomorphic_atlas_v1` (Card 13, Block E-4)
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Topology Metric WithLp
open scoped Matrix

theorem S_6_1_family_short_holomorphic_atlas_v1_v1
    (flowClasses : T_6_1_family_short_flow_classes_v1)
    (qCharts : T_6_1_family_short_quotient_charts_v1)
    (sep : T_4_2_short_time_separation)
    (est : T_4_2_hit_estimates)
    (agree : T_4_2_short_affine_meeting)
    (normalize : T_4_3_normalized_spinor_scale)
    (nr : T_4_2_null_readout)
    (branch : T_4_2_sky_branch)
    (bounds : T_4_2_sky_branch_estimates)
    (parents : T_4_2_short_free_parent)
    (back : T_4_2_short_open_hit_return)
    (footprint : T_4_2_short_hit_footprint)
    (unique : T_4_2_hit_unique)
    (holo : T_4_2_hit_open_holo) :
    T_6_1_family_short_holomorphic_atlas_v1 := by
  classical
  intro ρ₀ R K T hR hRT hRρ
  dsimp only
  let d := T / 32
  let C := 4 * ρ₀ / d ^ 2
  let δ := min (min d R) ((1 / 72) / (C + 1))
  obtain ⟨hδ, hδR, hδT, _, hδ5T, hFam⟩ := flowClasses ρ₀ R K T hR hRT hRρ
  have hT : 0 < T := by linarith
  intro g F γ hf r hr hr11
  obtain ⟨hChart, _, _, _⟩ := hFam g F γ hf
  have hr5 : r ≤ δ / 5 := by linarith
  have hrT32 : r ≤ T / 32 := hr5.trans hδ5T
  have hCommon (c d' : Bool × Bool) (w z : Fin 5 → ℂ) (hw : w ∈ canonChart δ c)
      (hz : z ∈ canonChart δ d') (A : Quotient (Relation.EqvGen.setoid (shortFlowStep g γ r R K T)))
      (hA : shortChartIncidence g F γ r R K T c w A)
      (hB : shortChartIncidence g F γ r R K T d' z A) :
      let f := γ (hitBase c w) (canonDir F c w)
      let h := γ (hitBase d' z) (canonDir F d' z)
      ∃ (s t : ℂ) (a : ℂˣ), ‖s‖ < 2 * r ∧ ‖t‖ < 2 * r ∧ ‖s‖ < T / 2 ∧ ‖t‖ < T / 2 ∧
        f s = h t ∧ deriv h t = (a : ℂ) • deriv f s := by
    obtain ⟨t₀, P, ht₀, hP, eP⟩ := hA
    obtain ⟨t, Q, ht, hQ, eQ⟩ := hB
    have related : shortFlowRelated g γ r R K T P Q := Quotient.exact (eP.trans eQ.symm)
    let f := fun b => γ (hitBase c b) (canonDir F c b)
    let p := (p1Hat c.1, p1Hat c.2)
    have enlarge (b : Fin 5 → ℂ) (h : b ∈ canonChart δ c) : b ∈ canonChart R c := ⟨h.1.trans_le hδR, h.2⟩
    have member (b : Fin 5 → ℂ) (hb : b ∈ canonChart δ c) (θ : ℂ → ℂ)
        (hinv : ∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f b (θ u) p = u) (S : ShortDirection g r) (u : ℂ)
        (hu : ‖u‖ < T / 2) (hsrep : shortRep S (f b u) (deriv (f b) u)) :
        S ∈ shortGraphPlaque g r δ (f b) θ := by
      obtain ⟨q, _, hx, _⟩ := id hsrep
      have hball := q.property.1
      rw [hx] at hball
      have hc := (PiLp.norm_apply_le (toLp 2 (f b u) : EuclideanSpace ℂ Index) p).trans_lt hball
      change ‖f b u p‖ < r at hc
      have hcδ : f b u p ∈ ball 0 δ := mem_ball_zero_iff.mpr (by linarith)
      obtain ⟨hθ, he⟩ := hinv _ hcδ
      have bound := (sep g F γ ρ₀ R K T hf c b (enlarge _ hb) (θ (f b u p)) u
        (by linarith) (by linarith)).1
      change ‖u - θ (f b u p)‖ ≤ 2 * ‖f b u p - f b (θ (f b u p)) p‖ at bound
      change f b (θ (f b u p)) p = f b u p at he
      rw [he, sub_self, norm_zero, mul_zero] at bound
      have eq := sub_eq_zero.mp (norm_le_zero_iff.mp bound)
      refine ⟨_, hcδ, ?_⟩
      rw [← eq]
      exact hsrep
    obtain ⟨θ, _, iθ, cθ⟩ := hChart c w hw
    have hmP := member w hw θ iθ P t₀ ht₀ hP
    obtain ⟨u, hu, hfQ⟩ := (cθ r hr hr5 P hmP Q).mp related
    have times (c' : Bool × Bool) (b : Fin 5 → ℂ) (hb : b ∈ canonChart δ c') (s : ℂ)
        (hs : ‖s‖ < T / 2) (rep : shortRep Q (γ (hitBase c' b) (canonDir F c' b) s)
          (deriv (γ (hitBase c' b) (canonDir F c' b)) s)) : ‖s‖ < 2 * r := by
      have hx := hb.1.trans_le hδR
      have hk := ((est g F γ ρ₀ R K T hf).1 c' b hx hb.2.1 hb.2.2).2.2
      obtain ⟨_, _, _, _, _, _, flow, _⟩ := id hf
      have sep' := (sep g F γ ρ₀ R K T hf c' b ⟨hx, hb.2⟩ 0 s (by simpa using hT) (by linarith)).1
      rw [sub_zero, (flow.2 _ _ hx hk).1,
        show hitBase c' b (p1Hat c'.1, p1Hat c'.2) = 0 by simp [hitBase], sub_zero] at sep'
      obtain ⟨q, _, hpos, _⟩ := id rep
      have small := q.property.1
      rw [hpos] at small
      have coord := (PiLp.norm_apply_le (toLp 2 (γ (hitBase c' b) (canonDir F c' b) s) :
        EuclideanSpace ℂ Index) (p1Hat c'.1, p1Hat c'.2)).trans_lt small
      exact sep'.trans_lt (mul_lt_mul_of_pos_left coord (by norm_num))
    have hs := (iθ u hu).1
    have bs := times c w hw (θ u) hs hfQ
    have bt := times d' z hz t ht hQ
    obtain ⟨q, eq, hx, hv⟩ := id hfQ
    obtain ⟨q', eq', hx', hv'⟩ := id hQ
    obtain ⟨ex, a, ev⟩ := Quotient.exact (eq.trans eq'.symm)
    exact ⟨θ u, t, a, bs, bt, hs, ht, hx.symm.trans (ex.trans hx'),
      hv'.symm.trans (ev.trans (congrArg _ hv))⟩
  have hPhysHit : ∀ (c d' : Bool × Bool) (w z : Fin 5 → ℂ), w ∈ canonChart δ c → z ∈ canonChart δ d' →
      ∀ A, shortChartIncidence g F γ r R K T c w A → shortChartIncidence g F γ r R K T d' z A →
        ∃ b τ : ℂ, canonHitAt F γ T (hitBase c w) (canonDir F c w) d' z b τ := by
    intro c d' w z hw hz A hA hB
    obtain ⟨s, t, a, bs, bt, hs, ht, pos, vel⟩ := hCommon c d' w z hw hz A hA hB
    let x := hitBase c w
    let k := canonDir F c w
    let y := hitBase d' z
    let l := canonDir F d' z
    let f := γ x k
    let h := γ y l
    change f s = h t at pos
    change deriv h t = (a : ℂ) • deriv f s at vel
    have hx : ‖x‖ < R := hw.1.trans_le hδR
    have hy : ‖y‖ < R := hz.1.trans_le hδR
    have hEst := (est g F γ ρ₀ R K T hf).1
    obtain ⟨_, hnear, hk⟩ := hEst c w hx hw.2.1 hw.2.2
    obtain ⟨hlmax, _, hl⟩ := hEst d' z hy hz.2.1 hz.2.2
    obtain ⟨_, _, _, _, _, _, flow, _, _, _, _, vbound, _⟩ := id hf
    have hks : ‖deriv f s - k‖ ≤ 1 / 100 := (vbound x k s hx hk (by linarith)).1
    have hlt : ‖deriv h t - l‖ ≤ 1 / 100 := (vbound y l t hy hl (by linarith)).1
    let p := (p1Hat c.1, p1Hat c.2)
    have lower : 4 / 5 ≤ ‖deriv f s‖ := by
      have h1 := norm_sub_le (k p) (k p - 1)
      rw [sub_sub_cancel, norm_one] at h1
      have h2 := norm_sub_le (deriv f s) (deriv f s - k)
      rw [sub_sub_cancel] at h2
      change ‖k p - 1‖ ≤ 4 / 25 at hnear
      linarith [norm_le_pi_norm k p]
    have upper : ‖deriv h t‖ ≤ 5 := by
      have h1 := norm_sub_le (deriv h t - l) (-l)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
      linarith
    rw [vel, norm_smul] at upper
    have ha : ‖(a : ℂ)‖ ≤ 7 := by nlinarith [mul_nonneg (norm_nonneg (a : ℂ)) (sub_nonneg.mpr lower)]
    let τ := s - (a : ℂ) * t
    have htau : ‖τ‖ < T := by
      have h1 := norm_sub_le s ((a : ℂ) * t)
      rw [norm_mul] at h1
      change ‖s - (a : ℂ) * t‖ < T
      linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg t)]
    have meet : τ + (a : ℂ) * t = s := sub_add_cancel _ _
    have zero : τ + (a : ℂ) * 0 = τ := by simp
    obtain ⟨e, v⟩ := agree g F γ ρ₀ R K T hf x k y l τ (a : ℂ) t hx hk hy hl
      (by linarith) (by rw [meet]; linarith) (by rw [meet]; exact pos.symm)
      (by rw [meet]; exact vel) 0 (by simpa using hT) (by rwa [zero])
    rw [zero, (flow.2 y l hy hl).1] at e
    rw [zero, (flow.2 y l hy hl).2.1] at v
    refine ⟨(a : ℂ)⁻¹, τ, htau, e.symm, ?_⟩
    change deriv f τ = (a : ℂ)⁻¹ • l
    rw [v, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
  have hProjSky : ∀ (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
      ∀ (a b : Bool) (z : ℂ × ℂ),
        let v := (F x).mulVec (nullDir (a, b) z)
        let sky := skyFamily F γ T R (Equiv.refl (Bool × Bool)) x a b z
        ∃ P : ShortDirection g r, shortRep P x v ∧
          shortChartIncidence g F γ r R K T sky.1 sky.2 (Quotient.mk _ P) := by
    let δSky := min R (T / 8)
    have hδSky : 0 < δSky := lt_min hR (by linarith)
    have hδSkyR : δSky ≤ R := min_le_left ..
    have hrSky : r ≤ δSky / 5 := by
      have hδle : δ ≤ δSky := le_min hδR (by linarith)
      linarith
    intro x hx a b z
    let c := skyChart a b z
    let Z := skyCoord a b z
    let B := skyBranch F γ T R x c Z
    let w := B.1
    let v := (F x).mulVec (nullDir (a, b) z)
    let k := (F x).mulVec (nullDir c Z)
    have hsup := ((pi_norm_le_iff_of_nonneg (norm_nonneg (toLp 2 x : EuclideanSpace ℂ Index))).2
      (PiLp.norm_apply_le (toLp 2 x : EuclideanSpace ℂ Index))).trans_lt hx
    have hbase : ‖x‖ < R / 5 := by linarith
    obtain ⟨hz₁, hz₂, m, hm, hraw⟩ := normalize (a, b) z
    change ‖Z.1‖ ≤ 1 at hz₁
    change ‖Z.2‖ ≤ 1 at hz₂
    change nullDir (a, b) z = m • nullDir c Z at hraw
    have hm0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hm; linarith
    have vel : v = m • k := by dsimp only [v, k]; rw [hraw, Matrix.mulVec_smul]
    have hbranch := (branch g F γ ρ₀ R K T R T hf hR le_rfl hRT le_rfl).1 x c Z hbase
      (by linarith) (by linarith)
    have hits : skyHits F γ T R x c Z w B.2.1 B.2.2 := hbranch.1
    obtain ⟨_, _, pivot, hest⟩ := bounds g F γ ρ₀ R K T R T hf hR le_rfl hRT le_rfl
      x c Z hbase (by linarith) (by linarith)
    have smallHit := (hest w B.2.1 B.2.2 hits).2.1
    have hits' : skyHits F γ T δSky x c Z w B.2.1 B.2.2 :=
      ⟨⟨by linarith, hits.1.2⟩, hits.2⟩
    obtain ⟨θ, _, _, full⟩ := parents g F γ ρ₀ R K T hf c w hits.1
    let f := γ (hitBase c w) (canonDir F c w)
    let u := x (p1Hat c.1, p1Hat c.2)
    have invθ (t : ℂ) (ht : t ∈ ball 0 δSky) : ‖θ t‖ < T / 2 ∧ f (θ t) (p1Hat c.1, p1Hat c.2) = t := by
      have h := full t (ball_subset_ball (min_le_right R (T / 8)) ht)
      exact ⟨h.2.1, h.2.2.1⟩
    have hu := back g F γ ρ₀ R K T hf δSky r hδSky hδSkyR hrSky x c Z hx (by linarith) (by linarith)
      w B.2.1 B.2.2 hits' θ invθ
    have vk : k ≠ 0 := by
      intro h
      change 15 / 16 ≤ ‖k _‖ at pivot
      rw [h] at pivot
      norm_num at pivot
    have vn : v ≠ 0 := by rw [vel]; exact smul_ne_zero hm0 vk
    have hnull : metricPair (g x) v v = 0 := by
      let vec := nullDir (a, b) z
      have eq : metricPair (((F x)ᵀ * g x) * F x) vec vec = metricPair (g x) v v := by
        unfold metricPair
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [← eq, (hf.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr (by linarith))).2.1]
      exact nr.1 _ _
    let q : ShortNullCone g r := ⟨(x, v), hx, vn, hnull⟩
    let scale : ℂˣ := Units.mk0 (m * B.2.1) (mul_ne_zero hm0 hits.2.1)
    let speed := deriv f (θ u)
    have vs : v = (scale : ℂ) • speed := by
      rw [vel, show k = B.2.1 • speed from hu.2.2.2.1.symm, smul_smul]
      rfl
    have hs : speed ≠ 0 := fun h => vn (by simpa [h] using vs)
    have hn : metricPair (g x) speed speed = 0 := by
      rw [vs] at hnull
      simpa [metricPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, scale.ne_zero] using hnull
    let q' : ShortNullCone g r := ⟨(x, speed), hx, hs, hn⟩
    refine ⟨Quotient.mk _ q, ⟨q, rfl, rfl, rfl⟩, θ u, Quotient.mk _ q, (invθ u hu.1).1, ?_, rfl⟩
    exact ⟨q', Quotient.sound (show (shortLineSetoid g r).r q' q from ⟨rfl, scale, vs⟩), hu.2.2.1.symm, rfl⟩
  refine ⟨hPhysHit, hProjSky, ?_⟩
  choose c U a hU sub emb contains graph using qCharts ρ₀ R K T hR hRT hRρ g F γ hf r hr hr5
  let e := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ T R e
  have tr : IsHitTransition F γ T R e φ := by
    intro i j w hw
    obtain ⟨hm, z, hz, b, τ, he⟩ := hw
    have ex : ∃ v : Fin 5 → ℂ, v ∈ canonChart R (e j) ∧ ∃ s t : ℂ,
        canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) v s t := ⟨z, hz, b, τ, he⟩
    have spec : φ i j w ∈ canonChart R (e j) ∧ ∃ s t : ℂ,
        canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s t :=
      Classical.epsilon_spec ex
    obtain ⟨hm', s, t, h'⟩ := spec
    refine ⟨hm', s, t, h', ?_⟩
    intro z' s' t' hz' he'
    obtain ⟨eq, _, et⟩ := unique g F γ ρ₀ R K T R T hf le_rfl le_rfl i j w z' _ s' s t' t hm hz' hm' he' h'
    exact ⟨eq, et⟩
  have rwit (A) (w : U A) : w.val ∈ canonChart R (c A) := by
    have hw := (sub A w.property).1
    exact ⟨hw.1.trans_le hδR, hw.2⟩
  have small (A) (w : U A) : w.val ∈ canonChart δ (c A) := by
    have bound := footprint g F γ ρ₀ R K T hf r (c A) w.val (rwit A w) (a A w) ((graph A w _).mp rfl)
    exact ⟨by linarith, (rwit A w).2⟩
  have compare (A B) (w : U A) (z : U B) (eq : a A w = a B z) :
      w.val ∈ hitOverlap F γ T R (c A) (c B) ∧ φ (c A) (c B) w.val = z.val := by
    obtain ⟨s, t, h⟩ := hPhysHit _ _ w.val z.val (small A w) (small B z) (a B z)
      ((graph A w _).mp eq) ((graph B z _).mp rfl)
    have hw : w.val ∈ hitOverlap F γ T R (c A) (c B) := ⟨rwit A w, z.val, rwit B z, s, t, h⟩
    obtain ⟨_, _, _, _, only⟩ := tr (c A) (c B) w.val hw
    exact ⟨hw, ((only z.val s t (rwit B z) h).1).symm⟩
  refine ⟨c, U, a, tr, fun A => ⟨fun w hw => rwit A ⟨w, hw⟩, hU A, emb A, contains A, graph A⟩, ?_, ?_⟩
  rotate_left
  · intro A B C w z v hw hz
    change φ (c B) (c C) (φ (c A) (c B) w.val) = φ (c A) (c C) w.val
    rw [(compare A B w z hw).2, (compare B C z v hz).2, (compare A C w v (hw.trans hz)).2]
  intro A B
  let O := {w | ∃ hw : w ∈ U A, a A ⟨w, hw⟩ ∈ range (a B)}
  have eqO : O = Subtype.val '' (a A ⁻¹' range (a B)) := by
    ext w
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨⟨w, hw⟩, h, rfl⟩
    · rintro ⟨b, h, rfl⟩
      exact ⟨b.property, h⟩
  have op : IsOpen O := by
    rw [eqO]
    exact (hU A).isOpenMap_subtype_val _ ((emb B).isOpen_range.preimage (emb A).continuous)
  have ho := (holo g F γ ρ₀ R K T R T _ e φ hf hR le_rfl hRT le_rfl tr (c A) (c B)).2
  have subset : O ⊆ hitOverlap F γ T R (c A) (c B) := by
    rintro w ⟨hw, z, hz⟩
    exact (compare A B ⟨w, hw⟩ z hz.symm).1
  exact ⟨op, subset, ho.mono subset, fun w z eq => ⟨(compare A B w z eq).2, (compare B A z w eq.symm).2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
