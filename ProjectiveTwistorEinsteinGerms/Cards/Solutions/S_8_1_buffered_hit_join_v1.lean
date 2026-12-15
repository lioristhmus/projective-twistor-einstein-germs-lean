module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_single_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_buffered_hit_join
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp

theorem S_8_1_buffered_hit_join_v1 (arcs : T_4_2_short_single_arc)
    (separation : T_4_2_short_time_separation) (estimates : T_4_2_hit_estimates) :
    T_8_1_buffered_hit_join := by
  intro g F γ ρ R K T data
  obtain ⟨a, ha, arc⟩ := arcs g F γ ρ R K T data
  have hT : 0 < T := by linarith [data.1, data.2.1]
  refine ⟨min (a / 40) (T / 4), lt_min (by linarith) (by linarith), ?_⟩
  intro r hr hrSmall j w hw L A hInc
  have hrA := hrSmall.trans (min_le_left (a / 40) (T / 4))
  have hrT := hrSmall.trans (min_le_right (a / 40) (T / 4))
  have hParent : 40 * r ≤ a := by linarith
  have hrParent : r ≤ 40 * r := by linarith
  have hTime : 2 * r < T := by linarith
  let x := hitBase j w
  let k := canonDir F j w
  let p := (p1Hat j.1, p1Hat j.2)
  let f := γ x k
  obtain ⟨t, P, ht, hP, hPA⟩ := hInc
  have htT : ‖t‖ < T := ht.trans (by linarith)
  obtain ⟨hkSize, hkNear, hk⟩ := (estimates g F γ ρ R K T data).1 j w hw.1 hw.2.1 hw.2.2
  obtain ⟨_, _, _, _, _, _, flow, _, _, holo, _, conserve, _⟩ := id data
  obtain ⟨hZero, hVel, hODE⟩ := flow.2 x k hw.1 hk
  have hxCoord : x p = 0 := by simp [x, p, hitBase]
  have hpNear : ‖k p - 1‖ ≤ 4 / 25 := hkNear
  have hkCoord : 1 / 50 < ‖k p‖ := by
    have h := norm_sub_le (k p) (k p - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith
  have hknorm : 1 / 50 < ‖k‖ := hkCoord.trans_le (norm_le_pi_norm k p)
  have hknz : k ≠ 0 := by
    intro h
    rw [h, norm_zero] at hknorm
    linarith
  obtain ⟨q, _, hqBase, hqVel⟩ := id hP
  change q.val.1 = f t at hqBase
  change q.val.2 = deriv f t at hqVel
  have hInner : ‖(toLp 2 (f t) : EuclideanSpace ℂ Index)‖ < r := by
    rw [← hqBase]
    exact q.property.1
  have hConserved (u : ℂ) (hu : ‖u‖ < T) :
      metricPair (g (f u)) (deriv f u) (deriv f u) = metricPair (g x) k k :=
    (conserve x k u hw.1 hk hu).2
  have hNull : metricPair (g x) k k = 0 := by
    rw [← hConserved t htT, ← hqBase, ← hqVel]
    exact q.property.2.2
  have htSmall : ‖t‖ < 2*r := by
    have htCoord : ‖f t p‖ < r :=
      (PiLp.norm_apply_le (toLp 2 (f t) : EuclideanSpace ℂ Index) p).trans_lt hInner
    have htDiff := (separation g F γ ρ R K T data j w hw 0 t (by simpa using hT) htT).1
    change ‖t - 0‖ ≤ 2 * ‖f t p - f 0 p‖ at htDiff
    rw [show f 0 = x from hZero, hxCoord, sub_zero, sub_zero] at htDiff
    linarith
  have hSup : ‖f t‖ < r := by
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (toLp 2 (f t) : EuclideanSpace ℂ Index))).2
      (PiLp.norm_apply_le (toLp 2 (f t) : EuclideanSpace ℂ Index))).trans_lt hInner
  have hLinear := fun u hu => (estimates g F γ ρ R K T data).2.1 x k u hw.1 hk hu
  have hxSmall : ‖x‖ < 10*r := by
    have hxEq : x = f t - t • k - (f t - x - t • k) := by abel
    have hErr : ‖f t - x - t • k‖ ≤ ‖t‖ / 100 := hLinear t htT
    have hScale : ‖t • k‖ ≤ ‖t‖ * (104 / 25) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hkSize (norm_nonneg _)
    have hxBound : ‖x‖ ≤ ‖f t‖ + ‖t • k‖ + ‖f t - x - t • k‖ := by
      calc
        ‖x‖ = ‖f t - t • k - (f t - x - t • k)‖ := congrArg norm hxEq
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le (f t) (t • k)) le_rfl)
    linarith
  have toHermitian (z : Point) : ‖(toLp 2 z : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖(toLp 2 z : EuclideanSpace ℂ Index) i‖ ^ 2 ≤ ∑ _i : Index, ‖z‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
          (norm_le_pi_norm z i))
      _ = (2 * ‖z‖) ^ 2 := by
        norm_num [Finset.sum_const, nsmul_eq_mul, mul_pow]
  have hLaunchIn (u : ℂ) (hu : ‖u‖ < 2*r) :
      ‖(toLp 2 (f u) : EuclideanSpace ℂ Index)‖ < 40*r := by
    have huT : ‖u‖ < T := hu.trans hTime
    have hErr : ‖f u - x - u • k‖ ≤ ‖u‖ / 100 := hLinear u huT
    have hScale : ‖u • k‖ ≤ ‖u‖ * (104 / 25) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hkSize (norm_nonneg _)
    have hEq : f u = x + u • k + (f u - x - u • k) := by abel
    have hBound : ‖f u‖ ≤ ‖x‖ + ‖u • k‖ + ‖f u - x - u • k‖ := by
      calc
        ‖f u‖ = ‖x + u • k + (f u - x - u • k)‖ := congrArg norm hEq
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le x (u • k)) le_rfl)
    linarith [toHermitian (f u)]
  let expandCone (v : ShortNullCone g r) : ShortNullCone g (40*r) :=
    ⟨v.val, v.property.1.trans_le hrParent, v.property.2⟩
  let expand : ShortDirection g r → ShortDirection g (40*r) :=
    Quotient.lift (fun v => Quotient.mk (shortLineSetoid g (40*r)) (expandCone v))
      (fun _ _ h => Quotient.sound h)
  have expandRep {Q : ShortDirection g r} {y v : Point} (hq : shortRep Q y v) :
      shortRep (expand Q) y v := by
    obtain ⟨b, hb, hy, hv⟩ := hq
    exact ⟨expandCone b, congrArg expand hb, hy, hv⟩
  let hCone : ShortNullCone g (40*r) := ⟨(x,k), by linarith [toHermitian x], hknz, hNull⟩
  let H : ShortDirection g (40*r) := Quotient.mk _ hCone
  have hH : shortRep H x k := ⟨hCone, rfl, rfl, rfl⟩
  have hFromHit : shortPregeodesicArc g (40*r) H (expand P) := by
    refine ⟨ball 0 (2*r), f, 0, t, isOpen_ball, (convex_ball _ _).isPreconnected, ?_,
      mem_ball_zero_iff.mpr htSmall, ?_, ?_, expandRep hP⟩
    · exact mem_ball_self (by linarith)
    · intro u hu
      have huSmall := mem_ball_zero_iff.mp hu
      have huT : ‖u‖ < T := huSmall.trans hTime
      have hArgs : AnalyticAt ℂ (fun z : ℂ => (x,k,z)) u :=
        analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
      have hAnalytic : AnalyticAt ℂ f u :=
        (holo _ (show (x,k,u) ∈ flowDom R K T from ⟨hw.1, hk, huT⟩)).comp (f := fun z : ℂ => (x,k,z)) hArgs
      have hDeriv : deriv f u ≠ 0 := by
        intro hz
        have huNear := (conserve x k u hw.1 hk huT).1
        change ‖deriv f u - k‖ ≤ 1 / 100 at huNear
        rw [hz, zero_sub, norm_neg] at huNear
        linarith
      refine ⟨hAnalytic, hLaunchIn u huSmall, hDeriv, (hConserved u huT).trans hNull, 0, ?_⟩
      rw [(hODE u huT).deriv]
      simp [f]
    · simpa only [show f 0 = x from hZero, show deriv f 0 = k from hVel] using hH
  refine ⟨H, hH, ?_⟩
  intro Q y v hQA hQ
  have hRelated : shortFlowRelated g γ r R K T P Q := Quotient.exact (hPA.trans hQA.symm)
  obtain ⟨D, c, s, e, hOpen, hConn, hs, he, shape, hStart, hEnd⟩ :=
    (arc r hr (by linarith) P Q).2.mp hRelated
  have enlargedArc : shortPregeodesicArc g (40*r) (expand P) (expand Q) := by
    refine ⟨D, c, s, e, hOpen, hConn, hs, he, ?_, expandRep hStart, expandRep hEnd⟩
    intro u hu
    obtain ⟨ha, hNorm, hVel, hNull, hEq⟩ := shape u hu
    exact ⟨ha, hNorm.trans_le hrParent, hVel, hNull, hEq⟩
  have hFirst := (arc (40*r) (by linarith) hParent H (expand P)).2.mpr hFromHit
  have hLast := (arc (40*r) (by linarith) hParent (expand P) (expand Q)).2.mpr enlargedArc
  exact ⟨expand Q, expandRep hQ, Relation.EqvGen.trans _ _ _ hFirst hLast⟩

end ProjectiveTwistorEinsteinGerms.Cards
