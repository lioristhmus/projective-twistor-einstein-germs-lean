module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_aux_single
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_aux_kernel
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an49_aux_single` (Section 6.2, Supplier #6)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

private theorem an49d_launchPulledSky_launchLabel {P : GenerationPresentation}
    (present : IsGenerationPresentation P) (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (i : K5Chart) (x : MPt) (q : K5Dir) :
    launchPulledSky Y Q₀ x i.2 i.1 (generationLaunchLabel Y i x q) =
      ((launchOldPoint P Y Q₀ i x q).1,
        storedMoser Y (launchOldPoint P Y Q₀ i x q).1 true (launchOldPoint P Y Q₀ i x q).2) := by
  simp only [launchPulledSky, generationLaunchLabel, launchOldPoint, neg_neg,
    present.2.2.2.1 i]

private theorem an49d_normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an49d_moserLeft {P : GenerationPresentation} {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    {D : GenerationDomains} {Y : StoredRayTuple ℂ} (h : IsPrescribedMoser P α D Y) :
    AN49MoserLeftOnCharts Y D.chart := by
  obtain ⟨_, _, hf⟩ := h
  exact fun i z hz => (hf i z hz).2.2.1

private theorem an49d_tgt_of_same (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (left : ∀ j, ∀ z ∈ V j, storedMoser Y j true (storedMoser Y j false z) = z)
    (old : K5Chart × P9Pt) (i : K5Chart) (w : P9Pt)
    (hsrc : ∃ v ∈ V old.1, storedMoser Y old.1 false v = old.2)
    (hsame : AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2) (i, w)) :
    ∃ v ∈ V i, storedMoser Y i false v = atlasCoord φ₀ old i := by
  obtain ⟨v, hv, hMv⟩ := hsrc
  have hinv : storedMoser Y old.1 true old.2 = v :=
    (congrArg (storedMoser Y old.1 true) hMv).symm.trans (left old.1 v hv)
  obtain ⟨h0, -⟩ := hsame
  have h1 : storedMoser Y old.1 true old.2 ∈ launchConjugateOverlap Y V O₀ φ₀ old.1 i := h0
  obtain ⟨-, -, v', hv', hMv'⟩ := h1
  exact ⟨v', hv', hMv'.trans
    (congrArg (φ₀ old.1 i) ((congrArg (storedMoser Y old.1 false) hinv).trans hMv))⟩

private theorem an49d_himg_of_storedInputs {k : ℕ} {P : GenerationPresentation}
    (present : IsGenerationPresentation P) {W : CartanGenerationWitness k}
    {p : GenerationParam k} {ε : ℂ} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (h : AN49StoredInputs P W p ε D Y) :
    ∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      ∃ v ∈ D.chart (false, false), storedMoser Y (false, false) false v =
        atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart)
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
            (storedEval Y true x)
            (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
            (Y (.graphDirectionInverse (false, false) 0) (x, q),
              Y (.graphDirectionInverse (false, false) 1) (x, q))) (false, false) := by
  obtain ⟨⟨hmos, -, -⟩, -, ⟨hgc, -, -⟩, -, hsky⟩ := h
  intro x hx q hq
  obtain ⟨-, hsame, -⟩ := hgc x hx (false, false) q hq
  dsimp only [an49PhysSky] at hsame
  rw [an49d_launchPulledSky_launchLabel present Y
    (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
    (false, false) x q] at hsame
  have hsrc : ∃ v ∈ D.chart (launchOldPoint P Y
        (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
        (false, false) x q).1,
      storedMoser Y (launchOldPoint P Y
        (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
        (false, false) x q).1 false v =
        (launchOldPoint P Y
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          (false, false) x q).2 :=
    hsky x hx
      (skyChart (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
        (Y (.graphDirectionInverse (false, false) 0) (x, q),
          Y (.graphDirectionInverse (false, false) 1) (x, q)))
      (skyCoord (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
        (Y (.graphDirectionInverse (false, false) 0) (x, q),
          Y (.graphDirectionInverse (false, false) 1) (x, q)))
      (an49d_normal_le (P.physicalChart (false, false)).1
        (Y (.graphDirectionInverse (false, false) 0) (x, q)))
      (an49d_normal_le (P.physicalChart (false, false)).2
        (Y (.graphDirectionInverse (false, false) 1) (x, q)))
  exact an49d_tgt_of_same Y D.chart (an49Overlap P W p ε) (an49Transition P W p ε)
    (an49d_moserLeft hmos)
    (launchOldPoint P Y
      (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
      (false, false) x q)
    (false, false) _ hsrc hsame

private theorem an49d_slice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : Set (GenerationParam k)} {T : ℝ} {par : Set E} {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn N T par Yc) {p : GenerationParam k} {ε : ℂ} (hp : p ∈ N)
    (hε : ε ∈ Metric.closedBall (0 : ℂ) T) {z : E} (hz : z ∈ par) :
    AnalyticAt ℂ (Yc p ε) z :=
  AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun w : E => ((p, ε, w) : GenerationParam k × ℂ × E))
    (h (p, ε, z) (Set.mk_mem_prod hp (Set.mk_mem_prod hε hz)))
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))

private theorem an49d_wo_eval (Y opt : StoredRayTuple ℂ) (b : Bool) :
    storedEval (an49WithOptics Y opt) b = storedEval Y b := rfl

private theorem an49d_wo_moser (Y opt : StoredRayTuple ℂ) (i : K5Chart) (b : Bool) :
    storedMoser (an49WithOptics Y opt) i b = storedMoser Y i b := rfl

private theorem an49d_wo_graph (Y opt : StoredRayTuple ℂ) (i : K5Chart) :
    an49WithOptics Y opt (.graph i) = Y (.graph i) := rfl

private theorem an49d_wo_gdi (Y opt : StoredRayTuple ℂ) (i : K5Chart) (s : Fin 2) :
    an49WithOptics Y opt (.graphDirectionInverse i s) = Y (.graphDirectionInverse i s) := rfl

private theorem an49d_wo_dens (Y opt : StoredRayTuple ℂ) (b : Bool) :
    an49WithOptics Y opt (.density b) = Y (.density b) := rfl

set_option maxHeartbeats 800000 in
/-- Proof of `T_6_2_an49_aux_single` from `T_6_2_an49_aux_kernel`. -/
theorem S_6_2_an49_aux_single_v1 (hKern : T_6_2_an49_aux_kernel) : T_6_2_an49_aux_single := by
  unfold T_6_2_an49_aux_kernel at hKern
  unfold T_6_2_an49_aux_single
  intro k P hP a W hW hTb I ρE N δ Rd r rg aff δ₁ R₁ η m Yd hball hev hRd hdens hsup hall
    hrE S hS hSN hSan hSb hSdet hSmark hI5
  obtain ⟨dens, hda, hdne, hd0, hσS, hA4⟩ := hKern (P := P) (W := W) hS hSan hSb hSdet hSmark
  refine ⟨dens, hda, hdne, hd0, hσS, ?_⟩
  intro r' m' hr' hm' hrm hmm hmrg opt bound Gt Ht It Xt Tt comparison B hB p hp ε hε
  have hr'r : r' ≤ r := by linarith
  have hallB : AN49OuterClause a W B ∧ AN49NormalizerInputs P W B ∧ AN49LaunchCore P a W B := by
    subst hB
    exact hall r' hr' hr'r m' hm' hmm dens hdne hd0 opt bound Gt Ht It Xt Tt comparison
  obtain ⟨⟨⟨-, -, hbase⟩, -, -, -, -, -⟩, inputs, ⟨-, -, -, -, -, hcore⟩⟩ := hallB
  have hpN : p ∈ N := by
    subst hB
    exact hp
  have hε' : ε ∈ Metric.closedBall (0 : ℂ) (3 / 2) := by
    subst hB
    exact hε
  have hBY : B.Y p ε = an49WithOptics (Yd dens p ε) (opt p ε) := by
    subst hB
    rfl
  have hBD : B.D = an11Domains δ Rd r' rg aff δ₁ R₁ η m' := by
    subst hB
    rfl
  have hε2 : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    rw [hTb]
    exact Metric.closedBall_subset_closedBall (by norm_num) hε'
  obtain ⟨-, -, -, -, -, hwit⟩ := hW
  obtain ⟨-, -, -, hflow, -, htrans, hray, -⟩ := hwit p (hbase hp) ε hε2
  obtain ⟨-, -, hnorm, -⟩ := hcore p hp ε hε
  rw [hray, hBY, hBD] at hnorm
  obtain ⟨-, stored⟩ := inputs p hp ε hε
  rw [hBY, hBD] at stored
  have himg := an49d_himg_of_storedInputs hP stored
  obtain ⟨⟨hmos, -, -⟩, -, -, -, -⟩ := stored
  rw [hBY, hBD]
  have hxE : ∀ x ∈ Metric.ball (0 : MPt) r', x ∈ Metric.ball (0 : MPt) ρE :=
    fun x hx => Metric.ball_subset_ball (hr'r.trans hrE) hx
  refine hA4 p ε (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
    (an49WithOptics (Yd dens p ε) (opt p ε)) (ε * a.label p) (B.ray p ε)
    hflow htrans hnorm hmos hRd
    (fun x hx => hSN p hpN ε hε' x (hxE x hx))
    (fun x => (congrFun (an49d_wo_eval (Yd dens p ε) (opt p ε) true) x).trans (hev dens p ε x))
    (fun x => (congrFun (an49d_wo_dens (Yd dens p ε) (opt p ε) false) x).trans (hdens dens p ε x))
    (fun x hx => (AnalyticAt.comp (g := I) (f := fun y : MPt => ((p, ε), y))
      (hball p hpN ε hε' x (hxE x hx)) (analyticAt_const.prod analyticAt_id)).differentiableAt)
    (fun x hx => hI5 p hpN ε hε' x (hxE x hx))
    (fun x hx q hq => by
      simp only [an49d_wo_graph, an49d_wo_gdi]
      have hpar : ((x, q) : MPt × K5Dir) ∈
          (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.graph (false, false)) :=
        Metric.self_subset_thickening hm' _ ⟨hx, mem_ball_zero_iff.mpr hq⟩
      have hpar' : ∀ s, ((x, q) : MPt × K5Dir) ∈
          (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.graphDirectionInverse (false, false) s) :=
        fun _ => Metric.self_subset_thickening hm' _ ⟨hx, mem_ball_zero_iff.mpr hq⟩
      have hg0 : componentAnalyticOn (E := MPt × K5Dir) N (3 / 2)
          ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.graph (false, false)))
          (fun p ε => Yd dens p ε (.graph (false, false))) :=
        hsup dens r' m' hrm hmm hmrg (.graph (false, false)) trivial
      have hgd : ∀ s, componentAnalyticOn (E := MPt × K5Dir) N (3 / 2)
          ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.graphDirectionInverse (false, false) s))
          (fun p ε => Yd dens p ε (.graphDirectionInverse (false, false) s)) :=
        fun s => hsup dens r' m' hrm hmm hmrg (.graphDirectionInverse (false, false) s) trivial
      exact ⟨an49d_slice hg0 hpN hε' hpar, fun s => an49d_slice (hgd s) hpN hε' (hpar' s)⟩)
    (fun z hz => by
      rw [an49d_wo_moser]
      have hmz : ∀ q : Fin 5,
          AnalyticAt ℂ (fun w : P9Pt => Yd dens p ε (.moser (false, false) false q) w) z := by
        intro q
        have hzq : z ∈ (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent
            (.moser (false, false) false q) :=
          Metric.self_subset_thickening hm' _ hz
        have hmq : componentAnalyticOn (E := P9Pt) N (3 / 2)
            ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.moser (false, false) false q))
            (fun p ε => Yd dens p ε (.moser (false, false) false q)) :=
          hsup dens r' m' hrm hmm hmrg (.moser (false, false) false q) trivial
        exact an49d_slice hmq hpN hε' hzq
      exact (AnalyticAt.pi hmz).differentiableAt)
    himg

end ProjectiveTwistorEinsteinGerms.Cards
