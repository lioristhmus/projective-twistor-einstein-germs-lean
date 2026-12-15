module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Proof of `T_2_4_generated_ray_at_one_bridge_v1`

Lightweight Stage-1 assembly (zero `Closed.C_*` imports) proving `IsGeneratedRayAtOne` at
`ε = 1` for arbitrary `(P, k, a, W, B)` (including named `IsFixedMarkIsometryVia` on both
`B.comparison` and `storedEval`, `generationAuxMetric =ᶠ normalRescaledMetric g σ_B`, and
two-sided faithfulness) and exact free-record decoding of `germInput`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

private theorem rayComparable_of_rayHom {ι κ : Type} {S : RayTuple ι} {S' : RayTuple κ}
    {h : RayHom ι κ} (hc : IsRayComparisonT S S' h) : RayComparableT S S' := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases S' with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  exact ⟨ψ, V, V', f, f', B, hc⟩

private theorem isFixedMarkIsometryVia_congr {F₁ F₂ : MPt → MPt} {g h : MetricField}
    (heq : F₁ =ᶠ[𝓝 (0 : MPt)] F₂) (hIso : IsFixedMarkIsometryVia F₁ g h) :
    IsFixedMarkIsometryVia F₂ g h := by
  obtain ⟨hAn, h0, hD, hPb⟩ := hIso
  refine ⟨hAn.congr heq, heq.self_of_nhds.symm.trans h0, hD.congr_of_eventuallyEq heq.symm, ?_⟩
  filter_upwards [hPb, heq.eventually_nhds] with x hPbx heqx
  have heqx' : F₁ =ᶠ[𝓝 x] F₂ := heqx
  have hf : fderiv ℂ F₂ x = fderiv ℂ F₁ x := heqx'.symm.fderiv_eq
  have hjac : ActualNonlinearMetricPullback.jacobian F₂ x =
      ActualNonlinearMetricPullback.jacobian F₁ x := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hf]
  change (ActualNonlinearMetricPullback.jacobian F₂ x).transpose * h (F₂ x) *
      ActualNonlinearMetricPullback.jacobian F₂ x = g x
  rw [hjac, ← heqx'.self_of_nhds]
  exact hPbx

/-- Proof of `T_2_4_generated_ray_at_one_bridge_v1` from the nine closed Stage-1 theorem cards. -/
theorem S_2_4_generated_ray_at_one_bridge_v1_v1
    (hMetric : T_2_4_metric_level)
    (hVia : T_2_4_fixed_mark_isometric_iff_via)
    (hSymm : T_2_4_fixed_mark_isometric_symm)
    (hCech : T_3_1_cech_cohomologous_equivalence)
    (hContour : T_3_1_residue_contour_rep_independent)
    (hUnique : T_4_1_marked_isometry_uniqueness)
    (hInvariant : T_4_1_record_fixed_mark_invariant)
    (hRecog : T_4_3_ray_recognition)
    (hCongr : T_4_3_marked_einstein_germ_congr) :
    T_2_4_generated_ray_at_one_bridge_v1 := by
  constructor
  · intro P k a W B ha hW hB p hp
    obtain ⟨⟨_, _, hBase⟩, _, hTc, hTb, _, _, _, _, hGeom⟩ := hB
    have hpBase : p ∈ a.base := hBase hp
    have hOne : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) B.Tc := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact le_of_lt hTc
    have hOneB : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact le_of_lt (hTc.trans hTb)
    obtain ⟨hWg, _, _, _, _, _, _, _, hWr, hWrec, hWplus, hWminus⟩ :=
      hW.2.2.2.2.2 p hpBase 1 hOneB
    obtain ⟨_, _, _, _, _, _, _, _, hS, hSiso, hSbase, _, _, _, _⟩ := hGeom p hp 1 hOne
    simp only [one_mul, one_smul] at hWg hWr hWplus hWminus hS
    have hRecB := hRecog (a.label p) K5Chart inferInstance (B.ray p 1) hS
    obtain ⟨⟨g, hgRec, hgEin⟩, hgUniq⟩ := hRecB.1
    have hIsoCompVia : IsFixedMarkIsometryVia (RayHom.base (B.comparison p 1)) g (W.metric p 1) :=
      (hRecB.2.2 K5Chart inferInstance (W.ray p 1) hWr g (W.metric p 1) hgRec hWrec).1
        (B.comparison p 1) hSiso
    have hIsoEvalVia : IsFixedMarkIsometryVia (storedEval (B.Y p 1) true) g (W.metric p 1) :=
      isFixedMarkIsometryVia_congr hSbase hIsoCompVia
    have hAuxEq : generationAuxMetric (B.Y p 1) (W.metric p 1) =ᶠ[𝓝 (0 : MPt)]
        normalRescaledMetric g (B.Y p 1 (.density false)) := by
      filter_upwards [hIsoEvalVia.2.2.2] with x hx
      change (B.Y p 1 (.density false) x ^ 2) •
          ActualNonlinearMetricPullback.pullback (storedEval (B.Y p 1) true) (W.metric p 1) x =
        (B.Y p 1 (.density false) x ^ 2) • g x
      rw [hx]
    have hIsoW : FixedMarkIsometric g (W.metric p 1) :=
      (hVia g (W.metric p 1)).2 ⟨RayHom.base (B.comparison p 1), hIsoCompVia⟩
    have hIsoWsymm : FixedMarkIsometric (W.metric p 1) g :=
      hSymm (a.label p) g (W.metric p 1) hgEin hWg hIsoW
    obtain ⟨hgp, hgm⟩ := hInvariant (a.label p) g (W.metric p 1) hgEin hWg hIsoW
    have hgpOrig : germPlusRecord (a.label p) g = generationPlus (a.input p) := hgp.trans hWplus
    have hgmOrig : germMinusRecord (a.label p) g = generationMinus (a.input p) := hgm.trans hWminus
    refine ⟨hS, hSiso, hSbase, g, hgRec, (fun g' hg' => hgUniq g' g hg' hgRec), hgEin,
      hIsoCompVia, hIsoEvalVia, hAuxEq, hIsoW, hIsoWsymm, hgpOrig, hgmOrig, ?_, ?_, ?_⟩
    · have horig : IsOriginalInput (a.input p) := ha.2.2.2.2.1 p hpBase
      obtain ⟨g₀, _, h₀p, h₀m, δ, ρ, hrep, heq⟩ := (hMetric (a.label p)).1 (a.input p) horig
      let gp := germPlusRecord (a.label p) g₀
      let gm := germMinusRecord (a.label p) g₀
      let ap := (a.input p).1
      let am := (a.input p).2
      have reverseCech (m : ℤ) (u v : {q : CechClassRep // IsCechClassRep q})
          (h : CechClassRepEquiv m u.1 v.1) : CechClassRepEquiv m v.1 u.1 :=
        @Equivalence.symm _ _ (hCech m) u v h
      have ep : CechCohomologous 2 ap.1 ap.2.1 ap.2.2 δ ρ (residueEncoderPlus gp) :=
        reverseCech 2 ⟨(germInput (a.label p) g₀ δ ρ).1, hrep.1⟩ ⟨ap, horig.1⟩ heq.1
      have em : CechCohomologous (-6) am.1 am.2.1 am.2.2 δ ρ (residueEncoderMinus gm) :=
        reverseCech (-6) ⟨(germInput (a.label p) g₀ δ ρ).2, hrep.2⟩ ⟨am, horig.2⟩ heq.2
      obtain ⟨_, _, _, hp₀⟩ := hContour.1.2 gp h₀p ap.1 ap.2.1 ap.2.2 δ ρ horig.1 ep
      obtain ⟨_, _, _, hm₀⟩ := hContour.2.2 gm h₀m am.1 am.2.1 am.2.2 δ ρ horig.2 em
      have egp : germPlusRecord (a.label p) g = gp := hgpOrig.trans (funext hp₀)
      have egm : germMinusRecord (a.label p) g = gm := hgmOrig.trans (funext hm₀)
      have hsame : germInput (a.label p) g δ ρ = germInput (a.label p) g₀ δ ρ := by
        unfold germInput
        rw [egp, egm]
      refine ⟨δ, ρ, ?_, ?_⟩
      · rw [hsame]
        exact hrep
      · rw [hsame]
        exact heq
    · intro g' hg' hplus hminus
      have h1 := hUnique (a.label p) g g' hgEin hg' (hgpOrig.trans hplus.symm) (hgmOrig.trans hminus.symm)
      exact ⟨h1, hSymm (a.label p) g g' hgEin hg' h1⟩
    · intro ι hι S hS' gS hgS hplus hminus
      have hRecS := hRecog (a.label p) ι hι S hS'
      obtain ⟨gS₀, hgS₀Rec, hgS₀Ein⟩ := hRecS.1.1
      have hgSEin : IsMarkedEinsteinGerm (a.label p) gS :=
        hCongr (a.label p) gS gS₀ (hRecS.1.2 gS gS₀ hgS hgS₀Rec) hgS₀Ein
      have hIso1 : FixedMarkIsometric g gS :=
        hUnique (a.label p) g gS hgEin hgSEin (hgpOrig.trans hplus.symm) (hgmOrig.trans hminus.symm)
      have hIso2 : FixedMarkIsometric gS g := hSymm (a.label p) g gS hgEin hgSEin hIso1
      obtain ⟨F₁, hF₁⟩ := (hVia g gS).1 hIso1
      obtain ⟨F₂, hF₂⟩ := (hVia gS g).1 hIso2
      have hFF1 := hRecB.2.2 ι hι S hS' g gS hgRec hgS
      have hFF2 := hRecS.2.2 K5Chart inferInstance (B.ray p 1) hS gS g hgS hgRec
      obtain ⟨h₁, hh₁, _⟩ := hFF1.2.1 F₁ hF₁
      obtain ⟨h₂, hh₂, _⟩ := hFF2.2.1 F₂ hF₂
      exact ⟨⟨h₁, hh₁, hFF1.1 h₁ hh₁⟩, ⟨h₂, hh₂, hFF2.1 h₂ hh₂⟩,
        rayComparable_of_rayHom hh₁, rayComparable_of_rayHom hh₂, hFF1.2.2, hFF2.2.2⟩
  · intro Λ g hg δ ρ hOrig
    obtain ⟨hfp, hfm, _⟩ := (hMetric Λ).2.1 g hg
    have hRefl2 : CechCohomologous 2 δ ρ (residueEncoderPlus (germPlusRecord Λ g))
        δ ρ (residueEncoderPlus (germPlusRecord Λ g)) :=
      @Equivalence.refl _ _ (hCech 2) ⟨(germInput Λ g δ ρ).1, hOrig.1⟩
    have hRefl6 : CechCohomologous (-6) δ ρ (residueEncoderMinus (germMinusRecord Λ g))
        δ ρ (residueEncoderMinus (germMinusRecord Λ g)) :=
      @Equivalence.refl _ _ (hCech (-6)) ⟨(germInput Λ g δ ρ).2, hOrig.2⟩
    obtain ⟨_, _, _, hp⟩ := hContour.1.2 (germPlusRecord Λ g) hfp δ ρ
      (residueEncoderPlus (germPlusRecord Λ g)) δ ρ hOrig.1 hRefl2
    obtain ⟨_, _, _, hm⟩ := hContour.2.2 (germMinusRecord Λ g) hfm δ ρ
      (residueEncoderMinus (germMinusRecord Λ g)) δ ρ hOrig.2 hRefl6
    exact ⟨funext hp, funext hm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
