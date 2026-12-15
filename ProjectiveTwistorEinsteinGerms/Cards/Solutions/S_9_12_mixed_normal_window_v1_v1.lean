module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_normal_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology Matrix

private lemma mnGerm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : Point → Y} (h : f =ᶠ[𝓝 (0 : Point)] g) : Thm912MarkedGermJetsV1 f g :=
  ⟨h, fun n => (h.iteratedFDeriv ℂ n).eq_of_nhds⟩

private lemma mnMatrix {g h : MetricField} (e : g =ᶠ[𝓝 (0 : Point)] h) :
    Thm912MatrixGermJetsV1 g h :=
  ⟨e, fun i j => mnGerm (e.mono fun _ he => congrFun (congrFun he i) j)⟩

private lemma mnBall {g h : MetricField} {b : ℝ} (hb : 0 < b)
    (hg : ∀ x ∈ Metric.ball (0 : Point) b, ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hh : ∀ x ∈ Metric.ball (0 : Point) b, ∀ i j, AnalyticAt ℂ (fun y => h y i j) x)
    (he : g =ᶠ[𝓝 (0 : Point)] h) : EqOn g h (Metric.ball 0 b) := by
  intro x hx
  apply Matrix.ext
  intro i j
  have h₁ : AnalyticOnNhd ℂ (fun y => g y i j) (Metric.ball 0 b) := fun y hy => hg y hy i j
  have h₂ : AnalyticOnNhd ℂ (fun y => h y i j) (Metric.ball 0 b) := fun y hy => hh y hy i j
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball 0 b).isPreconnected
    (Metric.mem_ball_self hb) ((mnMatrix he).2 i j).1 hx

/-- Use the two record comparisons in opposite directions. Normal-chart
uniqueness can then be applied to any given forward or backward map. -/
private lemma mnCompare (hIso : T_4_1_marked_isometry_uniqueness)
    (hUniq : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {m t g h e : MetricField} {f u : Point → Point} {ρ w : ℝ}
    (hm : IsMarkedEinsteinGerm Λ m) (hmN : IsMarkedNormalEinsteinOn Λ m ρ)
    (ht : IsRadialFrameOn m ρ t) (hg : IsMarkedEinsteinGerm Λ g)
    (hc : IsCanonicalNormalChartOf Λ g h w e f u)
    (hp : germPlusRecord Λ m = germPlusRecord Λ g)
    (hn : germMinusRecord Λ m = germMinusRecord Λ g) :
    Thm912MatrixGermJetsV1 m h ∧ Thm912MatrixGermJetsV1 t e ∧
    IsFixedMarkIsometryVia f m g ∧ IsFixedMarkIsometryVia u g m ∧
    (∀ η, IsFixedMarkIsometryVia η m g → Thm912MarkedGermJetsV1 η f) ∧
    (∀ ξ, IsFixedMarkIsometryVia ξ g m → Thm912MarkedGermJetsV1 ξ u) := by
  obtain ⟨F, hF⟩ := hIso Λ m g hm hg hp hn
  obtain ⟨U, hU⟩ := hIso Λ g m hg hm hp.symm hn.symm
  obtain ⟨hh, he, hf, hf0, hfD, hu, hu0, huD, _, _, hlo⟩ := hc
  obtain ⟨_, _, _, hfP, huP⟩ := hlo 0 (Metric.mem_ball_self hh.1)
  rw [hf0] at huP
  have compare (η ξ : Point → Point) (a : IsFixedMarkIsometryVia η m g)
      (b : IsFixedMarkIsometryVia ξ g m) :=
    (hUniq.1 Λ g hg).2 m h ρ w t e η ξ f u hmN ht hh he
      a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
      hf hf0 hfD hfP hu hu0 huD huP
  have eq := compare F U hF hU
  have tend : Tendsto u (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hu0] using hu.continuousAt.tendsto
  have huM : ActualNonlinearMetricPullback.pullback u m =ᶠ[𝓝 (0 : Point)]
      ActualNonlinearMetricPullback.pullback u h := by
    filter_upwards [tend.eventually eq.1] with x hx
    unfold ActualNonlinearMetricPullback.pullback
    rw [hx]
  exact ⟨mnMatrix eq.1, mnMatrix eq.2.2.2, ⟨hf, hf0, hfD, hfP.trans eq.1.symm⟩,
    ⟨hu, hu0, huD, huM.trans huP⟩, fun η a => mnGerm (compare η U a hU).2.1,
    fun ξ b => mnGerm (compare F ξ hF b).2.2.1⟩

private lemma mnJoint {k ℓ : ℕ} {B : Set (GenerationParam ℓ)}
    {Ω : Set (H1PassiveParameterV1 k)} {b d : ℝ}
    {A : GenerationParam ℓ → H1PassiveParameterV1 k}
    {L : GenerationParam ℓ → MetricField} {R : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    (hB : IsOpen B) (hbd : b ≤ d) (hA : AnalyticOnNhd ℂ A B) (hΩ : MapsTo A B Ω)
    (hR : ∀ i j, Thm912PointTaylorOnV1 Ω d (fun q => R q i j))
    (hL : ∀ p ∈ B, EqOn (L p) (fun x => R (A p, x)) (Metric.ball 0 b))
    {p : GenerationParam ℓ} (hp : p ∈ B) {x : Point} (hx : x ∈ Metric.ball (0 : Point) b)
    (i j : Index) (n : ℕ) :
    h5JetEq n (p, x) (fun z => L z.1 z.2 i j) (fun z => R (A z.1, z.2) i j) := by
  have ha : AnalyticAt ℂ (fun z : GenerationParam ℓ × Point => (A z.1, z.2)) (p, x) :=
    ((hA p hp).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hr : AnalyticAt ℂ (fun z : GenerationParam ℓ × Point => R (A z.1, z.2) i j) (p, x) :=
    ((hR i j).1 (A p, x) ⟨hΩ hp, Metric.ball_subset_ball hbd hx⟩).comp_of_eq ha rfl
  have he : (fun z : GenerationParam ℓ × Point => L z.1 z.2 i j) =ᶠ[𝓝 (p, x)]
      (fun z => R (A z.1, z.2) i j) := by
    filter_upwards [(hB.prod Metric.isOpen_ball).mem_nhds
      (show (p, x) ∈ B ×ˢ Metric.ball (0 : Point) b from ⟨hp, hx⟩)] with z hz
    exact congrFun (congrFun (hL z.1 hz.1 hz.2) i) j
  exact ⟨hr.congr he.symm, hr, fun l _ => (he.iteratedFDeriv ℂ l).eq_of_nhds⟩

set_option maxHeartbeats 1100000 in
/-- Read the Cartan records at one, compare on each fibre and extend
on the intersection ball before taking any parameter derivatives. -/
theorem S_9_12_mixed_normal_window_v1_v1
    (hIso : T_4_1_marked_isometry_uniqueness)
    (hUniq : T_8_3_general_germ_physical_hom_v1) :
    T_9_12_mixed_normal_window_v1 := by
  intro k ℓ P a W Ω Λ r d s w G N E φ ψ A ha hW hwin hG hA hrec
  let b := min W.radius d
  have hb : 0 < b := lt_min hW.2.2.1 hwin.1
  have hbd : b ≤ d := min_le_right _ _
  have hbW : b ≤ W.radius := min_le_left _ _
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_one] using hW.1.le
  have hTaylor := hwin.2.2.2.2.2.2.1
  have hfields := hwin.2.2.2.2.2.2.2.2.2.2
  have fibre (p : GenerationParam ℓ) (hp : p ∈ a.base) :
      let g : MetricField := fun x => G (A p, x)
      let h : MetricField := fun x => N (A p, x)
      let e : MetricField := fun x => E (A p, x)
      let f := fun x => φ (A p, x)
      let u := fun x => ψ (A p, x)
      EqOn (W.metric p 1) h (Metric.ball 0 b) ∧
      EqOn (W.frame p 1) e (Metric.ball 0 b) ∧
      Thm912MatrixGermJetsV1 (W.metric p 1) h ∧
      Thm912MatrixGermJetsV1 (W.frame p 1) e ∧
      IsFixedMarkIsometryVia f (W.metric p 1) g ∧
      IsFixedMarkIsometryVia u g (W.metric p 1) ∧
      (∀ η, IsFixedMarkIsometryVia η (W.metric p 1) g → Thm912MarkedGermJetsV1 η f) ∧
      (∀ ξ, IsFixedMarkIsometryVia ξ g (W.metric p 1) → Thm912MarkedGermJetsV1 ξ u) := by
    obtain ⟨hpΩ, hl, hplus, hminus⟩ := hrec p hp
    have hw := hW.2.2.2.2.2 p hp 1 h1
    have hm := hw.1
    have hmN := hw.2.1
    have ht := hw.2.2.1
    have hrecords := hw.2.2.2.2.2.2.2.2.2.2
    rw [one_mul, hl] at hm hmN hrecords
    have hplus' := hrecords.1.trans ((funext fun n => one_smul ℂ (generationPlus (a.input p) n)).trans hplus)
    have hminus' := hrecords.2.trans ((funext fun n => one_smul ℂ (generationMinus (a.input p) n)).trans hminus)
    have hn := hfields (A p) hpΩ
    have he := mnCompare hIso hUniq hm hmN ht (hG (A p) hpΩ) hn.2.2.1 hplus' hminus'
    refine ⟨mnBall hb ?_ ?_ he.1.1, mnBall hb ?_ ?_ he.2.1.1, he⟩
    · exact fun x hx => (hmN.2.2 x (Metric.ball_subset_ball hbW hx)).1
    · exact fun x hx => (hn.1.2.2 x (Metric.ball_subset_ball hbd hx)).1
    · exact fun x hx => (ht.2 x (Metric.ball_subset_ball hbW hx)).1
    · exact fun x hx => (hn.2.1.2 x (Metric.ball_subset_ball hbd hx)).1
  refine ⟨hb, fun p hp => ?_⟩
  have h := fibre p hp
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, fun x hx i j n => ?_⟩
  have hΩ : MapsTo A a.base Ω := fun p hp => (hrec p hp).1
  exact ⟨mnJoint (L := fun p => W.metric p 1) (R := N) ha.1 hbd hA hΩ
      (fun i j => (hTaylor i j).1) (fun p hp => (fibre p hp).1) hp hx i j n,
    mnJoint (L := fun p => W.frame p 1) (R := E) ha.1 hbd hA hΩ
      (fun i j => (hTaylor i j).2) (fun p hp => (fibre p hp).2.1) hp hx i j n⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
