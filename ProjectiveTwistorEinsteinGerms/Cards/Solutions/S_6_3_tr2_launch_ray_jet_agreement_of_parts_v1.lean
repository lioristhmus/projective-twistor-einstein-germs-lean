module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_launch_ray_jet_agreement_of_parts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_jet_trunc_eq_of_coeff_sub
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_ode_jets_param
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr2Angle_analyticAt (z : P9Pt) : AnalyticAt ℂ launchRayAngle z := by
  have hangEq : launchRayAngle = fun z' : P9Pt => fun k => z' (![2, 4] k) := by
    funext z' k
    fin_cases k <;> simp [launchRayAngle]
  rw [hangEq]
  exact AnalyticAt.pi (f := fun k (w : P9Pt) => w (![2, 4] k)) fun k =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (![2, 4] k)).analyticAt z

private theorem tr2StoredRay_mono {P : GenerationPresentation} {Y : StoredRayTuple ℂ}
    {g : MetricField} {i : K5Chart} {z : P9Pt} {ρ ρ' : ℝ} {X : ℂ → MPt} (hle : ρ ≤ ρ')
    (h : IsLaunchStoredRay P Y g i z ρ' X) : IsLaunchStoredRay P Y g i z ρ X := by
  unfold IsLaunchStoredRay at h ⊢
  exact ⟨h.1, fun u hu => h.2 u (Metric.ball_subset_ball hle hu)⟩

private theorem tr2_launchRayJetAgreement_of_parts (tr2_jetTrunc_eq_of_coeff_sub : T_6_jet_coeff_clm_comp → T_6_3_tr2_jet_trunc_eq_of_coeff_sub) (tr2_ode_jets_param : T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_tr2_ode_jets_param)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail) (clm : T_6_jet_coeff_clm_comp)
    {P : GenerationPresentation} {N : ℕ} {YF YB : ℂ → StoredRayTuple ℂ}
    {SF SB : ℂ → RayTuple K5Chart} {gF gB : ℂ → MetricField} {i : K5Chart} {z : P9Pt}
    {ρF ρB : ℝ} {XF XB : ℂ → P9Pt → ℂ → MPt} (hρF : 0 < ρF) (hρB : 0 < ρB)
    (rayF : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρF (XF y.1 y.2))
    (rayB : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρB (XB y.1 y.2))
    (anF : ∀ u ∈ Metric.ball (0 : ℂ) ρF,
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2) ((0 : ℂ), z, u))
    (anB : ∀ u ∈ Metric.ball (0 : ℂ) ρB,
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), z, u))
    (hVF : AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (YF p.1.1) (gF p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (YF 0) i z))
    (hVB : AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (YB p.1.1) (gB p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (YB 0) i z))
    (hSF : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (YF v.1) i v.2) ((0 : ℂ), z))
    (hSB : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (YB v.1) i v.2) ((0 : ℂ), z))
    (hstart0 : launchRayStart P (YB 0) i z = launchRayStart P (YF 0) i z)
    (idF : ∀ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρ (X y.1 y.2)) →
      ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (YF y.1) (SF y.1) (gF y.1) i y.2 x U →
          Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ))
    (idB : ∀ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρ (X y.1 y.2)) →
      ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (YB y.1) (SB y.1) (gB y.1) i y.2 x U →
          Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ))
    (fieldJet : ∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z, launchRayStart P (YF 0) i z),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (YF ε) (gF ε) i w.1 w.2 -
        launchRayField (YB ε) (gB ε) i w.1 w.2) k = 0)
    (startJet : ∀ᶠ z' in 𝓝 z, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z') k = 0) :
    LaunchRayJetAgreement P N YF YB SF SB gF gB i z := by
  rw [hstart0] at hVB
  -- the field on the state `(q, x)`
  have hmapS : AnalyticAt ℂ (fun p : ℂ × (K5Dir × MPt) => ((p.1, p.2.1), p.2.2))
      ((0 : ℂ), (launchRayAngle z, launchRayStart P (YF 0) i z)) :=
    (analyticAt_fst.prod (AnalyticAt.comp (g := fun s : K5Dir × MPt => s.1)
      (f := fun p : ℂ × (K5Dir × MPt) => p.2) analyticAt_fst analyticAt_snd)).prod
      (AnalyticAt.comp (g := fun s : K5Dir × MPt => s.2)
        (f := fun p : ℂ × (K5Dir × MPt) => p.2) analyticAt_snd analyticAt_snd)
  have hV : AnalyticAt ℂ (fun p : ℂ × (K5Dir × MPt) =>
      ((0 : K5Dir), launchRayField (YF p.1) (gF p.1) i p.2.1 p.2.2))
      ((0 : ℂ), (launchRayAngle z, launchRayStart P (YF 0) i z)) :=
    analyticAt_const.prod (AnalyticAt.comp
      (g := fun p : (ℂ × K5Dir) × MPt => launchRayField (YF p.1.1) (gF p.1.1) i p.1.2 p.2)
      (f := fun p : ℂ × (K5Dir × MPt) => ((p.1, p.2.1), p.2.2)) hVF hmapS)
  have hW : AnalyticAt ℂ (fun p : ℂ × (K5Dir × MPt) =>
      ((0 : K5Dir), launchRayField (YB p.1) (gB p.1) i p.2.1 p.2.2))
      ((0 : ℂ), (launchRayAngle z, launchRayStart P (YF 0) i z)) :=
    analyticAt_const.prod (AnalyticAt.comp
      (g := fun p : (ℂ × K5Dir) × MPt => launchRayField (YB p.1.1) (gB p.1.1) i p.1.2 p.2)
      (f := fun p : ℂ × (K5Dir × MPt) => ((p.1, p.2.1), p.2.2)) hVB hmapS)
  -- the flows on the state
  have hang : AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ => launchRayAngle p.2.1) ((0 : ℂ), z, (0 : ℂ)) :=
    AnalyticAt.comp (g := launchRayAngle) (f := fun p : ℂ × P9Pt × ℂ => p.2.1)
      (tr2Angle_analyticAt z)
      (AnalyticAt.comp (g := fun a : P9Pt × ℂ => a.1) (f := fun p : ℂ × P9Pt × ℂ => p.2)
        analyticAt_fst analyticAt_snd)
  have hf : AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ => (launchRayAngle p.2.1, XF p.1 p.2.1 p.2.2))
      ((0 : ℂ), z, (0 : ℂ)) := hang.prod (anF 0 (Metric.mem_ball_self hρF))
  have hg : AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ => (launchRayAngle p.2.1, XB p.1 p.2.1 p.2.2))
      ((0 : ℂ), z, (0 : ℂ)) := hang.prod (anB 0 (Metric.mem_ball_self hρB))
  have hF0 : XF 0 z 0 = launchRayStart P (YF 0) i z := rayF.self_of_nhds.1
  have hB0 : XB 0 z 0 = launchRayStart P (YB 0) i z := rayB.self_of_nhds.1
  have centers : ((launchRayAngle z, XF 0 z 0) : K5Dir × MPt) =
        (launchRayAngle z, launchRayStart P (YF 0) i z) ∧
      ((launchRayAngle z, XB 0 z 0) : K5Dir × MPt) =
        (launchRayAngle z, launchRayStart P (YF 0) i z) := by
    rw [hF0, hB0, hstart0]
    exact ⟨rfl, rfl⟩
  -- the laws
  have hmapY : Tendsto (fun p : ℂ × P9Pt × ℂ => (p.1, p.2.1)) (𝓝 ((0 : ℂ), z, (0 : ℂ)))
      (𝓝 ((0 : ℂ), z)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have hmapT : Tendsto (fun p : ℂ × P9Pt × ℂ => p.2.2) (𝓝 ((0 : ℂ), z, (0 : ℂ))) (𝓝 0) :=
    (continuous_snd.comp continuous_snd).tendsto _
  have laws : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z, (0 : ℂ)),
      HasDerivAt (fun t => ((launchRayAngle p.2.1, XF p.1 p.2.1 t) : K5Dir × MPt))
        ((0 : K5Dir), launchRayField (YF p.1) (gF p.1) i (launchRayAngle p.2.1)
          (XF p.1 p.2.1 p.2.2)) p.2.2 ∧
      HasDerivAt (fun t => ((launchRayAngle p.2.1, XB p.1 p.2.1 t) : K5Dir × MPt))
        ((0 : K5Dir), launchRayField (YB p.1) (gB p.1) i (launchRayAngle p.2.1)
          (XB p.1 p.2.1 p.2.2)) p.2.2 := by
    filter_upwards [hmapY.eventually (rayF.and rayB),
      hmapT (Metric.ball_mem_nhds (0 : ℂ) (lt_min hρF hρB))] with p hp ht
    have ht' : p.2.2 ∈ Metric.ball (0 : ℂ) (min ρF ρB) := ht
    exact ⟨(hasDerivAt_const p.2.2 (launchRayAngle p.2.1)).prodMk
        (hp.1.2 p.2.2 (Metric.ball_subset_ball (min_le_left _ _) ht')),
      (hasDerivAt_const p.2.2 (launchRayAngle p.2.1)).prodMk
        (hp.2.2 p.2.2 (Metric.ball_subset_ball (min_le_right _ _) ht'))⟩
  -- the field jets on the state
  have hmapU : Tendsto (fun w : K5Dir × MPt => (((0 : ℂ), w.1), w.2))
      (𝓝 (launchRayAngle z, launchRayStart P (YF 0) i z))
      (𝓝 (((0 : ℂ), launchRayAngle z), launchRayStart P (YF 0) i z)) :=
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).tendsto _
  have fieldJet' : ∀ᶠ w in 𝓝 ((launchRayAngle z, launchRayStart P (YF 0) i z) : K5Dir × MPt),
      ∀ k ≤ N, ampTaylorCoeff (fun ε =>
        ((0 : K5Dir), launchRayField (YF ε) (gF ε) i w.1 w.2) -
          ((0 : K5Dir), launchRayField (YB ε) (gB ε) i w.1 w.2)) k = 0 := by
    filter_upwards [hmapU.eventually hVF.eventually_analyticAt,
      hmapU.eventually hVB.eventually_analyticAt, fieldJet] with w hAF hAB hJ k hk
    have hline : AnalyticAt ℂ (fun ε : ℂ => ((ε, w.1), w.2)) 0 :=
      (analyticAt_id.prod analyticAt_const).prod analyticAt_const
    have hΔ : AnalyticAt ℂ (fun ε => launchRayField (YF ε) (gF ε) i w.1 w.2 -
        launchRayField (YB ε) (gB ε) i w.1 w.2) 0 :=
      (AnalyticAt.comp
        (g := fun p : (ℂ × K5Dir) × MPt => launchRayField (YF p.1.1) (gF p.1.1) i p.1.2 p.2)
        (f := fun ε : ℂ => ((ε, w.1), w.2)) hAF hline).sub
      (AnalyticAt.comp
        (g := fun p : (ℂ × K5Dir) × MPt => launchRayField (YB p.1.1) (gB p.1.1) i p.1.2 p.2)
        (f := fun ε : ℂ => ((ε, w.1), w.2)) hAB hline)
    have e : (fun ε => ((0 : K5Dir), launchRayField (YF ε) (gF ε) i w.1 w.2) -
          ((0 : K5Dir), launchRayField (YB ε) (gB ε) i w.1 w.2)) =
        fun ε => ContinuousLinearMap.inr ℂ K5Dir MPt
          (launchRayField (YF ε) (gF ε) i w.1 w.2 - launchRayField (YB ε) (gB ε) i w.1 w.2) := by
      funext ε
      refine Prod.ext ?_ ?_
      · show (0 : K5Dir) - 0 = 0
        exact sub_self 0
      · rfl
    rw [e, clm MPt (K5Dir × MPt) (ContinuousLinearMap.inr ℂ K5Dir MPt) _ hΔ k, hJ k hk,
      map_zero]
  -- the start jets on the state
  have hsw : ∀ᶠ q : P9Pt × ℂ in 𝓝 (z, (0 : ℂ)),
      IsLaunchStoredRay P (YF q.2) (gF q.2) i q.1 ρF (XF q.2 q.1) ∧
        IsLaunchStoredRay P (YB q.2) (gB q.2) i q.1 ρB (XB q.2 q.1) :=
    (continuous_swap.tendsto (z, (0 : ℂ))).eventually (rayF.and rayB)
  rw [nhds_prod_eq] at hsw
  have hmapZ : Tendsto (fun z' : P9Pt => ((0 : ℂ), z')) (𝓝 z) (𝓝 ((0 : ℂ), z)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have initial : ∀ᶠ z' in 𝓝 z, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      ((launchRayAngle z', XF ε z' 0) : K5Dir × MPt) - (launchRayAngle z', XB ε z' 0)) k = 0 := by
    filter_upwards [hsw.curry, startJet, hmapZ.eventually hSF.eventually_analyticAt,
      hmapZ.eventually hSB.eventually_analyticAt] with z' hcz hJ hAF hAB k hk
    have hline : AnalyticAt ℂ (fun ε : ℂ => (ε, z')) 0 := analyticAt_id.prod analyticAt_const
    have hΔ : AnalyticAt ℂ (fun ε =>
        launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z') 0 :=
      (AnalyticAt.comp (g := fun v : ℂ × P9Pt => launchRayStart P (YF v.1) i v.2)
        (f := fun ε : ℂ => (ε, z')) hAF hline).sub
      (AnalyticAt.comp (g := fun v : ℂ × P9Pt => launchRayStart P (YB v.1) i v.2)
        (f := fun ε : ℂ => (ε, z')) hAB hline)
    have e : (fun ε => ((launchRayAngle z', XF ε z' 0) : K5Dir × MPt) -
          (launchRayAngle z', XB ε z' 0)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ContinuousLinearMap.inr ℂ K5Dir MPt
          (launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z') := by
      filter_upwards [hcz] with ε hε
      have h1 : XF ε z' 0 = launchRayStart P (YF ε) i z' := hε.1.1
      have h2 : XB ε z' 0 = launchRayStart P (YB ε) i z' := hε.2.1
      refine Prod.ext ?_ ?_
      · show launchRayAngle z' - launchRayAngle z' = 0
        exact sub_self _
      · show XF ε z' 0 - XB ε z' 0 = launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z'
        rw [h1, h2]
    have hgerm : ampTaylorCoeff (fun ε => ((launchRayAngle z', XF ε z' 0) : K5Dir × MPt) -
          (launchRayAngle z', XB ε z' 0)) k =
        ampTaylorCoeff (fun ε => ContinuousLinearMap.inr ℂ K5Dir MPt
          (launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z')) k := by
      simp only [ampTaylorCoeff, e.iteratedDeriv_eq k]
    rw [hgerm, clm MPt (K5Dir × MPt) (ContinuousLinearMap.inr ℂ K5Dir MPt) _ hΔ k, hJ k hk,
      map_zero]
  obtain ⟨b, hb, hjet⟩ := tr2_ode_jets_param ode coeff series tail N
    (fun p : ℂ × (K5Dir × MPt) => ((0 : K5Dir), launchRayField (YF p.1) (gF p.1) i p.2.1 p.2.2))
    (fun p : ℂ × (K5Dir × MPt) => ((0 : K5Dir), launchRayField (YB p.1) (gB p.1) i p.2.1 p.2.2))
    (fun p : ℂ × P9Pt × ℂ => ((launchRayAngle p.2.1, XF p.1 p.2.1 p.2.2) : K5Dir × MPt))
    (fun p : ℂ × P9Pt × ℂ => ((launchRayAngle p.2.1, XB p.1 p.2.1 p.2.2) : K5Dir × MPt))
    z (launchRayAngle z, launchRayStart P (YF 0) i z) hV hW hf hg centers initial laws fieldJet'
  -- analyticity in the amplitude near `(0, z, 0)`
  obtain ⟨δF, hδF, boxF⟩ := Metric.eventually_nhds_iff.mp
    (anF 0 (Metric.mem_ball_self hρF)).eventually_analyticAt
  obtain ⟨δB, hδB, boxB⟩ := Metric.eventually_nhds_iff.mp
    (anB 0 (Metric.mem_ball_self hρB)).eventually_analyticAt
  obtain ⟨ρ, hρ, hρF', hρB', hρb, hρδF, hρδB⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρF ∧ ρ ≤ ρB ∧ ρ ≤ b ∧
      ρ ≤ δF ∧ ρ ≤ δB :=
    ⟨min ρF (min ρB (min b (min δF δB))),
      lt_min hρF (lt_min hρB (lt_min hb (lt_min hδF hδB))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have rayF' : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρ (XF y.1 y.2) :=
    rayF.mono fun _ h => tr2StoredRay_mono hρF' h
  have rayB' : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρ (XB y.1 y.2) :=
    rayB.mono fun _ h => tr2StoredRay_mono hρB' h
  unfold LaunchRayJetAgreement
  refine ⟨ρ, XF, XB, hρ, ?_, fun u hu => ⟨anF u (Metric.ball_subset_ball hρF' hu),
    anB u (Metric.ball_subset_ball hρB' hu)⟩, ?_⟩
  · filter_upwards [rayF', rayB', idF ρ XF hρ rayF', idB ρ XB hρ rayB'] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · filter_upwards [Metric.ball_mem_nhds z hρ] with z' hz' u hu k
    have hdist : dist ((0 : ℂ), z', u) ((0 : ℂ), z, (0 : ℂ)) < ρ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt hρ (max_lt (Metric.mem_ball.mp hz') (mem_ball_zero_iff.mp hu))
    have hline : AnalyticAt ℂ (fun ε : ℂ => (ε, z', u)) 0 :=
      analyticAt_id.prod analyticAt_const
    have hXF : AnalyticAt ℂ (fun ε => XF ε z' u) 0 :=
      AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2)
        (f := fun ε : ℂ => (ε, z', u)) (boxF (hdist.trans_le hρδF)) hline
    have hXB : AnalyticAt ℂ (fun ε => XB ε z' u) 0 :=
      AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2)
        (f := fun ε : ℂ => (ε, z', u)) (boxB (hdist.trans_le hρδB)) hline
    have hpair : AnalyticAt ℂ (fun ε => ((launchRayAngle z', XF ε z' u) : K5Dir × MPt) -
        (launchRayAngle z', XB ε z' u)) 0 :=
      (analyticAt_const.prod hXF).sub (analyticAt_const.prod hXB)
    have hco : ∀ n ≤ N, ampTaylorCoeff (fun ε =>
        ((launchRayAngle z', XF ε z' u) : K5Dir × MPt) - (launchRayAngle z', XB ε z' u)) n = 0 :=
      hjet z' (Metric.ball_subset_ball hρb hz') u (Metric.ball_subset_ball hρb hu)
    refine tr2_jetTrunc_eq_of_coeff_sub clm N hXF hXB (fun n hn => ?_) k
    have e := clm (K5Dir × MPt) MPt (ContinuousLinearMap.snd ℂ K5Dir MPt) _ hpair n
    rw [hco n hn, map_zero] at e
    exact e

/-- The card `T_6_3_tr2_launch_ray_jet_agreement_of_parts`. -/
theorem S_6_3_tr2_launch_ray_jet_agreement_of_parts_v1
    (h1 : T_6_3_tr2_jet_trunc_eq_of_coeff_sub)
    (h2 : T_6_3_tr2_ode_jets_param)
    (h3 : T_6_jet_ode_congruent)
    (h4 : T_6_3_taylor_coeff_bound)
    (h5 : T_6_3_taylor_hasSum)
    (h6 : T_6_3_geometric_tail)
    (h7 : T_6_jet_coeff_clm_comp) :
    T_6_3_tr2_launch_ray_jet_agreement_of_parts := by
  unfold T_6_3_tr2_launch_ray_jet_agreement_of_parts
  intro P N YF YB SF SB gF gB i z ρF ρB XF XB hρF hρB rayF rayB anF anB hVF hVB hSF hSB hstart0 idF idB fieldJet startJet
  exact @tr2_launchRayJetAgreement_of_parts (fun _ => h1) (fun _ _ _ _ => h2) h3 h4 h5 h6 h7 P N YF YB SF SB gF gB i z ρF ρB XF XB hρF hρB rayF rayB anF anB hVF hVB hSF hSB hstart0 idF idB fieldJet startJet

end ProjectiveTwistorEinsteinGerms.Cards
