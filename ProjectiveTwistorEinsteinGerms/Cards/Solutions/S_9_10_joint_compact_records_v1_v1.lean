module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_records_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
  ActualMetricCovariantSlotCommutator ActualFullRiemannJets MultiParameterNativeJets
  Metric Matrix Filter Set
open scoped Topology BigOperators Matrix

private theorem jointRecords_raised_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ
      (fun y : P × Point => raisedCurvature (g y.1) (ordinaryMetricInverse (g y.1)) y.2 a b c m) u := by
  have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g reg det
  unfold raisedCurvature
  apply ((analyticAt_coordinatePartial (conn b c m) a).fun_sub
    (analyticAt_coordinatePartial (conn a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((conn a k m).fun_mul (conn b c k)).fun_sub ((conn b k m).fun_mul (conn a c k))

private theorem jointRecords_riemann_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (u : P × Point)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) u) (det : (g u.1 u.2).det ≠ 0)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y : P × Point => riemannJet (g y.1) r y.2 v) u := by
  induction r with
  | zero =>
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun m _ => (reg _ m).fun_mul (jointRecords_raised_joint g u reg det _ _ _ m))
  | succ r ih =>
    exact MultiParameterNativeJets.analyticAt_step g (fun e => ordinaryMetricInverse (g e))
      (fun e => riemannJet (g e) r) ih
      (GenericAnalyticGeodesic.analyticAt_connection_joint g reg det) v

private theorem jointRecords_germRecord_joint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P → MetricField) (L : P → ℂ) (u : P) (hL : AnalyticAt ℂ L u)
    (reg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (u, 0))
    (det : (g u 0).det ≠ 0) (r i j : ℕ) :
    AnalyticAt ℂ
      (fun t => residuePlusComp r (germPlusRecord (L t) (g t) r) i j) u ∧
    AnalyticAt ℂ
      (fun t => residueMinusComp r (germMinusRecord (L t) (g t) r) i j) u := by
  let J : P → HighestCurvature.Jet r := fun t =>
    FiniteCurvature.atOrderJet r
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (riemannJet (g t)) 0) -
      FiniteCurvature.scalarJet r (L t)
  have hslice : AnalyticAt ℂ (fun t : P => (t, (0 : Point))) u :=
    analyticAt_id.prod analyticAt_const
  have hJ : ∀ v a b c d, AnalyticAt ℂ (fun t => J t v a b c d) u := fun v a b c d => by
    have h1 : AnalyticAt ℂ (fun t =>
        FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (riemannJet (g t)) 0) v a b c d) u := by
      have heq : (fun t =>
          FiniteCurvature.atOrderJet r
            (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
              (riemannJet (g t)) 0) v a b c d) =
          fun t => riemannJet (g t) r 0 (Sum.elim v ![a, b, c, d]) := funext fun t => by
        simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
          TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
          LinearEquiv.refl_apply, FrameContraction.transform_identity]
      rw [heq]
      exact AnalyticAt.comp
        (g := fun y : P × Point => riemannJet (g y.1) r y.2 (Sum.elim v ![a, b, c, d]))
        (f := fun t : P => (t, (0 : Point)))
        (jointRecords_riemann_joint g (u, 0) reg det r (Sum.elim v ![a, b, c, d])) hslice
    have h2 : AnalyticAt ℂ
        (fun t => FiniteCurvature.scalarJet r (L t) v a b c d) u := by
      cases r with
      | zero =>
        change AnalyticAt ℂ (fun t =>
          (L t / 3) *
            (metric a d * metric b c - metric b d * metric a c)) u
        exact hL.div_const.fun_mul analyticAt_const
      | succ _ =>
        change AnalyticAt ℂ (fun _ => (0 : ℂ)) u
        exact analyticAt_const
    exact h1.fun_sub h2
  constructor
  · unfold residuePlusComp
    split_ifs with h
    · let a : Fin ((r + 4) + 1) := ⟨i, Nat.lt_succ_of_le h.1⟩
      let b : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le h.2⟩
      have heq : (fun t => Spinor.mixedComponent ℂ (r + 4) r a b
            (germPlusRecord (L t) (g t) r)) =
          fun t => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
            ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
              -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
                epsilonUpper a' b' * epsilonUpper c' d' *
                  J t (fun k => (HighestSpinor.canonical a (σ (Sum.inl k)),
                      Spinor.canonicalSlots b (τ k)))
                    (HighestSpinor.canonical a (σ (Sum.inr 0)), a')
                    (HighestSpinor.canonical a (σ (Sum.inr 1)), b')
                    (HighestSpinor.canonical a (σ (Sum.inr 2)), c')
                    (HighestSpinor.canonical a (σ (Sum.inr 3)), d') := funext fun t => by
        change Spinor.mixedComponent ℂ (r + 4) r a b (HighestCurvature.plusInput (J t)) = _
        rw [← FiniteCurvature.coefficientMap_projection_plus (J t) (a, b),
          FiniteCurvature.coefficientMap_projection]
        rfl
      rw [heq]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
          analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
                Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
                  analyticAt_const.fun_mul (hJ _ _ _ _ _)))
    · exact analyticAt_const
  · unfold residueMinusComp
    split_ifs with h
    · let a : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le h.1⟩
      let b : Fin ((r + 4) + 1) := ⟨j, Nat.lt_succ_of_le h.2⟩
      have heq : (fun t => Spinor.mixedComponent ℂ r (r + 4) a b
            (germMinusRecord (L t) (g t) r)) =
          fun t => (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ *
            ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
              -(1 / 4 : ℂ) * ∑ a' : SpinIndex, ∑ b' : SpinIndex, ∑ c' : SpinIndex, ∑ d' : SpinIndex,
                epsilonUpper a' b' * epsilonUpper c' d' *
                  J t (fun k => (Spinor.canonicalSlots a (τ k),
                      HighestSpinor.canonical b (σ (Sum.inl k))))
                    (a', HighestSpinor.canonical b (σ (Sum.inr 0)))
                    (b', HighestSpinor.canonical b (σ (Sum.inr 1)))
                    (c', HighestSpinor.canonical b (σ (Sum.inr 2)))
                    (d', HighestSpinor.canonical b (σ (Sum.inr 3))) := funext fun t => by
        change Spinor.mixedComponent ℂ r (r + 4) a b (HighestCurvature.minusInput (J t)) = _
        rw [← FiniteCurvature.coefficientMap_projection_minus (J t) (b, a),
          FiniteCurvature.coefficientMap_projection]
        rfl
      rw [heq]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun τ _ =>
          analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a' _ =>
            Finset.analyticAt_fun_sum Finset.univ fun b' _ =>
              Finset.analyticAt_fun_sum Finset.univ fun c' _ =>
                Finset.analyticAt_fun_sum Finset.univ fun d' _ =>
                  analyticAt_const.fun_mul (hJ _ _ _ _ _)))
    · exact analyticAt_const

private theorem jointRecords_compact_finset_norm_bound {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {K : Set E} (hK : IsCompact K) (F : ι → E → ℂ) (hC : ∀ i, ContinuousOn (F i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ K, ‖F i z‖ ≤ B := by
  by_cases hne : K.Nonempty
  · have h1 : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ K, ‖F i z‖ ≤ b := fun i => by
      obtain ⟨z₀, _, hmax⟩ := hK.exists_isMaxOn hne (hC i).norm
      exact ⟨‖F i z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
    choose b hb0 hble using h1
    refine ⟨∑ i : ι, b i, Finset.sum_nonneg fun i _ => hb0 i, fun i z hz => ?_⟩
    exact (hble i z hz).trans (Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ i))
  · exact ⟨0, le_rfl, fun _ z hz => absurd ⟨z, hz⟩ hne⟩

private theorem jointRecords_riemannJet_germ_congr (g₁ g₂ : MetricField) (x : Point)
    (hg : g₁ =ᶠ[𝓝 x] g₂) (r : ℕ) :
    ActualFullRiemannJets.riemannJet g₁ r =ᶠ[𝓝 x] ActualFullRiemannJets.riemannJet g₂ r := by
  have hfirst : ∀ᶠ y in 𝓝 x, metricFirst g₁ y = metricFirst g₂ y := by
    filter_upwards [hg.eventually_nhds] with y hy
    funext a b c
    exact ActualCoordinateCalculus.coordPartial_congr
      (hy.mono fun z hz => congrArg (fun M : Matrix Index Index ℂ => M b c) hz) a
  have hconn : ∀ᶠ y in 𝓝 x,
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y =
      connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) y := by
    filter_upwards [hg, hfirst] with y hy hfy
    funext a b m
    unfold connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hy, hfy]
  induction r with
  | zero =>
    filter_upwards [hg, hconn, hconn.eventually_nhds] with y hy hcy hcy_nhds
    funext v
    change curvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) =
      curvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        y (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
    unfold curvature raisedCurvature
    rw [hy]
    apply Finset.sum_congr rfl; intro m _
    congr 1
    have hp1 : coordPartial (v (.inr 0))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 1)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 0))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 1)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    have hp2 : coordPartial (v (.inr 1))
        (fun z => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
          z (v (.inr 0)) (v (.inr 2)) m) y =
        coordPartial (v (.inr 1))
        (fun z => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
          z (v (.inr 0)) (v (.inr 2)) m) y :=
      ActualCoordinateCalculus.coordPartial_congr
        (hcy_nhds.mono fun z hz => congrFun (congrFun (congrFun hz _) _) _) _
    rw [hp1, hp2, hcy]
  | succ r ih =>
    filter_upwards [hconn, ih, ih.eventually_nhds] with y hcy hry hry_nhds
    funext v
    change CoordinateCovariantJets.step g₁
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁)
        (ActualFullRiemannJets.riemannJet g₁ r) y v =
      CoordinateCovariantJets.step g₂
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂)
        (ActualFullRiemannJets.riemannJet g₂ r) y v
    unfold CoordinateCovariantJets.step
    have hp := ActualCoordinateCalculus.coordPartial_congr
      (hry_nhds.mono fun z hz => congrFun hz (CoordinateCovariantJets.tail v)) (v (.inl 0))
    rw [hp, hcy, hry]

private theorem jointRecords_germRecordPair_germ_congr (Λ : ℂ) (g₁ g₂ : MetricField)
    (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    germRecordPair Λ g₁ = germRecordPair Λ g₂ := by
  funext r
  have hfam : ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₁) 0 =
      ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (ActualFullRiemannJets.riemannJet g₂) 0 := by
    unfold ActualPointMarkedScalarProjection.framedFamily
    congr 1
    funext k
    congr 1
    funext D a b c d
    rw [(jointRecords_riemannJet_germ_congr g₁ g₂ 0 hg k).self_of_nhds]
  unfold germRecordPair
  rw [hfam]

private theorem jointRecords_overlap_mono {δ' ρ' δ ρ : ℝ} (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ := fun _ hp =>
  ⟨⟨hp.1.1.trans_le hδ, hp.1.2.trans_le hρ⟩, hp.2.1,
    ⟨hp.2.2.1.trans_le hδ, hp.2.2.2.trans_le hρ⟩⟩

private theorem jointRecords_cech_restrict {k : ℕ} {T : Set (Fin k → ℂ)} {δ ρ δ' ρ' : ℝ}
    {F : (Fin k → ℂ) → CechPt → ℂ} (h : IsCechBoundedFamily k T δ ρ F)
    (hδ' : 0 < δ') (hρ' : 1 < ρ') (hs : cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ) :
    IsCechBoundedFamily k T δ' ρ' F := by
  rcases h with ⟨hT, _, _, hF, M, hM⟩
  exact ⟨hT, hδ', hρ', hF.mono (Set.prod_mono Subset.rfl hs), M, fun t ht p hp => hM t ht p (hs hp)⟩

private theorem jointRecords_scale_bound {A B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    (2 : ℝ) ^ (n + 2) * ((n.factorial : ℝ) * A * B ^ n) ≤
      (1 + 4 * A) * (n.factorial : ℝ) * (((2 * B)⁻¹) ^ n)⁻¹ := by
  rw [inv_pow, inv_inv]
  calc
    _ = (4 * A) * ((n.factorial : ℝ) * (2 * B) ^ n) := by rw [pow_add, mul_pow]; ring
    _ ≤ (1 + 4 * A) * ((n.factorial : ℝ) * (2 * B) ^ n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem S_9_10_joint_compact_records_v1_v1
    (rawBound : T_c_5_trial_raw_record_bound)
    (evBound : T_3_1_residue_component_ev_bounds)
    (encoder : T_3_1_residue_family) : T_9_10_joint_compact_records_v1 := by
  intro E _ _ _ V K r L G hV hK hKV hr hL hG hdet
  let _ : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
  obtain ⟨Ω, hΩ, hKΩ, hΩV, hΩc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  have hsub : Ω ⊆ V := subset_closure.trans hΩV
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : R < r := half_lt_self hr
  let S := closure Ω ×ˢ closedBall (0 : Point) R
  have hS : IsCompact S := hΩc.prod (isCompact_closedBall (0 : Point) R)
  have hSV : S ⊆ V ×ˢ ball (0 : Point) r := fun _ hz =>
    ⟨hΩV hz.1, closedBall_subset_ball hRr hz.2⟩
  let g : E → MetricField := fun t x => G (t, x)
  have hreg (z : E × Point) (hz : z ∈ V ×ˢ ball (0 : Point) r) (a b : Index) :
      AnalyticAt ℂ (fun y : E × Point => g y.1 y.2 a b) z :=
    hG a b z hz
  obtain ⟨M, hM, hMb⟩ := jointRecords_compact_finset_norm_bound hS
    (fun (v : Slots 0 → Index) (z : E × Point) => riemannJet (g z.1) 0 z.2 v)
    (fun v z hz =>
      (jointRecords_riemann_joint g z (hreg z (hSV hz)) (hdet z (hSV hz)) 0 v).continuousAt.continuousWithinAt)
  obtain ⟨H, hH, hHb⟩ := jointRecords_compact_finset_norm_bound hS
    (fun (abc : Index × Index × Index) (z : E × Point) =>
      connection (g z.1) (ordinaryMetricInverse (g z.1)) z.2 abc.1 abc.2.1 abc.2.2)
    (fun abc z hz =>
      (GenericAnalyticGeodesic.analyticAt_connection_joint g (hreg z (hSV hz)) (hdet z (hSV hz))
        abc.1 abc.2.1 abc.2.2).continuousAt.continuousWithinAt)
  obtain ⟨J, hJ, hJb⟩ := jointRecords_compact_finset_norm_bound hΩc
    (fun (_ : Unit) (t : E) => L t)
    (fun _ t ht => (hL t (hΩV ht)).continuousAt.continuousWithinAt)
  let A := M * Real.exp 1 + J
  let B := 1 + Real.exp 1 * (R⁻¹ + 16 * H)
  let C := 1 + 4 * A
  let R₀ := (2 * B)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C, A]; positivity
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  let Up := fun t : E => germPlusRecord (L t) (g t)
  let Um := fun t : E => germMinusRecord (L t) (g t)
  have hEv : ∀ t ∈ Ω, ∀ n : ℕ,
      residueEvNormPlus n (Up t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
      residueEvNormMinus n (Um t n) ≤ C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ := by
    intro t ht n
    have hball (x : Point) (hx : x ∈ ball 0 R) : (t, x) ∈ S :=
      ⟨subset_closure ht, ball_subset_closedBall hx⟩
    have hslice (x : Point) : AnalyticAt ℂ (fun y : Point => (t, y)) x :=
      analyticAt_const.prod analyticAt_id
    have hBound := rawBound (g t) (L t) R M H J hR hM hH (hJb () t (subset_closure ht))
      (fun x hx a b => (hreg (t, x) (hSV (hball x hx)) a b).comp (hslice x))
      (fun x hx => hdet (t, x) (hSV (hball x hx)))
      (fun x hx v => hMb v (t, x) (hball x hx))
      (fun x hx a b c => hHb (a, b, c) (t, x) (hball x hx))
    exact ⟨((evBound.1 n (Up t n)).2 _ (fun a j => (hBound n a j).1)).trans
        (jointRecords_scale_bound hB.le n),
      ((evBound.2 n (Um t n)).2 _ (fun a j => (hBound n a j).2)).trans
        (jointRecords_scale_bound hB.le n)⟩
  have hAna (t : E) (ht : t ∈ Ω) (n a j : ℕ) :
      AnalyticAt ℂ (fun q => residuePlusComp n (Up q n) a j) t ∧
      AnalyticAt ℂ (fun q => residueMinusComp n (Um q n) a j) t := by
    have hs : (t, (0 : Point)) ∈ V ×ˢ ball (0 : Point) r :=
      ⟨hsub ht, mem_ball_self hr⟩
    exact jointRecords_germRecord_joint g L t (hL t (hsub ht)) (hreg (t, 0) hs) (hdet (t, 0) hs) n a j
  refine ⟨Ω, C, R₀, hΩ, hKΩ, hΩV, hΩc, hC, hR₀, hEv,
    fun n a j => ⟨fun t ht => (hAna t ht n a j).1, fun t ht => (hAna t ht n a j).2⟩, ?_, ?_⟩
  · intro g' hg' t ht
    have heq : ∀ᶠ q in 𝓝 t, germRecordPair (L q) (g q) = germRecordPair (L q) (g' q) :=
      (show ∀ᶠ q in 𝓝 t, q ∈ Ω from hΩ.mem_nhds ht).mono fun q hq =>
        jointRecords_germRecordPair_germ_congr (L q) (g q) (g' q) (hg' q hq)
    exact ⟨heq.mono fun _ h => funext fun n => congrArg Prod.fst (congrFun h n),
      heq.mono fun _ h => funext fun n => congrArg Prod.snd (congrFun h n)⟩
  · intro k e
    dsimp only
    let T := e ⁻¹' Ω
    have hT : IsOpen T := hΩ.preimage e.continuous
    have he (t : Fin k → ℂ) : AnalyticAt ℂ (fun z => e z) t :=
      e.toContinuousLinearMap.analyticAt t
    have hp : IsResidueHoloPlusFamily k T (fun t => Up (e t)) :=
      ⟨hT, ⟨C, R₀, hC, hR₀, fun t ht n => (hEv (e t) ht n).1⟩,
        fun n a j t ht => (((hAna (e t) ht n a j).1).comp (he t)).differentiableAt.differentiableWithinAt⟩
    have hm : IsResidueHoloMinusFamily k T (fun t => Um (e t)) :=
      ⟨hT, ⟨C, R₀, hC, hR₀, fun t ht n => (hEv (e t) ht n).2⟩,
        fun n a j t ht => (((hAna (e t) ht n a j).2).comp (he t)).differentiableAt.differentiableWithinAt⟩
    obtain ⟨δp, ρp, hfp, hsp⟩ := encoder.1.2 k T _ hp
    obtain ⟨δm, ρm, hfm, hsm⟩ := encoder.2.2 k T _ hm
    have hδ : 0 < min δp δm := lt_min hfp.2.1 hfm.2.1
    have hρ : 1 < min ρp ρm := lt_min hfp.2.2.1 hfm.2.2.1
    have hdomp := jointRecords_overlap_mono (min_le_left δp δm) (min_le_left ρp ρm)
    have hdomm := jointRecords_overlap_mono (min_le_right δp δm) (min_le_right ρp ρm)
    exact ⟨hp, hm, min δp δm, min ρp ρm,
      jointRecords_cech_restrict hfp hδ hρ hdomp, jointRecords_cech_restrict hfm hδ hρ hdomm,
      fun t ht p hz => ⟨hsp t ht p (hdomp hz), hsm t ht p (hdomm hz)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
