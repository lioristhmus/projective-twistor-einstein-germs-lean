module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transition_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_compose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_bundle_core_v1.entry (M : Matrix (Fin 6) (Fin 6) ℂ) (l l' : Fin 6) :
    M l l' = bundleForm M (Pi.single l 1) (Pi.single l' 1) := by
  rw [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

theorem S_4_2_tractor_bundle_core_v1.congr (A H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) :
    bundleForm (A.transpose * H * A) u v = bundleForm H (A.mulVec u) (A.mulVec v) := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_bundle_core_v1.metric_congr (m F : Matrix Index Index ℂ) (a b : Point) :
    metricPair (F.transpose * m * F) a b = metricPair m (F.mulVec a) (F.mulVec b) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_bundle_core_v1.theta_smul (a : ℂ) (v : Point) :
    trTheta (a • v) = a • trTheta v := by
  funext l
  simp only [trTheta, trVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem S_4_2_tractor_bundle_core_v1.sp_diff (a : Bool) (n : Fin 5) (q : SpinIndex) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) := by
  by_cases h : q = p1Hat a
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun _ => 1 := by
      funext w
      simp [p1Spinor, h]
    rw [e]
    exact differentiable_const _
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun w => w n := by
      funext w
      simp [p1Spinor, h]
    rw [e]
    exact differentiable_apply n

theorem S_4_2_tractor_bundle_core_v1.T_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => trTheta (nullDir c (hitDir w))) := by
  rw [differentiable_pi]
  intro l
  by_cases h0 : l = 0
  · have e : (fun w : Fin 5 → ℂ => trTheta (nullDir c (hitDir w)) l) = fun _ => 0 := by
      funext w
      simp [trTheta, trVec, h0]
    rw [e]
    exact differentiable_const _
  · by_cases h5 : l = 5
    · have e : (fun w : Fin 5 → ℂ => trTheta (nullDir c (hitDir w)) l) = fun _ => 0 := by
        funext w
        simp [trTheta, trVec, h5]
      rw [e]
      exact differentiable_const _
    · have e : (fun w : Fin 5 → ℂ => trTheta (nullDir c (hitDir w)) l) =
          fun w => p1Spinor c.1 (w 3) (trUnIdx l).1 * p1Spinor c.2 (w 4) (trUnIdx l).2 := by
        funext w
        simp [trTheta, trVec, nullDir, hitDir, h0, h5]
      rw [e]
      exact (S_4_2_tractor_bundle_core_v1.sp_diff c.1 3 _).mul
        (S_4_2_tractor_bundle_core_v1.sp_diff c.2 4 _)

theorem S_4_2_tractor_bundle_core_v1 (hL : T_4_2_tractor_linear)
    (hC : T_4_2_tractor_const_data) (hFM : T_4_2_tractor_frame_matrix)
    (hPar : T_4_2_tractor_transport_parallel) (hNull : T_4_2_tractor_transport_null)
    (hCoc : T_4_2_tractor_transport_cocycle) (hHolo : T_4_2_tractor_transition_holo)
    (hComp : T_4_2_hit_compose) (hU : T_4_2_hit_unique) (hInv : T_4_2_hit_inverse)
    (hCy : T_4_2_hit_cocycle) (hSp : T_4_2_hit_speed) (hN : T_4_2_null_readout) :
    T_4_2_tractor_bundle_core := by
  unfold T_4_2_tractor_bundle_core
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  have hD' := hD
  obtain ⟨-, -, -, -, hball, hframe, hflow, hdir, hρ, -⟩ := hD'
  obtain ⟨-, hB, hM, -⟩ := hL
  obtain ⟨-, -, hfr, hsymH, hdetH, hconst⟩ := hC
  have hPar' := hPar
  unfold T_4_2_tractor_transport_parallel at hPar'
  have hNull' := hNull
  unfold T_4_2_tractor_transport_null at hNull'
  have hCoc' := hCoc
  unfold T_4_2_tractor_transport_cocycle at hCoc'
  have hComp' := hComp
  unfold T_4_2_hit_compose at hComp'
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  have hInv' := hInv
  unfold T_4_2_hit_inverse at hInv'
  obtain ⟨hII, -, -⟩ := hInv' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hCy' := hCy
  unfold T_4_2_hit_cocycle at hCy'
  have hSp' := hSp
  unfold T_4_2_hit_speed at hSp'
  obtain ⟨hsp1, -, -⟩ := hSp' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hHolo' := hHolo
  unfold T_4_2_tractor_transition_holo at hHolo'
  -- chart points
  have hyR : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      ‖hitBase c w‖ < R := fun c w hw => lt_of_lt_of_le hw.1 hrR
  have hkK : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      ‖canonDir F c w‖ < K := fun c w hw =>
    hdir c (hitBase c w) (hitDir w) (hyR c w hw) hw.2.1 hw.2.2
  have hFo : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      (F (hitBase c w)).transpose * g (hitBase c w) * F (hitBase c w) = metric :=
    fun c w hw => (hframe.2 _ (mem_ball_zero_iff.mpr (hyR c w hw))).2.1
  have hnull : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      metricPair (g (hitBase c w)) (canonDir F c w) (canonDir F c w) = 0 := fun c w hw => by
    show metricPair (g (hitBase c w)) ((F (hitBase c w)).mulVec (nullDir c (hitDir w)))
      ((F (hitBase c w)).mulVec (nullDir c (hitDir w))) = 0
    rw [← S_4_2_tractor_bundle_core_v1.metric_congr, hFo c w hw]
    exact hN.1 c (hitDir w)
  have hMH : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      (trFrameMat (F (hitBase c w))).transpose * trFormMatAt (g (hitBase c w)) *
        trFrameMat (F (hitBase c w)) = trFormMatAt metric := fun c w hw =>
    (hFM _ _ (hFo c w hw)).1
  have hMu : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      IsUnit (trFrameMat (F (hitBase c w))).det := fun c w hw =>
    isUnit_iff_ne_zero.mpr (hFM _ _ (hFo c w hw)).2
  have hinvL : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c → ∀ v : Fin 6 → ℂ,
      (trFrameMat (F (hitBase c w)))⁻¹.mulVec ((trFrameMat (F (hitBase c w))).mulVec v) = v :=
    fun c w hw v => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hMu c w hw), Matrix.one_mulVec]
  have hinvR : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c → ∀ v : Fin 6 → ℂ,
      (trFrameMat (F (hitBase c w))).mulVec ((trFrameMat (F (hitBase c w)))⁻¹.mulVec v) = v :=
    fun c w hw v => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hMu c w hw), Matrix.one_mulVec]
  have hMI : ∀ Fm : Matrix Index Index ℂ, (trFrameMat Fm).mulVec (trI Λ) = trI Λ := fun Fm => by
    rw [hM, trI, hfr, Matrix.mulVec_zero]
  have hMX : ∀ Fm : Matrix Index Index ℂ, (trFrameMat Fm).mulVec trX = trX := fun Fm => by
    rw [hM, trX, hfr, Matrix.mulVec_zero]
  have hMθ : ∀ (Fm : Matrix Index Index ℂ) (n : Point),
      (trFrameMat Fm).mulVec (trTheta n) = trTheta (Fm.mulVec n) := fun Fm n => by
    rw [hM, trTheta, hfr]
    rfl
  have hMinvI : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      (trFrameMat (F (hitBase c w)))⁻¹.mulVec (trI Λ) = trI Λ := fun c w hw => by
    nth_rewrite 1 [← hMI (F (hitBase c w))]
    exact hinvL c w hw _
  have hMinvX : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      (trFrameMat (F (hitBase c w)))⁻¹.mulVec trX = trX := fun c w hw => by
    nth_rewrite 1 [← hMX (F (hitBase c w))]
    exact hinvL c w hw _
  have hMinvθ : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      (trFrameMat (F (hitBase c w)))⁻¹.mulVec (trTheta (canonDir F c w)) =
        trTheta (nullDir c (hitDir w)) := fun c w hw => by
    rw [show canonDir F c w = (F (hitBase c w)).mulVec (nullDir c (hitDir w)) from rfl,
      ← hMθ]
    exact hinvL c w hw _
  -- transport along one hit
  have hTr : ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ) (s τ : ℂ), w ∈ canonChart r c →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s τ →
      (P (hitBase c w) (canonDir F c w) τ).transpose * trFormMatAt (g (hitBase d w')) *
          P (hitBase c w) (canonDir F c w) τ = trFormMatAt (g (hitBase c w)) ∧
        (P (hitBase c w) (canonDir F c w) τ).mulVec (trI Λ) = trI Λ ∧
        (P (hitBase c w) (canonDir F c w) τ).mulVec (trTheta (canonDir F c w)) =
          s • trTheta (canonDir F d w') ∧
        (P (hitBase c w) (canonDir F c w) τ).mulVec trX =
          trX - (τ * s) • trTheta (canonDir F d w') := by
    intro c d w w' s τ hw hhit
    obtain ⟨hτ, hpos, hvel⟩ := hhit
    have hτT : ‖τ‖ < T := lt_of_lt_of_le hτ hTm
    have hpres :=
      (hPar' Λ g γ P ρ₀ R K T hball hflow hP hρ _ _ (hyR c w hw) (hkK c w hw)).1 τ hτT
    rw [hpos] at hpres
    obtain ⟨hI, hθ, hX⟩ := hNull' Λ g γ P ρ₀ R K T hball hflow hP hρ _ _ (hyR c w hw)
      (hkK c w hw) (hnull c w hw) τ hτT
    rw [hvel, S_4_2_tractor_bundle_core_v1.theta_smul] at hθ
    rw [hvel, S_4_2_tractor_bundle_core_v1.theta_smul, smul_smul] at hX
    exact ⟨hpres, hI, hθ, hX⟩
  -- the chosen hit time and velocity factor form a hit
  have hHT : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) (hitTime F γ Tm e φ i j w) := by
    intro i j w hw
    obtain ⟨hφU, s0, τ0, h0, -⟩ := hφ i j w hw
    obtain ⟨-, τs, hs⟩ := hsp1 i j w hw
    obtain ⟨s', ht'⟩ := Classical.epsilon_spec (p := fun τ : ℂ => ∃ s : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ)
      ⟨τ0, s0, h0⟩
    obtain ⟨-, -, hττ⟩ := hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w)
      _ _ _ _ hw.1 hφU hφU hs ht'
    rw [hττ] at hs
    exact hs
  have hG : ∀ (i j : ι) (w : Fin 5 → ℂ) (v : Fin 6 → ℂ),
      (tractorTransition F γ P Tm e φ i j w).mulVec v =
        (trFrameMat (F (hitBase (e j) (φ i j w))))⁻¹.mulVec
          ((P (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w)).mulVec
            ((trFrameMat (F (hitBase (e i) w))).mulVec v)) := by
    intro i j w v
    simp only [tractorTransition]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hT0 : (0 : ℝ) < Tm := by linarith
  -- (D2) bundle
  have hD2 : IsHoloBundle (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ 6 (tractorTransition F γ P Tm e φ) := by
    refine ⟨fun i j a b => hHolo' Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ i j a b,
      ?_, ?_⟩
    · intro i w hw
      have hwO : w ∈ hitOverlap F γ Tm r (e i) (e i) := by
        rw [(hII i).1]
        exact hw
      have hφw : φ i i w = w := (hII i).2 w hw
      obtain ⟨h0, hd0, -⟩ := hflow.2 _ _ (hyR _ w hw) (hkK _ w hw)
      have hit0 : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e i) w 1 0 :=
        ⟨by rw [norm_zero]; exact hT0, h0, by rw [hd0, one_smul]⟩
      have h1 := hHT i i w hwO
      rw [hφw] at h1
      have hτ0 : hitTime F γ Tm e φ i i w = 0 :=
        (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e i) w w w _ _ _ _ hw hw hw h1 hit0).2.2
      simp only [tractorTransition]
      rw [hφw, hτ0, (hP.2 _ _ (hyR _ w hw) (hkK _ w hw)).1, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ (hMu _ w hw)]
    · intro i j l x hx hx2
      obtain ⟨hxil, hφc⟩ := hCy' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j l x hx hx2
      have h1 := hHT i j x hx
      have h2 := hHT j l (φ i j x) hx2
      have h1U := (hφ i j x hx).1
      have h2U := (hφ j l (φ i j x) hx2).1
      have h3 := hComp' g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm (e i) (e j) (e l) x (φ i j x)
        (φ j l (φ i j x)) _ _ _ _ hx.1 h1U h2U h1 h2
      have h4 := hHT i l x hxil
      rw [← hφc] at h4
      have hτil := (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e l) x _ _ _ _ _ _ hx.1 h2U h2U
        h4 h3).2.2
      have hs1 := (hsp1 i j x hx).1
      obtain ⟨hτ1, hpos1, hvel1⟩ := h1
      have hcoc := hCoc' Λ g γ P ρ₀ R K T hball hflow hP hρ _ _ _
        (hitSpeed F γ Tm e φ i j x)⁻¹ (hyR _ x hx.1) (hkK _ x hx.1) (lt_of_lt_of_le hτ1 hTm)
        (by rw [hpos1]; exact hyR _ _ h1U)
        (by rw [hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul]; exact hkK _ _ h1U)
        (hitTime F γ Tm e φ j l (φ i j x)) (lt_of_lt_of_le h2.1 hTm) (lt_of_lt_of_le h3.1 hTm)
      rw [hpos1, hvel1, smul_smul, inv_mul_cancel₀ hs1, one_smul] at hcoc
      simp only [tractorTransition]
      rw [hφc, hτil]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hMu _ _ h1U), ← Matrix.mul_assoc
        (P (hitBase (e j) (φ i j x)) (canonDir F (e j) (φ i j x))
          (hitTime F γ Tm e φ j l (φ i j x))), hcoc]
  -- metric facts
  have hmetT : (metric : Matrix Index Index ℂ).transpose = metric :=
    Matrix.ext fun a b => metric_symmetric b a
  have hmetD : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse metric_mul_self
  -- (D3) quadratic form
  have hD3 : IsBundleQuadForm (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (tractorTransition F γ P Tm e φ)
      tractorChartForm := by
    refine ⟨fun i a b => ?_, fun _ _ _ => ⟨hsymH _ hmetT, hdetH _ hmetD⟩, ?_⟩
    · show DifferentiableOn ℂ (fun _ : Fin 5 → ℂ => trFormMatAt metric a b) (canonChart r (e i))
      exact differentiableOn_const _
    intro i j x hx
    have h1U := (hφ i j x hx).1
    obtain ⟨hpres, -, -, -⟩ := hTr _ _ x _ _ _ hx.1 (hHT i j x hx)
    have key : ∀ u v : Fin 6 → ℂ,
        bundleForm (trFormMatAt metric) ((tractorTransition F γ P Tm e φ i j x).mulVec u)
          ((tractorTransition F γ P Tm e φ i j x).mulVec v) =
          bundleForm (trFormMatAt metric) u v := by
      intro u v
      calc bundleForm (trFormMatAt metric) ((tractorTransition F γ P Tm e φ i j x).mulVec u)
            ((tractorTransition F γ P Tm e φ i j x).mulVec v)
          = bundleForm ((trFrameMat (F (hitBase (e j) (φ i j x)))).transpose *
              trFormMatAt (g (hitBase (e j) (φ i j x))) * trFrameMat (F (hitBase (e j) (φ i j x))))
              ((tractorTransition F γ P Tm e φ i j x).mulVec u)
              ((tractorTransition F γ P Tm e φ i j x).mulVec v) := by
            rw [hMH _ _ h1U]
        _ = bundleForm (trFormMatAt (g (hitBase (e j) (φ i j x))))
              ((P (hitBase (e i) x) (canonDir F (e i) x) (hitTime F γ Tm e φ i j x)).mulVec
                ((trFrameMat (F (hitBase (e i) x))).mulVec u))
              ((P (hitBase (e i) x) (canonDir F (e i) x) (hitTime F γ Tm e φ i j x)).mulVec
                ((trFrameMat (F (hitBase (e i) x))).mulVec v)) := by
            rw [S_4_2_tractor_bundle_core_v1.congr, hG, hG, hinvR _ _ h1U, hinvR _ _ h1U]
        _ = bundleForm ((P (hitBase (e i) x) (canonDir F (e i) x)
              (hitTime F γ Tm e φ i j x)).transpose * trFormMatAt (g (hitBase (e j) (φ i j x))) *
              P (hitBase (e i) x) (canonDir F (e i) x) (hitTime F γ Tm e φ i j x))
              ((trFrameMat (F (hitBase (e i) x))).mulVec u)
              ((trFrameMat (F (hitBase (e i) x))).mulVec v) :=
            (S_4_2_tractor_bundle_core_v1.congr _ _ _ _).symm
        _ = bundleForm ((trFrameMat (F (hitBase (e i) x))).transpose *
              trFormMatAt (g (hitBase (e i) x)) * trFrameMat (F (hitBase (e i) x))) u v := by
            rw [hpres, S_4_2_tractor_bundle_core_v1.congr]
        _ = bundleForm (trFormMatAt metric) u v := by
            rw [hMH _ _ hx.1]
    show (tractorTransition F γ P Tm e φ i j x).transpose * trFormMatAt metric *
        tractorTransition F γ P Tm e φ i j x = trFormMatAt metric
    refine Matrix.ext fun l l' => ?_
    rw [S_4_2_tractor_bundle_core_v1.entry ((tractorTransition F γ P Tm e φ i j x).transpose *
        trFormMatAt metric * tractorTransition F γ P Tm e φ i j x) l l',
      S_4_2_tractor_bundle_core_v1.entry (trFormMatAt metric) l l',
      S_4_2_tractor_bundle_core_v1.congr, key]
  -- (D4) section I
  have hD4 : IsBundleSectionOn (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
      (tractorTransition F γ P Tm e φ) (fun i => canonChart r (e i)) (tractorI Λ) := by
    refine ⟨fun i => ?_, ?_⟩
    · show DifferentiableOn ℂ (fun _ : Fin 5 → ℂ => trI Λ) (canonChart r (e i))
      exact differentiableOn_const _
    intro i j x hx _ _
    have h1U := (hφ i j x hx).1
    obtain ⟨-, hI, -, -⟩ := hTr _ _ x _ _ _ hx.1 (hHT i j x hx)
    show trI Λ = (tractorTransition F γ P Tm e φ i j x).mulVec (trI Λ)
    rw [hG, hMI, hI, hMinvI _ _ h1U]
  -- (D5) affine line
  have hD5 : IsAffineLineSubbundle (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (tractorTransition F γ P Tm e φ)
      tractorY (tractorT e) := by
    refine ⟨fun i => ⟨by
      show DifferentiableOn ℂ (fun _ : Fin 5 → ℂ => trX) (canonChart r (e i))
      exact differentiableOn_const _,
      (S_4_2_tractor_bundle_core_v1.T_diff (e i)).differentiableOn⟩,
      fun i x _ => (hconst Λ (e i) (hitDir x)).2.2.2.2.2.2, ?_⟩
    intro i j x hx
    have h1U := (hφ i j x hx).1
    obtain ⟨-, -, hθ, hX⟩ := hTr _ _ x _ _ _ hx.1 (hHT i j x hx)
    refine ⟨-(hitTime F γ Tm e φ i j x * hitSpeed F γ Tm e φ i j x),
      hitSpeed F γ Tm e φ i j x, (hsp1 i j x hx).1, ?_, ?_⟩
    · show (tractorTransition F γ P Tm e φ i j x).mulVec (trTheta (nullDir (e i) (hitDir x))) =
        hitSpeed F γ Tm e φ i j x • trTheta (nullDir (e j) (hitDir (φ i j x)))
      rw [hG, hMθ, show (F (hitBase (e i) x)).mulVec (nullDir (e i) (hitDir x)) =
        canonDir F (e i) x from rfl, hθ, Matrix.mulVec_smul, hMinvθ _ _ h1U]
    · show (tractorTransition F γ P Tm e φ i j x).mulVec trX =
        trX + (-(hitTime F γ Tm e φ i j x * hitSpeed F γ Tm e φ i j x)) •
          trTheta (nullDir (e j) (hitDir (φ i j x)))
      rw [hG, hMX, hX, Matrix.mulVec_sub, Matrix.mulVec_smul, hMinvX _ _ h1U, hMinvθ _ _ h1U,
        sub_eq_add_neg, ← neg_smul]
  refine ⟨hD2, hD3, hD4, hD5, fun _ _ u u' => hB metric u u', ?_, ?_⟩
  · intro i w
    obtain ⟨hII', hXX, hXT, hTT, hIX, hIT, -⟩ := hconst Λ (e i) (hitDir w)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show bundleForm (trFormMatAt metric) (trI Λ) (trI Λ) = -Λ / 3
      rw [hB]
      exact hII'
    · show bundleForm (trFormMatAt metric) trX trX = 0
      rw [hB]
      exact hXX
    · show bundleForm (trFormMatAt metric) trX (trTheta (nullDir (e i) (hitDir w))) = 0
      rw [hB]
      exact hXT
    · show bundleForm (trFormMatAt metric) (trTheta (nullDir (e i) (hitDir w)))
        (trTheta (nullDir (e i) (hitDir w))) = 0
      rw [hB]
      exact hTT
    · show bundleForm (trFormMatAt metric) (trI Λ) trX = 1
      rw [hB]
      exact hIX
    · show bundleForm (trFormMatAt metric) (trI Λ) (trTheta (nullDir (e i) (hitDir w))) = 0
      rw [hB]
      exact hIT
  · intro i j w hw
    have h1U := (hφ i j w hw).1
    refine ⟨hitTime F γ Tm e φ i j w, ?_, ?_⟩
    · simp only [hitContactScale, inv_inv]
      exact hHT i j w hw
    · intro u
      rw [← hM, ← hM, hG, hinvR _ _ h1U]

end ProjectiveTwistorEinsteinGerms.Cards
