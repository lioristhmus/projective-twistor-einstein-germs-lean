module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_tractor_affine_at_hit

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_physical_tractor_affine_at_hit_v1.physical_metric_congr (m F : Matrix Index Index ℂ) (a b : Point) :
    metricPair (F.transpose * m * F) a b = metricPair m (F.mulVec a) (F.mulVec b) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_physical_tractor_affine_at_hit_v1.physical_theta_smul (a : ℂ) (v : Point) :
    trTheta (a • v) = a • trTheta v := by
  funext l
  simp only [trTheta, trVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem S_4_2_physical_tractor_affine_at_hit_v1.main (hL : T_4_2_tractor_linear) (hC : T_4_2_tractor_const_data)
    (hFM : T_4_2_tractor_frame_matrix) (hNull : T_4_2_tractor_transport_null)
    (hU : T_4_2_hit_unique) (hSp : T_4_2_hit_speed) (hN : T_4_2_null_readout)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T r Tm : ℝ)
    {ι : Type} (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hD : IsHitFlowData g F γ ρ₀ R K T) (hP : IsTractorTransportOn Λ g R K T γ P)
    (hr : 0 < r) (hrR : r ≤ R) (h3r : 3*r ≤ Tm) (hTm : Tm ≤ T)
    (hφ : IsHitTransition F γ Tm r e φ) (i j : ι) (x : Fin 5 → ℂ)
    (hx : x ∈ hitOverlap F γ Tm r (e i) (e j)) (m n : ℂˣ) (t : ℂ) :
    let s := hitSpeed F γ Tm e φ i j x
    let τ := hitTime F γ Tm e φ i j x
    (tractorTransition F γ P Tm e φ i j x).mulVec
      (trX + (t / (m : ℂ)) • tractorT e i x) =
      trX + (s * (n : ℂ) / (m : ℂ) * (t - (m : ℂ)*τ)) •
        ((↑n⁻¹ : ℂ) • tractorT e j (φ i j x)) := by
  intro speed time
  have flowData := hD
  obtain ⟨_,_,_,_,hball,hframe,hflow,hdir,hρ,_⟩ := flowData
  obtain ⟨_, _, hM, _⟩ := hL
  obtain ⟨_, _, hfr, _⟩ := hC
  have hSp' := hSp
  unfold T_4_2_hit_speed at hSp'
  obtain ⟨hsp1, -, -⟩ := hSp' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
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
    rw [← physical_metric_congr, hFo c w hw]
    exact hN.1 c (hitDir w)
  have hMu : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c →
      IsUnit (trFrameMat (F (hitBase c w))).det := fun c w hw =>
    isUnit_iff_ne_zero.mpr (hFM _ _ (hFo c w hw)).2
  have hinvL : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r c → ∀ v : Fin 6 → ℂ,
      (trFrameMat (F (hitBase c w)))⁻¹.mulVec ((trFrameMat (F (hitBase c w))).mulVec v) = v :=
    fun c w hw v => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hMu c w hw), Matrix.one_mulVec]
  have hMX : ∀ Fm : Matrix Index Index ℂ, (trFrameMat Fm).mulVec trX = trX := fun Fm => by
    rw [hM, trX, hfr, Matrix.mulVec_zero]
  have hMθ : ∀ (Fm : Matrix Index Index ℂ) (n : Point),
      (trFrameMat Fm).mulVec (trTheta n) = trTheta (Fm.mulVec n) := fun Fm n => by
    rw [hM, trTheta, hfr]
    rfl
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
  have hHT : ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j),
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ Tm e φ i j w) (hitTime F γ Tm e φ i j w) := by
    intro i j w hw
    obtain ⟨hφU, s0, τ0, h0, -⟩ := hφ i j w hw
    obtain ⟨-, τs, hs⟩ := hsp1 i j w hw
    obtain ⟨s', ht'⟩ := Classical.epsilon_spec (p := fun τ : ℂ => ∃ s : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ)
      ⟨τ0, s0, h0⟩
    obtain ⟨-, -, hττ⟩ := hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w)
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
  have h1U := (hφ i j x hx).1
  obtain ⟨bound,_,vel⟩ := hHT i j x hx
  obtain ⟨_,hθ,hX⟩ := hNull Λ g γ P ρ₀ R K T hball hflow hP hρ _ _
    (hyR _ _ hx.1) (hkK _ _ hx.1) (hnull _ _ hx.1) time (bound.trans_le hTm)
  rw [vel,physical_theta_smul] at hθ
  rw [vel,physical_theta_smul,smul_smul] at hX
  have dir : (tractorTransition F γ P Tm e φ i j x).mulVec (tractorT e i x) =
      speed • tractorT e j (φ i j x) := by
    unfold tractorT
    rw [hG,hMθ,show (F (hitBase (e i) x)).mulVec (nullDir (e i) (hitDir x)) =
      canonDir F (e i) x from rfl,hθ,Matrix.mulVec_smul,hMinvθ _ _ h1U]
  have pos : (tractorTransition F γ P Tm e φ i j x).mulVec trX =
      trX - (time*speed) • tractorT e j (φ i j x) := by
    unfold tractorT
    rw [hG,hMX,hX,Matrix.mulVec_sub, Matrix.mulVec_smul,hMinvX _ _ h1U,hMinvθ _ _ h1U]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,dir,pos,smul_smul,smul_smul]
  funext l
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem S_4_2_physical_tractor_affine_at_hit_v1 (h1 : T_4_2_tractor_linear) (h2 : T_4_2_tractor_const_data) (h3 : T_4_2_tractor_frame_matrix) (h4 : T_4_2_tractor_transport_null) (h5 : T_4_2_hit_unique) (h6 : T_4_2_hit_speed) (h7 : T_4_2_null_readout) :
    T_4_2_physical_tractor_affine_at_hit := by
  unfold T_4_2_physical_tractor_affine_at_hit
  exact S_4_2_physical_tractor_affine_at_hit_v1.main h1 h2 h3 h4 h5 h6 h7

end ProjectiveTwistorEinsteinGerms.Cards
