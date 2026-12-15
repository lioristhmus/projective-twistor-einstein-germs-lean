module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_selected_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_selected_schouten_admission_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_flagged_bundle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_selected_ray_test_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem j6_hit_kbound {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K := h.2.2.2.2.2.2.2.1


theorem S_j_2_regular_selected_descent_v6_v1
    (ha : T_j_2_selected_schouten_admission_v6)
    (hb : T_j_2_regular_flagged_bundle_v6)
    (htest : T_j_2_regular_selected_ray_test_v6) :
    T_j_2_regular_selected_descent_v6 := by
  unfold T_j_2_regular_selected_descent_v6
  intro ι D hD C
  obtain ⟨g,hg,h0,huniq,hωall⟩ := ha.2.2 ι D hD
  refine ⟨g,hg,h0,huniq,?_⟩
  intro ω han hω L
  obtain ⟨hΦ,hiff,hyes⟩ := hωall ω han hω
  refine ⟨hΦ,?_⟩
  intro Φ δ hδ
  have hnear : ∀ᶠ y in 𝓝 (0 : Point), I2IsAdmittedProjectiveInfinity (L 0) D →
      (L y = L 0 ∧ Φ y = i3InfinityCov (L 0 / 6)) ∧
      ∀ (F : Point → Matrix Index Index ℂ) (v : Point),
        j2RegularLTConnV6 g F y v = j6EinsteinLTConn (L 0) g F y v := by
    by_cases h : I2IsAdmittedProjectiveInfinity (L 0) D
    · obtain ⟨he,hc⟩ := hyes h
      filter_upwards [hc,ha.1 (L 0) g he] with y hy hy' using fun _ => ⟨hy,hy'.2⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hnear
  let d := min δ s
  have hd : 0 < d := lt_min hδ hs
  have hδ' : d ≤ δ := min_le_left _ _
  have hd' (y : Point) (hy : ‖y‖ < d) := @hs' y (mem_ball_zero_iff.mpr
    (hy.trans_le (min_le_right δ s)))
  obtain ⟨F,γ,ρ,r,K,Tm,P,H⟩ := hb g ⟨hg.1,hg.2.mono fun _ h => h.1,h0⟩ d hd
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl _
  let φ := hitTransition F γ Tm r e
  let O := fun i j => hitOverlap F γ Tm r (e i) (e j)
  let M := j2RayLTTransition (fun _ => 1) F γ P Tm e φ
  obtain ⟨hHit,hRad,htr,hatlas,hr,hstay,hdiff,hode,hrest⟩ := H
  have ht := htest g F γ ρ r K Tm P hHit hRad hode ω
  have hT : 0 < Tm := by linarith [hHit.1,hHit.2.1]
  have hkeep (h : I2IsAdmittedProjectiveInfinity (L 0) D)
      (x k : Point) (hx : ‖x‖ < r) (hk : ‖k‖ < K) :=
    ht.2 (L 0) x k hx hk (fun t hu => by
      have h' := hd' _ (hstay x k t hx hk hu) h
      exact ⟨h'.1.2,h'.2 F⟩)
  refine ⟨F,γ,ρ,r,K,Tm,P,hHit,hRad,htr,hatlas,by linarith,
    fun x k t hx hk hu => (hstay x k t hx hk hu).trans_le hδ',hdiff,hode,⟨?_,?_⟩,?_,hrest⟩
  · intro h
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hHit.1] with x hx
    intro k hk _
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hT] with t hu
    exact (hkeep h x k (mem_ball_zero_iff.mp hx) hk t (mem_ball_zero_iff.mp hu)).1
  · intro h
    apply hiff.mpr
    filter_upwards [ht.1 hΦ h,hg.2] with x hsx hx
    exact ha.2.1 g x (L x / 6) hx.2.1 hx.1 hsx
  · intro h
    refine ⟨(hyes h).1,fun x hx => (hd' x (by linarith) h).1,?_,?_⟩
    · intro x k hx hk
      have h₀ := hode x k hx hk
      refine ⟨⟨h₀.1,h₀.2.1,?_⟩,hkeep h x k hx hk⟩
      intro t hu
      dsimp only
      rw [← (hd' _ (hstay x k t hx hk (mem_ball_zero_iff.mp hu)) h).2 F]
      exact h₀.2.2 t hu
    · intro i j w hw
      have hx : ‖hitBase i w‖ < r := hw.1.1
      have hk : ‖canonDir F i w‖ < K :=
        j6_hit_kbound hHit i (hitBase i w) (hitDir w) hx hw.1.2.1 hw.1.2.2
      obtain ⟨a,t,ht',_⟩ := (htr i j w hw).2
      obtain ⟨b,hu⟩ : ∃ b, canonHitAt F γ Tm (hitBase i w) (canonDir F i w)
          j (φ i j w) b (hitTime F γ Tm e φ i j w) :=
        Classical.epsilon_spec (p := fun u => ∃ b,
          canonHitAt F γ Tm (hitBase i w) (canonDir F i w) j (φ i j w) b u)
          ⟨t,a,ht'⟩
      have hp := hkeep h _ _ hx hk _ hu.1
      have hm : M i j w = P (hitBase i w) (canonDir F i w) (hitTime F γ Tm e φ i j w) := by
        have hi : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := by
          apply Matrix.inv_eq_right_inv; simp only [Matrix.mul_one]
        dsimp only [M,j2RayLTTransition,e,Equiv.refl_apply]
        rw [hi,Matrix.one_mul,Matrix.mul_one]
      rw [hu.2.1] at hp
      rw [← hm] at hp
      exact hp

end ProjectiveTwistorEinsteinGerms.Cards

end
