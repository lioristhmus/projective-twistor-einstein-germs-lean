module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_transverse_cochain_descent_v4
public import Mathlib.Analysis.Complex.Liouville

public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 2400000
set_option maxRecDepth 3600

private theorem qb_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private theorem qb_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hsame : AtlasSame O φ p q) (hk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ p k = atlasCoord φ q k := by
  have hsym := qb_atlasSame_symm hA hsame
  have hcoc := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hsym.1 (hsym.2.symm ▸ hk)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsym.2, hcoc.2]⟩

private lemma vanishOnNorth {R : ℝ} (hR : 1 < R) (N S : ℂ → ℂ)
    (hN : DifferentiableOn ℂ N (ball 0 R)) (hS : DifferentiableOn ℂ S (ball 0 R))
    (h : ∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R → N z = (z⁻¹)^6 * S z⁻¹) :
    ∀ z ∈ ball (0 : ℂ) R, N z = 0 := by
  let g := fun z : ℂ => if ‖z‖ ≤ 1 then N z else (z⁻¹)^6 * S z⁻¹
  have hi := inv_lt_one_of_one_lt₀ hR
  have hp : 0 < R := by linarith
  have gn (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : g z = N z := by
    unfold g
    split_ifs with hl
    · rfl
    · exact (h z (hi.trans (not_le.mp hl)) (mem_ball_zero_iff.mp hz)).symm
  have gs (z : ℂ) (hz : R⁻¹ < ‖z‖) : g z = (z⁻¹)^6 * S z⁻¹ := by
    unfold g
    split_ifs with hl
    · exact h z hz (hl.trans_lt hR)
    · rfl
  have hg : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · have m := isOpen_ball.mem_nhds hz
      exact (hN.differentiableAt m).congr_of_eventuallyEq (eventually_of_mem m gn)
    · have h1 : 1 < ‖z‖ := hR.trans_le (not_lt.mp (mt mem_ball_zero_iff.mpr hz))
      have h2 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have h3 : z⁻¹ ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff,norm_inv]
        exact (inv_lt_one_of_one_lt₀ h1).trans hR
      have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z := differentiableAt_inv h2
      have hw : ∀ᶠ w : ℂ in 𝓝 z, R⁻¹ < ‖w‖ :=
        (isOpen_Ioi.preimage continuous_norm).mem_nhds (hi.trans h1)
      exact ((hd.pow 6).mul ((hS.differentiableAt (isOpen_ball.mem_nhds h3)).comp z hd)).congr_of_eventuallyEq
        (hw.mono gs)
  have ht : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hS0 := hS.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hp))
  have hu : Tendsto g (cocompact ℂ) (𝓝 0) := by
    have hx := (ht.pow 6).mul (hS0.continuousAt.tendsto.comp ht)
    rw [zero_pow (by decide : 6 ≠ 0),zero_mul] at hx
    refine hx.congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with w hw
    have hl : 1 < ‖w‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hw)
    exact (gs w (hi.trans hl)).symm
  intro z hz
  exact (gn z hz).symm.trans (hg.apply_eq_of_tendsto_cocompact z hu)

private lemma vanishOnCharts {R : ℝ} (hR : 1 < R) (v : Bool → ℂ → ℂ)
    (hd : ∀ a, DifferentiableOn ℂ (v a) (ball 0 R))
    (h : ∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R → v false z = (z⁻¹)^6 * v true z⁻¹) :
    ∀ a, ∀ z ∈ ball (0 : ℂ) R, v a z = 0 := by
  intro a
  cases a
  · exact vanishOnNorth hR _ _ (hd false) (hd true) h
  apply vanishOnNorth hR _ _ (hd true) (hd false)
  intro z hlo hhi
  have hr : 0 < R := by linarith
  have hz := lt_trans (inv_pos.mpr hr) hlo
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz)
  have h1 : R⁻¹ < ‖z⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ hz hhi
  have h2 : ‖z⁻¹‖ < R := by
    rw [norm_inv]
    have t := inv_strictAnti₀ (inv_pos.mpr hr) hlo
    rwa [inv_inv] at t
  rw [h _ h1 h2,inv_inv,← mul_assoc,← mul_pow,inv_mul_cancel₀ hz₀,one_pow,one_mul]

theorem S_7_4_transverse_cochain_descent_v4_v1 : T_7_4_transverse_cochain_descent_v4 := by
  intro ι U O φ β h E R₀ r ε D D' Q Q' θ H Γ t lam bq f d L K hU hA hlam hdiag hE
    hD hQ ht ht0 ht1 hlam₂ hd hL hK hβ x hx hx' F b V hV hcov hb c hloc hann R hR hR' v' hd' he
  obtain ⟨-,hε,hr,-,-,hh,-,hover,hchart,-⟩ := hE
  have hr' : 0 < r := by linarith
  let Z (a : Bool) (z : ℂ) := H a (x,z)
  let v (a : Bool) := alphaFree a x
  let w (a : Bool) (z : ℂ) := t a (v a) (Z a z)
  let Δ := ball (0 : ℂ) (4/3)
  have hxr : x ∈ ball (0 : Point) (r / 2) := ball_subset_ball hr.le hx
  have hΔ : Δ ⊆ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num)
  have M (a : Bool) (z : ℂ) (hz : z ∈ Δ) : Z a z ∈ D' a := (hchart a x hx z hz).1
  have HΓ (a : Bool) (z : ℂ) (hz : z ∈ Δ) :
      v a ∈ ball 0 r ∧ Γ a (v a) (Z a z) = (x,z) := by
    have e := (hh a).2.2.2.2.2 (x,z) ⟨hxr,hΔ hz⟩ (M a z hz)
    rw [show 2 * (r/2) = r by ring] at e
    exact e
  have Mv (a : Bool) (z : ℂ) (hz : z ∈ Δ) : v a ∈ ball 0 (2*r) :=
    ball_subset_ball (by linarith) (HΓ a z hz).1
  have MZ (a : Bool) (z : ℂ) (hz : z ∈ Δ) : Z a z ∈ D a := hD a (M a z hz)
  have Si (a : Bool) (i : ι) (z : ℂ) (hz : z ∈ Δ) (hi : z ∈ V a i) :
      AtlasInChart O (f (a,Z a z)) i ∧
      atlasCoord φ (L a (x,z)) i = atlasCoord φ (f (a,Z a z)) i := by
    have e := hL a _ (MZ a z hz) _ (Mv a z hz)
    rw [(HΓ a z hz).2] at e
    exact qb_atlasSame_inChart hU e ((hV a i).2 z hi)
  have wd (a : Bool) : DifferentiableOn ℂ (Z a) Δ := by
    intro z hz
    exact (((hh a).2.1 (x,z) ⟨hxr,hΔ hz⟩).differentiableAt.comp z
      (differentiableAt_const x |>.prodMk differentiableAt_id)).differentiableWithinAt
  have ww (a : Bool) : DifferentiableOn ℂ (w a) Δ :=
    (ht a).comp ((differentiableOn_const _).prodMk (wd a))
      (fun z hz => ⟨Mv a z hz,MZ a z hz⟩)
  let B (a : Bool) (i : ι) (z : ℂ) := w a z ^ 6 * d a i (Z a z)
  have main (a a' : Bool) (i j : ι) (z : ℂ) (hz : z ∈ Δ) (hi : z ∈ V a i)
      (hZ : Z a z ∈ Q a a') (hj : AtlasInChart O (f (a',θ a a' (Z a z))) j) :
      w a z ^ 6 * bq a a' (Z a z) =
        c a i j z + (w a z * lam a a' (Z a z)) ^ 6 * d a' j (θ a a' (Z a z)) - B a i z := by
    obtain ⟨hi',eq⟩ := Si a i z hz hi
    have hki := hK a _ (MZ a z hz) i hi' _ (Mv a z hz)
    rw [(HΓ a z hz).2] at hki
    have wn := ht0 a _ (MZ a z hz) _ (Mv a z hz)
    change w a z ≠ 0 at wn
    change w a z * K a i (x,z) = K a i (alphaSection a (Z a z)) at hki
    dsimp only [c,B]
    rw [hβ a a' i j _ hZ hi' hj, ← hki,eq,mul_sub,mul_add,← mul_assoc,
      ← mul_pow, mul_inv_rev, mul_comm ((K a i (x,z))⁻¹) ((w a z)⁻¹)]
    have eqk : w a z * ((w a z)⁻¹ * (K a i (x,z))⁻¹) = (K a i (x,z))⁻¹ := by
      rw [← mul_assoc,mul_inv_cancel₀ wn,one_mul]
    rw [eqk, mul_pow (w a z) (lam a a' (Z a z)),← mul_assoc ((w a z) ^ 6) ((lam a a' (Z a z)) ^ 6)]
  have Zloc (a : Bool) (i j : ι) (z : ℂ) (hz : z ∈ Δ) (hi : z ∈ V a i) (hj : z ∈ V a j) :
      b a i z + B a i z = b a j z + B a j z := by
    have hz' : Z a z ∈ Q a a := by rw [(hA.2.2.1 a).1]; exact MZ a z hz
    have ez := (hA.2.2.1 a).2 _ (MZ a z hz)
    have e := main a a i j z hz hi hz' (by rw [ez]; exact (Si a j z hz hj).1)
    rw [hdiag a _ (MZ a z hz),ez,hlam.2.1 a _ (MZ a z hz),mul_one,hloc a i j z hi hj] at e
    change w a z ^ 6 * 0 = b a j z - b a i z + B a j z - B a i z at e
    linear_combination e
  have hchoose (a : Bool) (z : ℂ) : ∃ u : ℂ, z ∈ Δ → ∀ i, z ∈ V a i → u = b a i z + B a i z := by
    by_cases hz : z ∈ Δ
    · obtain ⟨j,hj⟩ := hcov a z (mem_ball_zero_iff.mp hz)
      exact ⟨_,fun _ i hi => Zloc a j i z hz hj hi⟩
    · exact ⟨0,fun e => (hz e).elim⟩
  choose A hch using hchoose
  have ha (a : Bool) : DifferentiableOn ℂ (A a) Δ := by
    intro z hz
    obtain ⟨i,hi⟩ := hcov a z (mem_ball_zero_iff.mp hz)
    have m : Δ ∩ V a i ∈ 𝓝 z := inter_mem (isOpen_ball.mem_nhds hz) ((hV a i).1.mem_nhds hi)
    have hdi : DifferentiableOn ℂ (B a i) (Δ ∩ V a i) :=
      (((ww a).mono inter_subset_left).pow 6).mul ((hd a i).comp ((wd a).mono inter_subset_left)
        (fun y hy => ⟨MZ a y hy.1,(Si a i y hy.1 hy.2).1⟩))
    exact (((((hb a i).mono inter_subset_right).add hdi).differentiableAt m).congr_of_eventuallyEq
      (Filter.eventually_of_mem m fun y hy => hch a y hy.1 i hy.2)).differentiableWithinAt
  have ev : ∀ z : ℂ, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
      e1QuotientPullback h E H Γ (bq false true) (x,z) - F z =
        z ^ (-6 : ℤ) * A true z⁻¹ - A false z := by
    intro z h1 h2
    have h3 : ‖z⁻¹‖ < 4/3 := by
      rw [norm_inv]
      have t' := inv_strictAnti₀ (by norm_num : 0 < (4/3 : ℝ)⁻¹) h1
      rwa [inv_inv] at t'
    have hN : z ∈ Δ := mem_ball_zero_iff.mpr h2
    have hS : z⁻¹ ∈ Δ := mem_ball_zero_iff.mpr h3
    obtain ⟨i,hi⟩ := hcov false z h2
    obtain ⟨j,hj⟩ := hcov true z⁻¹ h3
    obtain ⟨hzQ,hθ,-⟩ := hover x hx z h1 h2
    change Z true z⁻¹ = θ false true (Z false z) at hθ
    have e := main false true i j z hN hi (hQ _ _ hzQ)
      (by rw [← hθ]; exact (Si true j z⁻¹ hS hj).1)
    have l := hlam₂ (Z false z) (hQ _ _ hzQ) _ (Mv false z hN)
      (by rw [(HΓ false z hN).2]; exact hx')
    rw [(HΓ false z hN).2, ← hθ] at l
    have w0 : w false z ≠ 0 := ht0 _ _ (MZ false z hN) _ (Mv false z hN)
    have wl : w false z * lam false true (Z false z) = w true z⁻¹ / z := by
      rw [l]
      change w false z * (w true z⁻¹ / (w false z * z)) = _
      field_simp
    rw [wl,← hθ, div_pow,div_eq_mul_inv] at e
    have en := ht1 false _ (M false z hN) _ (HΓ false z hN).1
    change w false z = e1ParallelFactor1 h E Γ false (e1AlphaFree false x) (H false (x,z)) at en
    change (e1ParallelFactor1 h E Γ false (e1AlphaFree false x) (H false (x,z))) ^ 6 *
      bq false true (Z false z) - F z = _
    rw [← en, e, hch false z hN i hi,hch true z⁻¹ hS j hj]
    have h := hann i j z h1 h2 hi hj
    rw [show z ^ (-6 : ℤ) = (z ^ 6)⁻¹ by rw [show (-6 : ℤ) = -↑(6 : ℕ) by norm_num,zpow_neg,zpow_natCast]] at h ⊢
    unfold B
    linear_combination h
  have hsub : ball (0 : ℂ) R ⊆ Δ := ball_subset_ball hR'
  have hzz := vanishOnCharts hR (fun a z => v' a z - A a z)
    (fun a => (hd' a).sub ((ha a).mono hsub)) (by
      intro z h1 h2
      have h3 := (inv_anti₀ (by linarith : (0:ℝ) < R) hR').trans_lt h1
      have h4 := he z h1 h2
      have h5 := ev z h3 (h2.trans_le hR')
      rw [show z ^ (-6 : ℤ) = (z⁻¹) ^ 6 by simp] at h4 h5
      linear_combination h4 - h5)
  intro a i z hz hi
  have H' := sub_eq_zero.mp (hzz a z hz)
  change v' a z - b a i z = B a i z
  rw [H',hch a z (hsub hz) i hi,add_sub_cancel_left]

end ProjectiveTwistorEinsteinGerms.Cards
end
