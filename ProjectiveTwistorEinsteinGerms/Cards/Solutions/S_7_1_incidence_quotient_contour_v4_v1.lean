module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_incidence_quotient_contour_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_coboundary_contour_zero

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

private def e1SpinCount (B : Fin 4 → FixedTangent.SpinIndex) : ℕ :=
  ∑ i : Fin 4, (B i : ℕ)

private theorem e1SpinCount_lt_five (B : Fin 4 → FixedTangent.SpinIndex) : e1SpinCount B < 5 := by
  have hle : ∀ i : Fin 4, (B i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (B i).isLt
  calc e1SpinCount B = ∑ i : Fin 4, (B i : ℕ) := rfl
    _ ≤ ∑ _i : Fin 4, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hle i)
    _ = 4 := by simp
    _ < 5 := by omega

private theorem e1SpinWeight_eq_pow (B : Fin 4 → FixedTangent.SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ e1SpinCount B := by
  have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i
    generalize B i = bi
    fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e1SpinCount
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private theorem circComp (hc : T_cousin_p1_coboundary_contour_zero)
    (f g : Point × ℂ → ℂ) (x : Point) (A : Bool → ℂ → ℂ)
    (hg : ContinuousOn (fun z => g (x,z)) (sphere 0 1))
    (ha : ∀ a, DifferentiableOn ℂ (A a) (ball 0 (4/3)))
    (hs : ∀ z : ℂ, ‖z‖ = 1 → f (x,z) - g (x,z) =
       z ^ (-6 : ℤ) * A true z⁻¹ - A false z) (B : Fin 4 → SpinIndex) :
    e1Spin4Contour f x B = e1Spin4Contour g x B := by
  let j := e1SpinCount B
  have h0 := hc (A false) (A true) 5 (4/3) (by norm_num) (ha false) (ha true) j
    (e1SpinCount_lt_five B)
  let D (z : ℂ) := z ^ (-6 : ℤ) * A true z⁻¹ - A false z
  have hD : ContinuousOn D (sphere 0 1) := by
    have hne : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := by
      intro z hz
      exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
    refine ((continuousOn_id.zpow₀ (-6) (fun z hz => Or.inl (hne z hz))).mul
      ((ha true).continuousOn.comp (continuousOn_id.inv₀ hne) ?_)).sub
        ((ha false).continuousOn.mono ?_)
    · intro z hz
      change z⁻¹ ∈ ball (0 : ℂ) (4/3)
      rw [mem_ball_zero_iff,norm_inv,mem_sphere_zero_iff_norm.mp hz]
      norm_num
    · intro z hz
      rw [mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hz]
      norm_num
  have hF : ContinuousOn (fun z => f (x,z)) (sphere (0 : ℂ) 1) := by
    apply (hD.add hg).congr
    intro z hz
    exact sub_eq_iff_eq_add.mp (hs z (mem_sphere_zero_iff_norm.mp hz))
  have hcongr : EqOn (fun z : ℂ => z ^ j * f (x,z) - z ^ j * g (x,z))
      (fun z => z^j * (z ^ (-(((5 : ℕ) : ℤ) + 1)) * A true z⁻¹ - A false z)) (sphere 0 1) := by
    intro z hz
    dsimp only
    rw [← mul_sub,hs z (mem_sphere_zero_iff_norm.mp hz)]
    rfl
  have ihf := ContinuousOn.circleIntegrable zero_le_one ((continuous_id.pow j).continuousOn.mul hF)
  have ihg := ContinuousOn.circleIntegrable zero_le_one ((continuous_id.pow j).continuousOn.mul hg)
  unfold e1Spin4Contour
  simp_rw [e1SpinWeight_eq_pow]
  congr 1
  apply sub_eq_zero.mp
  exact (circleIntegral.integral_sub ihf ihg).symm.trans
    ((circleIntegral.integral_congr zero_le_one hcongr).trans h0)

theorem S_7_1_incidence_quotient_contour_v4_v1 (hc : T_cousin_p1_coboundary_contour_zero) :
    T_7_1_incidence_quotient_contour_v4 := by
  intro ι U O φ β h E R₀ r ε D D' Q Q' θ H Γ t lam bq f d L K hU hA hlam hdiag hE
    hD hQ ht ht0 ht1 hlam₂ hd hL hK hβ x hx hx' F b V hV hcov hF hb c hloc hann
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
  apply circComp hc (e1QuotientPullback h E H Γ (bq false true)) (fun u => F u.2) x A hF ha
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have h1 : (4/3 : ℝ)⁻¹ < ‖z‖ := by rw [hz]; norm_num
  have h2 : ‖z‖ < 4/3 := by rw [hz]; norm_num
  have h3 : ‖z⁻¹‖ < 4/3 := by rw [norm_inv,hz]; norm_num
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

end ProjectiveTwistorEinsteinGerms.Cards
