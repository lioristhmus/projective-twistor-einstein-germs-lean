module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_einstein_registration_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_buffered_parallel_transition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_fixed_quotient_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_inner_ordinary_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_e_5_einstein_family_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

open Set SpinConnectionAlgebra

private theorem qb_sign_const_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ} (hR : 0 < R) {f : E → ℂ} {c : ℂ}
    (hCont : ContinuousOn f (ball (0 : E) R))
    (hsq : ∀ x ∈ ball (0 : E) R, f x ^ 2 = 1) (h0 : f 0 = c) :
    ∀ x ∈ ball (0 : E) R, f x = c := by
  have hc2 : c ^ 2 = 1 := h0 ▸ hsq 0 (mem_ball_self hR)
  have hcne : c ≠ -c := by
    intro h
    have hc0 : c = 0 := by linear_combination h / 2
    rw [hc0] at hc2; norm_num at hc2
  have hdich : ∀ x ∈ ball (0 : E) R, f x = c ∨ f x = -c := by
    intro x hx
    have hfac : (f x - c) * (f x + c) = 0 := by linear_combination hsq x hx - hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let U₁ : Set E := {x ∈ ball (0 : E) R | f x ≠ -c}
  let U₂ : Set E := {x ∈ ball (0 : E) R | f x ≠ c}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcx : ContinuousAt f x := hCont.continuousAt (isOpen_ball.mem_nhds hx.1)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
      (hcx.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcx : ContinuousAt f x := hCont.continuousAt (isOpen_ball.mem_nhds hx.1)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
      (hcx.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have hcov : ball (0 : E) R ⊆ U₁ ∪ U₂ := by
    intro x hx
    rcases hdich x hx with h1 | h2
    · exact Or.inl ⟨hx, h1 ▸ hcne⟩
    · exact Or.inr ⟨hx, h2 ▸ hcne.symm⟩
  have hdisj : (ball (0 : E) R ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨x, hx, ⟨_, hne1⟩, ⟨_, hne2⟩⟩
    rcases hdich x hx with h1 | h2
    · exact hne2 h1
    · exact hne1 h2
  have hne1 : (ball (0 : E) R ∩ U₁).Nonempty := ⟨0, mem_ball_self hR, mem_ball_self hR, h0 ▸ hcne⟩
  have hpc : IsPreconnected (ball (0 : E) R) := (convex_ball (0 : E) R).isPreconnected
  have hempty2 : ¬ (ball (0 : E) R ∩ U₂).Nonempty := fun hne2 =>
    hdisj (hpc U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2)
  intro x hx
  rcases hdich x hx with h1 | h2
  · exact h1
  · exact False.elim (hempty2 ⟨x, hx, hx, h2 ▸ hcne.symm⟩)

private theorem c_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i


private theorem c_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h1 := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ f').prod
      (ContinuousLinearMap.toSpanSingleton ℂ g')) (1 : ℂ) = (f', g') := by
    apply Prod.ext <;> simp
  simpa only [h2] using h1.hasDerivAt


private theorem c_atlasSame_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} {j : ι}
    (hsame : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 j p.2 hsame.1 (by rwa [hsame.2])
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsame.2, hcoc.2]⟩

private theorem c_atlasInChart_transition {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rwa [hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]
  have hcoc := hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h2
  refine ⟨hcoc.1, ?_⟩
  unfold atlasCoord
  rw [← hcoc.2, hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]


private theorem c_ell_out
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (y : Point) (hy : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hgt : 3 / 4 < ‖ζ‖) :
    ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 ∧ H (!a) (y, ζ⁻¹) ∈ U (!a) ∧
      AtlasInChart O (ℓ y a ζ) (!a) ∧ atlasCoord φ (ℓ y a ζ) (!a) = H (!a) (y, ζ⁻¹) := by
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, hLineProps, _, _⟩ := hQuot
  have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖ζ⁻¹‖ < 4 / 3 := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]; linarith
  have hin := hEllIn y (!a) ζ⁻¹ hy hinv
  have hsame : AtlasSame O φ (ℓ y a ζ) (ℓ y (!a) ζ⁻¹) :=
    ((hLineProps y hy).1 a ζ (!a) ζ⁻¹).mp (Or.inr ⟨by cases a <;> decide, hne, rfl⟩)
  have hch := c_atlasSame_inChart hAtlas hsame hin.2.1
  exact ⟨hne, hinv, hin.1, hch.1, hch.2.trans hin.2.2⟩

private theorem c_ell_ann
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (y : Point) (hy : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) (hgt : 3 / 4 < ‖ζ‖) :
    ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 ∧ H a (y, ζ) ∈ O a (!a) ∧
      φ a (!a) (H a (y, ζ)) = H (!a) (y, ζ⁻¹) := by
  have hout := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot y hy a ζ hgt
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hin := hEllIn y a ζ hy hlt
  have htr := c_atlasInChart_transition hAtlas hin.2.1 hout.2.2.2.1
  rw [hin.2.2, hout.2.2.2.2] at htr
  exact ⟨hout.1, hout.2.1, htr.1, htr.2⟩


private theorem c_hol_curve_lt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) :
    IsAtlasHolAt O φ (ℓ x a) ζ a ∧
      curveVel φ (ℓ x) a ζ a = fderiv ℂ (H a) (x, ζ) (0, 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((c_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpen : IsOpen {η : ℂ | ‖η‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
  have hEq : (fun η => atlasCoord φ (ℓ x a η) a) =ᶠ[𝓝 ζ] (fun η => H a (x, η)) := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.2
  have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) a := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.1
  have hdH := ((hHSpec a).1 (x, ζ) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
  have hd := hdH.comp_hasDerivAt ζ (c_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
  refine ⟨⟨hIn, hd.differentiableAt.congr_of_eventuallyEq hEq⟩, ?_⟩
  unfold curveVel
  exact hEq.deriv_eq.trans hd.deriv


/-- The remaining ambiguity in the line calibration is a single sign.
It is determined at the same marked point on both charts by the
transition at ζ = 1. This argument takes place on the given quotient. -/
private theorem normalized_root
    (Λ : ℂ) (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQ : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (hk : Bool → ℂ → Bool → ℂ)
    (hbase : ∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
        ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0)
    (hsl : ∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam a (!a) z =
          tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
            (tFactor a lam₀ z * (Γ a lam₀ z).2))
    (hτ : ∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
        tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
          τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W))
    (hobj : IsOrdinaryObject Λ U O φ ℓ lam aK τ (fun _ _ _ => 0) hk) :
    ∃ κ, IsOrdinaryObject Λ U O φ ℓ lam aK τ (fun _ _ _ => 0) κ ∧
      ∀ a z, ‖z‖ ≤ 1 → κ a z a = 1 := by
  have hQc := hQ
  obtain ⟨hr,_,_,_,_,_,⟨_,_,_,hH⟩,_,_,_,hIn,_,_,_⟩ := hQc
  have hZ : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
    change ‖(0 : EuclideanSpace ℂ Index)‖ < r
    rwa [norm_zero]
  have hFree (a : Bool) : alphaFree a 0 = 0 := by cases a <;> rfl
  have h0 : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2*r) := mem_ball_self (by linarith)
  have hΓ (a : Bool) (z : ℂ) (hz : ‖z‖ < 4/3) : Γ a 0 (H a (0,z)) = (0,z) := by
    have he := (hH a).2.2.2.1 (0,z) hZ (mem_ball_zero_iff.mpr (by linarith))
    simpa only [hFree] using he
  obtain ⟨⟨hpart,u,hu,hroot⟩,hlabel⟩ := hobj
  obtain ⟨ha,hl,hh,hlines,hsections,hK,hKtr,ht,httr,hb,hbtr,hd,htr,hflip,hne,hcal⟩ := hpart
  have hsquare (a : Bool) (z : ℂ) (hz : ‖z‖ < 4/3) : hk a z a ^ 2 = 1 := by
    have hin := hIn 0 a z hZ hz
    have hf := hcal a z a hin.2.1
    have htau := hτ a (H a (0,z)) hin.1 0 h0 (0,1)
    rw [(hbase _ _ hin.1).1, hΓ a z hz, one_pow, one_mul] at htau
    have hθ : alphaThetaForm h E a (0,z) (0,1) = if a then (1 : ℂ) else -1 := by
      unfold alphaThetaForm primedSpinConnDir
      have hB0 : (∑ m : Index, (0 : Point) m • primedSpinConn h E 0 m) = 0 := by simp
      rw [hB0]
      cases a <;> simp [alphaSpinQuad]
    rw [hin.2.2, (c_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQ 0 hZ a z hz).2,
      ← htau,hθ] at hf
    cases a <;> simpa using hf
  have hs (a : Bool) (z : ℂ) (hz : ‖z‖ ≤ 1) : hk a z a = hk a 0 a := by
    have hd' : ContinuousOn (fun w => hk a w a) (ball (0 : ℂ) (4/3)) :=
      (hd a a).continuousOn.mono fun w hw => (hIn 0 a w hZ (mem_ball_zero_iff.mp hw)).2.1
    exact qb_sign_const_on_ball (by norm_num) hd' (fun w hw => hsquare a w
      (mem_ball_zero_iff.mp hw)) rfl z (mem_ball_zero_iff.mpr (by linarith))
  have h1 : ‖(1 : ℂ)‖ < 4/3 := by norm_num
  have hth : (3 : ℝ)/4 < ‖(1 : ℂ)‖ := by norm_num
  have hf := hIn 0 false 1 hZ h1
  have ht' := hIn 0 true 1 hZ h1
  have ho := c_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQ 0 hZ false 1 hth
  obtain ⟨_,_,hoo,hφ⟩ := c_ell_ann h E R₀ r U O φ Ψ H Γ ℓ hQ 0 hZ false 1 h1 hth
  have hlam : lam false true (H false (0,1)) = 1 := by
    have he := hsl false _ hoo 0 h0 (by rw [hΓ false 1 h1]; exact hZ)
    rw [hΓ false 1 h1,hφ] at he
    simp only [Bool.not_false,inv_one,hFree,(hbase true _ ht'.1).1,(hbase false _ hf.1).1,
      one_mul,div_one] at he
    exact he
  have hcoord := htr false 1 false true hf.2.1 ho.2.2.2.1
  rw [hf.2.2,hlam,inv_one,one_mul] at hcoord
  have hboth : hk false 0 false = hk true 0 true := by
    have hflip' := hflip 1 true one_ne_zero ho.2.2.2.1 (by rw [inv_one]; exact ht'.2.1)
    rw [inv_one,one_mul] at hflip'
    rw [← hs false 1 (by norm_num),← hs true 1 (by norm_num)]
    exact hcoord.symm.trans hflip'
  let e := hk false 0 false
  have he2 : e ^ 2 = 1 := hsquare false 0 (by norm_num)
  have he4 : e ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, he2, one_pow]
  have hen : e ≠ 0 := hne false 0 false (hIn 0 false 0 hZ (by norm_num)).2.1
  refine ⟨fun a z i => e * hk a z i,
    ⟨⟨⟨ha,hl,hh,hlines,hsections,hK,hKtr,ht,httr,hb,hbtr,?_,?_,?_,?_,?_⟩,u,hu,?_⟩,
    hlabel⟩,?_⟩
  · exact fun a i => (hd a i).const_mul e
  · intro a z i j hi hj
    dsimp only
    rw [htr a z i j hi hj, mul_left_comm]
  · intro z i hne' hi hj
    dsimp only
    rw [hflip z i hne' hi hj, mul_left_comm]
  · exact fun a z i hi => mul_ne_zero hen (hne a z i hi)
  · intro a z i hi
    rw [mul_pow,he2,one_mul]
    exact hcal a z i hi
  · intro a z i hi
    rw [mul_pow,he4,one_mul]
    exact hroot a z i hi
  · intro a z hz
    have he : hk a z a = e := by
      rw [hs a z hz]
      cases a
      · rfl
      · exact hboth.symm
    dsimp only
    rw [he, ← sq, he2]

private theorem reg_negMasslessFreeRecord_congr_germ
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun x hx =>
      heq x hx (fun i => u (Sum.inr i))
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]


/-- The common domain and maps are fixed before choosing the descended
forms. Only their values on these maps enter the decoded records. -/
theorem S_7_3_einstein_registration_family_v5_v1
    (hComp : T_2_3_ordinary_comparable_equiv)
    (hFactor : T_7_2_buffered_parallel_transition_v1)
    (hDesc : T_7_2_fixed_quotient_descent_v1)
    (hRestr : T_7_2_inner_ordinary_restriction_v1)
    (hReg : T_7_3_ordinary_registration)
    (hOrd : T_7_4_ordinary_counits_and_cross_inverses)
    (hPI : T_e_1_penrose_inverse)
    (hE5 : T_e_2_e_5_einstein_family_v1) :
    T_7_3_einstein_registration_family_v5 := by
  intro P _ _ _ W K Λ g ρ E ψ hW hK hKn hKW hData hg hE hML hψ
  obtain ⟨V,R,s,t,r,M,Ψ,H,Γ,hV,hKV,hVW,ht,hts,hsR,hRρ,hHdef,hΓdef,hF,hΨ,hH,hΓ,
      hr,hM,hrt,hMt,hMr,hQ,hG0,hU,hO,hSat,hClosed,I,ε,U_in,O_in,hKI,hIV,hε,hεr,
      hFam,hPar,hKop,_,_,_⟩ :=
    hE5 P W K Λ g ρ E hW hK hKn hKW hData hg hE
  let U := fun b => e2BufferedUV1 r M (Γ b)
  let O := fun b => e2BufferedOV1 r M (H b) (Γ b)
  let φ := fun b => e2BufferedPhiV1 (H b)
  let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
    {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
    {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
  let L := fun p => e1TwoChartBundleTrans (g p) (E p) (φ p) (Γ p)
  let b := fun p => e1PenroseInverse (g p) (E p) (φ p) (Γ p) (ψ p)
  let β := fun p => e1TwoChartCocycle (g p) (E p) (φ p) (Γ p) (b p)
  have hIW : I ⊆ W := hIV.trans hVW
  have hBA : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) :=
    (hKop ρ ψ hRρ le_rfl (fun p hp => hML p (hIW hp))
      (fun B => (hψ B).mono (Set.prod_mono hIW Set.Subset.rfl))).2.2
  have hFib : ∀ p : P,
      ∃ (aK : Bool → (Fin 3 → ℂ) → ℂ) (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
        (κ : Bool → ℂ → Bool → ℂ), p ∈ I →
        (∀ a z, ‖z‖ ≤ 1 → κ a z a = 1) ∧
        IsNormalizedQuotientOrdinary (Λ p) (g p) ρ (E p) R (r/2) ε
          (U' p) (O' p) (φ p) (H p) (Γ p) aK τ (β p) κ ∧
        ∀ a, ∀ z ∈ U' p a, ∀ y ∈ ball (0 : Fin 2 → ℂ) r,
          let t₁ := e1ParallelFactor1 (g p) (E p) (Γ p) a y z
          let q := Γ p a y z
          let dH := fderiv ℂ (H p a) q
          (∀ w : Point × ℂ, t₁ ^ 2 * alphaThetaForm (g p) (E p) a q w = τ a z (dH w)) ∧
          ∀ w₀ w₁ w₂ : Point × ℂ,
            t₁ ^ 4 * alphaThreeForm (g p) (E p) a q w₀ w₁ w₂ =
              aK a z * (Matrix.of ![dH w₀,dH w₁,dH w₂]).det := by
    intro p
    by_cases hp : p ∈ I
    · have hQp := hQ p (hIV hp)
      obtain ⟨hh,hE',hNeg⟩ := hData p (hIW hp)
      have hE2 := (hFam.2.2.2.2.2.1 p hp).2.2.1
      obtain ⟨tF,lam,aK,τ,hfd,hbase,hLam,hSl,hτ,hAK,κ0,hObj0,hPhys⟩ :=
        hDesc (Λ p) (g p) ρ (E p) R r (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
          (e1QuotientSkyLine (H p)) hh hE' hNeg hRρ hQp.1 hQp.2
      obtain ⟨κ,hObj,hunit⟩ := normalized_root (Λ p) (g p) (E p) R r (U p) (O p) (φ p)
        (Ψ p) (H p) (Γ p) (e1QuotientSkyLine (H p)) hQp.2 tF lam aK τ κ0 hbase hSl hτ hObj0
      obtain ⟨hTF,hLamEq,hCoc⟩ :=
        hFactor (Λ p) (g p) ρ (E p) R r M ε (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
          (e1QuotientSkyLine (H p)) tF lam aK τ hh hE' hNeg (by linarith) hRρ hQp.1 hQp.2
          hfd hbase hLam hSl hτ rfl (hΓdef p) hE2
      have hPinv := hPI (Λ p) (g p) ρ (E p) R (r/2) ε (U' p) (O' p) (φ p) (H p) (Γ p)
        hh hE' hRρ hE2
      have hb := hCoc (b p) (hPinv.2.2.1.2.1 ρ (ψ p) hRρ le_rfl (hML p (hIW hp))).1.differentiableOn
      have hRes := hRestr (Λ p) (g p) (E p) R r ε (U p) (O p) (φ p) (Ψ p) (H p) (Γ p)
        (e1QuotientSkyLine (H p)) lam aK τ κ (fun _ _ _ => 0) (β p)
        hQp.2 hObj hPhys hE2 hLamEq hb.1 hb.2
      refine ⟨aK,τ,κ, fun _ => ⟨hunit,⟨hh,hE',hNeg,hRρ,hE2,hRes.1,hRes.2,?_⟩,?_⟩⟩
      · intro c z hz w
        have hτ0 := hτ c z hz.1 0 (mem_ball_self (by linarith)) w
        have hΓ0 := ((hE2.2.2.2.2.2.1 c).2.2.1 z hz).1
        rw [(hbase c z hz.1).1,hΓ0] at hτ0
        simpa using hτ0
      · intro c z hz y hy
        have hy' := ball_subset_ball (by linarith : r ≤ 2*r) hy
        dsimp only
        rw [← hTF c z hz y hy]
        exact ⟨hτ c z hz.1 y hy',hAK c z hz.1 y hy'⟩
    · exact ⟨0,0,0,fun h => (hp h).elim⟩
  choose aK τ κ hZ using hFib
  let Z : P → OrdinaryTuple Bool := fun p =>
    ⟨U' p, O' p, φ p, e1QuotientSkyLine (H p), L p, aK p, τ p, β p, κ p⟩
  refine ⟨Z, ?_, ?_⟩
  case refine_2 =>
    intro p hp
    filter_upwards [hFam.1.mem_nhds (hKI hp)] with q hq
    exact (hZ q hq).1
  refine ⟨V,R,s,t,r,M,Ψ,H,Γ,hV,hKV,hVW,ht,hts,hsR,hRρ,hHdef,hΓdef,hF,hΨ,hH,hΓ,
    hr,hM,hrt,hMt,hMr,hQ,hG0,hU,hO,hSat,hClosed,I,ε,U_in,O_in,hKI,hIV,hε,hεr,hFam,
    hBA,hPar.2,?_,?_⟩
  · intro C hC hsub
    obtain ⟨L₀,hL₀⟩ := (hK.prod hC).exists_bound_of_continuousOn
      (hBA.continuousOn.mono (Set.prod_mono hKI hsub))
    exact ⟨L₀,fun p hp z hz => hL₀ (p,z) ⟨hp,hz⟩⟩
  intro p hp
  let A := Z p
  have hNorm := (hZ p hp).2.1
  have hObj : IsOrdinaryTuple (Λ p) A := hNorm.2.2.2.2.2.1
  have hRight := hReg.2.2.2 (Λ p) A (g p) ρ (E p) R (r/2) ε (H p) (Γ p) (ψ p)
    hNorm rfl rfl (hML p (hIW hp)) (fun _ _ => rfl)
  have hDec : IsOrdinaryDecodedRecords (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ
      (germPlusRecord (Λ p) (g p)) (negMasslessFreeRecord (ψ p)) :=
    ⟨g p,ρ,E p,R,r/2,ε,A.U,A.O,A.φ,H p,Γ p,A.aK,A.τ,A.β,A.κ,hNorm,
      hComp.2.2.2.1 hNorm.2.2.2.2.2.1.1.1,rfl,
      (reg_negMasslessFreeRecord_congr_germ hε hRight.1).symm⟩
  obtain ⟨hUniq,hChosen,hd,hPlus,hMinus⟩ := hOrd.1 (Λ p) Bool A hObj
  have heq : (ordinaryFreePlus (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ,
    ordinaryFreeMinus (Λ p) A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ) =
    (germPlusRecord (Λ p) (g p),negMasslessFreeRecord (ψ p)) := hUniq.unique hChosen hDec
  have hdPlus := hPlus.trans (congrArg Prod.fst heq)
  have hdMinus := hMinus.trans (congrArg Prod.snd heq)
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,hNorm,hObj,(hZ p hp).2.2,hRight.1,hRight.2.2,hDec,
    hd,hdPlus,hdMinus,?_⟩
  intro a ha hP hN
  have hdp : generationPlus (ordinaryTupleDecodeInput (Λ p) A) = generationPlus a := hdPlus.trans hP
  have hdn : generationMinus (ordinaryTupleDecodeInput (Λ p) A) = generationMinus a := hdMinus.trans hN
  have hΓa := hReg.2.1 (Λ p) a ha
  let B := ordinaryRegister (Λ p) a
  have hB : IsOrdinaryTuple (Λ p) B := hΓa.2.1
  obtain ⟨_,_,hdB,hBp,hBn⟩ := hOrd.1 (Λ p) Bool B hB
  have hdp' := hdp.trans (hBp.trans hΓa.2.2.2.1).symm
  have hdn' := hdn.trans (hBn.trans hΓa.2.2.2.2.1).symm
  exact ⟨⟨g p,ρ,E p,R,r/2,ε,H p,Γ p,ψ p,hNorm,rfl,rfl,hML p (hIW hp),fun _ _ => rfl,hP,hN⟩,
    (hReg.1 _ _ hd ha).2 ⟨hdp,hdn⟩,(hReg.1 _ _ ha hd).2 ⟨hdp.symm,hdn.symm⟩,
    (hOrd.2.2.2.1 (Λ p) Bool Bool A B hObj hB).2 ((hReg.1 _ _ hd hdB).2 ⟨hdp',hdn'⟩),
    (hOrd.2.2.2.1 (Λ p) Bool Bool B A hB hObj).2 ((hReg.1 _ _ hdB hd).2 ⟨hdp'.symm,hdn'.symm⟩)⟩

end ProjectiveTwistorEinsteinGerms.Cards
