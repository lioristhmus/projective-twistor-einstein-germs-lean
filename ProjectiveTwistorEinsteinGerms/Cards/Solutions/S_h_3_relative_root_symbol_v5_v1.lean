module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_root_symbol_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Matrix Topology

/-- Choose only the square frame of a chart. This step does not involve
the edge or a choice of square root of a transition. -/
private lemma localFrame (nearOne : T_7_1_holo_root_near_one)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Set E} {p : E} {s : E → ℂ}
    (ho : IsOpen X) (hp : p ∈ X) (ha : AnalyticOnNhd ℂ s X) (hn : ∀ y ∈ X, s y ≠ 0) :
    ∃ (r : ℝ) (f : E → ℂ), 0 < r ∧ ball p r ⊆ X ∧ AnalyticOnNhd ℂ f (ball p r) ∧
      ∀ y ∈ ball p r, f y ≠ 0 ∧ f y ^ 2 = s y := by
  obtain ⟨d,h,hd,_,_,hA,hS⟩ := nearOne 2 (by norm_num) 1 zero_lt_one
  have h₀ := hn p hp
  let u := fun y => s y / s p
  have hu : AnalyticOnNhd ℂ u X := fun y hy => (ha y hy).div analyticAt_const h₀
  have op : IsOpen (X ∩ u ⁻¹' ball 1 d) :=
    hu.continuousOn.isOpen_inter_preimage ho isOpen_ball
  have hit : p ∈ X ∩ u ⁻¹' ball 1 d := by
    refine ⟨hp,?_⟩
    change s p / s p ∈ ball (1 : ℂ) d
    rw [div_self h₀]
    exact mem_ball_self hd
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp op p hit
  let z := Complex.exp (Complex.log (s p) / 2)
  have hz : z ^ 2 = s p := by
    dsimp only [z]
    rw [pow_two, ← Complex.exp_add, show Complex.log (s p) / 2 + Complex.log (s p) / 2 =
      Complex.log (s p) by ring, Complex.exp_log h₀]
  refine ⟨r,fun y => z * h (u y),hr,hsub.trans inter_subset_left,?_,?_⟩
  · intro y hy
    exact analyticAt_const.mul ((hA _ (hsub hy).2).comp (hu _ (hsub hy).1))
  · intro y hy
    have eq : (z * h (u y)) ^ 2 = s y := by
      rw [mul_pow, hz, (hS _ (hsub hy).2).1]
      dsimp only [u]
      field_simp [h₀]
    refine ⟨?_,eq⟩
    intro zero
    change z * h (u y) = 0 at zero
    exact hn y (hsub hy).1 (by rw [← eq, zero, zero_pow (by decide)])

/-- Select the centres before choosing the common collar. The statement
also works over empty compact parents. -/
private lemma finiteCentres {E : Type} [PseudoMetricSpace E]
    (K : Set E) (hK : IsCompact K) (r : ↥K → ℝ) (hr : ∀ z, 0 < r z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ S : Finset ↥K,
      ∀ z ∈ K, ∃ a : ↥S, closedBall z δ ⊆ ball a.val.val (r a.val) := by
  classical
  let U := fun z : ↥K => ball (z:E) (r z / 2)
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩)
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a : ↥S, δ < r a.1 / 2 :=
    eventually_all.mpr fun a =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (hr a.1)))
  filter_upwards [small] with δ hδ
  refine ⟨S,?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hm,hza⟩ := mem_iUnion.mp ha
  refine ⟨⟨a,hm⟩,?_⟩
  intro y hy
  exact mem_ball.mpr ((dist_triangle y z (a:E)).trans_lt
    ((add_lt_add ((mem_closedBall.mp hy).trans_lt (hδ ⟨a,hm⟩)) (mem_ball.mp hza)).trans_eq
      (add_halves (r a))))

/-- The two angular coordinate conventions use precisely the same
derivative. The two guards are part of the original overlap. -/
private lemma angularJac (σ τ : P1P1Chart) (q : H3ModQ)
    (h₁ : σ.1 ≠ τ.1 → q 0 ≠ 0) (h₂ : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    let χ := fun w : H3ModQ =>
      let u := p1p1Coord σ τ (w 0,w 1)
      (![u.1,u.2] : H3ModQ)
    h1RootRelJacV1 σ τ (q 0, q 1) =
      (fderiv ℂ (fun w => χ w 0) q ![1,0] * fderiv ℂ (fun w => χ w 1) q ![0,1] -
       fderiv ℂ (fun w => χ w 0) q ![0,1] * fderiv ℂ (fun w => χ w 1) q ![1,0]) := by
  let p := (q 0,q 1)
  let a := if σ.1 = τ.1 then (1 : ℂ) else -(p.1 ^ 2)⁻¹
  let b := if σ.2 = τ.2 then (1 : ℂ) else -(p.2 ^ 2)⁻¹
  let ua : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let ub : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hA : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.1 τ.1 z.1) (a • ua) p := by
    by_cases h : σ.1 = τ.1
    · simp only [a,p1FactorCoord,h,ite_true,one_smul]
      change HasFDerivAt ua ua p
      exact ua.hasFDerivAt
    · simp only [a,p1FactorCoord,h,ite_false]
      exact (hasDerivAt_inv (h₁ h)).comp_hasFDerivAt p ua.hasFDerivAt
  have hB : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.2 τ.2 z.2) (b • ub) p := by
    by_cases h : σ.2 = τ.2
    · simp only [b,p1FactorCoord,h,ite_true,one_smul]
      change HasFDerivAt ub ub p
      exact ub.hasFDerivAt
    · simp only [b,p1FactorCoord,h,ite_false]
      exact (hasDerivAt_inv (h₂ h)).comp_hasFDerivAt p ub.hasFDerivAt
  let L := (a • ua).prod (b • ub)
  let unpack : H3ModQ →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have hD : HasFDerivAt (p1p1Coord σ τ) L (q 0, q 1) := hA.prodMk hB
  have hDu : HasFDerivAt (p1p1Coord σ τ) L (unpack q) := hD
  have hU : HasFDerivAt unpack unpack q := unpack.hasFDerivAt
  have hComp := hDu.comp q hU
  have hC : HasFDerivAt (fun w : H3ModQ => p1p1Coord σ τ (w 0,w 1))
      (L.comp unpack) q := hComp
  let F := fun w : H3ModQ => (p1p1Coord σ τ (w 0,w 1)).1
  let G := fun w : H3ModQ => (p1p1Coord σ τ (w 0,w 1)).2
  change h1RootRelJacV1 σ τ (q 0, q 1) =
    fderiv ℂ F q ![1,0] * fderiv ℂ G q ![0,1] - fderiv ℂ F q ![0,1] * fderiv ℂ G q ![1,0]
  unfold h1RootRelJacV1 F G
  rw [hD.fderiv,hC.fst.fderiv,hC.snd.fderiv]
  rfl

private lemma frameAlgebra {u v r s t J A B C : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0) (h₁ : u ^ 2 = s) (h₂ : v ^ 2 = t)
    (h₃ : r ^ 2 = A) (h₄ : A * s = J * t) (h₅ : C = A * B) :
    r * u / v ≠ 0 ∧ (r * u / v) ^ 2 = J ∧ C * s = (r * u / v) ^ 2 * t * B := by
  have he : (r * u / v) ^ 2 = J := by
    rw [div_pow,mul_pow,h₃,h₁,h₂,h₄,mul_div_cancel_right₀ _ (h₂ ▸ pow_ne_zero 2 hv)]
  refine ⟨div_ne_zero (mul_ne_zero hr hu) hv,he,?_⟩
  rw [he,← h₄,h₅]
  ring

private lemma gaugeAlgebra {u v a b r : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0) :
    r * a / b = r * u / v * (a / u) / (b / v) := by
  field_simp

theorem S_h_3_relative_root_symbol_v5_v1 (nearOne : T_7_1_holo_root_near_one) :
    T_h_3_relative_root_symbol_v5 := by
  classical
  intro D ι α _ _ _ O R ref X K square move root edge hX hR
  have sn : ∀ a, ∀ p ∈ X a, square a p ≠ 0 := by
    intro a p hp
    obtain ⟨hb,hm⟩ := (hX a).2.2.2.2 p hp
    exact ((R p.1.1).squareCoord_local p.1.2 hb (ref a) _ hm).1
  have localData : ∀ a, ∀ z : ↥(K a),
      ∃ (r : ℝ) (f : (D × MPt) × H3ModQ → ℂ),
        0 < r ∧ ball z.val r ⊆ X a ∧ AnalyticOnNhd ℂ f (ball z.val r) ∧
        ∀ y ∈ ball z.val r, f y ≠ 0 ∧ f y ^ 2 = square a y := by
    intro a z
    exact localFrame nearOne (hX a).2.2.1 ((hX a).2.1 z.property) (hX a).2.2.2.1 (sn a)
  choose r f hr using localData
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, ∃ S : Finset ↥(K a),
      ∀ z ∈ K a, ∃ c : ↥S, closedBall z δ ⊆ ball c.val.val (r a c.val) :=
    eventually_all.mpr fun a => finiteCentres (K a) (hX a).1 (r a) (fun z => (hr a z).1)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hs⟩ := (pos.and small).exists
  choose S cover using hs
  refine ⟨δ,hδ,S,?_⟩
  intro β
  let Ω := fun i : β => ball i.2.val.val.1 (r i.1 i.2.val)
  let V := fun i : β => ball i.2.val.val.2 (r i.1 i.2.val)
  let g := fun (i : β) (μ : D × MPt) (q : H3ModQ) => f i.1 i.2.val (μ,q)
  refine ⟨Ω,V,g,?_⟩
  intro U χ value frame
  have unitBall (i : β) : U i = ball i.2.val.val (r i.1 i.2.val) :=
    ball_prod_same _ _ _
  have sub (i : β) : U i ⊆ X i.1 := by
    rw [unitBall]
    exact (hr i.1 i.2.val).2.1
  have hg : frame g := by
    intro i
    rw [unitBall]
    exact (hr i.1 i.2.val).2.2
  refine ⟨?_,?_,hg,?_,?_⟩
  · intro i
    refine ⟨isOpen_ball,isOpen_ball,(convex_ball _ _).isPreconnected,?_,sub i⟩
    rw [unitBall]
    exact mem_ball_self (hr i.1 i.2.val).1
  · intro a z hz
    obtain ⟨c,hc⟩ := cover a z hz
    refine ⟨c,?_⟩
    rw [unitBall]
    exact hc
  · intro i j W hWi hWj he hχ
    have fromRoot := fun p hp => hR i.1 j.1 p (sub i (hWi hp))
      (sub j (hWj hp)) (he p hp)
    constructor
    · intro p hp
      have hj : AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => g j y.1 (χ i j y.1 y.2)) p :=
        AnalyticAt.comp (f := fun y : (D × MPt) × H3ModQ => (y.1, χ i j y.1 y.2))
          (g := fun y : (D × MPt) × H3ModQ => g j y.1 y.2)
          ((hg j).1 _ (hWj hp)) (analyticAt_fst.prod (hχ p hp))
      exact (((fromRoot p hp).1).mul ((hg i).1 p (hWi hp))).div hj ((hg j).2 _ (hWj hp)).1
    · intro p hp
      obtain ⟨_,hr₀,hr₂,ht⟩ := fromRoot p hp
      obtain ⟨hi₀,hi₂⟩ := (hg i).2 p (hWi hp)
      obtain ⟨hj₀,hj₂⟩ := (hg j).2 _ (hWj hp)
      have hb := ((hX i.1).2.2.2.2 p (sub i (hWi hp))).1
      have ov := he p hp
      have hsq := (R p.1.1).square p.1.2 hb (ref i.1) (ref j.1) (p.2 0,p.2 1) 1 ov
      have res := frameAlgebra hi₀ hj₀ hr₀ hi₂ hj₂ hr₂ hsq ht
      exact ⟨res.1, res.2.1.trans (angularJac _ _ p.2 ov.2.1 ov.2.2.1), res.2.2⟩
  · intro F hF ε
    constructor
    · intro i
      constructor
      · intro p hp
        exact ((hF i).1 p hp).div ((hg i).1 p hp) ((hg i).2 p hp).1
      · intro p hp
        have s₀ := sn i.1 p (sub i hp)
        dsimp only [ε]
        rw [div_pow, ((hF i).2 p hp).2, ((hg i).2 p hp).2, div_self s₀]
    · intro i j p hi hj
      exact gaugeAlgebra ((hg i).2 p hi).1 ((hg j).2 _ hj).1 ((hF j).2 _ hj).1

end ProjectiveTwistorEinsteinGerms.Cards
end
