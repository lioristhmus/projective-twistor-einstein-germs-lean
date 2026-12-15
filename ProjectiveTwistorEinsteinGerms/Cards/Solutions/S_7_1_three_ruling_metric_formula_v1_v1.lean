module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_three_ruling_metric_formula_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1900000

private abbrev Mat44 := Matrix Index Index ℂ
private abbrev Tri71 := Fin 3 → ℂ

private def alt71 (c : ℂ) (v u w : Tri71) :=
  c * (Matrix.of ![v,u,w]).det

private theorem alt71_sum {ι : Type} [Fintype ι] (c : ℂ) (v : Tri71)
    (u w : ι → Tri71) (a b : ι → ℂ) :
    alt71 c v (∑ i, a i • u i) (∑ j, b j • w j) =
      ∑ j, (∑ i, a i * alt71 c v (u i) (w j)) * b j := by
  have hr (w : Tri71) (a : ι → ℂ) :
      alt71 c v (∑ i, a i • u i) w = ∑ i, a i * alt71 c v (u i) w := by
    simp only [alt71, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hl (u' : Tri71) :
      alt71 c v u' (∑ j, b j • w j) = ∑ j, alt71 c v u' (w j) * b j := by
    simp only [alt71, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl]
  simp_rw [hr]

private def skew71 (c : ℂ) (v : Tri71) (L : MPt →L[ℂ] Tri71) : Mat44 :=
  Matrix.of fun i j => alt71 c v (L (Pi.single i 1)) (L (Pi.single j 1))

private lemma skew71_eval (c : ℂ) (v : Tri71) (L : MPt →L[ℂ] Tri71) (E : Mat44) (a b : Index) :
    (Eᵀ * skew71 c v L * E) a b =
      alt71 c v (L (E.mulVec (Pi.single a 1))) (L (E.mulVec (Pi.single b 1))) := by
  have hex (a : Index) : L (E.mulVec (Pi.single a 1)) =
      ∑ i, E i a • L (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
  rw [hex, hex, alt71_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, skew71, Matrix.of_apply]

private def model71 (a : Bool) (z : ℂ) : Mat44 :=
  Matrix.of fun i j : Index =>
    epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2

private lemma skew71_frame (B : ℂ) (V u v : Tri71) (k t : ℂ) (a : Bool) (z : ℂ)
    (L : MPt →L[ℂ] Tri71) (E : Mat44)
    (hcal : k ^ 2 * t = if a then 1 else -1)
    (hroot : alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V) u v = 1)
    (hp : ∀ i : Index, ∃ r : ℂ,
      L (E.mulVec (Pi.single i 1)) = r • V +
        p1LinearCoeff a z i.2 • (if i.1 = 0 then u else v)) :
    t ≠ 0 ∧ Eᵀ * skew71 (B * (t ^ 2)⁻¹) ((if a then (1 : ℂ) else -1) • V) L * E =
      model71 a z := by
  have ht : k ^ 4 * t ^ 2 = 1 := by
    rw [show k ^ 4 * t ^ 2 = (k ^ 2 * t)^2 by ring, hcal]
    split <;> norm_num
  have ht0 : t ≠ 0 := by
    intro he
    simp [he] at ht
  refine ⟨ht0, ?_⟩
  have hi0 : (t ^ 2)⁻¹ = k ^ 4 := by
    calc (t ^ 2)⁻¹ = k ^ 4 * t ^ 2 * (t ^ 2)⁻¹ := by rw [ht,one_mul]
         _ = k ^ 4 := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
  rw [hi0]
  ext i j
  obtain ⟨ri,hi⟩ := hp i
  obtain ⟨rj,hj⟩ := hp j
  rw [skew71_eval, hi, hj]
  change _ = epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2
  suffices alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V)
      (ri • V + p1LinearCoeff a z i.2 • (if i.1 = 0 then u else v))
      (rj • V + p1LinearCoeff a z j.2 • (if j.1 = 0 then u else v)) =
      alt71 (B * k ^ 4) ((if a then (1 : ℂ) else -1) • V) u v *
        (epsilonLower i.1 j.1 * p1LinearCoeff a z i.2 * p1LinearCoeff a z j.2) by
    rw [hroot,one_mul] at this
    exact this
  have two (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases two i.1 with hi' | hi' <;> rcases two j.1 with hj' | hj' <;>
    cases a <;> simp [hi', hj', alt71, epsilonLower, Matrix.det_fin_three,
      Matrix.of_apply, -mul_eq_zero, -pow_eq_zero_iff] <;> ring

private theorem model71_involution :
    let F := model71 false 0 + model71 true 0
    let D := model71 false 0 - model71 true 0
    let M := model71 false 1 - model71 false 0 - model71 true 0
    (-F) * F = 1 ∧ D * (-F) * M = FixedTangent.metric := by
  intro F D M
  have hleft : (-F) * F = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [F, model71, p1LinearCoeff, epsilonLower, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
  have hdiag : D * (-F) = Matrix.diagonal (fun i : Index =>
      if i.2 = 0 then (1 : ℂ) else -1) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [F, D, model71, p1LinearCoeff, epsilonLower,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  refine ⟨hleft,?_⟩
  rw [hdiag]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [M, model71, p1LinearCoeff, FixedTangent.metric, epsilonLower, Matrix.diagonal_mul]

private lemma matrix71_recover (A B C g E : Mat44)
    (hE : IsUnit E.det) (hg : Eᵀ * g * E = FixedTangent.metric)
    (hA : Eᵀ * A * E = model71 false 0)
    (hB : Eᵀ * B * E = model71 true 0)
    (hC : Eᵀ * C * E = model71 false 1) :
    (A + B).det ≠ 0 ∧ g = (A - B) * (A + B)⁻¹ * (C - A - B) := by
  let D := A - B
  let F := A + B
  let M := C - A - B
  have hd : Eᵀ * D * E = model71 false 0 - model71 true 0 := by
    rw [show D = A - B from rfl, mul_sub, sub_mul, hA, hB]
  have hf : Eᵀ * F * E = model71 false 0 + model71 true 0 := by
    rw [show F = A + B from rfl, mul_add, add_mul, hA, hB]
  have hm : Eᵀ * M * E = model71 false 1 - model71 false 0 - model71 true 0 := by
    dsimp only [M]; rw [mul_sub, mul_sub, sub_mul, sub_mul, hA, hB, hC]
  have h0 := model71_involution.1
  rw [← hf] at h0
  have hT : IsUnit (Eᵀ).det := by rwa [Matrix.det_transpose]
  have hunit : IsUnit (Eᵀ * F * E).det := Matrix.isUnit_det_of_left_inverse h0
  have hF : F.det ≠ 0 := by
    intro hh
    rw [Matrix.det_mul, Matrix.det_mul, hh, mul_zero, zero_mul] at hunit
    exact hunit.ne_zero rfl
  refine ⟨hF, ?_⟩
  have hInv : -(Eᵀ * F * E) = (Eᵀ * F * E)⁻¹ :=
    Matrix.left_inv_eq_left_inv h0 (Matrix.nonsing_inv_mul _ hunit)
  have hm' : Eᵀ * D * E * (Eᵀ * F * E)⁻¹ * (Eᵀ * M * E) = FixedTangent.metric := by
    rw [← hInv, hd, hf, hm]
    exact model71_involution.2
  have hfin : Eᵀ * (D * F⁻¹ * M) * E = Eᵀ * g * E := by
    rw [hg, ← hm', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hE,
      Matrix.nonsing_inv_mul_cancel_left _ _ hT]
  have hf' := congrArg (fun N : Mat44 => (Eᵀ)⁻¹ * N * E⁻¹) hfin
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hE] at hf'
  exact hf'.symm

theorem S_7_1_three_ruling_metric_formula_v1_v1 (hF : T_7_1_holomorphic_scale_frame) :
    T_7_1_three_ruling_metric_formula_v1 := by
  intro ι W hUnl
  obtain ⟨r, g, E, u, k, hr, hℓ_hol, hg_an, _hg_sym, _hg0, _hE_an, _hE0, hE_orth, hCal, _, _, _⟩ :=
    hF hUnl
  refine ⟨g, ?_, ?_⟩
  · rcases W with ⟨U,O,φ,ℓ,lam,aK,τ,β,κ⟩
    have hA : IsHoloAtlas 3 U O φ := hUnl.1.1
    refine ⟨fun i j => hg_an i j 0 (Metric.mem_ball_self hr), ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr] with x hx
    let EL : MPt →L[ℂ] MPt := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (E x))
    have hEL_apply : ∀ v : MPt, EL v = (E x).mulVec v := fun _ => rfl
    let m : MPt → Bool → ℂ → ι × (Fin 3 → ℂ) := fun y => ℓ (x + EL y)
    have hm0 : m 0 = ℓ x := by
      funext a ζ
      simp only [m, map_zero, add_zero]
    have haff_cont : Continuous (fun y : MPt => x + EL y) := continuous_const.add EL.continuous
    have hW_mem : (fun y : MPt => x + EL y) ⁻¹' Metric.ball (0 : MPt) r ∈ 𝓝 (0 : MPt) :=
      haff_cont.continuousAt.preimage_mem_nhds (by
        simpa only [map_zero, add_zero] using Metric.isOpen_ball.mem_nhds hx)
    obtain ⟨W, hW_sub, hW_open, h0W⟩ := _root_.mem_nhds_iff.mp hW_mem
    have hm_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m p.1 a p.2) := by
      intro a p hp
      let ψ : MPt × ℂ → MPt × ℂ := fun q => (x + EL q.1, q.2)
      have hψ_diff : Differentiable ℂ ψ :=
        ((differentiable_const x).add (EL.differentiable.comp differentiable_fst)).prodMk
          differentiable_snd
      obtain ⟨j, hj_in, hj_diff⟩ := hℓ_hol a (ψ p) ⟨hW_sub hp.1, Set.mem_univ _⟩
      exact ⟨j, hψ_diff.continuous.continuousAt.preimage_mem_nhds hj_in,
        hj_diff.comp p (hψ_diff p)⟩
    have hE_orth_x : (E x).transpose * g x * E x = FixedTangent.metric := (hE_orth x hx).2
    have hCal_x := hCal x hx
    refine ⟨EL, m, k x, u x, ?_, ⟨W, hW_open.mem_nhds h0W, hm_hol⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro v v'
      have hsum : ∀ c d : FixedTangent.Index,
          EL v c * g x c d * EL v' d =
            ∑ a, ∑ b, v a * (E x c a * g x c d * E x d b) * v' b := by
        intro c d
        simp only [hEL_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      have hbil : ∀ M : Matrix FixedTangent.Index FixedTangent.Index ℂ,
          ∑ a, ∑ b, v a * (((E x).transpose * M * E x) a b) * v' b =
            ∑ c, ∑ d, ∑ a, ∑ b, v a * (E x c a * M c d * E x d b) * v' b := by
        intro M
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ a, ∑ b, ∑ d, ∑ c, v a * (E x c a * M c d * E x d b) * v' b
            = ∑ a, ∑ d, ∑ b, ∑ c, v a * (E x c a * M c d * E x d b) * v' b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ d, ∑ a, ∑ b, ∑ c, v a * (E x c a * M c d * E x d b) * v' b := Finset.sum_comm
          _ = ∑ d, ∑ a, ∑ c, ∑ b, v a * (E x c a * M c d * E x d b) * v' b :=
                Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ d, ∑ c, ∑ a, ∑ b, v a * (E x c a * M c d * E x d b) * v' b :=
                Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ c, ∑ d, ∑ a, ∑ b, v a * (E x c a * M c d * E x d b) * v' b := Finset.sum_comm
      calc ∑ c, ∑ d, EL v c * g x c d * EL v' d
          = ∑ c, ∑ d, ∑ a, ∑ b, v a * (E x c a * g x c d * E x d b) * v' b :=
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hsum c d
        _ = ∑ a, ∑ b, v a * (((E x).transpose * g x * E x) a b) * v' b := (hbil (g x)).symm
        _ = ∑ a, ∑ b, v a * FixedTangent.metric a b * v' b := by rw [hE_orth_x]
    · filter_upwards [hW_open.mem_nhds h0W] with y hy a ζ
      refine ⟨a, ζ, ?_⟩
      obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x + EL y, ζ) ⟨hW_sub hy, Set.mem_univ _⟩
      have h_in_U : (ℓ (x + EL y) a ζ).2 ∈ U (ℓ (x + EL y) a ζ).1 :=
        (hA.2.1 (ℓ (x + EL y) a ζ).1 j).2 hj_in.self_of_nhds
      exact ⟨by rwa [(hA.2.2.1 _).1], (hA.2.2.1 _).2 _ h_in_U⟩
    · simpa only [hm0] using hCal_x.1
    · exact hCal_x.2.1
    · simpa only [hm0] using hCal_x.2.2.1
    · exact hCal_x.2.2.2
  intro F V c A
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr] with x hx
  intro i j k' hi hj hk hdi hdj hdk A₀ A₂ A₁
  obtain ⟨_,hmark,hline,hroot⟩ := hCal x hx
  have atChart (a : Bool) (z : ℂ) (l : ι) (hl : AtlasInChart W.O (W.ℓ x a z) l)
      (hD : DifferentiableAt ℂ (F a z l) x) :
      c a z l x ≠ 0 ∧ (E x)ᵀ * A a z l x * E x = model71 a z := by
    have h0 : x + (E x).mulVec 0 = x := by simp
    have hr' := hroot a z l (by simpa only [h0] using hl)
    have htlin := hline.2.2.2.2 a z l (by simpa only [h0] using hl)
    simp only [h0] at hr' htlin
    refine skew71_frame (W.aK l (F a z l x)) (V a z l x) (u x 0 a z l) (u x 1 a z l)
      (k x a z l) (c a z l x) a z (fderiv ℂ (F a z l) x) (E x)
      htlin hr' ?_
    intro b
    obtain ⟨t,ht⟩ := hmark.2.2 (Pi.single b 1) a z l (by simpa only [h0] using hl)
    simp only [h0] at ht
    let v : MPt := Pi.single b 1
    have hvel : HasDerivAt (fun s : ℂ => x + (E x).mulVec (s • v)) ((E x).mulVec v) 0 := by
      simp_rw [Matrix.mulVec_smul]
      simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const ((E x).mulVec v)).const_add x)
    have hd0 : HasFDerivAt (F a z l) (fderiv ℂ (F a z l) x) (x + (E x).mulVec ((0 : ℂ) • v)) := by
      simpa only [zero_smul,h0] using hD.hasFDerivAt
    have hcomp := (hd0.comp_hasDerivAt (0 : ℂ) hvel).deriv
    change deriv (fun s : ℂ => F a z l (x + (E x).mulVec (s • v))) 0 - _ = _ at ht
    change deriv (fun s : ℂ => F a z l (x + (E x).mulVec (s • v))) 0 = _ at hcomp
    rw [hcomp] at ht
    refine ⟨t, ?_⟩
    rw [sub_eq_iff_eq_add] at ht
    rw [show Pi.single b (1 : ℂ) = v from rfl, ht]
    congr 1
    rcases b with ⟨b,b'⟩
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two, Pi.single_apply]
  obtain ⟨hc₀, hA⟩ := atChart false 0 i hi hdi
  obtain ⟨hc₂, hB⟩ := atChart true 0 j hj hdj
  obtain ⟨hc₁, hC⟩ := atChart false 1 k' hk hdk
  exact ⟨hc₀,hc₂,hc₁,matrix71_recover A₀ A₂ A₁ (g x) (E x)
    (hE_orth x hx).1 (hE_orth x hx).2 hA hB hC⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
