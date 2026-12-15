module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solution for `T_7_1_physical_scale_exists`

Derives `IsOrdinaryPhysicalScale` directly from the holomorphic calibrated frame produced by
`T_7_1_holomorphic_scale_frame`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Proof of `T_7_1_physical_scale_exists` from `T_7_1_holomorphic_scale_frame`. -/
theorem S_7_1_physical_scale_exists_v1 (hF : T_7_1_holomorphic_scale_frame) :
    T_7_1_physical_scale_exists := by
  intro ι U O φ ℓ lam aK τ β κ hUnl
  obtain ⟨r, g, E, u, k, hr, hℓ_hol, hg_an, _hg_sym, _hg0, _hE_an, _hE0, hE_orth, hCal, _, _, _⟩ :=
    hF hUnl
  have hA : IsHoloAtlas 3 U O φ := hUnl.1.1
  refine ⟨g, fun i j => hg_an i j 0 (Metric.mem_ball_self hr), ?_⟩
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
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hW_mem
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

end ProjectiveTwistorEinsteinGerms.Cards
