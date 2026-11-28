module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The frame matrix with columns `e k`. -/
def S_4_3_frame_change_const_v1.fm (e : Fin 6 → (Fin 6 → ℂ)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun r k => e k r

theorem S_4_3_frame_change_const_v1.fm_unit (e : Fin 6 → (Fin 6 → ℂ))
    (h : LinearIndependent ℂ e) : IsUnit (S_4_3_frame_change_const_v1.fm e).det := by
  have hc : LinearIndependent ℂ (S_4_3_frame_change_const_v1.fm e).col := h
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hc)

/-- A good chart at every point of the sky `Q_x`. -/
theorem S_4_3_frame_change_const_v1.good {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (W : Set MPt) (x : MPt) (hxW : x ∈ W)
    (hWhol : ∀ a b, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2))
    (a b : Bool) (z : ℂ × ℂ) : ∃ j, ∀ᶠ z' in nhds z, AtlasInChart O (Q x a b z') j := by
  obtain ⟨j, hj1, -⟩ := hWhol a b (x, z) ⟨hxW, Set.mem_univ _⟩
  have ht : Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  exact ⟨j, ht.eventually hj1⟩

/-- At each `x` near the mark the two frames differ by a constant matrix
(`T_4_3_sky_frame_const`), chosen by `Classical.epsilon`. Near `x`, reading at the sky point
`(false, false, 0)` in a chart containing a neighborhood, `M(y) = F(y)⁻¹ F'(y)`, which is
differentiable at `x` (`T_matrix_inv_differentiableAt`). -/
theorem S_4_3_frame_change_const_v1 (hC : T_4_3_sky_frame_const)
    (hinv : T_matrix_inv_differentiableAt) : T_4_3_frame_change_const := by
  intro Λ ι U O φ α c Q G H I Y T hD E E' A A' ιI ξ ιI' ξ' Hm Hm' hf hf'
  have hinc : IsSkyIncidence U O φ α c Q := hD.1
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  obtain ⟨W, hW, hWhol⟩ := hinc.2.2.1
  have hP : ∀ᶠ x in nhds (0 : MPt), ∃ C : Matrix (Fin 6) (Fin 6) ℂ,
      ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
        ∀ k, E' x k a b z i = ∑ l, C l k • E x l a b z i := by
    filter_upwards [hW, hinc.2.2.2, hf, hf'] with x hxW hsky hfx hfx'
    exact hC ι U O φ G (Q x) (E x) (E' x) hatlas hsky.1
      (S_4_3_frame_change_const_v1.good O φ Q W x hxW hWhol) hfx.1 hfx'.1
      (fun a b z i hi => (hfx.2.2.2 a b z i hi).1)
  refine ⟨fun x => Classical.epsilon fun C : Matrix (Fin 6) (Fin 6) ℂ =>
    ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
      ∀ k, E' x k a b z i = ∑ l, C l k • E x l a b z i, ?_⟩
  have hM : ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart O (Q x a b z) i → ∀ k, E' x k a b z i = ∑ l, (Classical.epsilon
        fun C : Matrix (Fin 6) (Fin 6) ℂ => ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart O (Q x a b z) i →
            ∀ k, E' x k a b z i = ∑ l, C l k • E x l a b z i) l k • E x l a b z i :=
    hP.mono fun x hx => Classical.epsilon_spec hx
  filter_upwards [hM, hM.eventually_nhds, hf, hf', hf.eventually_nhds, hW] with x hMx hMn hfx hfx' hfn hxW
  refine ⟨?_, hMx⟩
  obtain ⟨j, hj1, -⟩ := hWhol false false (x, (0, 0)) ⟨hxW, Set.mem_univ _⟩
  have hpair : Filter.Tendsto (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) (nhds x)
      (nhds (x, (0, 0))) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have hpd : DifferentiableAt ℂ (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h1 : ∀ᶠ y in nhds x, AtlasInChart O (Q y false false (0, 0)) j := hpair.eventually hj1
  have hin : AtlasInChart O (Q x false false (0, 0)) j := h1.self_of_nhds
  have hfr := hfx.2.2.2 false false (0, 0) j hin
  have hEd : ∀ k r, DifferentiableAt ℂ (fun y => E y k false false (0, 0) j r) x := by
    intro k r
    have h := (hfr.2.1 k).comp x hpd
    exact differentiableAt_pi.1 h r
  have hfr' := hfx'.2.2.2 false false (0, 0) j hin
  have hE'd : ∀ k r, DifferentiableAt ℂ (fun y => E' y k false false (0, 0) j r) x := by
    intro k r
    have h := (hfr'.2.1 k).comp x hpd
    exact differentiableAt_pi.1 h r
  have hnear : ∀ᶠ y in nhds x, (Classical.epsilon fun C : Matrix (Fin 6) (Fin 6) ℂ =>
      ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q y a b z) i →
        ∀ k, E' y k a b z i = ∑ l, C l k • E y l a b z i) =
      (S_4_3_frame_change_const_v1.fm fun k => E y k false false (0, 0) j)⁻¹ *
        S_4_3_frame_change_const_v1.fm fun k => E' y k false false (0, 0) j := by
    filter_upwards [h1, hMn, hfn] with y hy1 hyM hyf
    have hu := S_4_3_frame_change_const_v1.fm_unit _ (hyf.2.2.2 false false (0, 0) j hy1).1
    have hFF : (S_4_3_frame_change_const_v1.fm fun k => E' y k false false (0, 0) j) =
        (S_4_3_frame_change_const_v1.fm fun k => E y k false false (0, 0) j) *
          Classical.epsilon (fun C : Matrix (Fin 6) (Fin 6) ℂ =>
            ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q y a b z) i →
              ∀ k, E' y k a b z i = ∑ l, C l k • E y l a b z i) := by
      refine Matrix.ext fun r k => ?_
      show E' y k false false (0, 0) j r = _
      rw [hyM false false (0, 0) j hy1 k, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by
        simp only [Pi.smul_apply, smul_eq_mul, S_4_3_frame_change_const_v1.fm, Matrix.of_apply]
        ring
    rw [hFF, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hdet : (S_4_3_frame_change_const_v1.fm fun k => E x k false false (0, 0) j).det ≠ 0 :=
    (S_4_3_frame_change_const_v1.fm_unit _ hfr.1).ne_zero
  have hinvd := hinv MPt (Fin 6) (fun y => S_4_3_frame_change_const_v1.fm fun k =>
    E y k false false (0, 0) j) x (fun r k => hEd k r) hdet
  intro l k
  have hd : DifferentiableAt ℂ (fun y =>
      ((S_4_3_frame_change_const_v1.fm fun k => E y k false false (0, 0) j)⁻¹ *
        S_4_3_frame_change_const_v1.fm fun k => E' y k false false (0, 0) j) l k) x := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun m _ => (hinvd l m).fun_mul (hE'd k m)
  exact hd.congr_of_eventuallyEq (hnear.mono fun y hy => congrFun (congrFun hy l) k)

end ProjectiveTwistorEinsteinGerms.Cards
