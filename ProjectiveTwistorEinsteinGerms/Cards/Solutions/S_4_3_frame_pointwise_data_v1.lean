module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Gram matrix of the columns of `F` for `H` is `Fᵀ H F`. -/
theorem S_4_3_frame_pointwise_data_v1.gram (H F : Matrix (Fin 6) (Fin 6) ℂ) (k l : Fin 6) :
    bundleForm H (fun r => F r k) (fun r => F r l) = (F.transpose * H * F) k l := by
  simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-- Expansion of `H(a + t b, c + s d)`. -/
theorem S_4_3_frame_pointwise_data_v1.expand (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a b c' d : Fin 6 → ℂ) (t s : ℂ) :
    bundleForm H (a + t • b) (c' + s • d) =
      bundleForm H a c' + s * bundleForm H a d + t * bundleForm H b c' +
        t * s * bundleForm H b d := by
  simp only [bundleForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Expansion of `H(a, c + s d)`. -/
theorem S_4_3_frame_pointwise_data_v1.expand_right (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a c' d : Fin 6 → ℂ) (s : ℂ) :
    bundleForm H a (c' + s • d) = bundleForm H a c' + s * bundleForm H a d := by
  simp only [bundleForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- `y ↦ H_y(u_y, w_y)` is differentiable when all entries are. -/
theorem S_4_3_frame_pointwise_data_v1.bfdiff (M : MPt → Matrix (Fin 6) (Fin 6) ℂ)
    (u w : MPt → (Fin 6 → ℂ)) (x : MPt)
    (hM : ∀ r s, DifferentiableAt ℂ (fun y => M y r s) x)
    (hu : ∀ r, DifferentiableAt ℂ (fun y => u y r) x)
    (hw : ∀ s, DifferentiableAt ℂ (fun y => w y s) x) :
    DifferentiableAt ℂ (fun y => bundleForm (M y) (u y) (w y)) x := by
  simp only [bundleForm, dotProduct, Matrix.mulVec]
  exact DifferentiableAt.fun_sum fun r _ =>
    (hu r).fun_mul (DifferentiableAt.fun_sum fun s _ => (hM r s).fun_mul (hw s))

/-- Read `Hm`, `ιI`, `ξ` at the sky point `(false, false, 0)` of `Q_x` in a chart `j` that
contains a neighborhood: `Hm = Fᵀ H F` for the frame matrix `F`, `I = F ιI`, `F ξ = Y + t T`;
the values of `H` on `I`, `Y`, `T` give the Gram matrix, `det F ≠ 0` by independence, and near
`x` the same reading gives `Hm` and `ιI = F⁻¹ I` as differentiable expressions. -/
theorem S_4_3_frame_pointwise_data_v1 (hinv : T_matrix_inv_differentiableAt) :
    T_4_3_frame_pointwise_data := by
  intro Λ ι U O φ α c Q G H I Y T hD E A ιI ξ Hm hf
  have hinc : IsSkyIncidence U O φ α c Q := hD.1
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  obtain ⟨W, hW, hWhol⟩ := hinc.2.2.1
  filter_upwards [hf, hf.eventually_nhds, hW] with x hfx hfnx hxW
  obtain ⟨j, hj1, hj2⟩ := hWhol false false (x, (0, 0)) ⟨hxW, Set.mem_univ _⟩
  have hin : AtlasInChart O (Q x false false (0, 0)) j := hj1.self_of_nhds
  have hy0 : atlasCoord φ (Q x false false (0, 0)) j ∈ U j :=
    (hatlas.2.1 j (Q x false false (0, 0)).1).2
      (hatlas.2.2.2.2.1 (Q x false false (0, 0)).1 j hin)
  set y0 := atlasCoord φ (Q x false false (0, 0)) j
  have hHsym : (H j y0).transpose = H j y0 := (hD.2.2.1.2.1 j y0 hy0).1
  have hHdet : (H j y0).det ≠ 0 := (hD.2.2.1.2.1 j y0 hy0).2
  set Fy : MPt → Matrix (Fin 6) (Fin 6) ℂ :=
    fun y => Matrix.of fun r k => E y k false false (0, 0) j r with hFydef
  have hfr := hfx.2.2.2 false false (0, 0) j hin
  have hHm : Hm x = (Fy x).transpose * H j y0 * Fy x := by
    refine Matrix.ext fun k l => ?_
    rw [hfr.2.2.2.2.1 k l]
    exact S_4_3_frame_pointwise_data_v1.gram (H j y0) (Fy x) k l
  have hFv : ∀ (y : MPt) (u : Fin 6 → ℂ),
      ∑ k, u k • E y k false false (0, 0) j = (Fy y).mulVec u := by
    intro y u
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hFydef,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hbf : ∀ u w, bundleForm (Hm x) u w =
      bundleForm (H j y0) ((Fy x).mulVec u) ((Fy x).mulVec w) := by
    intro u w
    rw [hHm]
    simp only [bundleForm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u (Fy x).transpose,
      Matrix.vecMul_transpose]
  have hsymm : ∀ u w, bundleForm (H j y0) u w = bundleForm (H j y0) w u := by
    intro u w
    simp only [bundleForm]
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hHsym]
  have hF : (Fy x).det ≠ 0 := by
    have hcol : LinearIndependent ℂ (Fy x).col := hfr.1
    exact ((Matrix.isUnit_iff_isUnit_det (Fy x)).1
      (Matrix.linearIndependent_col_iff_isUnit.1 hcol)).ne_zero
  have hI : (Fy x).mulVec (ιI x) = I j y0 := by
    rw [← hFv x, ← hfr.2.2.1]
  obtain ⟨t, ht⟩ := hfr.2.2.2.1
  have hX : (Fy x).mulVec (ξ x) = Y j y0 + t • T j y0 := by
    rw [← hFv x, ht]
  obtain ⟨hYY, hYT, hTT, hIY, hIT⟩ := hD.2.2.2.2.2.2.1 j y0 hy0
  have hIX : bundleForm (Hm x) (ιI x) (ξ x) = 1 := by
    rw [hbf, hI, hX, S_4_3_frame_pointwise_data_v1.expand_right, hIY, hIT]
    ring
  -- differentiability near `x`
  have hpair : Filter.Tendsto (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) (nhds x)
      (nhds (x, (0, 0))) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have hpd : DifferentiableAt ℂ (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h1 : ∀ᶠ y in nhds x, AtlasInChart O (Q y false false (0, 0)) j := hpair.eventually hj1
  have hE : ∀ k r, DifferentiableAt ℂ (fun y => E y k false false (0, 0) j r) x := by
    intro k r
    have h := (hfr.2.1 k).comp x hpd
    exact differentiableAt_pi.1 h r
  have hcoord : DifferentiableAt ℂ (fun y => atlasCoord φ (Q y false false (0, 0)) j) x := by
    have h := hj2.comp x hpd
    exact h
  have hHj : ∀ a b, DifferentiableAt ℂ
      (fun y => H j (atlasCoord φ (Q y false false (0, 0)) j) a b) x :=
    fun a b => by
      have h := ((hD.2.2.1.1 j a b).differentiableAt ((hatlas.1 j).mem_nhds hy0)).comp x hcoord
      exact h
  have hIj : ∀ r, DifferentiableAt ℂ (fun y => I j (atlasCoord φ (Q y false false (0, 0)) j) r) x :=
    fun r => differentiableAt_pi.1
      (((hD.2.2.2.1.1 j).differentiableAt ((hatlas.1 j).mem_nhds hy0)).comp x hcoord) r
  have hnear : ∀ᶠ y in nhds x,
      (∀ k l, Hm y k l = bundleForm (H j (atlasCoord φ (Q y false false (0, 0)) j))
        (E y k false false (0, 0) j) (E y l false false (0, 0) j)) ∧
      ιI y = (Fy y)⁻¹.mulVec (I j (atlasCoord φ (Q y false false (0, 0)) j)) := by
    filter_upwards [h1, hfnx] with y hy1 hy2
    have hfy := hy2.2.2.2 false false (0, 0) j hy1
    refine ⟨hfy.2.2.2.2.1, ?_⟩
    have hcol : LinearIndependent ℂ (Fy y).col := hfy.1
    have hu : IsUnit (Fy y).det := (Matrix.isUnit_iff_isUnit_det (Fy y)).1
      (Matrix.linearIndependent_col_iff_isUnit.1 hcol)
    rw [hfy.2.2.1, hFv y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_, ?_, hIX, ?_, ?_, ?_⟩
  · rw [hHm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hHsym, Matrix.mul_assoc]
  · rw [hHm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hF hHdet) hF
  · rw [hbf, hI]
    exact hD.2.2.2.2.2.1 j y0 hy0
  · rw [hbf, hX, S_4_3_frame_pointwise_data_v1.expand, hsymm (T j y0) (Y j y0), hYY, hYT, hTT]
    ring
  · rw [hbf, hsymm, ← hbf]
    exact hIX
  · intro k l
    refine (S_4_3_frame_pointwise_data_v1.bfdiff
      (fun y => H j (atlasCoord φ (Q y false false (0, 0)) j))
      (fun y => E y k false false (0, 0) j) (fun y => E y l false false (0, 0) j) x
      hHj (hE k) (hE l)).congr_of_eventuallyEq ?_
    exact hnear.mono fun y hy => hy.1 k l
  · have hinvd : ∀ r s, DifferentiableAt ℂ (fun y => (Fy y)⁻¹ r s) x :=
      hinv MPt (Fin 6) Fy x (fun r k => hE k r) hF
    have hd : DifferentiableAt ℂ
        (fun y => (Fy y)⁻¹.mulVec (I j (atlasCoord φ (Q y false false (0, 0)) j))) x := by
      refine differentiableAt_pi.2 fun r => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun s _ => (hinvd r s).fun_mul (hIj s)
    exact hd.congr_of_eventuallyEq (hnear.mono fun y hy => hy.2)

end ProjectiveTwistorEinsteinGerms.Cards
