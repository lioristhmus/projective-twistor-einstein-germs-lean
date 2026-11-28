module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_change_span
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Reindexing a double linear combination. -/
theorem S_4_3_frame_change_v1.resum (a : Fin 6 → ℂ) (b : Fin 6 → Fin 6 → ℂ)
    (u : Fin 6 → (Fin 6 → ℂ)) :
    ∑ k, a k • ∑ l, b k l • u l = ∑ l, (∑ k, a k * b k l) • u l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The Gram matrix of the columns of `F` for `H` is `Fᵀ H F`. -/
theorem S_4_3_frame_change_v1.gram (H F : Matrix (Fin 6) (Fin 6) ℂ) (k l : Fin 6) :
    bundleForm H (fun r => F r k) (fun r => F r l) = (F.transpose * H * F) k l := by
  simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-- Assembly of the frame change: `M` from `T_4_3_frame_change_const`; `ξ = M ξ'` from the
uniqueness of the affine section (`T_4_3_affine_coeff_unique`); `Hm' = Mᵀ Hm M` read at one sky
point; the connection relation along each `q`-fiber direction (`T_4_3_frame_change_fiber`),
extended to all directions by `T_4_3_qfiber_span` and `T_4_3_frame_change_span`. -/
theorem S_4_3_frame_change_v1 (hC : T_4_3_frame_change_const) (hU : T_4_3_affine_coeff_unique)
    (hS : T_4_3_qfiber_span) (hF : T_4_3_frame_change_fiber) (hP : T_4_3_frame_change_span) :
    T_4_3_frame_change := by
  intro Λ ι U O φ α c Q G H I Y T hD E E' A A' ιI ξ ιI' ξ' Hm Hm' hf hf'
  obtain ⟨M, hM⟩ := hC Λ ι U O φ α c Q G H I Y T hD E E' A A' ιI ξ ιI' ξ' Hm Hm' hf hf'
  refine ⟨M, ?_⟩
  have hinc : IsSkyIncidence U O φ α c Q := hD.1
  obtain ⟨W, hW, hWhol⟩ := hinc.2.2.1
  have hspan := hS ι U O φ α c Q hinc
  have huniq := hU Λ ι U O φ α c Q G H I Y T hD
  filter_upwards [hM, hM.eventually_nhds, hf, hf', hspan, huniq, hW] with x hMx hMnx hfx hfx'
    hspx hux hxW
  refine ⟨hMx.1, ?_, ?_, ?_⟩
  · -- `ξ = M ξ'`
    refine hux (E x) hfx.1 (fun a b z i hi => (hfx.2.2.2 a b z i hi).1) (ξ x)
      ((M x).mulVec (ξ' x)) (fun a b z i hi => (hfx.2.2.2 a b z i hi).2.2.2.1) ?_
    intro a b z i hi
    obtain ⟨t, ht⟩ := (hfx'.2.2.2 a b z i hi).2.2.2.1
    refine ⟨t, ?_⟩
    rw [← ht]
    simp only [hMx.2 a b z i hi]
    rw [S_4_3_frame_change_v1.resum (fun k => ξ' x k) (fun k l => M x l k)
      (fun l => E x l a b z i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · -- `Hm' = Mᵀ Hm M`, read at one point of the sky
    obtain ⟨j, hj1, -⟩ := hWhol false false (x, (0, 0)) ⟨hxW, Set.mem_univ _⟩
    have hin : AtlasInChart O (Q x false false (0, 0)) j := hj1.self_of_nhds
    set Hc := H j (atlasCoord φ (Q x false false (0, 0)) j)
    set F : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun r k => E x k false false (0, 0) j r
      with hFdef
    set F' : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun r k => E' x k false false (0, 0) j r
      with hF'def
    have hHm : Hm x = F.transpose * Hc * F := by
      refine Matrix.ext fun k l => ?_
      rw [(hfx.2.2.2 false false (0, 0) j hin).2.2.2.2.1 k l]
      exact S_4_3_frame_change_v1.gram Hc F k l
    have hHm' : Hm' x = F'.transpose * Hc * F' := by
      refine Matrix.ext fun k l => ?_
      rw [(hfx'.2.2.2 false false (0, 0) j hin).2.2.2.2.1 k l]
      exact S_4_3_frame_change_v1.gram Hc F' k l
    have hFF : F' = F * M x := by
      refine Matrix.ext fun r k => ?_
      simp only [hF'def, hFdef, Matrix.of_apply, Matrix.mul_apply,
        hMx.2 false false (0, 0) j hin k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hHm', hHm, hFF]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · -- `M A'(v) = A(v) M + ∂_v M` for every `v`
    refine hP M A A' x _ hspx ?_
    intro v hv
    obtain ⟨a, b, z, i, w, hev, -, hker⟩ := hv
    have hin : AtlasInChart O (Q x a b z) i := hev.self_of_nhds
    have hrel : ∀ᶠ q in nhds (x, z), ∀ k,
        E' q.1 k a b q.2 i = ∑ l, M q.1 l k • E q.1 l a b q.2 i := by
      have h1 := (continuousAt_fst (p := (x, z)) :
        Filter.Tendsto Prod.fst (nhds (x, z)) (nhds x)).eventually hMnx
      filter_upwards [h1, hev] with q hq1 hq2
      exact hq1.2 a b q.2 i hq2
    exact hF (fun k q => E q.1 k a b q.2 i) (fun k q => E' q.1 k a b q.2 i) M A A' (x, z) v w
      (hfx.2.2.2 a b z i hin).2.1 hMx.1 (hfx.2.2.2 a b z i hin).1 hrel
      (fun k => (hfx.2.2.2 a b z i hin).2.2.2.2.2 v w hker k)
      (fun k => (hfx'.2.2.2 a b z i hin).2.2.2.2.2 v w hker k)

end ProjectiveTwistorEinsteinGerms.Cards
