module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_finite_nine_graph_readout

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude
open scoped BigOperators

def S_5_2_finite_nine_graph_readout_v1.upperEntries {R : Type} (H : Matrix (Fin 4) (Fin 4) R) : Fin 10 → R :=
  ![H 0 0,H 0 1,H 0 2,H 0 3,H 1 1,H 1 2,H 1 3,H 2 2,H 2 3,H 3 3]

theorem S_5_2_finite_nine_graph_readout_v1.finiteUnit {N : ℕ} (u : JetAlgebra N) (h : residue N u ≠ 0) : IsUnit u := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N), ← residue_kernel]
  exact h

theorem S_5_2_finite_nine_graph_readout_v1.rowAt {R : Type} [CommRing R] (v : Fin 9 → Fin 4 → R) (j : Fin 9) :
    nineDirectionSystem v j.castSucc = nineQuadRow (v j) := by fin_cases j <;> rfl

theorem S_5_2_finite_nine_graph_readout_v1.finiteSystemMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 9 → Fin 4 → R) :
    φ.mapMatrix (nineDirectionSystem v) = nineDirectionSystem (fun j k => φ (v j k)) := by
  ext i k
  change φ (nineDirectionSystem v i k) = nineDirectionSystem _ i k
  refine Fin.lastCases ?_ (fun j => ?_) i
  · fin_cases k <;> norm_num [nineDirectionSystem,map_ofNat]
  · rw [rowAt,rowAt]
    fin_cases k <;> norm_num [nineQuadRow,map_ofNat]

theorem S_5_2_finite_nine_graph_readout_v1.gridEquations {R : Type} [CommRing R] (v : Fin 9 → Fin 4 → R)
    (H : Matrix (Fin 4) (Fin 4) R) (s : H.IsSymm)
    (tr : 2*(H 0 3-H 1 2)=4) (nulls : ∀ j, dotProduct (v j) (H.mulVec (v j))=0) :
    (nineDirectionSystem v).mulVec (upperEntries H) = Fin.lastCases 4 (fun _ => 0) := by
  have sw (i k : Fin 4) : H k i = H i k := congrFun (congrFun s i) k
  have quadratic (p : Fin 4 → R) : dotProduct (nineQuadRow p) (upperEntries H) =
      dotProduct p (H.mulVec p) := by
    simp [nineQuadRow,upperEntries,dotProduct,Matrix.mulVec,Fin.sum_univ_succ,
      sw 0 1,sw 0 2,sw 0 3,sw 1 2,sw 1 3,sw 2 3]
    ring
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change dotProduct (![0,0,0,2,0,-2,0,0,0,0] : Fin 10 → R) (upperEntries H) = 4
    simp [dotProduct,upperEntries,Fin.sum_univ_succ]
    linear_combination tr
  · rw [Fin.lastCases_castSucc]
    change dotProduct (nineDirectionSystem v j.castSucc) (upperEntries H) = 0
    rw [rowAt,quadratic,nulls]

theorem S_5_2_finite_nine_graph_readout_v1.main {N : ℕ} (v : Fin 9 → Fin 4 → JetAlgebra N)
    (regular : (nineDirectionSystem (fun j k => residue N (v j k))).det ≠ 0)
    (σ : JetAlgebra N) (scale : residue N σ ≠ 0)
    (H K g h : Matrix (Fin 4) (Fin 4) (JetAlgebra N))
    (sH : H.IsSymm) (sK : K.IsSymm)
    (tH : 2*(H 0 3-H 1 2)=4) (tK : 2*(K 0 3-K 1 2)=4)
    (nullH : ∀ j, dotProduct (v j) (H.mulVec (v j)) = 0)
    (nullK : ∀ j, dotProduct (v j) (K.mulVec (v j)) = 0)
    (scaleH : H * (σ^2 • g) = 1) (scaleK : K * (σ^2 • h) = 1) :
    H = K ∧ g = h := by
  have det := finiteUnit (nineDirectionSystem v).det (by
    change (residue N).toRingHom _ ≠ 0
    rw [RingHom.map_det,finiteSystemMap]
    exact regular)
  have eq := (gridEquations v H sH tH nullH).trans (gridEquations v K sK tK nullK).symm
  have upper := congrArg (fun u => ((nineDirectionSystem v)⁻¹).mulVec u) eq
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ det,Matrix.one_mulVec] at upper
  have symH (i j : Fin 4) : H j i = H i j := congrFun (congrFun sH i) j
  have symK (i j : Fin 4) : K j i = K i j := congrFun (congrFun sK i) j
  have hk : H = K := by
    have agreed (i j : Fin 4) (order : i ≤ j) : H i j = K i j := by
      fin_cases i <;> fin_cases j <;>
        first | exact congrFun upper 0 | exact congrFun upper 1 | exact congrFun upper 2 |
          exact congrFun upper 3 | exact congrFun upper 4 | exact congrFun upper 5 |
          exact congrFun upper 6 | exact congrFun upper 7 | exact congrFun upper 8 |
          exact congrFun upper 9 | (exfalso; revert order; decide)
    ext i j
    rcases le_total i j with order | order
    · exact agreed i j order
    · exact (symH j i).trans ((agreed j i order).trans (symK j i).symm)
  refine ⟨hk, ?_⟩
  rw [← hk] at scaleK
  have invH := Matrix.nonsing_inv_mul H (Matrix.isUnit_det_of_right_inverse scaleH)
  have scaled := (left_inv_eq_right_inv invH scaleH).symm.trans (left_inv_eq_right_inv invH scaleK)
  ext i j
  exact ((finiteUnit σ scale).pow 2).mul_left_cancel (congrArg (fun B : Matrix _ _ _ => B i j) scaled)

theorem S_5_2_finite_nine_graph_readout_v1 : T_5_2_finite_nine_graph_readout := by
  unfold T_5_2_finite_nine_graph_readout
  exact S_5_2_finite_nine_graph_readout_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
