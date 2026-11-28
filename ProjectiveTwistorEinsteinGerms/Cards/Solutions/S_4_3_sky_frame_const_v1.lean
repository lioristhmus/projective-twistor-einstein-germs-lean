module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The frame matrix with columns `e k`. -/
def S_4_3_sky_frame_const_v1.fm (e : Fin 6 → (Fin 6 → ℂ)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun r k => e k r

theorem S_4_3_sky_frame_const_v1.fm_apply (e : Fin 6 → (Fin 6 → ℂ)) (r k : Fin 6) :
    S_4_3_sky_frame_const_v1.fm e r k = e k r := rfl

theorem S_4_3_sky_frame_const_v1.fm_unit (e : Fin 6 → (Fin 6 → ℂ)) (h : LinearIndependent ℂ e) :
    IsUnit (S_4_3_sky_frame_const_v1.fm e).det := by
  have hc : LinearIndependent ℂ (S_4_3_sky_frame_const_v1.fm e).col := h
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hc)

theorem S_4_3_sky_frame_const_v1.fm_mulVec (G : Matrix (Fin 6) (Fin 6) ℂ)
    (e : Fin 6 → (Fin 6 → ℂ)) :
    S_4_3_sky_frame_const_v1.fm (fun k => G.mulVec (e k)) = G * S_4_3_sky_frame_const_v1.fm e := by
  refine Matrix.ext fun r k => ?_
  simp only [S_4_3_sky_frame_const_v1.fm_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem S_4_3_sky_frame_const_v1.fm_col (e e' : Fin 6 → (Fin 6 → ℂ))
    (S : Matrix (Fin 6) (Fin 6) ℂ)
    (h : S_4_3_sky_frame_const_v1.fm e' = S_4_3_sky_frame_const_v1.fm e * S) (k : Fin 6) :
    e' k = ∑ l, S l k • e l := by
  funext r
  have h1 := congrFun (congrFun h r) k
  simp only [S_4_3_sky_frame_const_v1.fm_apply, Matrix.mul_apply] at h1
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- `F⁻¹ F'` for two families. -/
def S_4_3_sky_frame_const_v1.cm (e e' : Fin 6 → (Fin 6 → ℂ)) : Matrix (Fin 6) (Fin 6) ℂ :=
  (S_4_3_sky_frame_const_v1.fm e)⁻¹ * S_4_3_sky_frame_const_v1.fm e'

/-- The change matrix at a sky point, read in chart `i`. -/
def S_4_3_sky_frame_const_v1.qm {ι : Type} (E E' : Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (a b : Bool) (z : ℂ × ℂ) (i : ι) : Matrix (Fin 6) (Fin 6) ℂ :=
  S_4_3_sky_frame_const_v1.cm (fun k => E k a b z i) (fun k => E' k a b z i)

/-- In each chart the matrix `F⁻¹ F'` of the two frames is chart independent and holomorphic
along the sky (`T_matrix_inv_differentiableAt`); glued (`T_4_3_sky_glue`) and unchanged between
the four product charts (untwisted sections), its columns are constant
(`T_p1p1_section_O00_vec`). -/
theorem S_4_3_sky_frame_const_v1 (hglue : T_4_3_sky_glue) (hO : T_p1p1_section_O00_vec)
    (hinv : T_matrix_inv_differentiableAt) : T_4_3_sky_frame_const := by
  intro ι U O φ G σ E E' hatlas hcomp hch hE hE' hli
  have hown : ∀ a b z, AtlasInChart O (σ a b z) (σ a b z).1 := by
    intro a b z
    obtain ⟨j, hj⟩ := hch a b z
    have hU : (σ a b z).2 ∈ U (σ a b z).1 := (hatlas.2.1 (σ a b z).1 j).2 hj.self_of_nhds
    show (σ a b z).2 ∈ O (σ a b z).1 (σ a b z).1
    rw [(hatlas.2.2.1 (σ a b z).1).1]
    exact hU
  have hqm : ∀ a b z i, AtlasInChart O (σ a b z) i →
      S_4_3_sky_frame_const_v1.fm (fun k => E' k a b z i) =
        S_4_3_sky_frame_const_v1.fm (fun k => E k a b z i) *
          S_4_3_sky_frame_const_v1.qm E E' a b z i := by
    intro a b z i hi
    unfold S_4_3_sky_frame_const_v1.qm S_4_3_sky_frame_const_v1.cm
    rw [Matrix.mul_nonsing_inv_cancel_left _ _
      (S_4_3_sky_frame_const_v1.fm_unit _ (hli a b z i hi))]
  have hindM : ∀ a b z i j, AtlasInChart O (σ a b z) i → AtlasInChart O (σ a b z) j →
      S_4_3_sky_frame_const_v1.qm E E' a b z i = S_4_3_sky_frame_const_v1.qm E E' a b z j := by
    intro a b z i j hi hj
    have hEj : (fun k => E k a b z j) =
        fun k => (G i j (atlasCoord φ (σ a b z) i)).mulVec (E k a b z i) :=
      funext fun k => (hE k).2.1 a b z i j hi hj
    have hE'j : (fun k => E' k a b z j) =
        fun k => (G i j (atlasCoord φ (σ a b z) i)).mulVec (E' k a b z i) :=
      funext fun k => (hE' k).2.1 a b z i j hi hj
    have hu : IsUnit (G i j (atlasCoord φ (σ a b z) i) *
        S_4_3_sky_frame_const_v1.fm (fun k => E k a b z i)).det := by
      rw [← S_4_3_sky_frame_const_v1.fm_mulVec, ← hEj]
      exact S_4_3_sky_frame_const_v1.fm_unit _ (hli a b z j hj)
    have hui := S_4_3_sky_frame_const_v1.fm_unit _ (hli a b z i hi)
    symm
    unfold S_4_3_sky_frame_const_v1.qm S_4_3_sky_frame_const_v1.cm
    rw [hEj, hE'j, S_4_3_sky_frame_const_v1.fm_mulVec, S_4_3_sky_frame_const_v1.fm_mulVec]
    have key : G i j (atlasCoord φ (σ a b z) i) *
        S_4_3_sky_frame_const_v1.fm (fun k => E' k a b z i) =
        (G i j (atlasCoord φ (σ a b z) i) * S_4_3_sky_frame_const_v1.fm fun k => E k a b z i) *
          ((S_4_3_sky_frame_const_v1.fm fun k => E k a b z i)⁻¹ *
            S_4_3_sky_frame_const_v1.fm fun k => E' k a b z i) := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hui]
    rw [key, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hdiff : ∀ a b z, ∃ j, (∀ᶠ z' in nhds z, AtlasInChart O (σ a b z') j) ∧
      DifferentiableAt ℂ (fun z' => fun l k => S_4_3_sky_frame_const_v1.qm E E' a b z' j l k) z := by
    intro a b z
    obtain ⟨j, hj⟩ := hch a b z
    refine ⟨j, hj, ?_⟩
    have hEd : ∀ k r, DifferentiableAt ℂ (fun z' => E k a b z' j r) z := fun k r =>
      differentiableAt_pi.1 (((hE k).1 a b j).differentiableAt hj) r
    have hE'd : ∀ k r, DifferentiableAt ℂ (fun z' => E' k a b z' j r) z := fun k r =>
      differentiableAt_pi.1 (((hE' k).1 a b j).differentiableAt hj) r
    have hdet : (S_4_3_sky_frame_const_v1.fm fun k => E k a b z j).det ≠ 0 :=
      (S_4_3_sky_frame_const_v1.fm_unit _ (hli a b z j hj.self_of_nhds)).ne_zero
    have hinvd := hinv (ℂ × ℂ) (Fin 6) (fun z' => S_4_3_sky_frame_const_v1.fm fun k => E k a b z' j)
      z (fun r k => hEd k r) hdet
    refine differentiableAt_pi.2 fun l => differentiableAt_pi.2 fun k => ?_
    show DifferentiableAt ℂ (fun z' => ((S_4_3_sky_frame_const_v1.fm fun k => E k a b z' j)⁻¹ *
      S_4_3_sky_frame_const_v1.fm fun k => E' k a b z' j) l k) z
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun m _ => (hinvd l m).fun_mul (hE'd k m)
  obtain ⟨S, hSd, hSq⟩ := hglue ι 5 O σ (Fin 6 → Fin 6 → ℂ)
    (fun a b z i => fun l k => S_4_3_sky_frame_const_v1.qm E E' a b z i l k) hdiff
    (fun a b z i j hi hj => by rw [hindM a b z i j hi hj])
  -- the four product charts
  have hrel1 : ∀ (b : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → S false b p = S true b (p.1⁻¹, p.2) := by
    intro b p hp
    have hsame := hcomp false b p true b (p.1⁻¹, p.2)
      ⟨Or.inr ⟨Bool.false_ne_true, hp, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hi1 : AtlasInChart O (σ false b p) (σ true b (p.1⁻¹, p.2)).1 := hsame.1
    have hi2 := hown true b (p.1⁻¹, p.2)
    rw [hSq false b p _ hi1, hSq true b (p.1⁻¹, p.2) _ hi2]
    unfold S_4_3_sky_frame_const_v1.qm
    have e1 : (fun k => E k false b p (σ true b (p.1⁻¹, p.2)).1) =
        fun k => E k true b (p.1⁻¹, p.2) (σ true b (p.1⁻¹, p.2)).1 :=
      funext fun k => by rw [(hE k).2.2.1 b p _ hp hi1 hi2, zpow_zero, one_smul]
    have e2 : (fun k => E' k false b p (σ true b (p.1⁻¹, p.2)).1) =
        fun k => E' k true b (p.1⁻¹, p.2) (σ true b (p.1⁻¹, p.2)).1 :=
      funext fun k => by rw [(hE' k).2.2.1 b p _ hp hi1 hi2, zpow_zero, one_smul]
    rw [e1, e2]
  have hrel2 : ∀ (a : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → S a false p = S a true (p.1, p.2⁻¹) := by
    intro a p hp
    have hsame := hcomp a false p a true (p.1, p.2⁻¹)
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hp, rfl⟩⟩
    have hi1 : AtlasInChart O (σ a false p) (σ a true (p.1, p.2⁻¹)).1 := hsame.1
    have hi2 := hown a true (p.1, p.2⁻¹)
    rw [hSq a false p _ hi1, hSq a true (p.1, p.2⁻¹) _ hi2]
    unfold S_4_3_sky_frame_const_v1.qm
    have e1 : (fun k => E k a false p (σ a true (p.1, p.2⁻¹)).1) =
        fun k => E k a true (p.1, p.2⁻¹) (σ a true (p.1, p.2⁻¹)).1 :=
      funext fun k => by rw [(hE k).2.2.2 a p _ hp hi1 hi2, zpow_zero, one_smul]
    have e2 : (fun k => E' k a false p (σ a true (p.1, p.2⁻¹)).1) =
        fun k => E' k a true (p.1, p.2⁻¹) (σ a true (p.1, p.2⁻¹)).1 :=
      funext fun k => by rw [(hE' k).2.2.2 a p _ hp hi1 hi2, zpow_zero, one_smul]
    rw [e1, e2]
  choose cc hcc using fun k => hO 6 (fun a b z l => S a b z l k)
    (fun a b => differentiable_pi.2 fun l => differentiable_pi.1 (differentiable_pi.1 (hSd a b) l) k)
    (fun b p hp => funext fun l => congrFun (congrFun (hrel1 b p hp) l) k)
    (fun a p hp => funext fun l => congrFun (congrFun (hrel2 a p hp) l) k)
  refine ⟨Matrix.of fun l k => cc k l, fun a b z i hi k => ?_⟩
  have h1 : E' k a b z i = ∑ l, S_4_3_sky_frame_const_v1.qm E E' a b z i l k • E l a b z i :=
    S_4_3_sky_frame_const_v1.fm_col _ _ _ (hqm a b z i hi) k
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have h3 : S a b z l k = S_4_3_sky_frame_const_v1.qm E E' a b z i l k :=
    congrFun (congrFun (hSq a b z i hi) l) k
  rw [Matrix.of_apply, ← h3]
  exact congrFun (hcc k a b z) l

end ProjectiveTwistorEinsteinGerms.Cards
