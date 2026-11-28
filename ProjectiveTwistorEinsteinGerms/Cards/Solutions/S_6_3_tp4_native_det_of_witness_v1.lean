module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_det_of_witness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp2_native_coords
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology BigOperators

/-- The exterior derivative of the flat contact form in coordinates. -/
private theorem tp4_formDeriv_k5Alpha (z v w : P9Pt) :
    formDeriv k5AlphaCLM z v w = v 2 * w 1 + v 3 * w 4 - (w 2 * v 1 + w 3 * v 4) := by
  have hfun : k5AlphaCLM = fun x : P9Pt =>
      (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) +
        (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) x • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ) x • (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ) :=
    rfl
  have hd : HasFDerivAt k5AlphaCLM
      ((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight
          (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) z := by
    rw [hfun]
    exact (((ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).hasFDerivAt.smul_const
      (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)).const_add _).add
      ((ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).hasFDerivAt.smul_const
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
  unfold formDeriv
  rw [hd.fderiv]
  show v 2 * w 1 + v 3 * w 4 - (w 2 * v 1 + w 3 * v 4) = _
  rfl

/-- The derivative of an entry of a differentiable matrix curve. -/
private theorem tp4_entry_hasDerivAt {S : ℂ → Fin 2 → Fin 2 → ℂ} {u : ℂ} (hS : DifferentiableAt ℂ S u)
    (a b : Fin 2) : HasDerivAt (fun v => S v a b) (matDeriv 1 S u a b) u := by
  have h1 : HasDerivAt (fun v => S v a) (deriv S u a) u :=
    HasFDerivAt.comp_hasDerivAt (x := u)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a).hasFDerivAt
      hS.hasDerivAt
  have h2 : HasDerivAt (fun v => S v a b) (deriv S u a b) u :=
    HasFDerivAt.comp_hasDerivAt (x := u)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).hasFDerivAt h1
  show HasDerivAt (fun v => S v a b) (iteratedDeriv 1 S u a b) u
  rw [iteratedDeriv_one]
  exact h2

/-- **The frame relation with explicit matrices.** On a point `u` of a witness graph `S` in the
frame `(e, f)` where a symmetric `T` spans the same tangent plane in the native frame,
`T (A + B S) = C + D S` with `A = tp4Am e`, `B = tp4Am f`, `C = tp4Cm e`, `D = tp4Cm f`. -/
private theorem tp4_frame_relation (tp2_native_coords : T_6_3_tp2_native_coords) {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {i : ι} {z : P9Pt} {a b : Bool}
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → P9Pt} {U : Set ℂ}
    {S T : ℂ → Fin 2 → Fin 2 → ℂ}
    (hW : IsTangentSkyGraph O φ α Q i z a b x w e f U S) {u : ℂ} (hu : u ∈ U)
    (hTsym : ∀ k l, T u k l = T u l k)
    (hTspan : ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) :
    Matrix.of (T u) * (tp4Am e + tp4Am f * Matrix.of (S u)) =
      tp4Cm e + tp4Cm f * Matrix.of (S u) := by
  obtain ⟨-, -, -, -, -, -, hpt⟩ := hW
  obtain ⟨-, -, hSsym, -, hgen, -⟩ := hpt u hu
  have hSt : (Matrix.of (S u)).transpose = Matrix.of (S u) := Matrix.ext fun p q => by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hSsym q p
  have hTt : (Matrix.of (T u)).transpose = Matrix.of (T u) := Matrix.ext fun p q => by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hTsym q p
  have key : ∀ k : Fin 2,
      e k 1 + (S u k 0 * f 0 1 + S u k 1 * f 1 1) =
          (e k 2 + (S u k 0 * f 0 2 + S u k 1 * f 1 2)) * T u 0 0 +
            (e k 4 + (S u k 0 * f 0 4 + S u k 1 * f 1 4)) * T u 1 0 ∧
        -(e k 3 + (S u k 0 * f 0 3 + S u k 1 * f 1 3)) =
          (e k 2 + (S u k 0 * f 0 2 + S u k 1 * f 1 2)) * T u 0 1 +
            (e k 4 + (S u k 0 * f 0 4 + S u k 1 * f 1 4)) * T u 1 1 := by
    intro k
    obtain ⟨t, ht⟩ := hgen k
    obtain ⟨c, hc⟩ := hTspan t
    obtain ⟨n2, n4, n1, n3⟩ := tp2_native_coords z c (T u) _ (ht.symm.trans hc)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two] at n1 n2 n3 n4
    exact ⟨by linear_combination n1 - T u 0 0 * n2 - T u 1 0 * n4,
      by linear_combination -n3 - T u 0 1 * n2 - T u 1 1 * n4⟩
  rw [← hSt, ← hTt]
  have hent : ∀ m k, ((Matrix.of (T u)).transpose * (tp4Am e +
      tp4Am f * (Matrix.of (S u)).transpose)) m k =
      (tp4Cm e + tp4Cm f * (Matrix.of (S u)).transpose) m k := by
    simp only [tp4Am, tp4Cm, Fin.forall_fin_two, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Fin.sum_univ_two]
    exact ⟨⟨by linear_combination -(key 0).1, by linear_combination -(key 1).1⟩,
      ⟨by linear_combination -(key 0).2, by linear_combination -(key 1).2⟩⟩
  exact Matrix.ext hent

/-- The symplectic identities of a frame `(e, f)` for the flat form, in matrix form. -/
private theorem tp4_frame_symplectic {e f : Fin 2 → P9Pt} {z : P9Pt} {μ : ℂ}
    (hfe : ∀ k l, formDeriv k5AlphaCLM z (e k) (f l) = if k = l then μ else 0)
    (hff : ∀ k l, formDeriv k5AlphaCLM z (f k) (f l) = 0) :
    (tp4Cm f).transpose * tp4Am e - (tp4Am f).transpose * tp4Cm e = !![μ, 0; 0, μ] ∧
      (tp4Cm f).transpose * tp4Am f - (tp4Am f).transpose * tp4Cm f = 0 := by
  have w00 : formDeriv k5AlphaCLM z (e 0) (f 0) = μ := by simpa using hfe 0 0
  have w10 : formDeriv k5AlphaCLM z (e 1) (f 0) = 0 := by simpa using hfe 1 0
  have w01 : formDeriv k5AlphaCLM z (e 0) (f 1) = 0 := by simpa using hfe 0 1
  have w11 : formDeriv k5AlphaCLM z (e 1) (f 1) = μ := by simpa using hfe 1 1
  have g10 := hff 1 0
  have g01 := hff 0 1
  rw [tp4_formDeriv_k5Alpha] at w00 w10 w01 w11 g10 g01
  have h1 : ∀ m k, ((tp4Cm f).transpose * tp4Am e - (tp4Am f).transpose * tp4Cm e) m k =
      (!![μ, 0; 0, μ] : Matrix (Fin 2) (Fin 2) ℂ) m k := by
    simp only [tp4Am, tp4Cm, Fin.forall_fin_two, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Fin.sum_univ_two]
    exact ⟨⟨by linear_combination w00, by linear_combination w10⟩,
      ⟨by linear_combination w01, by linear_combination w11⟩⟩
  have h2 : ∀ m k, ((tp4Cm f).transpose * tp4Am f - (tp4Am f).transpose * tp4Cm f) m k =
      (0 : Matrix (Fin 2) (Fin 2) ℂ) m k := by
    simp only [tp4Am, tp4Cm, Fin.forall_fin_two, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Fin.sum_univ_two,
      Matrix.zero_apply]
    exact ⟨⟨by ring, by linear_combination g10⟩, ⟨by linear_combination g01, by ring⟩⟩
  exact ⟨Matrix.ext h1, Matrix.ext h2⟩

/-- **Regularity of the native graph.** If a symmetric `T`, differentiable at `0`, spans near
`u = 0` the tangent planes of a witness graph `S` (in the native frame), and the chart form is
the flat form near `z`, then `det T'(0) ≠ 0`. -/
private theorem tp4_native_det_of_witness (tp2_native_coords : T_6_3_tp2_native_coords) {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {i : ι} {z : P9Pt} {a b : Bool}
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → P9Pt} {U : Set ℂ}
    {S T : ℂ → Fin 2 → Fin 2 → ℂ}
    (hα : α i =ᶠ[𝓝 z] k5AlphaCLM)
    (hW : IsTangentSkyGraph O φ α Q i z a b x w e f U S) (h0U : (0 : ℂ) ∈ U)
    (hTd : DifferentiableAt ℂ T 0)
    (hread : ∀ᶠ u in 𝓝 (0 : ℂ), (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) :
    (matDeriv 1 T 0).det ≠ 0 := by
  have hW' := hW
  obtain ⟨-, ⟨μ, hμ, hform⟩, hUo, -, -, hSd, hpt⟩ := hW'
  have hfd : fderiv ℂ (α i) z = fderiv ℂ k5AlphaCLM z := hα.fderiv_eq
  have hfD : ∀ v v', formDeriv (α i) z v v' = formDeriv k5AlphaCLM z v v' := by
    intro v v'
    unfold formDeriv
    rw [hfd]
  have hfe : ∀ k l, formDeriv k5AlphaCLM z (e k) (f l) = if k = l then μ else 0 := by
    intro k l
    rw [← hfD]
    exact (hform k l).2.2
  have hff : ∀ k l, formDeriv k5AlphaCLM z (f k) (f l) = 0 := by
    intro k l
    rw [← hfD]
    exact (hform k l).2.1
  obtain ⟨hDA, hDB⟩ := tp4_frame_symplectic hfe hff
  have hUn : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds h0U
  have hrel : ∀ᶠ u in 𝓝 (0 : ℂ), Matrix.of (T u) * (tp4Am e + tp4Am f * Matrix.of (S u)) =
      tp4Cm e + tp4Cm f * Matrix.of (S u) := by
    filter_upwards [hread, hUn] with u hu hu'
    exact (tp4_frame_relation tp2_native_coords) hW hu' hu.1 hu.2
  have hS0 : DifferentiableAt ℂ S 0 := hSd.differentiableAt hUn
  obtain ⟨-, -, -, hSdet, -, -⟩ := hpt 0 h0U
  have hT := tp4_entry_hasDerivAt hTd
  have hS := tp4_entry_hasDerivAt hS0
  have hderiv : ∀ m k, (matDeriv 1 T 0 * (tp4Am e + tp4Am f * Matrix.of (S 0))) m k =
      ((tp4Cm f - Matrix.of (T 0) * tp4Am f) * matDeriv 1 S 0) m k := by
    intro m k
    have hP : ∀ r, HasDerivAt
        (fun u => tp4Am e r k + (tp4Am f r 0 * S u 0 k + tp4Am f r 1 * S u 1 k))
        (tp4Am f r 0 * matDeriv 1 S 0 0 k + tp4Am f r 1 * matDeriv 1 S 0 1 k) 0 := fun r =>
      (((hS 0 k).const_mul (tp4Am f r 0)).add ((hS 1 k).const_mul (tp4Am f r 1))).const_add _
    have hL := ((hT m 0).mul (hP 0)).add ((hT m 1).mul (hP 1))
    have hR : HasDerivAt
        (fun u => tp4Cm e m k + (tp4Cm f m 0 * S u 0 k + tp4Cm f m 1 * S u 1 k))
        (tp4Cm f m 0 * matDeriv 1 S 0 0 k + tp4Cm f m 1 * matDeriv 1 S 0 1 k) 0 :=
      (((hS 0 k).const_mul (tp4Cm f m 0)).add ((hS 1 k).const_mul (tp4Cm f m 1))).const_add _
    have hev : (fun u => tp4Cm e m k + (tp4Cm f m 0 * S u 0 k + tp4Cm f m 1 * S u 1 k)) =ᶠ[𝓝 0]
        (fun u => T u m 0 * (tp4Am e 0 k + (tp4Am f 0 0 * S u 0 k + tp4Am f 0 1 * S u 1 k)) +
          T u m 1 * (tp4Am e 1 k + (tp4Am f 1 0 * S u 0 k + tp4Am f 1 1 * S u 1 k))) := by
      filter_upwards [hrel] with u hu
      have h := congrFun (congrFun hu m) k
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_two] at h
      linear_combination -h
    have hEq := (hL.congr_of_eventuallyEq hev).unique hR
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    linear_combination hEq
  have hD1 : matDeriv 1 T 0 * (tp4Am e + tp4Am f * Matrix.of (S 0)) =
      (tp4Cm f - Matrix.of (T 0) * tp4Am f) * matDeriv 1 S 0 := Matrix.ext hderiv
  have hT0t : (Matrix.of (T 0)).transpose = Matrix.of (T 0) := Matrix.ext fun p q => by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hread.self_of_nhds.1 q p
  have hexp : (tp4Cm f).transpose * (tp4Am e + tp4Am f * Matrix.of (S 0)) -
      (tp4Am f).transpose * (tp4Cm e + tp4Cm f * Matrix.of (S 0)) =
      ((tp4Cm f).transpose * tp4Am e - (tp4Am f).transpose * tp4Cm e) +
        ((tp4Cm f).transpose * tp4Am f - (tp4Am f).transpose * tp4Cm f) * Matrix.of (S 0) := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hD2 : (tp4Cm f - Matrix.of (T 0) * tp4Am f).transpose *
      (tp4Am e + tp4Am f * Matrix.of (S 0)) = !![μ, 0; 0, μ] := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hT0t, Matrix.sub_mul, Matrix.mul_assoc,
      hrel.self_of_nhds, hexp, hDA, hDB, Matrix.zero_mul, add_zero]
  have d1 := congrArg Matrix.det hD1
  have d2 := congrArg Matrix.det hD2
  rw [Matrix.det_mul, Matrix.det_mul] at d1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two_of] at d2
  intro h0
  rw [h0, zero_mul] at d1
  have hM : (tp4Cm f - Matrix.of (T 0) * tp4Am f).det ≠ 0 := by
    intro hM0
    rw [hM0, zero_mul] at d2
    exact hμ (mul_self_eq_zero.mp (by linear_combination -d2))
  exact hSdet ((mul_eq_zero.mp d1.symm).resolve_left hM)

/-- The card `T_6_3_tp4_native_det_of_witness`. -/
theorem S_6_3_tp4_native_det_of_witness_v1
    (h1 : T_6_3_tp2_native_coords) :
    T_6_3_tp4_native_det_of_witness := by
  unfold T_6_3_tp4_native_det_of_witness
  intro ι O φ α Q i z a b x w e f U S T hα hW h0U hTd hread
  exact @tp4_native_det_of_witness h1 ι O φ α Q i z a b x w e f U S T hα hW h0U hTd hread

end ProjectiveTwistorEinsteinGerms.Cards
