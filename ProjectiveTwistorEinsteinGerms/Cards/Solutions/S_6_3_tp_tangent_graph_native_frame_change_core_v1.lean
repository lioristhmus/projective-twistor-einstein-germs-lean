module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_tangent_graph_native_frame_change_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp2_native_coords
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology BigOperators

/-- `formDeriv` is additive in its first vector. -/
private theorem tp2_formDeriv_add (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x v v' w : P9Pt) :
    formDeriv α x (v + v') w = formDeriv α x v w + formDeriv α x v' w := by
  unfold formDeriv
  rw [map_add, map_add]
  show fderiv ℂ α x v w + fderiv ℂ α x v' w - (fderiv ℂ α x w v + fderiv ℂ α x w v') = _
  ring

/-- `formDeriv` is homogeneous in its first vector. -/
private theorem tp2_formDeriv_smul (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x v w : P9Pt) (c : ℂ) :
    formDeriv α x (c • v) w = c * formDeriv α x v w := by
  unfold formDeriv
  rw [map_smul, map_smul]
  show c * fderiv ℂ α x v w - c * fderiv ℂ α x w v = _
  ring

/-- The contact form of the flat model in coordinates. -/
private theorem tp2_k5AlphaCLM_apply (z v : P9Pt) : k5AlphaCLM z v = v 0 + z 2 * v 1 + z 3 * v 4 :=
  rfl

/-- **(P2), core form.** A witness graph `S` in a frame `(e, f)` of the contact plane and a
graph `T` in the native Darboux frame along the same ray are related on the common domain by a
constant frame change `T (A + B S) = C + D S` with `A + B S` invertible. On the native side
only the symmetry of `T` and the span clause of the tangent-sky graph are used. -/
private theorem tp_tangent_graph_native_frame_change_core (tp2_native_coords : T_6_3_tp2_native_coords) {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {i : ι} {z : P9Pt} {a b : Bool}
    {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → P9Pt} {U V : Set ℂ}
    {S T : ℂ → Fin 2 → Fin 2 → ℂ}
    (hα : α i z = k5AlphaCLM z)
    (hW : IsTangentSkyGraph O φ α Q i z a b x w e f U S)
    (hTsym : ∀ u ∈ V, ∀ k l, T u k l = T u l k)
    (hTspan : ∀ u ∈ V, ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℂ, ∀ u ∈ U ∩ V,
      IsUnit (A + B * Matrix.of (S u)).det ∧
        Matrix.of (T u) * (A + B * Matrix.of (S u)) = C + D * Matrix.of (S u) := by
  obtain ⟨hker, ⟨μ, hμ, hform⟩, -, -, -, -, hpt⟩ := hW
  refine ⟨!![e 0 2, e 1 2; e 0 4, e 1 4], !![f 0 2, f 1 2; f 0 4, f 1 4],
    !![e 0 1, e 1 1; -e 0 3, -e 1 3], !![f 0 1, f 1 1; -f 0 3, -f 1 3], fun u hu => ?_⟩
  obtain ⟨-, -, hSsym, -, hgen, -⟩ := hpt u hu.1
  have hSt : (Matrix.of (S u)).transpose = Matrix.of (S u) := Matrix.ext fun p q => by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hSsym q p
  have hTt : (Matrix.of (T u)).transpose = Matrix.of (T u) := Matrix.ext fun p q => by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact hTsym u hu.2 q p
  -- the native coordinates of each witness graph vector
  have key : ∀ k : Fin 2,
      e k 1 + (S u k 0 * f 0 1 + S u k 1 * f 1 1) =
          (e k 2 + (S u k 0 * f 0 2 + S u k 1 * f 1 2)) * T u 0 0 +
            (e k 4 + (S u k 0 * f 0 4 + S u k 1 * f 1 4)) * T u 1 0 ∧
        -(e k 3 + (S u k 0 * f 0 3 + S u k 1 * f 1 3)) =
          (e k 2 + (S u k 0 * f 0 2 + S u k 1 * f 1 2)) * T u 0 1 +
            (e k 4 + (S u k 0 * f 0 4 + S u k 1 * f 1 4)) * T u 1 1 := by
    intro k
    obtain ⟨t, ht⟩ := hgen k
    obtain ⟨c, hc⟩ := hTspan u hu.2 t
    obtain ⟨n2, n4, n1, n3⟩ := tp2_native_coords z c (T u) _ (ht.symm.trans hc)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two] at n1 n2 n3 n4
    exact ⟨by linear_combination n1 - T u 0 0 * n2 - T u 1 0 * n4,
      by linear_combination -n3 - T u 0 1 * n2 - T u 1 1 * n4⟩
  -- kernel equations of the witness frame
  have hkerc : ∀ k : Fin 2, e k 0 + z 2 * e k 1 + z 3 * e k 4 = 0 ∧
      f k 0 + z 2 * f k 1 + z 3 * f k 4 = 0 := by
    intro k
    obtain ⟨h1, h2⟩ := hker k
    rw [hα, tp2_k5AlphaCLM_apply] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  have w00 : formDeriv (α i) z (e 0) (f 0) = μ := by simpa using (hform 0 0).2.2
  have w10 : formDeriv (α i) z (e 1) (f 0) = 0 := by simpa using (hform 1 0).2.2
  have w01 : formDeriv (α i) z (e 0) (f 1) = 0 := by simpa using (hform 0 1).2.2
  have w11 : formDeriv (α i) z (e 1) (f 1) = μ := by simpa using (hform 1 1).2.2
  have hzero : ∀ y : P9Pt, formDeriv (α i) z 0 y = 0 := by
    intro y
    have h := tp2_formDeriv_smul (α i) z 0 y 0
    rw [zero_smul, zero_mul] at h
    exact h
  rw [← hSt]
  refine ⟨isUnit_iff_ne_zero.mpr ?_, ?_⟩
  · intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hc0
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at e0 e1
    obtain ⟨t0, ht0⟩ := hgen 0
    obtain ⟨t1, ht1⟩ := hgen 1
    obtain ⟨d, hd⟩ := hTspan u hu.2 (c 0 • t0 + c 1 • t1)
    rw [map_add, map_smul, map_smul, ht0, ht1] at hd
    obtain ⟨n2, n4, n1, n3⟩ := tp2_native_coords z d (T u) _ hd
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two] at n1 n2 n3 n4
    obtain ⟨ke0, kf0⟩ := hkerc 0
    obtain ⟨ke1, kf1⟩ := hkerc 1
    have v1 : (c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l)) 1 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      linear_combination n1 + T u 0 0 * (e0 - n2) + T u 1 0 * (e1 - n4)
    have v2 : (c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l)) 2 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      linear_combination e0
    have v3 : (c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l)) 3 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      linear_combination n3 - T u 0 1 * (e0 - n2) - T u 1 1 * (e1 - n4)
    have v4 : (c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l)) 4 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      linear_combination e1
    have v0 : (c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l)) 0 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      linear_combination c 0 * (ke0 + S u 0 0 * kf0 + S u 0 1 * kf1) +
        c 1 * (ke1 + S u 1 0 * kf0 + S u 1 1 * kf1) -
        z 2 * (n1 + T u 0 0 * (e0 - n2) + T u 1 0 * (e1 - n4)) - z 3 * e1
    have hv : c 0 • (e 0 + ∑ l, S u 0 l • f l) + c 1 • (e 1 + ∑ l, S u 1 l • f l) = 0 := by
      funext n
      fin_cases n
      · exact v0
      · exact v1
      · exact v2
      · exact v3
      · exact v4
    have g0 := hzero (f 0)
    have g1 := hzero (f 1)
    rw [← hv] at g0 g1
    simp only [Fin.sum_univ_two, tp2_formDeriv_add, tp2_formDeriv_smul, w00, w10, w01, w11,
      (hform 0 0).2.1, (hform 1 0).2.1, (hform 0 1).2.1, (hform 1 1).2.1] at g0 g1
    have a0 : c 0 * μ = 0 := by linear_combination g0
    have a1 : c 1 * μ = 0 := by linear_combination g1
    funext k
    fin_cases k
    · exact (mul_eq_zero.mp a0).resolve_right hμ
    · exact (mul_eq_zero.mp a1).resolve_right hμ
  · rw [← hTt]
    have hent : ∀ m k, ((Matrix.of (T u)).transpose * (!![e 0 2, e 1 2; e 0 4, e 1 4] +
        !![f 0 2, f 1 2; f 0 4, f 1 4] * (Matrix.of (S u)).transpose)) m k =
        (!![e 0 1, e 1 1; -e 0 3, -e 1 3] + !![f 0 1, f 1 1; -f 0 3, -f 1 3] *
          (Matrix.of (S u)).transpose) m k := by
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val, Fin.sum_univ_two]
      exact ⟨⟨by linear_combination -(key 0).1, by linear_combination -(key 1).1⟩,
        ⟨by linear_combination -(key 0).2, by linear_combination -(key 1).2⟩⟩
    exact Matrix.ext hent

/-- The card `T_6_3_tp_tangent_graph_native_frame_change_core`. -/
theorem S_6_3_tp_tangent_graph_native_frame_change_core_v1
    (h1 : T_6_3_tp2_native_coords) :
    T_6_3_tp_tangent_graph_native_frame_change_core := by
  unfold T_6_3_tp_tangent_graph_native_frame_change_core
  intro ι O φ α Q i z a b x w e f U V S T hα hW hTsym hTspan
  exact @tp_tangent_graph_native_frame_change_core h1 ι O φ α Q i z a b x w e f U V S T hα hW hTsym hTspan

end ProjectiveTwistorEinsteinGerms.Cards
