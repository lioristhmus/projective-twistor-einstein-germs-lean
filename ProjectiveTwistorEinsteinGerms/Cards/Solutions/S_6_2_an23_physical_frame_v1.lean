module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an23_physical_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_cut_jacobi_initial_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_jacobi_column_on_cut
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_hilbert_exterior_at_cut
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_wronskians
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_wronskian_cauchy_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_6_2_an23_physical_frame` (Section 6.2, block AN23)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem s_an23_screen_solution (wr : T_5_3_normalized_jacobi_wronskians)
    (inv : T_5_3_wronskian_cauchy_inverse) (T : ℝ) (hT : 0 < T)
    (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hsym : ∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t)
    (hpair : IsNormalizedScreenJacobiPair T R Y V Z W)
    (j dj : ℂ → Fin 2 → ℂ)
    (hj : ∀ t : ℂ, ‖t‖ < T →
      HasDerivAt j (dj t) t ∧ HasDerivAt dj (-((R t).mulVec (j t))) t)
    (t : ℂ) (ht : ‖t‖ < T) :
    j t = (Y t).mulVec (j 0) + (Z t).mulVec (dj 0) := by
  have cj : ∀ s : ℂ, ‖s‖ < T → ∀ l : Fin 2, HasDerivAt (fun r => j r l) (dj s l) s :=
    fun s hs l => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) l).hasFDerivAt.comp_hasDerivAt s
      (hj s hs).1
  have cdj : ∀ s : ℂ, ‖s‖ < T → ∀ l : Fin 2,
      HasDerivAt (fun r => dj r l) (-((R s).mulVec (j s)) l) s :=
    fun s hs l => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) l).hasFDerivAt.comp_hasDerivAt s
      (hj s hs).2
  have hball : ∀ s : ℂ, s ∈ Metric.ball (0 : ℂ) T ↔ ‖s‖ < T := fun s => by simp
  have const : ∀ (A A' : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ s : ℂ, ‖s‖ < T → ∀ a b, HasDerivAt (fun r => A r a b) (A' s a b) s ∧
        HasDerivAt (fun r => A' r a b) (-(R s * A s) a b) s) →
      ∀ i : Fin 2, (A t 0 i * dj t 0 + A t 1 i * dj t 1 - (A' t 0 i * j t 0 + A' t 1 i * j t 1)) =
        (A 0 0 i * dj 0 0 + A 0 1 i * dj 0 1 - (A' 0 0 i * j 0 0 + A' 0 1 i * j 0 1)) := by
    intro A A' hA i
    let f : ℂ → ℂ := fun r =>
      A r 0 i * dj r 0 + A r 1 i * dj r 1 - (A' r 0 i * j r 0 + A' r 1 i * j r 1)
    have hd : ∀ s : ℂ, ‖s‖ < T → HasDerivAt f 0 s := by
      intro s hs
      have h := (((hA s hs 0 i).1.mul (cdj s hs 0)).add ((hA s hs 1 i).1.mul (cdj s hs 1))).sub
        (((hA s hs 0 i).2.mul (cj s hs 0)).add ((hA s hs 1 i).2.mul (cj s hs 1)))
      convert h using 1
      have hr : R s 1 0 = R s 0 1 := by
        have := congrFun (congrFun (hsym s hs) 0) 1
        simpa [Matrix.transpose_apply] using this
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hr]
      ring
    have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) T) :=
      fun s hs => (hd s ((hball s).1 hs)).differentiableAt.differentiableWithinAt
    have hzero : (Metric.ball (0 : ℂ) T).EqOn (deriv f) 0 :=
      fun s hs => (hd s ((hball s).1 hs)).deriv
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) T).isPreconnected
      hdiff hzero ((hball t).2 ht) ((hball 0).2 (by simpa using hT))
  have hYV : ∀ s : ℂ, ‖s‖ < T → ∀ a b, HasDerivAt (fun r => Y r a b) (V s a b) s ∧
      HasDerivAt (fun r => V r a b) (-(R s * Y s) a b) s :=
    fun s hs a b => ⟨(hpair.2.2.2.2 s hs a b).1, (hpair.2.2.2.2 s hs a b).2.1⟩
  have hZW : ∀ s : ℂ, ‖s‖ < T → ∀ a b, HasDerivAt (fun r => Z r a b) (W s a b) s ∧
      HasDerivAt (fun r => W r a b) (-(R s * Z s) a b) s :=
    fun s hs a b => ⟨(hpair.2.2.2.2 s hs a b).2.2.1, (hpair.2.2.2.2 s hs a b).2.2.2⟩
  obtain ⟨w1, w2, w3⟩ := wr T R Y V Z W hT hsym hpair t ht
  obtain ⟨hY0, hV0, hZ0, hW0, -⟩ := hpair
  have hb : (Y t).transpose.mulVec (dj t) - (V t).transpose.mulVec (j t) = dj 0 := by
    funext i
    have h := const Y V hYV i
    rw [hY0, hV0] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, Pi.sub_apply]
    rw [h]
    fin_cases i <;> simp [Matrix.one_apply]
  have ha : (Z t).transpose.mulVec (dj t) - (W t).transpose.mulVec (j t) = -(j 0) := by
    funext i
    have h := const Z W hZW i
    rw [hZ0, hW0] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, Pi.sub_apply,
      Pi.neg_apply]
    rw [h]
    fin_cases i <;> simp [Matrix.one_apply]
  exact (inv (Y t) (V t) (Z t) (W t) w1 w2 w3 (j t) (dj t) (j 0) (dj 0) hb ha).1

private theorem s_an23_gram_pair (H g : Matrix Index Index ℂ)
    (hgram : H.transpose * g * H =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0))
    (x y : Point) :
    metricPair g (H.mulVec x) (H.mulVec y) =
      x (0, 0) * y (0, 1) + x (0, 1) * y (0, 0) + x (1, 0) * y (1, 0) + x (1, 1) * y (1, 1) := by
  have h : metricPair g (H.mulVec x) (H.mulVec y) =
      dotProduct x ((H.transpose * g * H).mulVec y) := by
    unfold metricPair
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, hgram]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Equiv.swap_apply_def]
  ring

private theorem s_an23_frame_coord (H : Matrix Index Index ℂ) (hH : H.det ≠ 0) (x : Point)
    (h01 : (H⁻¹.mulVec x) (0, 1) = 0) (h10 : (H⁻¹.mulVec x) (1, 0) = 0)
    (h11 : (H⁻¹.mulVec x) (1, 1) = 0) :
    x = (H⁻¹.mulVec x) (0, 0) • H.col (0, 0) := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  have hx : x = H.mulVec (H⁻¹.mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu, Matrix.one_mulVec]
  have hc : H⁻¹.mulVec x = (H⁻¹.mulVec x) (0, 0) • Pi.single ((0, 0) : Index) (1 : ℂ) := by
    funext i
    rcases i with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [h01, h10, h11]
  conv_lhs => rw [hx, hc]
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]

private theorem s_an23_frame (α : (Fin 5 → ℂ) →ₗ[ℂ] ℂ) (p dk : (Fin 5 → ℂ) →ₗ[ℂ] Point)
    (Γk : Point →ₗ[ℂ] Point) (H g : Matrix Index Index ℂ) (hH : H.det ≠ 0)
    (hgram : H.transpose * g * H =
      Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0))
    (hcon : ∀ v, α v = 0 → metricPair g (H.col (0, 0)) (p v) = 0 ∧
      metricPair g (H.col (0, 0)) (dk v + Γk (p v)) = 0)
    (hhyp : ∀ v (c : ℂ), p v = c • H.col (0, 0) → c = 0)
    (hdir : ∀ v (c : ℂ), p v = 0 → dk v = c • H.col (0, 0) → v = 0)
    (ω : (Fin 5 → ℂ) → (Fin 5 → ℂ) → ℂ)
    (hω : ∀ v u, α v = 0 → α u = 0 →
      ω v u = metricPair g (dk v + Γk (p v)) (p u) - metricPair g (dk u + Γk (p u)) (p v)) :
    ∃ e f : Fin 2 → (Fin 5 → ℂ), ∀ k l : Fin 2,
      α (e k) = 0 ∧ α (f k) = 0 ∧
      (fun j : Fin 2 => (H⁻¹.mulVec (p (f k))) (1, j)) = Pi.single k 1 ∧
      (fun j : Fin 2 => (H⁻¹.mulVec (dk (f k) + Γk (p (f k)))) (1, j)) = 0 ∧
      (fun j : Fin 2 => (H⁻¹.mulVec (p (e k))) (1, j)) = 0 ∧
      (fun j : Fin 2 => (H⁻¹.mulVec (dk (e k) + Γk (p (e k)))) (1, j)) = -Pi.single k 1 ∧
      ω (e k) (e l) = 0 ∧ ω (f k) (f l) = 0 ∧
      ω (e k) (f l) = if k = l then -1 else 0 := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  have hx : ∀ x : Point, x = H.mulVec (H⁻¹.mulVec x) := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu, Matrix.one_mulVec]
  have hcol : H.col (0, 0) = H.mulVec (Pi.single ((0, 0) : Index) (1 : ℂ)) := by
    rw [Matrix.mulVec_single_one]
  have hk : ∀ x : Point, metricPair g (H.col (0, 0)) x = (H⁻¹.mulVec x) (0, 1) := by
    intro x
    conv_lhs => rw [hcol, hx x]
    rw [s_an23_gram_pair H g hgram]
    simp
  let scr : Point →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi fun j : Fin 2 =>
      (LinearMap.proj ((1, j) : Index)).comp (Matrix.mulVecLin H⁻¹)
  have hscr : ∀ x j, scr x j = (H⁻¹.mulVec x) (1, j) := fun _ _ => rfl
  let n : (Fin 5 → ℂ) →ₗ[ℂ] Point := dk + Γk.comp p
  have hn : ∀ v, n v = dk v + Γk (p v) := fun _ => rfl
  let Φ : (Fin 5 → ℂ) →ₗ[ℂ] ℂ × (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    α.prod ((scr.comp p).prod (scr.comp n))
  have hΦ : ∀ v, Φ v = (α v, scr (p v), scr (n v)) := fun _ => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hΦ] at hv
    simp only [Prod.mk_eq_zero] at hv
    obtain ⟨hα, hA, hB⟩ := hv
    obtain ⟨hp, hnv⟩ := hcon v hα
    rw [hk] at hp hnv
    have hA0 : ∀ j, (H⁻¹.mulVec (p v)) (1, j) = 0 := fun j => by
      rw [← hscr]; exact congrFun hA j
    have hpk := s_an23_frame_coord H hH (p v) hp (hA0 0) (hA0 1)
    have hp0 : p v = 0 := by
      rw [hpk, hhyp v _ hpk, zero_smul]
    have hB0 : ∀ j, (H⁻¹.mulVec (dk v)) (1, j) = 0 := fun j => by
      have := congrFun hB j
      rw [hscr, hn, hp0, map_zero, add_zero] at this
      exact this
    rw [hp0, map_zero, add_zero] at hnv
    exact hdir v _ hp0 (s_an23_frame_coord H hH (dk v) hnv (hB0 0) (hB0 1))
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  choose pre hpre using hsurj
  let f : Fin 2 → (Fin 5 → ℂ) := fun k => pre (0, Pi.single k 1, 0)
  let e : Fin 2 → (Fin 5 → ℂ) := fun k => pre (0, 0, -Pi.single k 1)
  have hf : ∀ k, α (f k) = 0 ∧ scr (p (f k)) = Pi.single k 1 ∧ scr (n (f k)) = 0 := by
    intro k
    have h := hpre (0, Pi.single k 1, 0)
    rw [hΦ] at h
    simp only [Prod.mk.injEq] at h
    exact h
  have he : ∀ k, α (e k) = 0 ∧ scr (p (e k)) = 0 ∧ scr (n (e k)) = -Pi.single k 1 := by
    intro k
    have h := hpre (0, 0, -Pi.single k 1)
    rw [hΦ] at h
    simp only [Prod.mk.injEq] at h
    exact h
  have hpair : ∀ v u, α v = 0 → α u = 0 →
      metricPair g (n v) (p u) = ∑ j : Fin 2, scr (n v) j * scr (p u) j := by
    intro v u hv hu'
    have h1 := (hcon v hv).2
    have h2 := (hcon u hu').1
    rw [hk] at h1 h2
    rw [← hn] at h1
    have hg := s_an23_gram_pair H g hgram (H⁻¹.mulVec (n v)) (H⁻¹.mulVec (p u))
    rw [← hx, ← hx] at hg
    rw [hg, h1, h2, Fin.sum_univ_two]
    simp only [hscr]
    ring
  have hωs : ∀ v u, α v = 0 → α u = 0 →
      ω v u = ∑ j : Fin 2, scr (n v) j * scr (p u) j -
        ∑ j : Fin 2, scr (n u) j * scr (p v) j := by
    intro v u hv hu'
    rw [hω v u hv hu', ← hn, ← hn, hpair v u hv hu', hpair u v hu' hv]
  refine ⟨e, f, fun k l => ⟨(he k).1, (hf k).1, (hf k).2.1, (hf k).2.2, (he k).2.1,
    (he k).2.2, ?_, ?_, ?_⟩⟩
  · rw [hωs _ _ (he k).1 (he l).1, (he k).2.1, (he l).2.1]
    simp
  · rw [hωs _ _ (hf k).1 (hf l).1, (hf k).2.2, (hf l).2.2]
    simp
  · rw [hωs _ _ (he k).1 (hf l).1, (he k).2.2, (hf l).2.1, (hf l).2.2, (he k).2.1]
    fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_two]

private theorem s_an23_p1Other_ne (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> decide

private theorem s_an23_hitBase_hat (c : Bool × Bool) (v : Fin 5 → ℂ) :
    hitBase c v (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

private theorem s_an23_hitBase_hyp (c : Bool × Bool) (v : Fin 5 → ℂ) (a : ℂ) (k : Point)
    (hk : k (p1Hat c.1, p1Hat c.2) ≠ 0) (h : hitBase c v = a • k) : a = 0 := by
  have h1 := congrFun h (p1Hat c.1, p1Hat c.2)
  rw [s_an23_hitBase_hat, Pi.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right hk

private theorem s_an23_hitBase_zero (c : Bool × Bool) (v : Fin 5 → ℂ) (h : hitBase c v = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  have n1 := s_an23_p1Other_ne c.1
  have n2 := s_an23_p1Other_ne c.2
  have h0 := congrFun h (p1Other c.1, p1Hat c.2)
  have h1 := congrFun h (p1Hat c.1, p1Other c.2)
  have h2 := congrFun h (p1Other c.1, p1Other c.2)
  simp [hitBase, n1, n2, n1.symm] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem s_an23_hitBase_line (c : Bool × Bool) (w v : Fin 5 → ℂ) (hv : hitBase c v = 0)
    (s : ℂ) : hitBase c (w + s • v) = hitBase c w := by
  obtain ⟨h0, h1, h2⟩ := s_an23_hitBase_zero c v hv
  funext q
  simp only [hitBase, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2, mul_zero, add_zero]

private theorem s_an23_spinor_line (a : Bool) (ζ dζ : ℂ) (s₁ : SpinIndex) :
    HasDerivAt (fun s : ℂ => p1Spinor a (ζ + s * dζ) s₁)
      (if s₁ = p1Hat a then 0 else dζ) 0 := by
  unfold p1Spinor
  by_cases h : s₁ = p1Hat a
  · simp only [h]
    simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  · simp only [h]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const dζ).const_add ζ

private theorem s_an23_canonDir_dir (F : Point → Matrix Index Index ℂ) (c : Bool × Bool)
    (w v : Fin 5 → ℂ) (hv : hitBase c v = 0) (hd : DifferentiableAt ℂ (canonDir F c) w)
    (hF : (F (hitBase c w)).det ≠ 0) (a : ℂ)
    (h : fderiv ℂ (canonDir F c) w v = a • canonDir F c w) : v = 0 := by
  obtain ⟨h0, h1, h2⟩ := s_an23_hitBase_zero c v hv
  let M := F (hitBase c w)
  let N' : Point := fun q =>
    (if q.1 = p1Hat c.1 then 0 else v 3) * p1Spinor c.2 (w 4) q.2 +
      p1Spinor c.1 (w 3) q.1 * (if q.2 = p1Hat c.2 then 0 else v 4)
  have hline : ∀ s : ℂ, canonDir F c (w + s • v) =
      M.mulVec (nullDir c (w 3 + s * v 3, w 4 + s * v 4)) := by
    intro s
    unfold canonDir
    rw [s_an23_hitBase_line c w v hv s]
    simp [hitDir, smul_eq_mul]
    rfl
  have hL : HasDerivAt (fun s : ℂ => w + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hd' : HasFDerivAt (canonDir F c) (fderiv ℂ (canonDir F c) w) (w + (0 : ℂ) • v) := by
    simpa using hd.hasFDerivAt
  have hcomp : ∀ p : Index, (fderiv ℂ (canonDir F c) w v) p = (M.mulVec N') p := by
    intro p
    have hcd : HasFDerivAt (fun x => canonDir F c x p)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp
          (fderiv ℂ (canonDir F c) w)) (w + (0 : ℂ) • v) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).hasFDerivAt.comp
        (w + (0 : ℂ) • v) hd'
    have hA0 := hcd.comp_hasDerivAt (0 : ℂ) hL
    have hA : HasDerivAt (fun s : ℂ => canonDir F c (w + s • v) p)
        ((fderiv ℂ (canonDir F c) w v) p) 0 := hA0
    have hB : HasDerivAt (fun s : ℂ => canonDir F c (w + s • v) p) ((M.mulVec N') p) 0 := by
      have hfun : (fun s : ℂ => canonDir F c (w + s • v) p) = fun s => ∑ q : Index,
          M p q * (p1Spinor c.1 (w 3 + s * v 3) q.1 * p1Spinor c.2 (w 4 + s * v 4) q.2) := by
        funext s
        rw [hline s]
        rfl
      rw [hfun]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℂ))
        (A := fun q s => M p q *
          (p1Spinor c.1 (w 3 + s * v 3) q.1 * p1Spinor c.2 (w 4 + s * v 4) q.2))
        (fun q _ => (((s_an23_spinor_line c.1 (w 3) (v 3) q.1).mul
          (s_an23_spinor_line c.2 (w 4) (v 4) q.2)).const_mul (M p q)))
      convert hsum using 1
      simp [N', Matrix.mulVec, dotProduct]
    exact hA.unique hB
  have hdk : fderiv ℂ (canonDir F c) w v = M.mulVec N' := funext hcomp
  have hk : canonDir F c w = M.mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hdk, hk, ← Matrix.mulVec_smul] at h
  have hN : N' = a • nullDir c (w 3, w 4) := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hF
    have := congrArg (fun x => M⁻¹.mulVec x) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu] using this
  have n1 := s_an23_p1Other_ne c.1
  have n2 := s_an23_p1Other_ne c.2
  have ehh := congrFun hN (p1Hat c.1, p1Hat c.2)
  have eoh := congrFun hN (p1Other c.1, p1Hat c.2)
  have eho := congrFun hN (p1Hat c.1, p1Other c.2)
  simp [N', nullDir, p1Spinor, n1, n2] at ehh eoh eho
  have ha : a = 0 := by simpa using ehh.symm
  subst ha
  have e3 : v 3 = 0 := by simpa using eoh
  have e4 : v 4 = 0 := by simpa using eho
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact e3
  · exact e4

private def s_an23HitBaseCLM (c : Bool × Bool) : (Fin 5 → ℂ) →L[ℂ] Point :=
  ContinuousLinearMap.pi fun q => hitCoordCLM c q

private theorem s_an23_hitBaseCLM_apply (c : Bool × Bool) (v : Fin 5 → ℂ) :
    s_an23HitBaseCLM c v = hitBase c v := by
  funext q
  simp only [s_an23HitBaseCLM, ContinuousLinearMap.pi_apply, hitCoordCLM, hitBase]
  split_ifs <;> simp

private def s_an23Chr (g : MetricField) (x μ : Point) : Point →ₗ[ℂ] Point :=
  Matrix.mulVecLin (Matrix.of fun m a => ∑ b : Index,
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m * μ b)

private theorem s_an23_chr_apply (g : MetricField) (x μ v : Point) :
    s_an23Chr g x μ v = christoffelAction g x v μ := by
  funext m
  simp only [s_an23Chr, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    christoffelAction, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private def s_an23Pos (γ : Point → Point → ℂ → Point) (F : Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (w₀ : Fin 5 → ℂ) (H : ℂ → Matrix Index Index ℂ) (t : ℂ) :
    (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  (LinearMap.pi fun j : Fin 2 =>
      (LinearMap.proj ((1, j) : Index)).comp (Matrix.mulVecLin (H t)⁻¹)).comp
    ((fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
        (hitBase c w₀, canonDir F c w₀, t)).toLinearMap.comp
      ((s_an23HitBaseCLM c).prod ((fderiv ℂ (canonDir F c) w₀).prod
        (0 : (Fin 5 → ℂ) →L[ℂ] ℂ))).toLinearMap)

private theorem s_an23_pos_apply (γ : Point → Point → ℂ → Point) (F : Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (w₀ : Fin 5 → ℂ) (H : ℂ → Matrix Index Index ℂ) (t : ℂ)
    (v : Fin 5 → ℂ) :
    s_an23Pos γ F c w₀ H t v = cauchyScreenCoordinate (H t)
      (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
        (hitBase c w₀, canonDir F c w₀, t) (hitBase c v, fderiv ℂ (canonDir F c) w₀ v, 0)) := by
  rw [← s_an23_hitBaseCLM_apply c v]
  rfl

theorem S_6_2_an23_physical_frame_v1
    (ci : T_5_3_cut_jacobi_initial_data)
    (col : T_5_3_screen_jacobi_column_on_cut)
    (ext : T_5_3_hilbert_exterior_at_cut)
    (wr : T_5_3_normalized_jacobi_wronskians)
    (inv : T_5_3_wronskian_cauchy_inverse)
    (sym : T_5_3_screen_tidal_symmetric) :
    T_6_2_an23_physical_frame := by
  intro ι g F γ ρ R K T hflow e i w₀ hw hd hk00 hF H hH T' hT' hT'T Y V Z W hpair
  have hT0 : 0 < T := lt_of_lt_of_le hT' hT'T
  have hH0 := hH 0 (by simpa using hT0)
  have hci := fun v (hv : hilbertForm g F e i w₀ v = 0) =>
    ci g F γ ρ R K T hflow e i w₀ v hw hd hv H hH
  have hη0 : γ (hitBase (e i) w₀) (canonDir F (e i) w₀) 0 = hitBase (e i) w₀ ∧
      deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) 0 = canonDir F (e i) w₀ := by
    obtain ⟨h1, h2, -⟩ := hci 0 (by simp)
    exact ⟨h1, h2⟩
  have hcolk : (H 0).col (0, 0) = canonDir F (e i) w₀ := by rw [hH0.1, hη0.2]
  have hgram : (H 0).transpose * g (hitBase (e i) w₀) * H 0 =
      Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) := by
    have := hH0.2.2.1
    rwa [hη0.1] at this
  obtain ⟨ef, fr, hfr⟩ := s_an23_frame (hilbertForm g F e i w₀).toLinearMap
    (s_an23HitBaseCLM (e i)).toLinearMap (fderiv ℂ (canonDir F (e i)) w₀).toLinearMap
    (s_an23Chr g (hitBase (e i) w₀) (canonDir F (e i) w₀))
    (H 0) (g (hitBase (e i) w₀)) hH0.2.1 hgram
    (by
      intro v hv
      obtain ⟨-, -, -, -, h5, h6⟩ := hci v hv
      rw [hcolk]
      simp only [ContinuousLinearMap.coe_coe, s_an23_hitBaseCLM_apply, s_an23_chr_apply]
      exact ⟨h5, h6⟩)
    (by
      intro v a h
      simp only [ContinuousLinearMap.coe_coe, s_an23_hitBaseCLM_apply, hcolk] at h
      exact s_an23_hitBase_hyp (e i) v a _ hk00 h)
    (by
      intro v a hv h
      simp only [ContinuousLinearMap.coe_coe, s_an23_hitBaseCLM_apply, hcolk] at hv h
      exact s_an23_canonDir_dir F (e i) w₀ v hv hd hF a h)
    (fun v u => formDeriv (hilbertForm g F e i) w₀ v u)
    (by
      intro v u _ _
      simp only [ContinuousLinearMap.coe_coe, s_an23_hitBaseCLM_apply, s_an23_chr_apply]
      exact ext g F γ ρ R K T hflow e i w₀ hw hd v u)
  have hsol : ∀ v, hilbertForm g F e i w₀ v = 0 → ∀ t : ℂ, ‖t‖ < T' →
      s_an23Pos γ F (e i) w₀ H t v =
        (Y t).mulVec (fun m => ((H 0)⁻¹.mulVec (s_an23HitBaseCLM (e i) v)) (1, m)) +
        (Z t).mulVec (fun m => ((H 0)⁻¹.mulVec (fderiv ℂ (canonDir F (e i)) w₀ v +
          s_an23Chr g (hitBase (e i) w₀) (canonDir F (e i) w₀) (s_an23HitBaseCLM (e i) v))) (1, m)) := by
    intro v hv t ht
    obtain ⟨hj0, hdj0, hode⟩ := col g F γ ρ R K T hflow e i w₀ v hw hd hv H hH
    have hsymR : ∀ s : ℂ, ‖s‖ < T' →
        (opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s)
          (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) s)
          (fun l => (H s).col (1, l))).transpose =
        opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s)
          (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) s) (fun l => (H s).col (1, l)) := by
      intro s hs
      have hs' : ‖s‖ < T := lt_of_lt_of_le hs hT'T
      have hbR : ‖hitBase (e i) w₀‖ < R := hw.1
      have hkK : ‖canonDir F (e i) w₀‖ < K :=
        hflow.2.2.2.2.2.2.2.1 (e i) (hitBase (e i) w₀) (hitDir w₀) hbR hw.2.1 hw.2.2
      have hηρ : ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s‖ < ρ :=
        hflow.2.2.2.2.2.2.2.2.1 (hitBase (e i) w₀) (canonDir F (e i) w₀) s hbR hkK hs'
      have hmet := hflow.2.2.2.2.1 _ hηρ
      have hev : ∀ᶠ y in 𝓝 (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s),
          ∀ a b, g y a b = g y b a := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hηρ)] with y hy
        exact (hflow.2.2.2.2.1 y (mem_ball_zero_iff.mp hy)).2.1
      exact sym g _ _ _ hmet.1 hmet.2.2 hev
    have h := s_an23_screen_solution wr inv T' hT' _ Y V Z W hsymR hpair
      (fun s => cauchyScreenCoordinate (H s)
        (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, s)
          (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0)))
      (fun s => cauchyScreenCoordinate (H s)
        (fderiv ℂ (fun a : Point × Point × ℂ => deriv (γ a.1 a.2.1) a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, s)
          (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0) +
          christoffelAction g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s)
            (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, s)
              (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0)) (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) s)))
      (fun s hs => hode s (lt_of_lt_of_le hs hT'T)) t ht
    have hj0' : cauchyScreenCoordinate (H 0) (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, 0) (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0)) =
        fun m => ((H 0)⁻¹.mulVec (hitBase (e i) v)) (1, m) := hj0
    have hdj0' : cauchyScreenCoordinate (H 0) (fderiv ℂ (fun a : Point × Point × ℂ => deriv (γ a.1 a.2.1) a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, 0) (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0) +
        christoffelAction g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) 0) (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2) (hitBase (e i) w₀, canonDir F (e i) w₀, 0) (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, 0)) (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) 0)) =
        fun m => ((H 0)⁻¹.mulVec (fderiv ℂ (canonDir F (e i)) w₀ v +
          christoffelAction g (hitBase (e i) w₀) (hitBase (e i) v) (canonDir F (e i) w₀))) (1, m) := hdj0
    beta_reduce at h
    rw [s_an23_pos_apply, h, hj0', hdj0', s_an23_hitBaseCLM_apply, s_an23_chr_apply]
  refine ⟨ef, fr, fun k' l => ?_⟩
  obtain ⟨he1, hf1, hfp, hfn, hep, hen, h00, h11, h01⟩ := hfr k' l
  simp only [ContinuousLinearMap.coe_coe] at he1 hf1 hfp hfn hep hen
  refine ⟨he1, hf1, h00, h11, h01, fun t ht => ⟨?_, ?_⟩⟩
  · rw [← s_an23_pos_apply, hsol _ hf1 t ht, hfp, hfn]
    ext m
    simp
  · rw [← s_an23_pos_apply, hsol _ he1 t ht, hep, hen]
    ext m
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end ProjectiveTwistorEinsteinGerms.Cards
