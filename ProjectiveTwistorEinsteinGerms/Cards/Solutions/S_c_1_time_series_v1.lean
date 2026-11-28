module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_time_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_time_series_v1.P0 (y : C1Pt) (s : ℂ) :
    c1AtTime 0 (y + s • (Pi.single 0 1 : C1Pt)) = c1AtTime 0 y := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp [c1AtTime, hj]

theorem S_c_1_time_series_v1.Pa (y : C1Pt) (s : ℂ) (a : Fin 4) (ha : a ≠ 0) :
    c1AtTime 0 (y + s • (Pi.single a 1 : C1Pt)) = c1AtTime 0 y + s • (Pi.single a 1 : C1Pt) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime, ha]
  · simp [c1AtTime, hj]

theorem S_c_1_time_series_v1.e0_eval (y : C1Pt) (s : ℂ) :
    (y + s • (Pi.single 0 1 : C1Pt)) 0 = y 0 + s := by
  simp

theorem S_c_1_time_series_v1.ea_eval (y : C1Pt) (s : ℂ) (a : Fin 4) (ha : a ≠ 0) :
    (y + s • (Pi.single a 1 : C1Pt)) 0 = y 0 := by
  simp [ha]

theorem S_c_1_time_series_v1.P_norm (y : C1Pt) : ‖c1AtTime 0 y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp only [c1AtTime, Function.update_of_ne hj]
    exact norm_le_pi_norm y j

theorem S_c_1_time_series_v1.P_mem (ρ : ℝ) (y : C1Pt) (hy : y ∈ c1Polydisc ρ) :
    c1AtTime 0 y ∈ c1Polydisc ρ :=
  mem_ball_zero_iff.mpr ((S_c_1_time_series_v1.P_norm y).trans_lt (mem_ball_zero_iff.mp hy))

theorem S_c_1_time_series_v1.P_diff (y : C1Pt) : DifferentiableAt ℂ (c1AtTime 0) y := by
  have h : (c1AtTime 0 : C1Pt → C1Pt) = fun z => z + (0 - z 0) • (Pi.single 0 1 : C1Pt) := by
    funext z j
    by_cases hj : j = 0
    · subst hj
      simp [c1AtTime]
    · simp [c1AtTime, hj]
  rw [h]
  exact differentiableAt_fun_id.fun_add
    (((differentiableAt_const (0 : ℂ)).fun_sub (differentiableAt_apply (𝕜 := ℂ) 0 y)).smul_const _)

theorem S_c_1_time_series_v1.F_diff (G : C1Pt → ℂ) (α : ℂ) (k : ℕ) (y : C1Pt)
    (hG : DifferentiableAt ℂ G (c1AtTime 0 y)) :
    DifferentiableAt ℂ (fun z => α * z 0 ^ k * G (c1AtTime 0 z)) y :=
  (((differentiableAt_apply (𝕜 := ℂ) 0 y).fun_pow k).const_mul α).fun_mul
    (hG.comp y (S_c_1_time_series_v1.P_diff y))

theorem S_c_1_time_series_v1.line (F : C1Pt → ℂ) (y : C1Pt) (i : Fin 4)
    (hF : DifferentiableAt ℂ F y) :
    HasDerivAt (fun s : ℂ => F (y + s • (Pi.single i 1 : C1Pt))) (c1D i F y) 0 := by
  have hg : HasDerivAt (fun s : ℂ => y + s • (Pi.single i 1 : C1Pt))
      ((1 : ℂ) • (Pi.single i 1 : C1Pt)) 0 :=
    ((hasDerivAt_id' (x := (0 : ℂ))).smul_const _).const_add y
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [one_smul] at h
  exact h

theorem S_c_1_time_series_v1.M0 (G : C1Pt → ℂ) (α : ℂ) (k : ℕ) (y : C1Pt)
    (hG : DifferentiableAt ℂ G (c1AtTime 0 y)) :
    c1D 0 (fun z => α * z 0 ^ k * G (c1AtTime 0 z)) y =
      α * (k : ℂ) * y 0 ^ (k - 1) * G (c1AtTime 0 y) := by
  have hl := S_c_1_time_series_v1.line _ y 0 (S_c_1_time_series_v1.F_diff G α k y hG)
  have hd : HasDerivAt (fun s : ℂ => α * (y 0 + s) ^ k * G (c1AtTime 0 y))
      (α * ((k : ℂ) * (y 0 + 0) ^ (k - 1) * 1) * G (c1AtTime 0 y)) 0 :=
    ((((hasDerivAt_id' (x := (0 : ℂ))).const_add (y 0)).fun_pow k).const_mul α).mul_const _
  have hd' : HasDerivAt (fun s : ℂ => α * (y + s • (Pi.single 0 1 : C1Pt)) 0 ^ k *
      G (c1AtTime 0 (y + s • (Pi.single 0 1 : C1Pt))))
      (α * ((k : ℂ) * (y 0 + 0) ^ (k - 1) * 1) * G (c1AtTime 0 y)) 0 := by
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [S_c_1_time_series_v1.P0, S_c_1_time_series_v1.e0_eval]
  rw [hl.unique hd']
  ring

theorem S_c_1_time_series_v1.Ma (G : C1Pt → ℂ) (α : ℂ) (k : ℕ) (y : C1Pt) (a : Fin 4)
    (ha : a ≠ 0) (hG : DifferentiableAt ℂ G (c1AtTime 0 y)) :
    c1D a (fun z => α * z 0 ^ k * G (c1AtTime 0 z)) y =
      α * y 0 ^ k * c1D a G (c1AtTime 0 y) := by
  have hl := S_c_1_time_series_v1.line _ y a (S_c_1_time_series_v1.F_diff G α k y hG)
  have hd : HasDerivAt (fun s : ℂ => α * y 0 ^ k * G (c1AtTime 0 y + s • (Pi.single a 1 : C1Pt)))
      (α * y 0 ^ k * c1D a G (c1AtTime 0 y)) 0 :=
    (S_c_1_time_series_v1.line G (c1AtTime 0 y) a hG).const_mul (α * y 0 ^ k)
  have hd' : HasDerivAt (fun s : ℂ => α * (y + s • (Pi.single a 1 : C1Pt)) 0 ^ k *
      G (c1AtTime 0 (y + s • (Pi.single a 1 : C1Pt))))
      (α * y 0 ^ k * c1D a G (c1AtTime 0 y)) 0 := by
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [S_c_1_time_series_v1.Pa y s a ha, S_c_1_time_series_v1.ea_eval y s a ha]
  exact hl.unique hd'

theorem S_c_1_time_series_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_time_series_v1.one (hsf : T_holo_series_fderiv) (ι : Type) (U : Set C1Pt)
    (f : ι → C1Pt → ℂ) (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hloc : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖f i y‖ ≤ u i) (a : Fin 4) :
    (∀ z ∈ U, HasSum (fun i => c1D a (f i) z) (c1D a (fun z => ∑' i, f i z) z)) ∧
    (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖c1D a (f i) y‖ ≤ u i) := by
  have hsf' := hsf
  unfold T_holo_series_fderiv at hsf'
  obtain ⟨heq, hlocd⟩ := hsf' C1Pt ι U f hU hf hloc
  refine ⟨fun z hz => ?_, hlocd (Pi.single a 1)⟩
  obtain ⟨ε, hε, -, u, hu, hb⟩ := hlocd (Pi.single a 1) z hz
  have hs : Summable (fun i => c1D a (f i) z) :=
    Summable.of_norm_bounded hu (fun i => hb i z (Metric.mem_ball_self hε))
  have e : c1D a (fun z => ∑' i, f i z) z = ∑' i, c1D a (f i) z := heq z hz (Pi.single a 1)
  rw [e]
  exact hs.hasSum

/-- Two levels of termwise differentiation on an open subset of `ℂ^4`. -/
theorem S_c_1_time_series_v1.two (hsf : T_holo_series_fderiv) (hpc : T_c_1_partial_calculus)
    (ι : Type) (U : Set C1Pt) (f : ι → C1Pt → ℂ) (hU : IsOpen U)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hloc : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖f i y‖ ≤ u i) :
    ∀ y ∈ U, ∀ a b : Fin 4,
      HasSum (fun i => c1D a (f i) y) (c1D a (fun z => ∑' i, f i z) y) ∧
      HasSum (fun i => c1D b (c1D a (f i)) y) (c1D b (c1D a (fun z => ∑' i, f i z)) y) := by
  have hpc' := hpc
  unfold T_c_1_partial_calculus at hpc'
  intro y hy a b
  obtain ⟨h1, hloc1⟩ := S_c_1_time_series_v1.one hsf ι U f hU hf hloc a
  refine ⟨h1 y hy, ?_⟩
  obtain ⟨h2, -⟩ := S_c_1_time_series_v1.one hsf ι U (fun i => c1D a (f i)) hU
    (fun i => (hpc' U (f i) hU (hf i)).1 a) hloc1 b
  have h2' : HasSum (fun i => c1D b (c1D a (f i)) y)
      (c1D b (fun z => ∑' i, c1D a (f i) z) y) := h2 y hy
  rw [S_c_1_time_series_v1.D_congr b U hU y hy _ (fun z => ∑' i, c1D a (f i) z)
    fun z hz => (h1 z hz).tsum_eq.symm]
  exact h2'

theorem S_c_1_time_series_v1 (h₁ : T_holo_series_differentiable) (h₂ : T_holo_series_fderiv)
    (h₃ : T_c_1_partial_calculus) : T_c_1_time_series := by
  have hsd := h₁
  unfold T_holo_series_differentiable at hsd
  have hpc := h₃
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_time_series
  intro ι ρ α k G u hG hu hb
  have hU : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  have hGat : ∀ i, ∀ y ∈ c1Polydisc ρ, DifferentiableAt ℂ (G i) (c1AtTime 0 y) :=
    fun i y hy => (hG i).differentiableAt (hU.mem_nhds (S_c_1_time_series_v1.P_mem ρ y hy))
  have hF : ∀ i, DifferentiableOn ℂ (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y))
      (c1Polydisc ρ) := fun i y hy =>
    (S_c_1_time_series_v1.F_diff (G i) (α i) (k i) y (hGat i y hy)).differentiableWithinAt
  have hloc : ∀ x ∈ c1Polydisc ρ, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ c1Polydisc ρ ∧
      ∃ v : ι → ℝ, Summable v ∧ ∀ i, ∀ y ∈ Metric.ball x ε,
        ‖α i * y 0 ^ k i * G i (c1AtTime 0 y)‖ ≤ v i := by
    intro x hx
    have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
    have hsub : Metric.ball x (ρ - ‖x‖) ⊆ c1Polydisc ρ := by
      show Metric.ball x (ρ - ‖x‖) ⊆ Metric.ball 0 ρ
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]
      linarith
    exact ⟨ρ - ‖x‖, by linarith, hsub, u, hu, fun i y hy => hb i y (hsub hy)⟩
  obtain ⟨hdiff, hsum⟩ := hsd C1Pt ι (c1Polydisc ρ)
    (fun i y => α i * y 0 ^ k i * G i (c1AtTime 0 y)) hU hF hloc
  have htwo := S_c_1_time_series_v1.two h₂ h₃ ι (c1Polydisc ρ)
    (fun i y => α i * y 0 ^ k i * G i (c1AtTime 0 y)) hU hF hloc
  refine ⟨hdiff, fun x hx => ⟨hsum x hx, ?_, ?_, ?_⟩⟩
  · have h : HasSum (fun i => c1D 0 (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y)) x)
        (c1D 0 (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y)) x) :=
      (htwo x hx 0 0).1
    have e : (fun i => c1D 0 (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y)) x) =
        fun i => α i * (k i : ℂ) * x 0 ^ (k i - 1) * G i (c1AtTime 0 x) :=
      funext fun i => S_c_1_time_series_v1.M0 (G i) (α i) (k i) x (hGat i x hx)
    rw [e] at h
    exact h
  · have h : HasSum
        (fun i => c1D 0 (c1D 0 (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y))) x)
        (c1D 0 (c1D 0 (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y))) x) :=
      (htwo x hx 0 0).2
    have e : (fun i => c1D 0 (c1D 0 (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y))) x) =
        fun i => α i * (k i : ℂ) * ((k i - 1 : ℕ) : ℂ) * x 0 ^ (k i - 1 - 1) *
          G i (c1AtTime 0 x) := by
      funext i
      rw [S_c_1_time_series_v1.D_congr 0 _ hU x hx _
        (fun y => α i * (k i : ℂ) * y 0 ^ (k i - 1) * G i (c1AtTime 0 y))
        fun y hy => S_c_1_time_series_v1.M0 (G i) (α i) (k i) y (hGat i y hy)]
      exact S_c_1_time_series_v1.M0 (G i) (α i * (k i : ℂ)) (k i - 1) x (hGat i x hx)
    rw [e] at h
    exact h
  · intro a ha
    have h : HasSum
        (fun i => c1D a (c1D a (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y))) x)
        (c1D a (c1D a (fun y => ∑' i, α i * y 0 ^ k i * G i (c1AtTime 0 y))) x) :=
      (htwo x hx a a).2
    have e : (fun i => c1D a (c1D a (fun y => α i * y 0 ^ k i * G i (c1AtTime 0 y))) x) =
        fun i => α i * x 0 ^ k i * c1D a (c1D a (G i)) (c1AtTime 0 x) := by
      funext i
      rw [S_c_1_time_series_v1.D_congr a _ hU x hx _
        (fun y => α i * y 0 ^ k i * c1D a (G i) (c1AtTime 0 y))
        fun y hy => S_c_1_time_series_v1.Ma (G i) (α i) (k i) y a ha (hGat i y hy)]
      exact S_c_1_time_series_v1.Ma (c1D a (G i)) (α i) (k i) x a ha
        (((hpc _ (G i) hU (hG i)).1 a).differentiableAt
          (hU.mem_nhds (S_c_1_time_series_v1.P_mem ρ x hx)))
    rw [e] at h
    exact h

end ProjectiveTwistorEinsteinGerms.Cards
