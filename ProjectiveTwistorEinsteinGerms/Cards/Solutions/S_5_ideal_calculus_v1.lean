module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
Strategy: prove everything first for the globally generated powers `k5GenIdeal` on an open
set by induction on the exponent (Leibniz rule for the coordinate partial derivative, with
`∂_j x_i = δ_ij`), then localize to `k5LocIdeal` by intersecting neighbourhoods.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_ideal_calculus_v1.gen_zero {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (h : (Fin d → ℂ) → ℂ) : h ∈ k5GenIdeal S U 0 ↔ AnalyticOnNhd ℂ h U := Iff.rfl

theorem S_5_ideal_calculus_v1.gen_succ {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (n : ℕ) (h : (Fin d → ℂ) → ℂ) : h ∈ k5GenIdeal S U (n + 1) ↔
      ∃ f : Fin d → (Fin d → ℂ) → ℂ, (∀ i ∈ S, f i ∈ k5GenIdeal S U n) ∧
        Set.EqOn h (fun x => ∑ i ∈ S, x i * f i x) U := Iff.rfl

theorem S_5_ideal_calculus_v1.loc_iff {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (n : ℕ) (h : (Fin d → ℂ) → ℂ) : h ∈ k5LocIdeal S U n ↔
      ∀ x ∈ U, ∃ W : Set (Fin d → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ h ∈ k5GenIdeal S W n :=
  Iff.rfl

theorem S_5_ideal_calculus_v1.an_coord {d : ℕ} (i : Fin d) (U : Set (Fin d → ℂ)) :
    AnalyticOnNhd ℂ (fun x : Fin d → ℂ => x i) U :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticOnNhd U

theorem S_5_ideal_calculus_v1.gen_analytic {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U n →
      AnalyticOnNhd ℂ h U := by
  intro n
  induction n with
  | zero => intro h hh; exact (S_5_ideal_calculus_v1.gen_zero S U h).1 hh
  | succ n ih =>
    intro h hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    have hr : AnalyticOnNhd ℂ (fun x => ∑ i ∈ S, x i * f i x) U :=
      Finset.analyticOnNhd_fun_sum S
        (fun i hi => (S_5_ideal_calculus_v1.an_coord i U).mul (ih (f i) (hf i hi)))
    intro x hx
    exact (hr x hx).congr (he.symm.eventuallyEq_of_mem (hU.mem_nhds hx))

theorem S_5_ideal_calculus_v1.gen_congr {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) : ∀ (n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U n →
      Set.EqOn h k U → k ∈ k5GenIdeal S U n := by
  intro n
  cases n with
  | zero =>
    intro h k hh he
    refine (S_5_ideal_calculus_v1.gen_zero S U k).2 (fun x hx => ?_)
    exact ((S_5_ideal_calculus_v1.gen_zero S U h).1 hh x hx).congr
      (he.eventuallyEq_of_mem (hU.mem_nhds hx))
  | succ n =>
    intro h k hh he
    obtain ⟨f, hf, hr⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    exact (S_5_ideal_calculus_v1.gen_succ S U n k).2 ⟨f, hf, he.symm.trans hr⟩

theorem S_5_ideal_calculus_v1.gen_mono {d : ℕ} (S : Finset (Fin d)) {U W : Set (Fin d → ℂ)}
    (hWU : W ⊆ U) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U n →
      h ∈ k5GenIdeal S W n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    exact (S_5_ideal_calculus_v1.gen_zero S W h).2
      (((S_5_ideal_calculus_v1.gen_zero S U h).1 hh).mono hWU)
  | succ n ih =>
    intro h hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    exact (S_5_ideal_calculus_v1.gen_succ S W n h).2
      ⟨f, fun i hi => ih (f i) (hf i hi), he.mono hWU⟩

theorem S_5_ideal_calculus_v1.gen_zero_fun {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) :
    ∀ n : ℕ, (fun _ : Fin d → ℂ => (0 : ℂ)) ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero => exact (S_5_ideal_calculus_v1.gen_zero S U _).2 analyticOnNhd_const
  | succ n ih =>
    refine (S_5_ideal_calculus_v1.gen_succ S U n _).2 ⟨fun _ _ => 0, fun _ _ => ih, ?_⟩
    intro x _
    simp

theorem S_5_ideal_calculus_v1.gen_succ_le {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U (n + 1) →
      h ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    exact (S_5_ideal_calculus_v1.gen_zero S U h).2
      (S_5_ideal_calculus_v1.gen_analytic S U hU 1 h hh)
  | succ n ih =>
    intro h hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U (n + 1) h).1 hh
    exact (S_5_ideal_calculus_v1.gen_succ S U n h).2 ⟨f, fun i hi => ih (f i) (hf i hi), he⟩

theorem S_5_ideal_calculus_v1.gen_add {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) :
    ∀ (n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U n → k ∈ k5GenIdeal S U n →
      h + k ∈ k5GenIdeal S U n ∧ h - k ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero =>
    intro h k hh hk
    have a := (S_5_ideal_calculus_v1.gen_zero S U h).1 hh
    have b := (S_5_ideal_calculus_v1.gen_zero S U k).1 hk
    exact ⟨(S_5_ideal_calculus_v1.gen_zero S U _).2 (a.add b),
      (S_5_ideal_calculus_v1.gen_zero S U _).2 (a.sub b)⟩
  | succ n ih =>
    intro h k hh hk
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    obtain ⟨g, hg, hge⟩ := (S_5_ideal_calculus_v1.gen_succ S U n k).1 hk
    refine ⟨(S_5_ideal_calculus_v1.gen_succ S U n _).2
        ⟨fun i => f i + g i, fun i hi => (ih _ _ (hf i hi) (hg i hi)).1, ?_⟩,
      (S_5_ideal_calculus_v1.gen_succ S U n _).2
        ⟨fun i => f i - g i, fun i hi => (ih _ _ (hf i hi) (hg i hi)).2, ?_⟩⟩
    · intro x hx
      simp only [Pi.add_apply, he hx, hge hx, mul_add, Finset.sum_add_distrib]
    · intro x hx
      simp only [Pi.sub_apply, he hx, hge hx, mul_sub, Finset.sum_sub_distrib]

theorem S_5_ideal_calculus_v1.gen_mul_an {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) :
    ∀ (n : ℕ) (a h : (Fin d → ℂ) → ℂ), AnalyticOnNhd ℂ a U → h ∈ k5GenIdeal S U n →
      (fun x => a x * h x) ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero =>
    intro a h ha hh
    exact (S_5_ideal_calculus_v1.gen_zero S U _).2
      (ha.mul ((S_5_ideal_calculus_v1.gen_zero S U h).1 hh))
  | succ n ih =>
    intro a h ha hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    refine (S_5_ideal_calculus_v1.gen_succ S U n _).2
      ⟨fun i x => a x * f i x, fun i hi => ih a (f i) ha (hf i hi), ?_⟩
    intro x hx
    simp only [he hx, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem S_5_ideal_calculus_v1.gen_mul {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) :
    ∀ (m n : ℕ) (h k : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U m → k ∈ k5GenIdeal S U n →
      (fun x => h x * k x) ∈ k5GenIdeal S U (m + n) := by
  intro m
  induction m with
  | zero =>
    intro n h k hh hk
    rw [Nat.zero_add]
    exact S_5_ideal_calculus_v1.gen_mul_an S U n h k
      ((S_5_ideal_calculus_v1.gen_zero S U h).1 hh) hk
  | succ m ih =>
    intro n h k hh hk
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U m h).1 hh
    rw [show m + 1 + n = (m + n) + 1 by omega]
    refine (S_5_ideal_calculus_v1.gen_succ S U (m + n) _).2
      ⟨fun i x => f i x * k x, fun i hi => ih n (f i) k (hf i hi) hk, ?_⟩
    intro x hx
    simp only [he hx, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem S_5_ideal_calculus_v1.gen_coord {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (i : Fin d) (hi : i ∈ S) : (fun x : Fin d → ℂ => x i) ∈ k5GenIdeal S U 1 := by
  refine (S_5_ideal_calculus_v1.gen_succ S U 0 _).2
    ⟨fun j _ => if j = i then 1 else 0,
      fun j _ => (S_5_ideal_calculus_v1.gen_zero S U _).2 analyticOnNhd_const, ?_⟩
  intro x _
  simp [hi, mul_ite]

theorem S_5_ideal_calculus_v1.gen_vanish {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (n : ℕ) (h : (Fin d → ℂ) → ℂ) (hh : h ∈ k5GenIdeal S U (n + 1)) (x : Fin d → ℂ)
    (hx : x ∈ U) (h0 : ∀ i ∈ S, x i = 0) : h x = 0 := by
  obtain ⟨f, _, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
  rw [he hx]
  exact Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul])

theorem S_5_ideal_calculus_v1.pd_analytic {d : ℕ} (U : Set (Fin d → ℂ)) (h : (Fin d → ℂ) → ℂ)
    (j : Fin d) (hh : AnalyticOnNhd ℂ h U) : AnalyticOnNhd ℂ (k5PD j h) U :=
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin d → ℂ)).comp_analyticOnNhd
    hh.fderiv

theorem S_5_ideal_calculus_v1.pd_congr {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {h g : (Fin d → ℂ) → ℂ} (he : Set.EqOn h g U) (j : Fin d) {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD j h x = k5PD j g x := by
  show fderiv ℂ h x (Pi.single j 1) = fderiv ℂ g x (Pi.single j 1)
  rw [(he.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

theorem S_5_ideal_calculus_v1.pd_mul {d : ℕ} (j : Fin d) (f g : (Fin d → ℂ) → ℂ)
    (x : Fin d → ℂ) (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    k5PD j (fun y => f y * g y) x = k5PD j f x * g x + f x * k5PD j g x := by
  show fderiv ℂ (fun y => f y * g y) x (Pi.single j 1) =
    fderiv ℂ f x (Pi.single j 1) * g x + f x * fderiv ℂ g x (Pi.single j 1)
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem S_5_ideal_calculus_v1.pd_coord {d : ℕ} (j i : Fin d) (x : Fin d → ℂ) :
    k5PD j (fun y => y i) x = if i = j then 1 else 0 := by
  show fderiv ℂ (fun y : Fin d → ℂ => y i) x (Pi.single j 1) = if i = j then 1 else 0
  rw [(hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
  simp [Pi.single_apply]

theorem S_5_ideal_calculus_v1.pd_term {d : ℕ} (j i : Fin d) (f : (Fin d → ℂ) → ℂ)
    (x : Fin d → ℂ) (hf : DifferentiableAt ℂ f x) :
    k5PD j (fun y => y i * f y) x = (if i = j then 1 else 0) * f x + x i * k5PD j f x := by
  rw [S_5_ideal_calculus_v1.pd_mul j (fun y => y i) f x (hasFDerivAt_apply (𝕜 := ℂ) i x).differentiableAt
    hf, S_5_ideal_calculus_v1.pd_coord]

theorem S_5_ideal_calculus_v1.pd_rep {d : ℕ} (S : Finset (Fin d)) (j : Fin d)
    (f : Fin d → (Fin d → ℂ) → ℂ) (x : Fin d → ℂ) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) x) :
    k5PD j (fun y => ∑ i ∈ S, y i * f i y) x =
      ∑ i ∈ S, ((if i = j then 1 else 0) * f i x + x i * k5PD j (f i) x) := by
  have hd : ∀ i ∈ S, DifferentiableAt ℂ (fun y => y i * f i y) x :=
    fun i hi => ((hasFDerivAt_apply (𝕜 := ℂ) i x).differentiableAt).fun_mul (hf i hi)
  show fderiv ℂ (fun y => ∑ i ∈ S, y i * f i y) x (Pi.single j 1) = _
  rw [fderiv_fun_sum hd]
  rw [show ∀ L : Fin d → ((Fin d → ℂ) →L[ℂ] ℂ),
      (∑ i ∈ S, L i) (Pi.single j 1) = ∑ i ∈ S, L i (Pi.single j 1) from
    fun L => map_sum (ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ) : Fin d → ℂ)) L S]
  exact Finset.sum_congr rfl (fun i hi => S_5_ideal_calculus_v1.pd_term j i (f i) x (hf i hi))

theorem S_5_ideal_calculus_v1.gen_pd {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) (j : Fin d) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ),
      h ∈ k5GenIdeal S U (n + 1) → k5PD j h ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    exact (S_5_ideal_calculus_v1.gen_zero S U _).2 (S_5_ideal_calculus_v1.pd_analytic U h j
      (S_5_ideal_calculus_v1.gen_analytic S U hU 1 h hh))
  | succ n ih =>
    intro h hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U (n + 1) h).1 hh
    have hfa : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U :=
      fun i hi => S_5_ideal_calculus_v1.gen_analytic S U hU _ _ (hf i hi)
    have hrep : Set.EqOn (k5PD j h)
        (fun x => (if j ∈ S then f j x else 0) + ∑ i ∈ S, x i * k5PD j (f i) x) U := by
      intro x hx
      rw [S_5_ideal_calculus_v1.pd_congr hU he j hx, S_5_ideal_calculus_v1.pd_rep S j f x
        (fun i hi => (hfa i hi x hx).differentiableAt)]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have h1 : (fun x => if j ∈ S then f j x else 0) ∈ k5GenIdeal S U (n + 1) := by
      by_cases hj : j ∈ S
      · exact S_5_ideal_calculus_v1.gen_congr S U hU _ (f j) _ (hf j hj)
          (fun x _ => by simp [hj])
      · exact S_5_ideal_calculus_v1.gen_congr S U hU _ (fun _ => 0) _
          (S_5_ideal_calculus_v1.gen_zero_fun S U _) (fun x _ => by simp [hj])
    have h2 : (fun x => ∑ i ∈ S, x i * k5PD j (f i) x) ∈ k5GenIdeal S U (n + 1) :=
      (S_5_ideal_calculus_v1.gen_succ S U n _).2
        ⟨fun i => k5PD j (f i), fun i hi => ih (f i) (hf i hi), fun x _ => rfl⟩
    exact S_5_ideal_calculus_v1.gen_congr S U hU _ _ _
      (S_5_ideal_calculus_v1.gen_add S U _ _ _ h1 h2).1 hrep.symm

theorem S_5_ideal_calculus_v1.gen_pd_tan {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) (j : Fin d) (hj : j ∉ S) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ),
      h ∈ k5GenIdeal S U n → k5PD j h ∈ k5GenIdeal S U n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    exact (S_5_ideal_calculus_v1.gen_zero S U _).2 (S_5_ideal_calculus_v1.pd_analytic U h j
      ((S_5_ideal_calculus_v1.gen_zero S U h).1 hh))
  | succ n ih =>
    intro h hh
    obtain ⟨f, hf, he⟩ := (S_5_ideal_calculus_v1.gen_succ S U n h).1 hh
    have hfa : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U :=
      fun i hi => S_5_ideal_calculus_v1.gen_analytic S U hU _ _ (hf i hi)
    refine (S_5_ideal_calculus_v1.gen_succ S U n _).2
      ⟨fun i => k5PD j (f i), fun i hi => ih (f i) (hf i hi), ?_⟩
    intro x hx
    rw [S_5_ideal_calculus_v1.pd_congr hU he j hx, S_5_ideal_calculus_v1.pd_rep S j f x
      (fun i hi => (hfa i hi x hx).differentiableAt)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    simp [hij]

theorem S_5_ideal_calculus_v1.loc_of_gen {d : ℕ} (S : Finset (Fin d)) (U : Set (Fin d → ℂ))
    (hU : IsOpen U) (n : ℕ) (h : (Fin d → ℂ) → ℂ) (hh : h ∈ k5GenIdeal S U n) :
    h ∈ k5LocIdeal S U n :=
  (S_5_ideal_calculus_v1.loc_iff S U n h).2 (fun _ hx => ⟨U, hU, hx, subset_rfl, hh⟩)

theorem S_5_ideal_calculus_v1.loc_pair {d : ℕ} (S : Finset (Fin d)) {U : Set (Fin d → ℂ)}
    {m n : ℕ} {h k : (Fin d → ℂ) → ℂ} (hh : h ∈ k5LocIdeal S U m)
    (hk : k ∈ k5LocIdeal S U n) : ∀ x ∈ U, ∃ W : Set (Fin d → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      h ∈ k5GenIdeal S W m ∧ k ∈ k5GenIdeal S W n := by
  intro x hx
  obtain ⟨W1, h1, hx1, hs1, hh1⟩ := (S_5_ideal_calculus_v1.loc_iff S U m h).1 hh x hx
  obtain ⟨W2, h2, hx2, _, hk2⟩ := (S_5_ideal_calculus_v1.loc_iff S U n k).1 hk x hx
  exact ⟨W1 ∩ W2, h1.inter h2, ⟨hx1, hx2⟩, fun y hy => hs1 hy.1,
    S_5_ideal_calculus_v1.gen_mono S Set.inter_subset_left m h hh1,
    S_5_ideal_calculus_v1.gen_mono S Set.inter_subset_right n k hk2⟩

theorem S_5_ideal_calculus_v1 : T_5_ideal_calculus := by
  unfold T_5_ideal_calculus
  intro d S U hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    constructor
    · intro hh x hx
      obtain ⟨W, _, hxW, _, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U 0 h).1 hh x hx
      exact (S_5_ideal_calculus_v1.gen_zero S W h).1 hhW x hxW
    · intro hh
      exact S_5_ideal_calculus_v1.loc_of_gen S U hU 0 h
        ((S_5_ideal_calculus_v1.gen_zero S U h).2 hh)
  · intro n h hh
    refine (S_5_ideal_calculus_v1.loc_iff S U n h).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, hWU, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U (n + 1) h).1 hh x hx
    exact ⟨W, hW, hxW, hWU, S_5_ideal_calculus_v1.gen_succ_le S W hW n h hhW⟩
  · intro n h k hh hk
    constructor
    · refine (S_5_ideal_calculus_v1.loc_iff S U n _).2 (fun x hx => ?_)
      obtain ⟨W, hW, hxW, hWU, hhW, hkW⟩ := S_5_ideal_calculus_v1.loc_pair S hh hk x hx
      exact ⟨W, hW, hxW, hWU, (S_5_ideal_calculus_v1.gen_add S W n h k hhW hkW).1⟩
    · refine (S_5_ideal_calculus_v1.loc_iff S U n _).2 (fun x hx => ?_)
      obtain ⟨W, hW, hxW, hWU, hhW, hkW⟩ := S_5_ideal_calculus_v1.loc_pair S hh hk x hx
      exact ⟨W, hW, hxW, hWU, (S_5_ideal_calculus_v1.gen_add S W n h k hhW hkW).2⟩
  · intro m n h k hh hk
    refine (S_5_ideal_calculus_v1.loc_iff S U (m + n) _).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, hWU, hhW, hkW⟩ := S_5_ideal_calculus_v1.loc_pair S hh hk x hx
    exact ⟨W, hW, hxW, hWU, S_5_ideal_calculus_v1.gen_mul S W m n h k hhW hkW⟩
  · intro i hi
    exact S_5_ideal_calculus_v1.loc_of_gen S U hU 1 _ (S_5_ideal_calculus_v1.gen_coord S U i hi)
  · intro n h hh x hx h0
    obtain ⟨W, _, hxW, _, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U (n + 1) h).1 hh x hx
    exact S_5_ideal_calculus_v1.gen_vanish S W n h hhW x hxW h0
  · intro h j hh
    exact S_5_ideal_calculus_v1.pd_analytic U h j hh
  · intro n h j hh
    refine (S_5_ideal_calculus_v1.loc_iff S U n _).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, hWU, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U (n + 1) h).1 hh x hx
    exact ⟨W, hW, hxW, hWU, S_5_ideal_calculus_v1.gen_pd S W hW j n h hhW⟩
  · intro n h j hj hh
    refine (S_5_ideal_calculus_v1.loc_iff S U n _).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, hWU, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U n h).1 hh x hx
    exact ⟨W, hW, hxW, hWU, S_5_ideal_calculus_v1.gen_pd_tan S W hW j hj n h hhW⟩
  · intro n h k hh he
    refine (S_5_ideal_calculus_v1.loc_iff S U n k).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, hWU, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U n h).1 hh x hx
    exact ⟨W, hW, hxW, hWU, S_5_ideal_calculus_v1.gen_congr S W hW n h k hhW (he.mono hWU)⟩
  · intro n h U' hU' hsub hh
    refine (S_5_ideal_calculus_v1.loc_iff S U' n h).2 (fun x hx => ?_)
    obtain ⟨W, hW, hxW, _, hhW⟩ := (S_5_ideal_calculus_v1.loc_iff S U n h).1 hh x (hsub hx)
    exact ⟨W ∩ U', hW.inter hU', ⟨hxW, hx⟩, Set.inter_subset_right,
      S_5_ideal_calculus_v1.gen_mono S Set.inter_subset_left n h hhW⟩
  · intro n h hloc
    refine (S_5_ideal_calculus_v1.loc_iff S U n h).2 (fun x hx => ?_)
    obtain ⟨W, _, hxW, hWU, hhW⟩ := hloc x hx
    obtain ⟨W', hW', hxW', hW'W, hh'⟩ := (S_5_ideal_calculus_v1.loc_iff S W n h).1 hhW x hxW
    exact ⟨W', hW', hxW', hW'W.trans hWU, hh'⟩

end ProjectiveTwistorEinsteinGerms.Cards
