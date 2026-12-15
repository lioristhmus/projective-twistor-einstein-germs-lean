module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_diagram_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_2_1_diagram_core_v1` (`S_2_1_diagram_core_v1_v1`)

Proof of the Definition 2.1 conditioned finite diagram core properties from `T_holo_osgood`:
finite buffer/unit minima, joint holomorphy of unit reciprocals and finite path composites,
compact order-`d` derivative bounds (including `a.label`), `JetAlgebra d` restriction/functoriality
(including `a.label` allowing `a.label (γp 0) = 0`), and real-slice real-analytic compatibility.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Amplitude
open scoped Topology BigOperators

/-! ### Part 1: Finite extrema and label analyticity helpers -/

private theorem exists_pos_min {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ f i := by
  by_cases hne : Nonempty ι
  · have hU : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' hU f, ?_, fun i => Finset.inf'_le f (Finset.mem_univ i)⟩
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hf i
  · exact ⟨1, one_pos, fun i => False.elim (hne ⟨i⟩)⟩

private theorem exists_nonneg_max {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  refine ⟨∑ i : ι, max (f i) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), fun i => ?_⟩
  exact (le_max_left (f i) 0).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i))

private theorem label_analyticOnNhd (hOsg : T_holo_osgood) {k : ℕ} {a : GenerationInput k}
    (ha : IsGenerationInput a) : AnalyticOnNhd ℂ a.label a.base := by
  rcases ha.2.2.2.2.2 with rfl | hBdd
  · have hConst : a.label = fun _ => a.label Fin.elim0 :=
      funext fun p => congrArg a.label (funext fun i => Fin.elim0 i)
    rw [hConst]
    exact analyticOnNhd_const
  · rcases hBdd with ⟨_δ, _ρ, _M, _hRad, _hFamP, _hFamM, hLabDiff, _hSpinD, _hBnds⟩
    exact hOsg (GenerationParam k) a.base a.label ha.1 hLabDiff

/-! ### Part 2: Path admissibility open set and joint holomorphy -/

private def pathAdmissibleSet {k : ℕ} {V E U C : Type}
    (D : ConditionedDiagramData k V E U C) (Ω : Set (GenerationParam k × ℂ))
    {u w : V} (p : DiagramPath D.src D.tgt u w) :
    Set ((GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ)) :=
  {x | x.1 ∈ Ω ∧ PathAdmissibleOn D x.1.1 x.1.2 p x.2}

private theorem stepEval_analytic {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    (hD : IsConditionedFiniteDiagram a Tin D)
    {u v : V} (s : DiagramStep D.src D.tgt u v) :
    AnalyticOnNhd ℂ
      (fun x : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) =>
        stepEval D x.1.1 x.1.2 s x.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ D.parent u) := by
  cases s with
  | fwd e => exact (hD.2.2.1 e).2.1
  | bwd e => exact (hD.2.2.1 e).2.2.1

private theorem pathEval_open_analytic {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    (ha : IsGenerationInput a) (hD : IsConditionedFiniteDiagram a Tin D) :
    ∀ {u w : V} (p : DiagramPath D.src D.tgt u w),
      IsOpen (pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) p) ∧
      AnalyticOnNhd ℂ
        (fun x : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) =>
          pathEval D x.1.1 x.1.2 p x.2)
        (pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) p) := by
  have hΩ : IsOpen (a.base ×ˢ Metric.ball (0 : ℂ) Tin) := ha.1.prod Metric.isOpen_ball
  intro u w p
  induction p with
  | nil v =>
    have hEq : pathAdmissibleSet D (a.base ×ˢ Metric.ball (0 : ℂ) Tin) (.nil v) =
        (a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ D.parent v := by
      ext x
      rfl
    rw [hEq]
    exact ⟨hΩ.prod (hD.2.1 v).1, analyticOnNhd_snd⟩
  | @cons u v w s rest ih =>
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    let g : (GenerationParam k × ℂ) × (Fin (D.dim u) → ℂ) →
        (GenerationParam k × ℂ) × (Fin (D.dim v) → ℂ) :=
      fun x => (x.1, stepEval D x.1.1 x.1.2 s x.2)
    have hDom : IsOpen (Ω ×ˢ D.parent u) := hΩ.prod (hD.2.1 u).1
    have hg : AnalyticOnNhd ℂ g (Ω ×ˢ D.parent u) :=
      analyticOnNhd_fst.prod (stepEval_analytic hD s)
    have hEq : pathAdmissibleSet D Ω (.cons s rest) =
        (Ω ×ˢ D.parent u) ∩ g ⁻¹' pathAdmissibleSet D Ω rest := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩
      · intro hx
        exact ⟨hx.1.1, hx.1.2, hx.2.2⟩
    rw [hEq]
    refine ⟨hg.continuousOn.isOpen_inter_preimage hDom ih.1, ?_⟩
    exact ih.2.comp (hg.mono Set.inter_subset_left) Set.inter_subset_right

/-! ### Part 3: Compact order-`d` derivative bounds -/

private theorem exists_iteratedFDeriv_bound_on_compact {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U K : Set E} {f : E → F}
    (hf : AnalyticOnNhd ℂ f U) (hK : IsCompact K) (hKU : K ⊆ U) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ d, ∀ x ∈ K, ‖iteratedFDeriv ℂ m f x‖ ≤ C := by
  have hEach : ∀ m : Fin (d + 1), ∃ Cm : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℂ m.val f x‖ ≤ Cm := by
    intro m
    exact hK.exists_bound_of_continuousOn ((hf.iteratedFDeriv m.val).continuousOn.mono hKU)
  choose Cm hCm using hEach
  obtain ⟨C, hC0, hCle⟩ := exists_nonneg_max Cm
  refine ⟨C, hC0, fun m hm x hx => ?_⟩
  exact (hCm ⟨m, Nat.lt_succ_of_le hm⟩ x hx).trans (hCle ⟨m, Nat.lt_succ_of_le hm⟩)

/-! ### Part 4: 1D `JetAlgebra d` ring hom and jet-determination lemmas -/

private theorem jetTruncPoly_coeff (d : ℕ) (f : ℂ → ℂ) (n : ℕ) :
    (jetTruncPoly d f).coeff n = if n ≤ d then ampTaylorCoeff f n else 0 := by
  unfold jetTruncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem jetTrunc_eq_iff (d : ℕ) (f g : ℂ → ℂ) :
    jetTrunc d f = jetTrunc d g ↔ ∀ n ≤ d, iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  constructor
  · intro h n hn
    have hdeg : ∀ hfn : ℂ → ℂ, (jetTruncPoly d hfn).degree < (vanishingPolynomial d).degree := by
      intro hfn
      rw [vanishingPolynomial, Polynomial.degree_X_pow]
      unfold jetTruncPoly
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro m hm
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le m _) ?_
      exact_mod_cast Finset.mem_range.mp hm
    have hmod : jetTruncPoly d f = jetTruncPoly d g := by
      have h1 : coefficientPolynomial d (jetTrunc d f) = jetTruncPoly d f := by
        unfold coefficientPolynomial jetTrunc
        rw [AdjoinRoot.modByMonicHom_mk]
        exact (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic d)).mpr (hdeg f)
      have h2 : coefficientPolynomial d (jetTrunc d g) = jetTruncPoly d g := by
        unfold coefficientPolynomial jetTrunc
        rw [AdjoinRoot.modByMonicHom_mk]
        exact (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic d)).mpr (hdeg g)
      rw [← h1, ← h2, h]
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff n) hmod
    rw [jetTruncPoly_coeff, jetTruncPoly_coeff] at hcoeff
    simp only [hn, ↓reduceIte] at hcoeff
    unfold ampTaylorCoeff at hcoeff
    simp only [smul_eq_mul] at hcoeff
    have hfac : ((n.factorial : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
    exact mul_left_cancel₀ hfac hcoeff
  · intro h
    unfold jetTrunc jetTruncPoly
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    unfold ampTaylorCoeff
    rw [h n hle]

private theorem residue_jetTrunc (d : ℕ) (f : ℂ → ℂ) :
    residue d (jetTrunc d f) = f 0 := by
  unfold jetTrunc
  rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero, jetTruncPoly_coeff]
  simp only [Nat.zero_le, ↓reduceIte, ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, iteratedDeriv_zero]

private theorem jetTrunc_const (d : ℕ) (c : ℂ) :
    jetTrunc d (fun _ => c) = algebraMap ℂ (JetAlgebra d) c := by
  have hpoly : jetTruncPoly d (fun _ => c) = Polynomial.C c := by
    ext n
    rw [jetTruncPoly_coeff, Polynomial.coeff_C]
    cases n with
    | zero =>
      simp [ampTaylorCoeff]
    | succ m =>
      have hderiv : iteratedDeriv (m + 1) (fun _ : ℂ => c) 0 = 0 := by
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℂ => c) = (0 : ℂ → ℂ) := by
          funext t
          exact deriv_const t c
        rw [h0]
        exact iteratedDeriv_const_zero
      by_cases hle : m + 1 ≤ d
      · simp [ampTaylorCoeff, hderiv, hle]
      · simp [hle]
  unfold jetTrunc
  rw [hpoly]
  rfl

private theorem ampTaylorCoeff_mul (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    ampTaylorCoeff (fun t => f t * g t) n =
      ∑ k ∈ Finset.range (n + 1), ampTaylorCoeff f k * ampTaylorCoeff g (n - k) := by
  have hfC : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  have hgC : ContDiffAt ℂ n g 0 := hg.contDiffAt.of_le le_top
  have hmul : iteratedDeriv n (fun t => f t * g t) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 := by
    have h := iteratedDeriv_mul hfC hgC
    change iteratedDeriv n (f * g) 0 = _
    rw [h]
  unfold ampTaylorCoeff
  simp only [smul_eq_mul]
  rw [hmul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hratio : ((n.factorial : ℂ))⁻¹ * (n.choose k : ℂ) =
      ((k.factorial : ℂ))⁻¹ * (((n - k).factorial : ℂ))⁻¹ := by
    field_simp [hfn, hfk, hfnk]
    rw [← hchoose]
  calc
    ((n.factorial : ℂ))⁻¹ *
        ((n.choose k : ℂ) * iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0) =
      (((n.factorial : ℂ))⁻¹ * (n.choose k : ℂ)) *
        iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 := by ring
    _ = (((k.factorial : ℂ))⁻¹ * (((n - k).factorial : ℂ))⁻¹) *
        iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 := by rw [hratio]
    _ = (((k.factorial : ℂ))⁻¹ * iteratedDeriv k f 0) *
        ((((n - k).factorial : ℂ))⁻¹ * iteratedDeriv (n - k) g 0) := by ring

private theorem jetTrunc_mul (d : ℕ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc d (fun t => f t * g t) = jetTrunc d f * jetTrunc d g := by
  unfold jetTrunc
  rw [← map_mul (AdjoinRoot.mk (vanishingPolynomial d))]
  apply sub_eq_zero.mp
  rw [← map_sub (AdjoinRoot.mk (vanishingPolynomial d)), AdjoinRoot.mk_eq_zero,
    vanishingPolynomial, Polynomial.X_pow_dvd_iff]
  intro n hn
  have hnd : n ≤ d := Nat.lt_succ_iff.mp hn
  rw [Polynomial.coeff_sub, jetTruncPoly_coeff]
  simp only [hnd, ↓reduceIte]
  rw [ampTaylorCoeff_mul f g hf hg n,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (jetTruncPoly d f).coeff a * (jetTruncPoly d g).coeff b) n]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (jetTruncPoly d f).coeff k * (jetTruncPoly d g).coeff (n - k)) =
      ∑ k ∈ Finset.range (n + 1), ampTaylorCoeff f k * ampTaylorCoeff g (n - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [jetTruncPoly_coeff, jetTruncPoly_coeff]
    simp only [hkn.trans hnd, (Nat.sub_le n k).trans hnd, ↓reduceIte]
  rw [hsum, sub_self]

private theorem jetTrunc_congr_nhds (d : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc d f = jetTrunc d g := by
  rw [jetTrunc_eq_iff]
  intro n _
  exact (h.iteratedDeriv n).eq_of_nhds

private theorem coord_decomp_triple {k n : ℕ} (v : (GenerationParam k × ℂ) × (Fin n → ℂ)) :
    v = (∑ i : Fin k, v.1.1 i • ((Pi.single i (1 : ℂ), (0 : ℂ)), (0 : Fin n → ℂ))) +
        v.1.2 • (((0 : GenerationParam k), (1 : ℂ)), (0 : Fin n → ℂ)) +
        (∑ j : Fin n, v.2 j • (((0 : GenerationParam k), (0 : ℂ)), Pi.single j (1 : ℂ))) := by
  have h1 : (∑ i : Fin k, v.1.1 i • ((Pi.single i (1 : ℂ), (0 : ℂ)), (0 : Fin n → ℂ))) =
      ((v.1.1, (0 : ℂ)), (0 : Fin n → ℂ)) := by
    apply Prod.ext
    · apply Prod.ext
      · funext i
        rw [Prod.fst_sum, Prod.fst_sum, Finset.sum_apply]
        simp [Pi.single_apply]
      · rw [Prod.fst_sum, Prod.snd_sum]
        simp
    · rw [Prod.snd_sum]
      simp
  have h2 : (∑ j : Fin n, v.2 j • (((0 : GenerationParam k), (0 : ℂ)), Pi.single j (1 : ℂ))) =
      (((0 : GenerationParam k), (0 : ℂ)), v.2) := by
    apply Prod.ext
    · apply Prod.ext
      · rw [Prod.fst_sum, Prod.fst_sum]
        simp
      · rw [Prod.fst_sum, Prod.snd_sum]
        simp
    · funext j
      rw [Prod.snd_sum, Finset.sum_apply]
      simp [Pi.single_apply]
  rw [h1, h2]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp
    · simp
  · funext j
    simp

private theorem deriv_triple_comp_eq {k n : ℕ}
    {f : (GenerationParam k × ℂ) × (Fin n → ℂ) → ℂ}
    {γp : ℂ → GenerationParam k} {γε : ℂ → ℂ} {z : ℂ → Fin n → ℂ}
    {t : ℂ}
    (hf : DifferentiableAt ℂ f ((γp t, γε t), z t))
    (hγp : DifferentiableAt ℂ γp t) (hγε : DifferentiableAt ℂ γε t)
    (hz : DifferentiableAt ℂ z t) :
    deriv (fun s => f ((γp s, γε s), z s)) t =
      (∑ i : Fin k,
        fderiv ℂ f ((γp t, γε t), z t) ((Pi.single i 1, 0), 0) *
          deriv (fun s => γp s i) t) +
      fderiv ℂ f ((γp t, γε t), z t) ((0, 1), 0) * deriv γε t +
      (∑ j : Fin n,
        fderiv ℂ f ((γp t, γε t), z t) ((0, 0), Pi.single j 1) *
          deriv (fun s => z s j) t) := by
  let g : ℂ → (GenerationParam k × ℂ) × (Fin n → ℂ) := fun s => ((γp s, γε s), z s)
  have hg : DifferentiableAt ℂ g t := (hγp.prodMk hγε).prodMk hz
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℂ f (g t) (deriv g t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hderiv : deriv (fun s => f ((γp s, γε s), z s)) t = fderiv ℂ f (g t) (deriv g t) :=
    hcomp.deriv
  have hp1 : (deriv g t).1.1 = deriv γp t :=
    (((ContinuousLinearMap.fst ℂ (GenerationParam k) ℂ).comp
      (ContinuousLinearMap.fst ℂ (GenerationParam k × ℂ) (Fin n → ℂ))).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt).deriv.symm
  have hp2 : (deriv g t).1.2 = deriv γε t :=
    (((ContinuousLinearMap.snd ℂ (GenerationParam k) ℂ).comp
      (ContinuousLinearMap.fst ℂ (GenerationParam k × ℂ) (Fin n → ℂ))).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt).deriv.symm
  have hz1 : (deriv g t).2 = deriv z t :=
    ((ContinuousLinearMap.snd ℂ (GenerationParam k × ℂ) (Fin n → ℂ)).hasFDerivAt.comp_hasDerivAt
      t hg.hasDerivAt).deriv.symm
  have hp1_i (i : Fin k) : (deriv g t).1.1 i = deriv (fun s => γp s i) t := by
    rw [hp1]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).hasFDerivAt.comp_hasDerivAt
      t hγp.hasDerivAt).deriv.symm
  have hz1_j (j : Fin n) : (deriv g t).2 j = deriv (fun s => z s j) t := by
    rw [hz1]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.comp_hasDerivAt
      t hz.hasDerivAt).deriv.symm
  rw [hderiv]
  conv_lhs => rw [coord_decomp_triple (deriv g t)]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, hp1_i, hp2, hz1_j]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

private theorem iteratedDeriv_comp_triple_eq {k n : ℕ}
    (γp γp' : ℂ → GenerationParam k) (γε γε' : ℂ → ℂ) (z z' : ℂ → Fin n → ℂ)
    (hγp : AnalyticAt ℂ γp 0) (hγε : AnalyticAt ℂ γε 0) (hz : AnalyticAt ℂ z 0)
    (hγp' : AnalyticAt ℂ γp' 0) (hγε' : AnalyticAt ℂ γε' 0) (hz' : AnalyticAt ℂ z' 0) :
    ∀ m : ℕ, ∀ f : (GenerationParam k × ℂ) × (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ f ((γp 0, γε 0), z 0) →
      (∀ j ≤ m,
        (∀ i : Fin k, iteratedDeriv j (fun t => γp t i) 0 = iteratedDeriv j (fun t => γp' t i) 0) ∧
        iteratedDeriv j γε 0 = iteratedDeriv j γε' 0 ∧
        (∀ i : Fin n, iteratedDeriv j (fun t => z t i) 0 = iteratedDeriv j (fun t => z' t i) 0)) →
      iteratedDeriv m (fun t => f ((γp t, γε t), z t)) 0 =
        iteratedDeriv m (fun t => f ((γp' t, γε' t), z' t)) 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hf hEq
    have h0p : γp 0 = γp' 0 := funext fun i => by
      simpa only [iteratedDeriv_zero] using (hEq 0 (Nat.zero_le m)).1 i
    have h0e : γε 0 = γε' 0 := by
      simpa only [iteratedDeriv_zero] using (hEq 0 (Nat.zero_le m)).2.1
    have h0z : z 0 = z' 0 := funext fun i => by
      simpa only [iteratedDeriv_zero] using (hEq 0 (Nat.zero_le m)).2.2 i
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero, h0p, h0e, h0z]
    | succ m =>
      let g : ℂ → (GenerationParam k × ℂ) × (Fin n → ℂ) := fun s => ((γp s, γε s), z s)
      let g' : ℂ → (GenerationParam k × ℂ) × (Fin n → ℂ) := fun s => ((γp' s, γε' s), z' s)
      have hg : AnalyticAt ℂ g 0 := (hγp.prod hγε).prod hz
      have hg' : AnalyticAt ℂ g' 0 := (hγp'.prod hγε').prod hz'
      have hf' : AnalyticAt ℂ f (g' 0) := by
        change AnalyticAt ℂ f ((γp' 0, γε' 0), z' 0)
        rwa [← h0p, ← h0e, ← h0z]
      have hNear : deriv (fun s => f (g s)) =ᶠ[𝓝 (0 : ℂ)]
          fun t =>
            (∑ i : Fin k, fderiv ℂ f (g t) ((Pi.single i 1, 0), 0) * deriv (fun s => γp s i) t) +
            fderiv ℂ f (g t) ((0, 1), 0) * deriv γε t +
            (∑ j : Fin n, fderiv ℂ f (g t) ((0, 0), Pi.single j 1) * deriv (fun s => z s j) t) := by
        filter_upwards [hg.continuousAt.eventually hf.eventually_analyticAt,
          hγp.eventually_analyticAt, hγε.eventually_analyticAt, hz.eventually_analyticAt] with
          t hft hpt het hzt
        exact deriv_triple_comp_eq hft.differentiableAt hpt.differentiableAt
          het.differentiableAt hzt.differentiableAt
      have hNear' : deriv (fun s => f (g' s)) =ᶠ[𝓝 (0 : ℂ)]
          fun t =>
            (∑ i : Fin k, fderiv ℂ f (g' t) ((Pi.single i 1, 0), 0) * deriv (fun s => γp' s i) t) +
            fderiv ℂ f (g' t) ((0, 1), 0) * deriv γε' t +
            (∑ j : Fin n, fderiv ℂ f (g' t) ((0, 0), Pi.single j 1) * deriv (fun s => z' s j) t) := by
        filter_upwards [hg'.continuousAt.eventually hf'.eventually_analyticAt,
          hγp'.eventually_analyticAt, hγε'.eventually_analyticAt, hz'.eventually_analyticAt] with
          t hft hpt het hzt
        exact deriv_triple_comp_eq hft.differentiableAt hpt.differentiableAt
          het.differentiableAt hzt.differentiableAt
      have hPartAnalytic (v : (GenerationParam k × ℂ) × (Fin n → ℂ)) :
          AnalyticAt ℂ (fun x => fderiv ℂ f x v) (g 0) :=
        ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f (g 0))).comp hf.fderiv
      have hPartAnalytic' (v : (GenerationParam k × ℂ) × (Fin n → ℂ)) :
          AnalyticAt ℂ (fun x => fderiv ℂ f x v) (g' 0) :=
        ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f (g' 0))).comp hf'.fderiv
      have hProdEq (v : (GenerationParam k × ℂ) × (Fin n → ℂ))
          (u u' : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu' : AnalyticAt ℂ u' 0)
          (huEq : ∀ j ≤ m + 1, iteratedDeriv j u 0 = iteratedDeriv j u' 0) :
          iteratedDeriv m (fun t => fderiv ℂ f (g t) v * deriv u t) 0 =
            iteratedDeriv m (fun t => fderiv ℂ f (g' t) v * deriv u' t) 0 := by
        have ha1 : ContDiffAt ℂ m (fun t => fderiv ℂ f (g t) v) 0 :=
          ((hPartAnalytic v).comp hg).contDiffAt.of_le le_top
        have ha2 : ContDiffAt ℂ m (deriv u) 0 := hu.deriv.contDiffAt.of_le le_top
        have hb1 : ContDiffAt ℂ m (fun t => fderiv ℂ f (g' t) v) 0 :=
          ((hPartAnalytic' v).comp hg').contDiffAt.of_le le_top
        have hb2 : ContDiffAt ℂ m (deriv u') 0 := hu'.deriv.contDiffAt.of_le le_top
        have hL := iteratedDeriv_mul ha1 ha2
        have hR := iteratedDeriv_mul hb1 hb2
        change iteratedDeriv m ((fun t => fderiv ℂ f (g t) v) * deriv u) 0 =
          iteratedDeriv m ((fun t => fderiv ℂ f (g' t) v) * deriv u') 0
        rw [hL, hR]
        apply Finset.sum_congr rfl
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : iteratedDeriv r (fun t => fderiv ℂ f (g t) v) 0 =
            iteratedDeriv r (fun t => fderiv ℂ f (g' t) v) 0 :=
          ih r (Nat.lt_succ_of_le hrm) (fun x => fderiv ℂ f x v) (hPartAnalytic v)
            (fun j hj => hEq j (hj.trans (Nat.le_succ_of_le hrm)))
        have h2 : iteratedDeriv (m - r) (deriv u) 0 = iteratedDeriv (m - r) (deriv u') 0 := by
          rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
          exact huEq (m - r + 1) (by omega)
        rw [h1, h2]
      have hProjP (i : Fin k) : AnalyticAt ℂ (fun s => γp s i) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt (γp 0)).comp hγp
      have hProjP' (i : Fin k) : AnalyticAt ℂ (fun s => γp' s i) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt (γp' 0)).comp
          hγp'
      have hProjZ (j : Fin n) : AnalyticAt ℂ (fun s => z s j) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt (z 0)).comp hz
      have hProjZ' (j : Fin n) : AnalyticAt ℂ (fun s => z' s j) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt (z' 0)).comp hz'
      have hTermP (i : Fin k) :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g t) ((Pi.single i 1, 0), 0) *
            deriv (fun s => γp s i) t) 0 :=
        (((hPartAnalytic ((Pi.single i 1, 0), 0)).comp hg).mul (hProjP i).deriv).contDiffAt.of_le
          le_top
      have hTermP' (i : Fin k) :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g' t) ((Pi.single i 1, 0), 0) *
            deriv (fun s => γp' s i) t) 0 :=
        (((hPartAnalytic' ((Pi.single i 1, 0), 0)).comp hg').mul
          (hProjP' i).deriv).contDiffAt.of_le le_top
      have hTermE :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g t) ((0, 1), 0) * deriv γε t) 0 :=
        (((hPartAnalytic ((0, 1), 0)).comp hg).mul hγε.deriv).contDiffAt.of_le le_top
      have hTermE' :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g' t) ((0, 1), 0) * deriv γε' t) 0 :=
        (((hPartAnalytic' ((0, 1), 0)).comp hg').mul hγε'.deriv).contDiffAt.of_le le_top
      have hTermZ (j : Fin n) :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g t) ((0, 0), Pi.single j 1) *
            deriv (fun s => z s j) t) 0 :=
        (((hPartAnalytic ((0, 0), Pi.single j 1)).comp hg).mul (hProjZ j).deriv).contDiffAt.of_le
          le_top
      have hTermZ' (j : Fin n) :
          ContDiffAt ℂ m (fun t => fderiv ℂ f (g' t) ((0, 0), Pi.single j 1) *
            deriv (fun s => z' s j) t) 0 :=
        (((hPartAnalytic' ((0, 0), Pi.single j 1)).comp hg').mul
          (hProjZ' j).deriv).contDiffAt.of_le le_top
      have hSumP : ContDiffAt ℂ m
          (fun t => ∑ i : Fin k, fderiv ℂ f (g t) ((Pi.single i 1, 0), 0) *
            deriv (fun s => γp s i) t) 0 :=
        ContDiffAt.sum (fun i _ => hTermP i)
      have hSumP' : ContDiffAt ℂ m
          (fun t => ∑ i : Fin k, fderiv ℂ f (g' t) ((Pi.single i 1, 0), 0) *
            deriv (fun s => γp' s i) t) 0 :=
        ContDiffAt.sum (fun i _ => hTermP' i)
      have hSumZ : ContDiffAt ℂ m
          (fun t => ∑ j : Fin n, fderiv ℂ f (g t) ((0, 0), Pi.single j 1) *
            deriv (fun s => z s j) t) 0 :=
        ContDiffAt.sum (fun j _ => hTermZ j)
      have hSumZ' : ContDiffAt ℂ m
          (fun t => ∑ j : Fin n, fderiv ℂ f (g' t) ((0, 0), Pi.single j 1) *
            deriv (fun s => z' s j) t) 0 :=
        ContDiffAt.sum (fun j _ => hTermZ' j)
      rw [iteratedDeriv_succ', iteratedDeriv_succ',
        (hNear.iteratedDeriv m).eq_of_nhds, (hNear'.iteratedDeriv m).eq_of_nhds]
      rw [iteratedDeriv_fun_add (hSumP.add hTermE) hSumZ,
        iteratedDeriv_fun_add hSumP hTermE,
        iteratedDeriv_fun_add (hSumP'.add hTermE') hSumZ',
        iteratedDeriv_fun_add hSumP' hTermE',
        iteratedDeriv_fun_sum (fun i _ => hTermP i),
        iteratedDeriv_fun_sum (fun i _ => hTermP' i),
        iteratedDeriv_fun_sum (fun j _ => hTermZ j),
        iteratedDeriv_fun_sum (fun j _ => hTermZ' j)]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl
          intro i _
          exact hProdEq ((Pi.single i 1, 0), 0)
            (fun s => γp s i) (fun s => γp' s i) (hProjP i) (hProjP' i)
            (fun j hj => (hEq j hj).1 i)
        · exact hProdEq ((0, 1), 0) γε γε' hγε hγε' (fun j hj => (hEq j hj).2.1)
      · apply Finset.sum_congr rfl
        intro j _
        exact hProdEq ((0, 0), Pi.single j 1)
          (fun s => z s j) (fun s => z' s j) (hProjZ j) (hProjZ' j)
          (fun r hr => (hEq r hr).2.2 j)

/-! ### Part 5: Real-slice continuous linear maps and path commutation -/

private def ofRealVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private def realPartVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private def realLiftTripleCLM (k n : ℕ) :
    (((Fin k → ℝ) × ℝ) × (Fin n → ℝ)) →L[ℝ] ((GenerationParam k × ℂ) × (Fin n → ℂ)) :=
  ((ofRealVecCLM k).prodMap Complex.ofRealCLM).prodMap (ofRealVecCLM n)

private theorem norm_ofRealVec_eq {n : ℕ} (x : Fin n → ℝ) : ‖ofRealVec x‖ = ‖x‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  simp [ofRealVec]

private theorem dist_ofRealVec_eq {n : ℕ} (x y : Fin n → ℝ) :
    dist (ofRealVec x) (ofRealVec y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : ofRealVec x - ofRealVec y = ofRealVec (x - y) := by
    funext i
    simp [ofRealVec]
  rw [hsub, norm_ofRealVec_eq]

private theorem ofRealVec_realPartVec {n : ℕ} {z : Fin n → ℂ} (hz : IsRealVec z) :
    ofRealVec (realPartVec z) = z := by
  funext i
  apply Complex.ext
  · rfl
  · exact (hz i).symm

private theorem realPartVec_ofRealVec {n : ℕ} (x : Fin n → ℝ) :
    realPartVec (ofRealVec x) = x := by
  funext i
  rfl

private theorem realLift_mem_prod {k n : ℕ}
    {a : GenerationInput k} {Tin : ℝ} {realBase : Set (Fin k → ℝ)}
    {S : Set (Fin n → ℂ)}
    (hBase : ofRealVec '' realBase ⊆ a.base)
    {x : ((Fin k → ℝ) × ℝ) × (Fin n → ℝ)}
    (hx : x ∈ (realBase ×ˢ Metric.ball (0 : ℝ) Tin) ×ˢ realSliceSet S) :
    realLiftTripleCLM k n x ∈ (a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ S := by
  refine ⟨⟨hBase ⟨x.1.1, hx.1.1, rfl⟩, ?_⟩, hx.2⟩
  have ht : ‖x.1.2‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using hx.1.2
  rw [Metric.mem_ball, dist_zero_right]
  change ‖(x.1.2 : ℂ)‖ < Tin
  simpa only [Complex.norm_real] using ht

private theorem analyticOnNhd_real_of_complex {k n : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : GenerationInput k} {Tin : ℝ} {realBase : Set (Fin k → ℝ)}
    {S : Set (Fin n → ℂ)}
    (hBase : ofRealVec '' realBase ⊆ a.base)
    {f : (GenerationParam k × ℂ) × (Fin n → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ S)) :
    AnalyticOnNhd ℝ
      (fun x : ((Fin k → ℝ) × ℝ) × (Fin n → ℝ) =>
        f ((ofRealVec x.1.1, (x.1.2 : ℂ)), ofRealVec x.2))
      ((realBase ×ˢ Metric.ball (0 : ℝ) Tin) ×ˢ realSliceSet S) := by
  intro x hx
  have hfx : AnalyticAt ℝ f (realLiftTripleCLM k n x) :=
    (hf (realLiftTripleCLM k n x) (realLift_mem_prod hBase hx)).restrictScalars
  exact hfx.comp ((realLiftTripleCLM k n).analyticAt x)

private theorem realPathEval_comm_ofRealVec {k : ℕ} {V E U C : Type}
    [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {realBase : Set (Fin k → ℝ)}
    {D : ConditionedDiagramData k V E U C}
    (hReal : IsRealCompatibleDiagram a Tin realBase D)
    {s : Fin k → ℝ} (hs : s ∈ realBase) {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) Tin) :
    ∀ {u w : V} (p : DiagramPath D.src D.tgt u w) (x : Fin (D.dim u) → ℝ),
      PathAdmissibleOn D (ofRealVec s) (t : ℂ) p (ofRealVec x) →
      ofRealVec (realPathEval D s t p x) =
        pathEval D (ofRealVec s) (t : ℂ) p (ofRealVec x) := by
  intro u w p
  induction p with
  | nil v =>
    intro x _
    rfl
  | @cons u v w st rest ih =>
    intro x hadm
    have hstReal : IsRealVec (stepEval D (ofRealVec s) (t : ℂ) st (ofRealVec x)) := by
      cases st with
      | fwd e => exact (hReal.2.2.2 e s hs t ht).1 x hadm.1
      | bwd e => exact (hReal.2.2.2 e s hs t ht).2 x hadm.1
    have hstep : ofRealVec (realStepEval D s t st x) =
        stepEval D (ofRealVec s) (t : ℂ) st (ofRealVec x) :=
      ofRealVec_realPartVec hstReal
    change ofRealVec (realPathEval D s t rest (realStepEval D s t st x)) =
      pathEval D (ofRealVec s) (t : ℂ) rest (stepEval D (ofRealVec s) (t : ℂ) st (ofRealVec x))
    rw [← hstep]
    exact ih (realStepEval D s t st x) (by simpa only [hstep] using hadm.2)

/-! ### Part 6: Main theorem proof -/

theorem S_2_1_diagram_core_v1_v1 (hOsg : T_holo_osgood) : T_2_1_diagram_core_v1 := by
  intro k a Tin V E U C _ _ _ _ D ha hD
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
  have hLabelAnalytic : AnalyticOnNhd ℂ a.label a.base := label_analyticOnNhd hOsg ha
  obtain ⟨rCoord, hrCoord, hrCoordLe⟩ := exists_pos_min D.coordBuf (fun v => (hD.2.1 v).2.2.2.1)
  obtain ⟨rConic, hrConic, hrConicLe⟩ := exists_pos_min D.conicBuf (fun v => (hD.2.1 v).2.2.2.2.1)
  obtain ⟨rComp, hrComp, hrCompLe⟩ := exists_pos_min D.compBuf (fun c => (hD.2.2.2.2 c).1)
  obtain ⟨uMin, huMin, huMinLe⟩ := exists_pos_min D.unitLower (fun u => (hD.2.2.2.1 u).1)
  obtain ⟨MMap, hMMap0, hMMapLe⟩ := exists_nonneg_max D.mapBound
  obtain ⟨MUnit, _hMUnit0, hMUnitLe⟩ := exists_nonneg_max D.unitUpper
  let rBuf : ℝ := min rCoord (min rConic rComp)
  let MCommon : ℝ := max MMap MUnit
  have hrBuf : 0 < rBuf := lt_min hrCoord (lt_min hrConic hrComp)
  have hMCommon : 0 ≤ MCommon := le_max_of_le_left hMMap0
  have hUnitInvAnalytic : ∀ u : U,
      AnalyticOnNhd ℂ
        (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
          (D.unitVal u x.1.1 x.1.2 x.2)⁻¹)
        (Ω ×ˢ D.parent (D.unitVertex u)) := by
    intro u x hx
    have hlow := ((hD.2.2.2.1 u).2.2.2 x.1.1 hx.1.1 x.1.2 hx.1.2 x.2 hx.2).1
    have hne : D.unitVal u x.1.1 x.1.2 x.2 ≠ 0 := by
      intro hz
      have hpos : 0 < D.unitLower u := (hD.2.2.2.1 u).1
      rw [hz, norm_zero] at hlow
      linarith
    exact ((hD.2.2.2.1 u).2.2.1 x hx).inv hne
  have hCompOpenAnalytic : ∀ c : C,
      IsOpen (pathAdmissibleSet D Ω (D.compPath c)) ∧
      AnalyticOnNhd ℂ
        (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
          pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
        (pathAdmissibleSet D Ω (D.compPath c)) :=
    fun c => pathEval_open_analytic ha hD (D.compPath c)
  have hCompSub : ∀ c : C, Ω ×ˢ D.compDomain c ⊆ pathAdmissibleSet D Ω (D.compPath c) := by
    intro c x hx
    exact ⟨hx.1, ((hD.2.2.2.2 c).2.2 x.1.1 hx.1.1 x.1.2 hx.1.2 x.2 hx.2).1⟩
  refine ⟨rBuf, uMin, MCommon, hrBuf, huMin, hMCommon, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Vertex buffers
    intro v
    have h1 : rBuf ≤ D.coordBuf v := (min_le_left _ _).trans (hrCoordLe v)
    have h2 : rBuf ≤ D.conicBuf v :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (hrConicLe v)
    have hhalf : rBuf / 2 < rBuf := half_lt_self hrBuf
    refine ⟨h1, h2, fun z hz => ?_, fun z hz => ?_⟩
    · exact (Metric.closedBall_subset_ball (hhalf.trans_le h1)).trans
        ((hD.2.1 v).2.2.2.2.2.1 z hz)
    · exact (Metric.closedBall_subset_ball (hhalf.trans_le h2)).trans
        ((hD.2.1 v).2.2.2.2.2.2 z hz)
  · -- (1b) Edge map bounds
    intro e
    exact (hMMapLe e).trans (le_max_left _ _)
  · -- (1c) Units and reciprocals
    intro u
    refine ⟨huMinLe u, (hMUnitLe u).trans (le_max_right _ _), hUnitInvAnalytic u, ?_⟩
    intro p hp ε hε z hz
    have hlow := ((hD.2.2.2.1 u).2.2.2 p hp ε hε z hz).1
    have hne : D.unitVal u p ε z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlow
      linarith [(hD.2.2.2.1 u).1]
    refine ⟨hne, mul_inv_cancel₀ hne, ?_⟩
    rw [norm_inv]
    exact inv_anti₀ huMin ((huMinLe u).trans hlow)
  · -- (1d) Specified finite composites
    intro c
    have hrc : rBuf ≤ D.compBuf c :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (hrCompLe c)
    have hhalf : rBuf / 2 < rBuf := half_lt_self hrBuf
    refine ⟨hrc, (hCompOpenAnalytic c).2.mono (hCompSub c), ?_⟩
    intro p hp ε hε z hz
    have hball := ((hD.2.2.2.2 c).2.2 p hp ε hε z hz).2
    exact ⟨(Metric.ball_subset_ball hrc).trans hball,
      (Metric.closedBall_subset_ball (hhalf.trans_le hrc)).trans hball⟩
  · -- (2a) Multivariate compact order-d derivative bounds (including a.label)
    intro Tc _hTc1 hTcTin d K Kc hK hKc
    let Kbase : Set (GenerationParam k × ℂ) := a.retained ×ˢ Metric.closedBall (0 : ℂ) Tc
    have hKbase : IsCompact Kbase := ha.2.1.prod (isCompact_closedBall (0 : ℂ) Tc)
    have hKbaseSub : Kbase ⊆ Ω :=
      Set.prod_mono ha.2.2.2.1 (Metric.closedBall_subset_ball hTcTin)
    obtain ⟨CLab, hCLab0, hCLab⟩ :=
      exists_iteratedFDeriv_bound_on_compact hLabelAnalytic ha.2.1 ha.2.2.2.1 d
    have hE1 : ∀ e : E, ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ m ≤ d, ∀ x ∈ Kbase ×ˢ K (D.src e),
        ‖iteratedFDeriv ℂ m
          (fun y : (GenerationParam k × ℂ) × (Fin (D.dim (D.src e)) → ℂ) =>
            D.edgeMap e y.1.1 y.1.2 y.2) x‖ ≤ Ce := fun e =>
      exists_iteratedFDeriv_bound_on_compact (hD.2.2.1 e).2.1
        (hKbase.prod (hK (D.src e)).1) (Set.prod_mono hKbaseSub (hK (D.src e)).2) d
    have hE2 : ∀ e : E, ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ m ≤ d, ∀ x ∈ Kbase ×ˢ K (D.tgt e),
        ‖iteratedFDeriv ℂ m
          (fun y : (GenerationParam k × ℂ) × (Fin (D.dim (D.tgt e)) → ℂ) =>
            D.edgeInv e y.1.1 y.1.2 y.2) x‖ ≤ Ce := fun e =>
      exists_iteratedFDeriv_bound_on_compact (hD.2.2.1 e).2.2.1
        (hKbase.prod (hK (D.tgt e)).1) (Set.prod_mono hKbaseSub (hK (D.tgt e)).2) d
    have hU1 : ∀ u : U, ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ m ≤ d, ∀ x ∈ Kbase ×ˢ K (D.unitVertex u),
        ‖iteratedFDeriv ℂ m
          (fun y : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
            D.unitVal u y.1.1 y.1.2 y.2) x‖ ≤ Cu := fun u =>
      exists_iteratedFDeriv_bound_on_compact (hD.2.2.2.1 u).2.2.1
        (hKbase.prod (hK (D.unitVertex u)).1) (Set.prod_mono hKbaseSub (hK (D.unitVertex u)).2) d
    have hU2 : ∀ u : U, ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ m ≤ d, ∀ x ∈ Kbase ×ˢ K (D.unitVertex u),
        ‖iteratedFDeriv ℂ m
          (fun y : (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) =>
            (D.unitVal u y.1.1 y.1.2 y.2)⁻¹) x‖ ≤ Cu := fun u =>
      exists_iteratedFDeriv_bound_on_compact (hUnitInvAnalytic u)
        (hKbase.prod (hK (D.unitVertex u)).1) (Set.prod_mono hKbaseSub (hK (D.unitVertex u)).2) d
    have hC1 : ∀ c : C, ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ m ≤ d, ∀ x ∈ Kbase ×ˢ Kc c,
        ‖iteratedFDeriv ℂ m
          (fun y : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
            pathEval D y.1.1 y.1.2 (D.compPath c) y.2) x‖ ≤ Cc := fun c =>
      exists_iteratedFDeriv_bound_on_compact (hCompOpenAnalytic c).2
        (hKbase.prod (hKc c).1)
        ((Set.prod_mono hKbaseSub (hKc c).2).trans (hCompSub c)) d
    choose CE1 _hCE10 hCE1 using hE1
    choose CE2 _hCE20 hCE2 using hE2
    choose CU1 _hCU10 hCU1 using hU1
    choose CU2 _hCU20 hCU2 using hU2
    choose CC1 _hCC10 hCC1 using hC1
    obtain ⟨ME1, _hME10, hME1⟩ := exists_nonneg_max CE1
    obtain ⟨ME2, _hME20, hME2⟩ := exists_nonneg_max CE2
    obtain ⟨MU1, _hMU10, hMU1⟩ := exists_nonneg_max CU1
    obtain ⟨MU2, _hMU20, hMU2⟩ := exists_nonneg_max CU2
    obtain ⟨MC1, _hMC10, hMC1⟩ := exists_nonneg_max CC1
    let Cd : ℝ := max CLab (max (max ME1 ME2) (max (max MU1 MU2) MC1))
    have hCd0 : 0 ≤ Cd := le_max_of_le_left hCLab0
    refine ⟨Cd, hCd0, fun m hm => ⟨fun p hp => (hCLab m hm p hp).trans (le_max_left _ _),
      fun p hp ε hε => ⟨?_, ?_, ?_⟩⟩⟩
    · intro e
      refine ⟨fun z hz => ?_, fun w hw => ?_⟩
      · exact (hCE1 e m hm ((p, ε), z) ⟨⟨hp, hε⟩, hz⟩).trans
          ((hME1 e).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      · exact (hCE2 e m hm ((p, ε), w) ⟨⟨hp, hε⟩, hw⟩).trans
          ((hME2 e).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    · intro u z hz
      refine ⟨?_, ?_⟩
      · exact (hCU1 u m hm ((p, ε), z) ⟨⟨hp, hε⟩, hz⟩).trans
          ((hMU1 u).trans ((le_max_left _ _).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      · exact (hCU2 u m hm ((p, ε), z) ⟨⟨hp, hε⟩, hz⟩).trans
          ((hMU2 u).trans ((le_max_right _ _).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    · intro c z hz
      exact (hCC1 c m hm ((p, ε), z) ⟨⟨hp, hε⟩, hz⟩).trans
        ((hMC1 c).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · -- (2b) 1D Taylor jet-ring restriction compatibility (including a.label)
    intro d γp γε hγp hγε hγp0 hγε0
    have hγMem : ∀ᶠ t in 𝓝 (0 : ℂ), γp t ∈ a.base ∧ γε t ∈ Metric.ball (0 : ℂ) Tin :=
      (hγp.continuousAt.eventually (ha.1.mem_nhds hγp0)).and
        (hγε.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hγε0))
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Unit invertibility in JetAlgebra d
      intro u z hz hz0
      let g : ℂ → (GenerationParam k × ℂ) × (Fin (D.dim (D.unitVertex u)) → ℂ) :=
        fun t => ((γp t, γε t), z t)
      have hg : AnalyticAt ℂ g 0 := (hγp.prod hγε).prod hz
      have hfu : AnalyticAt ℂ (fun t => D.unitVal u (γp t) (γε t) (z t)) 0 :=
        ((hD.2.2.2.1 u).2.2.1 (g 0) ⟨⟨hγp0, hγε0⟩, hz0⟩).comp hg
      have hfui : AnalyticAt ℂ (fun t => (D.unitVal u (γp t) (γε t) (z t))⁻¹) 0 :=
        (hUnitInvAnalytic u (g 0) ⟨⟨hγp0, hγε0⟩, hz0⟩).comp hg
      have hprod1 : (fun t => D.unitVal u (γp t) (γε t) (z t) *
          (D.unitVal u (γp t) (γε t) (z t))⁻¹) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
        filter_upwards [hγMem, hz.continuousAt.eventually ((hD.2.1 (D.unitVertex u)).1.mem_nhds hz0)]
          with t ht hzt
        have hlow := ((hD.2.2.2.1 u).2.2.2 (γp t) ht.1 (γε t) ht.2 (z t) hzt).1
        have hne : D.unitVal u (γp t) (γε t) (z t) ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hlow
          linarith [(hD.2.2.2.1 u).1]
        exact mul_inv_cancel₀ hne
      constructor
      · rw [← jetTrunc_mul d _ _ hfu hfui, jetTrunc_congr_nhds d hprod1, jetTrunc_const, map_one]
      · rw [residue_jetTrunc]
        exact (huMinLe u).trans ((hD.2.2.2.1 u).2.2.2 (γp 0) hγp0 (γε 0) hγε0 (z 0) hz0).1
    · -- Two-sided jet inverse identities on core
      intro e
      constructor
      · intro z _ hzCore
        funext i
        apply jetTrunc_congr_nhds d
        filter_upwards [hγMem, hzCore] with t ht hzt
        exact congrFun (((hD.2.2.1 e).2.2.2 (γp t) ht.1 (γε t) ht.2).2.2.1 (z t) hzt).2 i
      · intro w _ hwCore
        funext i
        apply jetTrunc_congr_nhds d
        filter_upwards [hγMem, hwCore] with t ht hwt
        exact congrFun (((hD.2.2.1 e).2.2.2 (γp t) ht.1 (γε t) ht.2).2.2.2 (w t) hwt).2 i
    · -- Strict order-d jet determination of every specified finite composite
      intro c γp' γε' z z' hγp' hγε' hz hz' hz0 hEqP hEqE hEqZ
      have hEqAll : ∀ j ≤ d,
          (∀ i : Fin k, iteratedDeriv j (fun t => γp t i) 0 = iteratedDeriv j (fun t => γp' t i) 0) ∧
          iteratedDeriv j γε 0 = iteratedDeriv j γε' 0 ∧
          (∀ i : Fin (D.dim (D.compStart c)),
            iteratedDeriv j (fun t => z t i) 0 = iteratedDeriv j (fun t => z' t i) 0) := by
        intro j hj
        refine ⟨fun i => ?_, ?_, fun i => ?_⟩
        · exact (jetTrunc_eq_iff d _ _).mp (congrFun hEqP i) j hj
        · exact (jetTrunc_eq_iff d _ _).mp hEqE j hj
        · exact (jetTrunc_eq_iff d _ _).mp (congrFun hEqZ i) j hj
      have hCompAt : AnalyticAt ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
            pathEval D x.1.1 x.1.2 (D.compPath c) x.2)
          ((γp 0, γε 0), z 0) :=
        (hCompOpenAnalytic c).2 ((γp 0, γε 0), z 0) (hCompSub c ⟨⟨hγp0, hγε0⟩, hz0⟩)
      funext i
      change jetTrunc d (fun t => pathEval D (γp t) (γε t) (D.compPath c) (z t) i) =
        jetTrunc d (fun t => pathEval D (γp' t) (γε' t) (D.compPath c) (z' t) i)
      rw [jetTrunc_eq_iff]
      intro j hj
      have hCoordAt : AnalyticAt ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin (D.dim (D.compStart c)) → ℂ) =>
            pathEval D x.1.1 x.1.2 (D.compPath c) x.2 i)
          ((γp 0, γε 0), z 0) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (D.dim (D.compEnd c)) => ℂ)
          i).analyticAt _).comp hCompAt
      exact iteratedDeriv_comp_triple_eq γp γp' γε γε' z z' hγp hγε hz hγp' hγε' hz'
        j _ hCoordAt (fun r hr => hEqAll r (hr.trans hj))
    · -- Strict order-d jet determination and residue matching of a.label (allowing a.label (γp 0) = 0)
      intro γp' hγp' hEqP
      refine ⟨?_, residue_jetTrunc d (fun t => a.label (γp t))⟩
      rw [jetTrunc_eq_iff]
      intro j hj
      have hFst1 : AnalyticOnNhd ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin 0 → ℂ) => x.1)
          (Ω ×ˢ (Set.univ : Set (Fin 0 → ℂ))) :=
        analyticOnNhd_fst
      have hFst2 : AnalyticOnNhd ℂ (fun y : GenerationParam k × ℂ => y.1) Ω :=
        analyticOnNhd_fst
      have hFst12 : AnalyticOnNhd ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin 0 → ℂ) => x.1.1)
          (Ω ×ˢ (Set.univ : Set (Fin 0 → ℂ))) :=
        hFst2.comp hFst1 (fun _ hx => hx.1)
      have hLabOn : AnalyticOnNhd ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin 0 → ℂ) => a.label x.1.1)
          (Ω ×ˢ (Set.univ : Set (Fin 0 → ℂ))) :=
        hLabelAnalytic.comp hFst12 (fun _ hx => hx.1.1)
      have hLabAt : AnalyticAt ℂ
          (fun x : (GenerationParam k × ℂ) × (Fin 0 → ℂ) => a.label x.1.1)
          ((γp 0, γε 0), Fin.elim0) :=
        hLabOn ((γp 0, γε 0), Fin.elim0) ⟨⟨hγp0, hγε0⟩, Set.mem_univ _⟩
      exact iteratedDeriv_comp_triple_eq γp γp' γε γε (fun _ => Fin.elim0) (fun _ => Fin.elim0)
        hγp hγε analyticAt_const hγp' hγε analyticAt_const j _ hLabAt
        (fun r hr => ⟨fun i => (jetTrunc_eq_iff d _ _).mp (congrFun hEqP i) r (hr.trans hj),
          rfl, fun i => Fin.elim0 i⟩)
  · -- (3) Real-slice real-analytic compatibility
    intro realBase hRealBaseOpen hRealBaseSub
    let ΩR : Set ((Fin k → ℝ) × ℝ) := realBase ×ˢ Metric.ball (0 : ℝ) Tin
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      exact ⟨analyticOnNhd_real_of_complex hRealBaseSub (hD.2.2.1 e).2.1,
        analyticOnNhd_real_of_complex hRealBaseSub (hD.2.2.1 e).2.2.1⟩
    · intro u
      exact ⟨analyticOnNhd_real_of_complex hRealBaseSub (hD.2.2.2.1 u).2.2.1,
        analyticOnNhd_real_of_complex hRealBaseSub (hUnitInvAnalytic u)⟩
    · intro c
      exact analyticOnNhd_real_of_complex hRealBaseSub ((hCompOpenAnalytic c).2.mono (hCompSub c))
    · intro hRealCompat
      refine ⟨?_, ?_⟩
      · intro e
        have hFwdR : AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
            (ΩR ×ˢ realSliceSet (D.parent (D.src e))) := fun x hx =>
          ((realPartVecCLM (D.dim (D.tgt e))).analyticAt _).comp
            (analyticOnNhd_real_of_complex hRealBaseSub (hD.2.2.1 e).2.1 x hx)
        have hBwdR : AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
            (ΩR ×ˢ realSliceSet (D.parent (D.tgt e))) := fun x hx =>
          ((realPartVecCLM (D.dim (D.src e))).analyticAt _).comp
            (analyticOnNhd_real_of_complex hRealBaseSub (hD.2.2.1 e).2.2.1 x hx)
        refine ⟨hFwdR, hBwdR, fun s hs t ht => ⟨?_, ?_⟩⟩
        · intro x hx
          have hp : ofRealVec s ∈ a.base := hRealBaseSub ⟨s, hs, rfl⟩
          have hε : (t : ℂ) ∈ Metric.ball (0 : ℂ) Tin := by
            have ht' : ‖t‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using ht
            simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht'
          have hPar : ofRealVec x ∈ D.parent (D.src e) :=
            (hD.2.1 (D.src e)).2.2.2.2.2.1 (ofRealVec x) hx
              (Metric.mem_ball_self (hD.2.1 (D.src e)).2.2.2.1)
          have hEq := ofRealVec_realPartVec ((hRealCompat.2.2.2 e s hs t ht).1 x hPar)
          have hInv := ((hD.2.2.1 e).2.2.2 (ofRealVec s) hp (t : ℂ) hε).2.2.1 (ofRealVec x) hx
          have hTgt : realStepEval D s t (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) := by
            change ofRealVec (realPartVec (D.edgeMap e (ofRealVec s) (t : ℂ) (ofRealVec x))) ∈
              D.parent (D.tgt e)
            simpa only [hEq] using hInv.1
          refine ⟨hTgt, ?_⟩
          change realPartVec (D.edgeInv e (ofRealVec s) (t : ℂ)
            (ofRealVec (realPartVec (D.edgeMap e (ofRealVec s) (t : ℂ) (ofRealVec x))))) = x
          rw [hEq, hInv.2, realPartVec_ofRealVec]
        · intro y hy
          have hp : ofRealVec s ∈ a.base := hRealBaseSub ⟨s, hs, rfl⟩
          have hε : (t : ℂ) ∈ Metric.ball (0 : ℂ) Tin := by
            have ht' : ‖t‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using ht
            simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht'
          have hPar : ofRealVec y ∈ D.parent (D.tgt e) :=
            (hD.2.1 (D.tgt e)).2.2.2.2.2.1 (ofRealVec y) hy
              (Metric.mem_ball_self (hD.2.1 (D.tgt e)).2.2.2.1)
          have hEq := ofRealVec_realPartVec ((hRealCompat.2.2.2 e s hs t ht).2 y hPar)
          have hInv := ((hD.2.2.1 e).2.2.2 (ofRealVec s) hp (t : ℂ) hε).2.2.2 (ofRealVec y) hy
          have hSrc : realStepEval D s t (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) := by
            change ofRealVec (realPartVec (D.edgeInv e (ofRealVec s) (t : ℂ) (ofRealVec y))) ∈
              D.parent (D.src e)
            simpa only [hEq] using hInv.1
          refine ⟨hSrc, ?_⟩
          change realPartVec (D.edgeMap e (ofRealVec s) (t : ℂ)
            (ofRealVec (realPartVec (D.edgeInv e (ofRealVec s) (t : ℂ) (ofRealVec y))))) = y
          rw [hEq, hInv.2, realPartVec_ofRealVec]
      · intro c
        have hComm : ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
            ∀ x ∈ realSliceSet (D.compDomain c),
              ofRealVec (realPathEval D s t (D.compPath c) x) =
                pathEval D (ofRealVec s) (t : ℂ) (D.compPath c) (ofRealVec x) := by
          intro s hs t ht x hx
          have hp : ofRealVec s ∈ a.base := hRealBaseSub ⟨s, hs, rfl⟩
          have hε : (t : ℂ) ∈ Metric.ball (0 : ℂ) Tin := by
            have ht' : ‖t‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using ht
            simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht'
          exact realPathEval_comm_ofRealVec hRealCompat hs ht (D.compPath c) x
            ((hD.2.2.2.2 c).2.2 (ofRealVec s) hp (t : ℂ) hε (ofRealVec x) hx).1
        have hOpenPre : IsOpen (realLiftTripleCLM k (D.dim (D.compStart c)) ⁻¹'
            pathAdmissibleSet D Ω (D.compPath c)) :=
          (hCompOpenAnalytic c).1.preimage (realLiftTripleCLM k (D.dim (D.compStart c))).continuous
        have hCompRealAnalytic : AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
            (ΩR ×ˢ realSliceSet (D.compDomain c)) := by
          intro x hx
          have hxMem : realLiftTripleCLM k (D.dim (D.compStart c)) x ∈
              pathAdmissibleSet D Ω (D.compPath c) :=
            hCompSub c (realLift_mem_prod hRealBaseSub hx)
          have hPreMem : x ∈ (ΩR ×ˢ Set.univ) ∩
              (realLiftTripleCLM k (D.dim (D.compStart c)) ⁻¹'
                pathAdmissibleSet D Ω (D.compPath c)) :=
            ⟨⟨hx.1, Set.mem_univ _⟩, hxMem⟩
          have hPreOpen : IsOpen ((ΩR ×ˢ Set.univ) ∩
              (realLiftTripleCLM k (D.dim (D.compStart c)) ⁻¹'
                pathAdmissibleSet D Ω (D.compPath c))) :=
            ((hRealBaseOpen.prod Metric.isOpen_ball).prod isOpen_univ).inter hOpenPre
          have hComplexReal : AnalyticAt ℝ
              (fun y : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
                realPartVec (pathEval D (ofRealVec y.1.1) (y.1.2 : ℂ) (D.compPath c) (ofRealVec y.2)))
              x :=
            ((realPartVecCLM (D.dim (D.compEnd c))).analyticAt _).comp
              (((hCompOpenAnalytic c).2 _ hxMem).restrictScalars.comp
                ((realLiftTripleCLM k (D.dim (D.compStart c))).analyticAt x))
          refine hComplexReal.congr ?_
          filter_upwards [hPreOpen.mem_nhds hPreMem] with y hy
          have hEqY := realPathEval_comm_ofRealVec hRealCompat hy.1.1.1 hy.1.1.2
            (D.compPath c) y.2 hy.2.2
          rw [← hEqY, realPartVec_ofRealVec]
        refine ⟨hCompRealAnalytic, fun s hs t ht x hx => ?_⟩
        have hp : ofRealVec s ∈ a.base := hRealBaseSub ⟨s, hs, rfl⟩
        have hε : (t : ℂ) ∈ Metric.ball (0 : ℂ) Tin := by
          have ht' : ‖t‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using ht
          simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht'
        have hrc : rBuf ≤ D.compBuf c :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (hrCompLe c)
        have hBallC := (Metric.ball_subset_ball hrc).trans
          ((hD.2.2.2.2 c).2.2 (ofRealVec s) hp (t : ℂ) hε (ofRealVec x) hx).2
        have hCommX := hComm s hs t ht x hx
        have hBallR : Metric.ball (realPathEval D s t (D.compPath c) x) rBuf ⊆
            realSliceSet (D.parent (D.compEnd c)) := by
          intro y hy
          change ofRealVec y ∈ D.parent (D.compEnd c)
          apply hBallC
          rw [← hCommX, Metric.mem_ball, dist_ofRealVec_eq]
          exact Metric.mem_ball.mp hy
        exact ⟨hCommX, hBallR,
          (Metric.closedBall_subset_ball (half_lt_self hrBuf)).trans hBallR⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
