module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_repair_coboundary_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Asymptotics
open scoped Topology BigOperators

private class FT13RepairGluingHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_1_repair_coboundary_target_germ [FT13RepairGluingHyp T_5_1_repair_coboundary_target_germ] : T_5_1_repair_coboundary_target_germ := FT13RepairGluingHyp.out

private theorem coeffSum {ι : Type} (N k : ℕ) (s : Finset ι) (f : ι → JetAlgebra N) :
    jetCoeff N (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff N (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem hamiltonianLogSlice_coeff (basic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (c : ℕ → ℕ → ℂ) :
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
        hamiltonianLogSlice N r c := by
  simp only [coeffSum, hamiltonianLogSlice]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases inRange : i + 1 + j ≤ N
  · rw [← Algebra.smul_def, (basic N).2.1, (basic N).2.2.2.2.1 _ _ inRange]
    split <;> simp_all
  · have big : N + 1 ≤ i + 1 + j := by omega
    have e : N + 1 + ((i + 1 + j) - (N + 1)) = i + 1 + j := by omega
    have nil : parameter N ^ (i + 1 + j) = 0 := by
      rw [← e, pow_add, parameter_pow_succ, zero_mul]
    have ne : r ≠ i + 1 + j := by omega
    simp [nil, ne, jetCoeff]

private theorem generationContactField_congr {h h' f f' : P9Pt → ℂ} {z : P9Pt}
    (hh : h =ᶠ[𝓝 z] h') (hf : f =ᶠ[𝓝 z] f') :
    p9ContactField h f z = p9ContactField h' f' z := by
  have dh : fderiv ℂ h z = fderiv ℂ h' z := hh.fderiv_eq
  have df : fderiv ℂ f z = fderiv ℂ f' z := hf.fderiv_eq
  simp only [p9ContactField, p9D, hh.self_of_nhds, dh, df]

private theorem generationContactField_zero (h : P9Pt → ℂ) (z : P9Pt) :
    p9ContactField h (fun _ => 0) z = 0 := by
  simp [p9ContactField, p9D]

private theorem generationParameter_power_zero (N m : ℕ) (large : N + 1 ≤ m) :
    parameter N ^ m = 0 := by
  have sum : N + 1 + (m - (N + 1)) = m := by omega
  rw [← sum, pow_add, parameter_pow_succ, zero_mul]

private theorem generationJetCoeff_sum {ι : Type} (N k : ℕ)
    (s : Finset ι) (f : ι → JetAlgebra N) :
    jetCoeff N (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff N (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem generationLogAction_increases_order (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N)
    (d : ℕ) (input : ∀ w l, l < d → jetCoeff N (f w) l = 0)
    (z : P9Pt) (r : ℕ) (hr : r < d + 1) :
    jetCoeff N (generationLogAction N h f z) r = 0 := by
  simp only [generationLogAction, generationJetCoeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l < d
  · have vanishes : (fun w => jetCoeff N (f w) l) = (fun _ : P9Pt => (0 : ℂ)) :=
      funext fun w => input w l hl
    rw [vanishes, generationContactField_zero]
    simp [jetCoeff]
  · by_cases e : k + 1 + l ≤ N
    · have ne : r ≠ k + 1 + l := by omega
      rw [← Algebra.smul_def, (basic N).2.1, (basic N).2.2.2.2.1 _ _ e]
      simp only [ne, ↓reduceIte, mul_zero]
    · rw [generationParameter_power_zero N _ (by omega), mul_zero]
      simp [jetCoeff]

private theorem generationLogAction_iterate_order (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (d : ℕ) :
    ∀ z r, r < d → jetCoeff N (((generationLogAction N h)^[d]) f z) r = 0 := by
  induction d with
  | zero =>
      intro z r hr
      exact (Nat.not_lt_zero r hr).elim
  | succ d ih =>
      intro z r hr
      rw [Function.iterate_succ_apply']
      exact generationLogAction_increases_order basic N h _ d ih z r hr

private theorem generationLogAction_nilpotent (basic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt) :
    ((generationLogAction N h)^[N + 1]) f z = 0 := by
  apply (basic N).2.2.2.2.2
  intro r hr
  rw [generationLogAction_iterate_order basic N h f (N + 1) z r (Nat.lt_succ_of_le hr)]
  simp [jetCoeff]

private theorem generationLogAction_restriction (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (h h' : ℕ → P9Pt → ℂ)
    (f : P9Pt → JetAlgebra (n + 1)) (g : P9Pt → JetAlgebra n) {U : Set P9Pt}
    (openU : IsOpen U)
    (logs : ∀ w ∈ U, ∀ k ≤ n, h k w = h' k w)
    (input : ∀ w ∈ U, restriction n (f w) = g w) (z : P9Pt) (hz : z ∈ U) :
    restriction n (generationLogAction (n + 1) h f z) = generationLogAction n h' g z := by
  let term := fun k l => restriction n
    (algebraMap ℂ (JetAlgebra (n + 1))
      (p9ContactField (h (k + 1)) (fun w => jetCoeff (n + 1) (f w) l) z) *
      parameter (n + 1) ^ (k + 1 + l))
  have high (k l) (large : n + 1 ≤ k + 1 + l) : term k l = 0 := by
    dsimp [term]
    rw [map_mul, map_pow, restriction_parameter, generationParameter_power_zero n _ large, mul_zero]
  have low (k l) (hk : k < n) (hl : l ≤ n) :
      term k l = algebraMap ℂ (JetAlgebra n)
        (p9ContactField (h' (k + 1)) (fun w => jetCoeff n (g w) l) z) *
          parameter n ^ (k + 1 + l) := by
    have eqLog : h (k + 1) =ᶠ[𝓝 z] h' (k + 1) := by
      filter_upwards [openU.mem_nhds hz] with w hw
      exact logs w hw (k + 1) (Nat.succ_le_of_lt hk)
    have eqInput : (fun w => jetCoeff (n + 1) (f w) l) =ᶠ[𝓝 z] (fun w => jetCoeff n (g w) l) := by
      filter_upwards [openU.mem_nhds hz] with w hw
      have c := coeff n (n + 1) (Nat.le_succ n) (f w) l
      change jetCoeff n (restriction n (f w)) l = _ at c
      rw [input w hw] at c
      simp only [hl, ↓reduceIte] at c
      exact c.symm
    have eqCoefficient :
        restriction n (algebraMap ℂ (JetAlgebra (n + 1))
          (p9ContactField (h (k + 1)) (fun w => jetCoeff (n + 1) (f w) l) z)) =
        algebraMap ℂ (JetAlgebra n) (p9ContactField (h' (k + 1)) (fun w => jetCoeff n (g w) l) z) :=
      ((restriction n).commutes _).trans
        (congrArg (algebraMap ℂ (JetAlgebra n)) (generationContactField_congr eqLog eqInput))
    have eqPower : restriction n (parameter (n + 1) ^ (k + 1 + l)) = parameter n ^ (k + 1 + l) := by
      rw [map_pow, restriction_parameter]
    exact (map_mul (restriction n) _ _).trans (congrArg₂ (· * ·) eqCoefficient eqPower)
  simp only [generationLogAction, map_sum]
  change (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range ((n + 1) + 1), term k l) = _
  calc
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range ((n + 1) + 1), term k l := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.le_succ n))
      intro k _ nk
      have hk : n ≤ k := Nat.le_of_not_gt (fun h => nk (Finset.mem_range.mpr h))
      apply Finset.sum_eq_zero
      intro l _
      exact high k l (by omega)
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n + 1), term k l := by
      apply Finset.sum_congr rfl
      intro k _
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.le_succ (n + 1)))
      intro l _ nl
      have hl : n + 1 ≤ l := Nat.le_of_not_gt (fun h => nl (Finset.mem_range.mpr h))
      exact high k l (by omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      exact low k l (Finset.mem_range.mp hk) (Nat.le_of_lt_succ (Finset.mem_range.mp hl))

private theorem generationPointFromLog_restriction
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (h h' : ℕ → P9Pt → ℂ) {U : Set P9Pt} (openU : IsOpen U)
    (logs : ∀ w ∈ U, ∀ k ≤ n, h k w = h' k w)
    (i j : K5Chart) (z : P9Pt) (hz : k5Transition i j z ∈ U) (d : Fin 5) :
    restriction n (generationPointFromLog (n + 1) h i j z d) =
      generationPointFromLog n h' i j z d := by
  let f := fun w : P9Pt => algebraMap ℂ (JetAlgebra (n + 1)) (w d)
  let g := fun w : P9Pt => algebraMap ℂ (JetAlgebra n) (w d)
  have iter (m : ℕ) : ∀ w ∈ U,
      restriction n (((generationLogAction (n + 1) h)^[m]) f w) =
        ((generationLogAction n h')^[m]) g w := by
    induction m with
    | zero =>
        intro w _
        exact (restriction n).commutes (w d)
    | succ m ih =>
        intro w hw
        simp only [Function.iterate_succ_apply']
        exact generationLogAction_restriction coeff n h h' _ _ openU logs ih w hw
  have term (m : ℕ) :
      restriction n (algebraMap ℂ (JetAlgebra (n + 1)) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
        ((generationLogAction (n + 1) h)^[m]) f (k5Transition i j z)) =
      algebraMap ℂ (JetAlgebra n) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
        ((generationLogAction n h')^[m]) g (k5Transition i j z) := by
    rw [map_mul, (restriction n).commutes, iter m _ hz]
  simp only [generationPointFromLog, map_sum]
  change (∑ m ∈ Finset.range ((n + 1) + 1),
    restriction n (algebraMap ℂ _ (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
      ((generationLogAction (n + 1) h)^[m]) f (k5Transition i j z))) = _
  simp only [term]
  rw [Finset.sum_range_succ]
  simp only [generationLogAction_nilpotent basic n h' g, mul_zero, add_zero, g]

private theorem logRow (basic : T_5_jet_coeff_basic) {N r : ℕ} (hr : r ≤ N)
    (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (x : P9Pt) :
    jetCoeff N (generationLogAction N h f x) r =
      hamiltonianLogSlice N r
        (fun i l => p9ContactField (h (i + 1)) (fun y => jetCoeff N (f y) l) x) :=
  hamiltonianLogSlice_coeff basic N r hr _

private theorem logNoConstant (basic : T_5_jet_coeff_basic) {N : ℕ}
    (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) :
    (fun w => jetCoeff N (generationLogAction N h f w) 0) = 0 := by
  funext w
  rw [logRow basic (Nat.zero_le _)]
  simp [hamiltonianLogSlice, show ∀ i l : ℕ, 0 ≠ i + 1 + l by omega]

private theorem fieldGerm {h k f g : P9Pt → ℂ} {x : P9Pt}
    (hk : h =ᶠ[𝓝 x] k) (fg : f =ᶠ[𝓝 x] g) :
    p9ContactField h f x = p9ContactField k g x := by
  simp only [p9ContactField, p9D, hk.self_of_nhds, hk.fderiv_eq (𝕜 := ℂ), fg.fderiv_eq (𝕜 := ℂ)]

private theorem iterateRows (basic : T_5_jet_coeff_basic) (n : ℕ) (h k : ℕ → P9Pt → ℂ)
    (U : Set P9Pt) (op : IsOpen U) (lower : ∀ d, 1 ≤ d → d ≤ n → Set.EqOn (h d) (k d) U)
    (f : P9Pt → JetAlgebra (n + 1)) (m : ℕ) :
    ∀ r ≤ n + 1, (r ≤ n ∨ m ≠ 1) → ∀ x ∈ U,
      jetCoeff (n + 1) (((generationLogAction (n + 1) h)^[m]) f x) r =
      jetCoeff (n + 1) (((generationLogAction (n + 1) k)^[m]) f x) r := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro r hr useRow x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      logRow basic hr, logRow basic hr]
    unfold hamiltonianLogSlice
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro l _
    by_cases degree : r = i + 1 + l
    · simp only [degree, ↓reduceIte]
      by_cases prev : i + 1 ≤ n
      · apply fieldGerm
        · have near : ∀ᶠ w in 𝓝 x, w ∈ U := op.mem_nhds hx
          exact near.mono fun w hw => lower (i + 1) (by omega) prev hw
        · have near : ∀ᶠ w in 𝓝 x, w ∈ U := op.mem_nhds hx
          exact near.mono fun w hw => ih l (by omega) (Or.inl (by omega)) w hw
      · have l0 : l = 0 := by omega
        have mpos : m ≠ 0 := by omega
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos
        simp only [l0, Function.iterate_succ_apply', logNoConstant basic]
        simp [p9ContactField, p9D]
    · simp only [degree, ↓reduceIte]

private theorem coordinateFirst (basic : T_5_jet_coeff_basic) (n : ℕ)
    (h : ℕ → P9Pt → ℂ) (x : P9Pt) (q : Fin 5) :
    jetCoeff (n + 1) (generationLogAction (n + 1) h (fun w => algebraMap ℂ _ (w q)) x) (n + 1) =
      p9ContactField (h (n + 1)) (fun w => w q) x := by
  have read0 : (fun w : P9Pt => jetCoeff (n + 1) (algebraMap ℂ _ (w q)) 0) = fun w => w q := by
    funext w
    rw [(basic (n + 1)).2.2.2.1]
    simp only [↓reduceIte]
  have readOther (l : ℕ) (hl : l ≠ 0) :
      (fun w : P9Pt => jetCoeff (n + 1) (algebraMap ℂ _ (w q)) l) = fun _ => 0 := by
    funext w
    rw [(basic (n + 1)).2.2.2.1]
    simp only [hl, ↓reduceIte]
  rw [logRow basic le_rfl]
  unfold hamiltonianLogSlice
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single 0]
    · rw [Nat.add_zero]
      simp only [↓reduceIte]
      change p9ContactField (h (n + 1)) (fun w => jetCoeff (n + 1) (algebraMap ℂ _ (w q)) 0) x = _
      rw [read0]
    · intro l _ hl
      have hne : n + 1 ≠ n + 1 + l := by omega
      simp only [hne, ↓reduceIte]
    · simp
  · intro i hi ne
    apply Finset.sum_eq_zero
    intro l _
    by_cases exponent : n + 1 = i + 1 + l
    · have ilt : i < n + 1 := Finset.mem_range.mp hi
      have nz : l ≠ 0 := by omega
      simp only [exponent, ↓reduceIte]
      change p9ContactField (h (i + 1)) (fun w => jetCoeff (n + 1) (algebraMap ℂ _ (w q)) l) x = 0
      rw [readOther l nz]
      simp [p9ContactField, p9D]
    · simp only [exponent, ↓reduceIte]
  · simp

private theorem contactLogHighestCoordinateRead (basic : T_5_jet_coeff_basic)
    (n : ℕ) (h k : ℕ → P9Pt → ℂ) (U : Set P9Pt) (op : IsOpen U)
    (lower : ∀ d, 1 ≤ d → d ≤ n → Set.EqOn (h d) (k d) U)
    (i j : K5Chart) (z : P9Pt) (inside : k5Transition i j z ∈ U) (q : Fin 5) :
    let y := k5Transition i j z
    jetCoeff (n + 1) (generationPointFromLog (n + 1) h i j z q) (n + 1) -
      jetCoeff (n + 1) (generationPointFromLog (n + 1) k i j z q) (n + 1) =
        p9ContactField (k (n + 1)) (fun w => w q) y -
          p9ContactField (h (n + 1)) (fun w => w q) y := by
  intro y
  let f := fun w : P9Pt => algebraMap ℂ (JetAlgebra (n + 1)) (w q)
  let A := fun (g : ℕ → P9Pt → ℂ) m =>
    jetCoeff (n + 1) (((generationLogAction (n + 1) g)^[m]) f y) (n + 1)
  let c := fun m : ℕ => ((-1 : ℂ) ^ m) / (m.factorial : ℂ)
  have expand (g : ℕ → P9Pt → ℂ) :
      jetCoeff (n + 1) (generationPointFromLog (n + 1) g i j z q) (n + 1) =
        ∑ m ∈ Finset.range (n + 1 + 1), c m * A g m := by
    unfold generationPointFromLog
    have coeffSum (s : Finset ℕ) (F : ℕ → JetAlgebra (n + 1)) :
        jetCoeff (n + 1) (∑ m ∈ s, F m) (n + 1) = ∑ m ∈ s, jetCoeff (n + 1) (F m) (n + 1) := by
      simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
    rw [coeffSum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Algebra.smul_def, (basic (n + 1)).2.1]
  change jetCoeff (n + 1) _ (n + 1) - jetCoeff (n + 1) _ (n + 1) = _
  rw [expand, expand, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · have read (g : ℕ → P9Pt → ℂ) : A g 1 = p9ContactField (g (n + 1)) (fun w => w q) y := by
      simpa only [A, Function.iterate_one] using coordinateFirst basic n g y q
    have one : c 1 = -1 := by simp [c]
    rw [one, read h, read k]
    ring
  · intro m _ hm
    have eq : A h m = A k m :=
      iterateRows basic n h k U op lower f m (n + 1) le_rfl (Or.inr hm) y inside
    rw [eq, sub_self]
  · simp

private theorem contactLogHighestRepair_shift
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (h k : ℕ → P9Pt → ℂ) (b : P9Pt → ℂ) {U : Set P9Pt} (op : IsOpen U)
    (lower : ∀ z ∈ U, ∀ d ≤ n, h d z = k d z)
    (shift : Set.EqOn (k (n + 1)) (fun y => h (n + 1) y - b y) U)
    (i j : K5Chart) (z : P9Pt) (inside : k5Transition i j z ∈ U)
    (ah : DifferentiableAt ℂ (h (n + 1)) (k5Transition i j z))
    (ab : DifferentiableAt ℂ b (k5Transition i j z)) (q : Fin 5) :
    generationPointFromLog (n + 1) k i j z q - generationPointFromLog (n + 1) h i j z q =
      p81ContactVector b (k5Transition i j z) q • highestGenerator n := by
  let y := k5Transition i j z
  let E := generationPointFromLog (n + 1) k i j z q - generationPointFromLog (n + 1) h i j z q
  have lowNew := generationPointFromLog_restriction basic coeff n k h op
    (fun w hw d hd => (lower w hw d hd).symm) i j z inside q
  have lowOld := generationPointFromLog_restriction basic coeff n h h op
    (fun _ _ _ _ => rfl) i j z inside q
  have highest : E ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (_ - _) = 0
    rw [map_sub, lowNew, lowOld, sub_self]
  have germ : k (n + 1) =ᶠ[𝓝 y] (fun w => h (n + 1) w - b w) :=
    (show ∀ᶠ w in 𝓝 y, w ∈ U from op.mem_nhds inside).mono fun _ hw => shift hw
  have shiftDeriv (d : Fin 5) : p9D d (k (n + 1)) y = p9D d (h (n + 1)) y - p9D d b y := by
    unfold p9D
    rw [germ.fderiv_eq (𝕜 := ℂ)]
    exact congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single d 1))
      (ah.hasFDerivAt.sub ab.hasFDerivAt).fderiv
  have coordD (d s : Fin 5) : p9D d (fun w => w s) y = (Pi.single d (1 : ℂ) : P9Pt) s :=
    congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single d 1))
      ((hasFDerivAt_apply (𝕜 := ℂ) s y).fderiv)
  have row := contactLogHighestCoordinateRead basic n k h U op
    (fun d _ hd w hw => (lower w hw d hd).symm) i j z inside q
  dsimp only at row
  have vectorRow : p9ContactField (h (n + 1)) (fun w => w q) y -
      p9ContactField (k (n + 1)) (fun w => w q) y = p81ContactVector b y q := by
    fin_cases q <;> simp [p9ContactField, p81ContactVector, coordD, shiftDeriv,
      germ.self_of_nhds] <;> ring
  have top : jetCoeff (n + 1) E (n + 1) = p81ContactVector b y q := by
    have subtract (a b : JetAlgebra (n + 1)) :
        jetCoeff (n + 1) (a - b) (n + 1) = jetCoeff (n + 1) a (n + 1) - jetCoeff (n + 1) b (n + 1) := by
      simp only [jetCoeff, map_sub, Polynomial.coeff_sub]
    rw [show E = _ from rfl, subtract]
    exact row.trans vectorRow
  obtain ⟨c, hc⟩ := (mem_highestIdeal_iff n E).mp highest
  have one : jetCoeff (n + 1) (highestGenerator n) (n + 1) = 1 := by
    simpa [highestGenerator] using (basic (n + 1)).2.2.2.2.1 (n + 1) (n + 1) le_rfl
  rw [hc, (basic (n + 1)).2.1, one, mul_one] at top
  change E = p81ContactVector b y q • highestGenerator n
  exact hc.trans (congrArg (fun a : ℂ => a • highestGenerator n) top)

private theorem sec5RepairFromCochain_point_shift
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    (sec5RepairFromCochain n P C b).point i j x d - C.point i j x d =
      p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n := by
  change C.point i j x d + _ - C.point i j x d = _
  abel

private theorem sec5RepairFromCochain_point_restriction
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    restriction n ((sec5RepairFromCochain n P C b).point i j x d) =
      restriction n (C.point i j x d) := by
  change restriction n (C.point i j x d +
    p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n) = _
  rw [map_add, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
    smul_zero, add_zero]

private theorem sec5RepairFromCochain_log_restriction
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (r : ℕ) (hr : r ≤ n) :
    (sec5RepairFromCochain n P C b).logCoeff i j r x = C.logCoeff i j r x := by
  have diff : r ≠ n + 1 := by omega
  simp [sec5RepairFromCochain, diff]

private theorem sec5RepairFromCochain_independent_point
    (basic : T_5_jet_coeff_basic) (coeff : T_5_jet_coeff_truncate)
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (i j : K5Chart) (ind : P.independent i j) (x : P9Pt) {U : Set P9Pt}
    (op : IsOpen U) (there : k5Transition i j x ∈ U)
    (oldLog : DifferentiableAt ℂ (C.logCoeff i j (n + 1)) (k5Transition i j x))
    (newPart : DifferentiableAt ℂ (b i j) (k5Transition i j x))
    (oldPoint : C.point i j x = generationPointFromLog (n + 1) (C.logCoeff i j) i j x) :
    let D := sec5RepairFromCochain n P C b
    D.point i j x = generationPointFromLog (n + 1) (D.logCoeff i j) i j x := by
  intro D
  have small (z : P9Pt) (_ : z ∈ U) (r : ℕ) (hr : r ≤ n) :
      C.logCoeff i j r z = D.logCoeff i j r z :=
    (sec5RepairFromCochain_log_restriction n P C b i j z r hr).symm
  have high : Set.EqOn (D.logCoeff i j (n + 1)) (fun y => C.logCoeff i j (n + 1) y - b i j y) U := by
    intro y _
    simp [D, sec5RepairFromCochain, ind]
  funext d
  have shift := contactLogHighestRepair_shift basic coeff n (C.logCoeff i j) (D.logCoeff i j)
    (b i j) op small high i j x there oldLog newPart d
  rw [← congrFun oldPoint d] at shift
  have eq := sub_eq_iff_eq_add.mp shift
  change C.point i j x d +
    p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n =
      generationPointFromLog (n + 1) (D.logCoeff i j) i j x d
  exact (add_comm _ _).trans eq.symm

private theorem bracketRead (h f : P9Pt → ℂ) (x : P9Pt) :
    p9Bracket h f x = fderiv ℂ f x (p81ContactVector h x) - p9D 0 h x * f x := by
  unfold p9Bracket
  congr 1
  have basis (v : P9Pt) : fderiv ℂ f x v = ∑ i : Fin 5, v i * p9D i f x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, map_smul, smul_eq_mul, p9D]
  rw [basis]
  simp [p9ContactField, p81ContactVector, Fin.sum_univ_succ]
  ring

private theorem flatHamiltonianFieldTransport (nat : T_5_contact_bracket_chart_naturality)
    (flat : T_5_flat_charts_contact) (i j : K5Chart) (x : P9Pt) (hx : x ∈ k5Overlap i j)
    (h : P9Pt → ℂ) (ah : DifferentiableAt ℂ h (k5Transition i j x)) :
    let T := k5Transition i j
    let H := fun y => (k5Multiplier i j y)⁻¹ * h (T y)
    fderiv ℂ T x (p81ContactVector H x) = p81ContactVector h (T x) := by
  intro T H
  let w := fun y => (k5Multiplier i j y)⁻¹
  let v := p81ContactVector H x
  let target := p81ContactVector h (T x)
  have atT := (flat.1 i j x hx).1
  have aw : DifferentiableAt ℂ w x := by
    by_cases u : i.1 = j.1 <;> by_cases s : i.2 = j.2 <;> simp [w, k5Multiplier, u, s] <;> fun_prop
  have dc := hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) (T x)
  have one := nat i j h (fun _ => 1) x hx ah dc.differentiableAt
  have unit : w x ≠ 0 := inv_ne_zero one.1
  have scale : fderiv ℂ w x v - p9D 0 H x * w x = w x * (0 - p9D 0 h (T x)) := by
    have a := one.2
    change p9Bracket H (fun y => w y * 1) x = w x * p9Bracket h (fun _ => 1) (T x) at a
    simp only [mul_one, bracketRead] at a
    rw [dc.fderiv] at a
    exact a
  funext d
  let q := fun y : P9Pt => y d
  let g := fun y => q (T y)
  let π : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj d
  have dq : HasFDerivAt q π (T x) := hasFDerivAt_apply d (T x) (𝕜 := ℂ)
  have dg : HasFDerivAt g (π.comp (fderiv ℂ T x)) x := dq.comp x atT.hasFDerivAt
  have a := (nat i j h q x hx ah dq.differentiableAt).2
  change p9Bracket H (fun y => w y * g y) x = w x * p9Bracket h q (T x) at a
  rw [bracketRead, bracketRead, (aw.hasFDerivAt.fun_mul dg).fderiv, dq.fderiv] at a
  change w x * ((fderiv ℂ T x v) d) + g x * (fderiv ℂ w x v) -
    p9D 0 H x * (w x * g x) = w x * (target d - p9D 0 h (T x) * g x) at a
  apply mul_left_cancel₀ unit
  change w x * (fderiv ℂ T x v) d = w x * target d
  linear_combination a - (g x) * scale

private theorem contactSectionPush_differentiable (flat : T_5_flat_charts_contact)
    (atlas : T_5_flat_charts_cocycle) (i j : K5Chart) (x : P9Pt) (ox : x ∈ k5Overlap i j)
    (b : P9Pt → ℂ) (ab : DifferentiableAt ℂ b x) :
    DifferentiableAt ℂ (contactSectionPush i j b) (k5Transition i j x) := by
  obtain ⟨back, eval⟩ := atlas.2.1 i j x ox
  have reverseDiff := (flat.1 j i (k5Transition i j x) back).1
  have multDiff : DifferentiableAt ℂ (k5Multiplier i j) x := by
    have varying (d : Fin 5) : DifferentiableAt ℂ (fun y : P9Pt => y d) x :=
      (hasFDerivAt_apply d x (𝕜 := ℂ)).differentiableAt
    unfold k5Multiplier
    by_cases a : i.1 = j.1
    · simp only [a, ↓reduceIte, one_mul]
      by_cases b : i.2 = j.2
      · simpa only [b, ↓reduceIte] using (differentiableAt_const (𝕜 := ℂ) (c := (1 : ℂ)))
      · simp only [b, ↓reduceIte]
        exact (varying 2).inv (ox.2 b)
    · simp only [a, ↓reduceIte]
      by_cases b : i.2 = j.2
      · simp only [b, ↓reduceIte, mul_one]
        exact (varying 4).inv (ox.1 a)
      · simp only [b, ↓reduceIte]
        exact ((varying 4).inv (ox.1 a)).fun_mul ((varying 2).inv (ox.2 b))
  rw [← eval] at multDiff ab
  exact (multDiff.comp _ reverseDiff).fun_mul (ab.comp _ reverseDiff)

private theorem contactCechDifferential_vectors (nat : T_5_contact_bracket_chart_naturality)
    (flat : T_5_flat_charts_contact) (atlas : T_5_flat_charts_cocycle)
    (j k : K5Chart) (x : P9Pt) (ox : x ∈ k5Overlap j k)
    (bij bjk bik h : P9Pt → ℂ)
    (abij : DifferentiableAt ℂ bij x)
    (abjk : DifferentiableAt ℂ bjk (k5Transition j k x))
    (abik : DifferentiableAt ℂ bik (k5Transition j k x))
    (repair : (fun z => bjk z + contactSectionPush j k bij z - bik z)
      =ᶠ[𝓝 (k5Transition j k x)] h) :
    let y := k5Transition j k x
    p81ContactVector bjk y + fderiv ℂ (k5Transition j k) x (p81ContactVector bij x) -
      p81ContactVector bik y = p81ContactVector h y := by
  intro y
  let b := contactSectionPush j k bij
  have ab : DifferentiableAt ℂ b y :=
    contactSectionPush_differentiable flat atlas j k x ox bij abij
  have tran := flatHamiltonianFieldTransport nat flat j k x ox b ab
  let T := k5Transition j k
  have near : ∀ᶠ z in 𝓝 x, z ∈ k5Overlap j k := by
    have openOne (d : Fin 5) (a b : Bool) : IsOpen {z : P9Pt | a ≠ b → z d ≠ 0} := by
      by_cases same : a = b
      · simp [same]
      · simpa [same] using
          (isOpen_ne_fun (continuous_apply d : Continuous fun z : P9Pt => z d) continuous_const)
    have op : IsOpen (k5Overlap j k) :=
      (openOne 4 j.1 k.1).inter (openOne 2 j.2 k.2)
    exact op.mem_nhds ox
  have germ : (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) =ᶠ[𝓝 x] bij := by
    filter_upwards [near] with z hz
    have goBack := (atlas.2.1 j k z hz).2
    have nz := (nat j k (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) z hz
      (differentiableAt_const 1) (differentiableAt_const 1)).1
    dsimp [b, contactSectionPush, T]
    rw [goBack, ← mul_assoc, inv_mul_cancel₀ nz, one_mul]
  have changeGerm : p81ContactVector (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) x =
      p81ContactVector bij x := by
    simp only [p81ContactVector, p9D, germ.self_of_nhds, germ.fderiv_eq (𝕜 := ℂ)]
  change fderiv ℂ T x
      (p81ContactVector (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) x) = p81ContactVector b y at tran
  rw [changeGerm] at tran
  rw [tran]
  have derivative : fderiv ℂ h y =
      fderiv ℂ bjk y + fderiv ℂ b y - fderiv ℂ bik y := by
    change (fun z => bjk z + b z - bik z) =ᶠ[𝓝 y] h at repair
    rw [← repair.fderiv_eq (𝕜 := ℂ)]
    exact ((abjk.hasFDerivAt.add ab.hasFDerivAt).sub abik.hasFDerivAt).fderiv
  have value : h y = bjk y + b y - bik y := repair.self_of_nhds.symm
  funext d
  fin_cases d <;> simp [p81ContactVector, p9D, derivative, value] <;> ring

private theorem sec5Repair_coboundary_target_germ [FT13RepairGluingHyp T_5_1_repair_coboundary_target_germ]
    (_flat : T_5_flat_charts_contact) (_atlas : T_5_flat_charts_cocycle)
    (S : K5Chart → K5Chart → Set P9Pt) (op : ∀ i j, IsOpen (S i j))
    (regular : ∀ i j, S i j ⊆ k5Overlap i j)
    (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (pointLaw : ∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let w := k5Transition i k x
      let y := k5Transition i j x
      b j k w + k5Multiplier j k y * b i j y - b i k w = h i j k w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ S i j) (ik : x ∈ S i k)
    (jk : k5Transition i j x ∈ S j k) (ki : k5Transition i k x ∈ S k i) :
    (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 (k5Transition i k x)]
      h i j k :=
  C_5_1_repair_coboundary_target_germ S op regular h b pointLaw i j k x ij ik jk ki

private theorem repairedFlatOverlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have row (d : Fin 5) (p : Prop) : IsOpen {x : P9Pt | p → x d ≠ 0} := by
    by_cases hp : p
    · simpa [hp] using
        (isOpen_ne_fun (continuous_apply d : Continuous fun x : P9Pt => x d) continuous_const)
    · simp [hp]
  exact (row 4 (i.1 ≠ j.1)).inter (row 2 (i.2 ≠ j.2))

private theorem repairedFlatTube_open (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have row (d : Fin 5) (r : ℝ) : IsOpen {x : P9Pt | ‖x d‖ < r} :=
    isOpen_lt (continuous_apply d : Continuous fun x : P9Pt => x d).norm continuous_const
  exact (row 0 δ).inter ((row 1 δ).inter ((row 3 δ).inter ((row 2 R).inter (row 4 R))))

private theorem sec5TubeOverlap_open (flat : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart) :
    IsOpen (sec5TubeOverlap δ R i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have around : ∀ᶠ z : P9Pt in 𝓝 x, z ∈ sec5TubeOverlap δ R i j := by
    have c := (flat.1 i j x hx.2.1).1.continuousAt
    filter_upwards [(repairedFlatTube_open δ R).mem_nhds hx.1,
      (repairedFlatOverlap_open i j).mem_nhds hx.2.1,
      c.tendsto.eventually ((repairedFlatTube_open δ R).mem_nhds hx.2.2)] with z src reg dst
    exact ⟨src, reg, dst⟩
  exact around

private theorem sec5RepairedAtlas_of_paired_triangles
    (flat : T_5_flat_charts_contact) (atlas : T_5_flat_charts_cocycle)
    (N : ℕ) (D : GenerationStage N) (δ R : ℝ) (pos : 0 < δ) (wide : 1 < R)
    (hol : ∀ i j q, JetHolomorphicOn N (fun x => D.point i j x q) (sec5TubeOverlap δ R i j))
    (diagonal : ∀ i, ∀ x ∈ k5Tube δ R, ∀ q, D.point i i x q = algebraMap ℂ _ (x q))
    (body : ∀ i j, ∀ x ∈ sec5TubeOverlap δ R i j,
      (fun q => residue N (D.point i j x q)) = k5Transition i j x)
    (triangles : ∀ i j k, ∀ x ∈ sec5TubeOverlap δ R i j, x ∈ sec5TubeOverlap δ R i k →
      k5Transition i j x ∈ sec5TubeOverlap δ R j k → ∀ q,
        generationPointComp N (D.point j k) (D.point i j) x q = D.point i k x q) :
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := sec5TubeOverlap δ R } := by
  have diagOverlap (i : K5Chart) : sec5TubeOverlap δ R i i = k5Tube δ R := by
    ext x
    have diag := atlas.1 i x
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, diag.1, diag.2.1.symm ▸ h⟩
  have reverse (i j : K5Chart) (x : P9Pt) (hx : x ∈ sec5TubeOverlap δ R i j) :
      k5Transition i j x ∈ sec5TubeOverlap δ R j i := by
    have h := atlas.2.1 i j x hx.2.1
    exact ⟨hx.2.2, h.1, h.2.symm ▸ hx.1⟩
  have closeTriangle (i j k : K5Chart) (x : P9Pt) (ij : x ∈ sec5TubeOverlap δ R i j)
      (jk : k5Transition i j x ∈ sec5TubeOverlap δ R j k) : x ∈ sec5TubeOverlap δ R i k := by
    have h := atlas.2.2.1 i j k x ij.2.1 jk.2.1
    exact ⟨ij.1, h.1, h.2.1 ▸ jk.2.2⟩
  refine ⟨⟨δ, R, pos, wide, fun _ => Set.Subset.rfl⟩, ?_, ?_, ?_, hol, ?_, ?_⟩
  · intro i j
    exact ⟨sec5TubeOverlap_open flat δ R i j, fun _ hx => hx.1⟩
  · exact fun i => ⟨diagOverlap i, diagonal i⟩
  · intro i j x hx _ ok dst
    exact ⟨hx, ok, dst⟩
  · intro i j x hx
    have rev := reverse i j x hx
    have same : x ∈ sec5TubeOverlap δ R i i := by
      rw [diagOverlap]
      exact hx.1
    refine ⟨(body i j x hx).symm ▸ rev, ?_⟩
    intro q
    exact (triangles i j i x hx same rev q).trans (diagonal i x hx.1 q)
  · intro i j k x ij jk
    have next : k5Transition i j x ∈ sec5TubeOverlap δ R j k := body i j x ij ▸ jk
    have ik := closeTriangle i j k x ij next
    exact ⟨ik, triangles i j k x ij ik next⟩

private theorem jetLift_zero_is_residue (N : ℕ) (a : JetAlgebra N) :
    jetLift N a 0 = residue N a := by
  calc
    _ = residue N (AdjoinRoot.mk (vanishingPolynomial N) (coefficientPolynomial N a)) :=
      (residue_mk _ _).symm
    _ = residue N a := congrArg (residue N) (coefficientPolynomial_represents N a)

private theorem jetLift_eq_sum_coeff (basic : T_5_jet_coeff_basic)
    (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ k ∈ Finset.range (N + 1), (jetCoeff N a k) * ε ^ k := by
  have polynomial : coefficientPolynomial N a =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (jetCoeff N a k) * Polynomial.X ^ k := by
    ext m
    change jetCoeff N a m = _
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    by_cases h : m ≤ N
    · simp [h]
    · simp only [h, ↓reduceIte, (basic N).2.2.1 a m (Nat.lt_of_not_ge h)]
  unfold jetLift
  rw [polynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

private theorem finiteProjectionPolynomial_analyticAt
    {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X} (openU : IsOpen U)
    (field : ∀ j, JetHolomorphicOn N (fun x => D x j) U) (x : X) (hx : x ∈ U) (ε : ℂ) :
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε, x) := by
  apply AnalyticAt.pi
  intro j
  simp only [finiteProjectionPolynomial, jetLift_eq_sum_coeff basic]
  apply Finset.analyticAt_fun_sum
  intro k _
  have h := osgood X U (fun x => jetCoeff N (D x j) k) openU (field j k) x hx
  have spatial : AnalyticAt ℂ (fun z : ℂ × X => jetCoeff N (D z.2 j) k) (ε, x) :=
    AnalyticAt.comp_of_eq (g := fun x => jetCoeff N (D x j) k) (f := Prod.snd)
      (x := (ε, x)) h analyticAt_snd rfl
  exact spatial.fun_mul (analyticAt_fst.pow k)

private theorem contactRepairHamiltonianVector_analyticAt {h : P9Pt → ℂ} {y : P9Pt}
    (a : AnalyticAt ℂ h y) :
    AnalyticAt ℂ (p81ContactVector h) y := by
  have partialA (d : Fin 5) : AnalyticAt ℂ (p9D d h) y :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp a.fderiv
  have xy (d : Fin 5) : AnalyticAt ℂ (fun w : P9Pt => w d) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) d).analyticAt y
  apply AnalyticAt.pi
  intro d
  fin_cases d
  · exact (a.fun_sub ((xy 2).fun_mul (partialA 2))).fun_sub ((xy 3).fun_mul (partialA 3))
  · exact partialA 2
  · exact ((xy 2).fun_mul (partialA 0)).fun_sub (partialA 1)
  · exact ((xy 3).fun_mul (partialA 0)).fun_sub (partialA 4)
  · exact partialA 3

private theorem sec5TrialRepair_cancels_actual_triple
    (osgood : T_holo_osgood) (atlas : T_5_flat_charts_cocycle)
    (flat : T_5_flat_charts_contact) (nat : T_5_contact_bracket_chart_naturality)
    (n : ℕ) (inputRule : Sec5HighestPointInputLaw n) (outerRule : Sec5HighestPointOuterLaw n)
    (C D : GenerationStage (n + 1)) (b : K5Chart → K5Chart → P9Pt → ℂ)
    (S : K5Chart → K5Chart → Set P9Pt) (op : ∀ a c, IsOpen (S a c))
    (holC : ∀ a c q, JetHolomorphicOn (n + 1) (fun x => C.point a c x q) (S a c))
    (holD : ∀ a c q, JetHolomorphicOn (n + 1) (fun x => D.point a c x q) (S a c))
    (regular : ∀ a c, S a c ⊆ k5Overlap a c)
    (flatC : ∀ a c x, x ∈ S a c → stagePointJetBody (n + 1) (C.point a c x) = k5Transition a c x)
    (shift : ∀ a c x, x ∈ S a c → ∀ q, D.point a c x q - C.point a c x q =
      p81ContactVector (b a c) (k5Transition a c x) q • highestGenerator n)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ S i j) (ik : x ∈ S i k)
    (jk : k5Transition i j x ∈ S j k) :
    let y := k5Transition i j x
    let z := k5Transition i k x
    let V := sec5TrialTripleDisplacement n C i j k x
    let h := sec5TrialTripleHamiltonian n C i j k
    AnalyticAt ℂ (b i j) y → AnalyticAt ℂ (b j k) z → AnalyticAt ℂ (b i k) z →
    (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
      V q • highestGenerator n) →
    V = -p81ContactVector h z →
    (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 z] h →
    ∀ q, generationPointComp (n + 1) (D.point j k) (D.point i j) x q = D.point i k x q := by
  intro y z V h abij abjk abik highest contact repair q
  let E := stagePointJetEval (n + 1)
  let Z := D.point i j x
  let W := C.point i j x
  let inputShift := p81ContactVector (b i j) y
  let transfer := fderiv ℂ (k5Transition j k) y inputShift
  have ytoz : k5Transition j k y = z :=
    (atlas.2.2.1 i j k x (regular i j ij) (regular j k jk)).2.1
  have keepsBody (a c : K5Chart) (w : P9Pt) (hw : w ∈ S a c) :
      stagePointJetBody (n + 1) (D.point a c w) = k5Transition a c w := by
    rw [← flatC a c w hw]
    funext d
    apply sub_eq_zero.mp
    change residue (n + 1) (D.point a c w d) - residue (n + 1) (C.point a c w d) = 0
    rw [← map_sub, shift a c w hw d, Algebra.smul_def, map_mul, highestGenerator,
      map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero n), mul_zero]
  have wp : stagePointJetBody (n + 1) W = y := flatC i j x ij
  have zp : stagePointJetBody (n + 1) Z = y := keepsBody i j x ij
  have near : ∀ᶠ w : P9Pt in 𝓝 y, w ∈ S j k := (op j k).mem_nhds jk
  have row : (fun w => residue (n + 1) (D.point j k w q)) =ᶠ[𝓝 y] (fun w => k5Transition j k w q) :=
    near.mono fun w hw => congrFun (keepsBody j k w hw) q
  have inner : E (D.point j k) Z q - E (D.point j k) W q = transfer q • highestGenerator n := by
    have eq := inputRule (D.point j k) (S j k) (op j k) (holD j k) Z W inputShift (zp.symm ▸ jk)
      (shift i j x ij) q
    rw [zp, row.fderiv_eq (𝕜 := ℂ), fderiv_apply ((flat.1 j k y (regular j k jk)).1)] at eq
    exact eq
  let Vedge := fun w => p81ContactVector (b j k) (k5Transition j k w)
  have aφ : AnalyticAt ℂ (k5Transition j k) y := by
    apply analyticAt_pi_iff.mpr
    intro d
    apply osgood P9Pt (S j k) _ (op j k) _ y jk
    intro w hw
    exact ((hasFDerivAt_apply (𝕜 := ℂ) d (k5Transition j k w)).comp w
      (flat.1 j k w (regular j k hw)).1.hasFDerivAt).differentiableAt.differentiableWithinAt
  have analyticEdge : AnalyticAt ℂ Vedge y := by
    change AnalyticAt ℂ (p81ContactVector (b j k) ∘ k5Transition j k) y
    have atFlat : AnalyticAt ℂ (b j k) (k5Transition j k y) := ytoz.symm ▸ abjk
    exact (contactRepairHamiltonianVector_analyticAt atFlat).comp (f := k5Transition j k) aφ
  have outer : E (D.point j k) W q - E (C.point j k) W q =
      p81ContactVector (b j k) z q • highestGenerator n := by
    have eq := outerRule (D.point j k) (C.point j k) Vedge (S j k) (op j k) (holD j k)
      (holC j k) W (wp.symm ▸ jk) (shift j k) q (wp.symm ▸ (analyticAt_pi_iff.mp analyticEdge q))
    rw [wp] at eq
    simpa only [Vedge, ytoz] using eq
  have vsub := contactCechDifferential_vectors nat flat atlas j k y (regular j k jk) (b i j) (b j k)
    (b i k) h abij.differentiableAt (ytoz.symm ▸ abjk.differentiableAt)
    (ytoz.symm ▸ abik.differentiableAt) (ytoz.symm ▸ repair)
  have fixed : p81ContactVector (b j k) z + transfer - p81ContactVector (b i k) z =
      p81ContactVector h z := by
    simpa only [ytoz] using vsub
  have coefficient :
      transfer q + p81ContactVector (b j k) z q + V q - p81ContactVector (b i k) z q = 0 := by
    have coboundary : p81ContactVector (b j k) z q + transfer q - p81ContactVector (b i k) z q =
        p81ContactVector h z q := congrFun fixed q
    have defectRow : V q = -p81ContactVector h z q := by
      simpa only [Pi.neg_apply] using congrFun contact q
    rw [defectRow, ← coboundary]
    abel
  apply sub_eq_zero.mp
  change E (D.point j k) Z q - D.point i k x q = 0
  calc
    _ = (E (D.point j k) Z q - E (D.point j k) W q) +
        (E (D.point j k) W q - E (C.point j k) W q) +
        (generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q) -
        (D.point i k x q - C.point i k x q) := by
      have oldComp : generationPointComp (n + 1) (C.point j k) (C.point i j) x q =
          E (C.point j k) W q := rfl
      rw [oldComp]
      abel
    _ = (transfer q + p81ContactVector (b j k) z q + V q - p81ContactVector (b i k) z q) •
          highestGenerator n := by
      rw [inner, outer, highest, shift i k x ik q]
      simp only [sub_smul, add_smul, z]
    _ = 0 := by rw [coefficient, zero_smul]

private theorem sec5TrialRepair_glues_paired_tube
    (osgood : T_holo_osgood) (atlas : T_5_flat_charts_cocycle)
    (flat : T_5_flat_charts_contact) (nat : T_5_contact_bracket_chart_naturality)
    (n : ℕ) (inputRule : Sec5HighestPointInputLaw n) (outerRule : Sec5HighestPointOuterLaw n)
    (C D : GenerationStage (n + 1)) (b : K5Chart → K5Chart → P9Pt → ℂ)
    (δ R : ℝ) (positive : 0 < δ) (wide : 1 < R) :
    let S := sec5TubeOverlap δ R
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => C.point i j x d) (S i j)) →
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => D.point i j x d) (S i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ q, D.point i i x q = algebraMap ℂ _ (x q)) →
    (∀ i j, ∀ x ∈ S i j, stagePointJetBody (n + 1) (C.point i j x) = k5Transition i j x) →
    (∀ i j, ∀ x ∈ S i j, ∀ q, D.point i j x q - C.point i j x q =
      p81ContactVector (b i j) (k5Transition i j x) q • highestGenerator n) →
    (∀ i j, ∀ x ∈ S i j, AnalyticAt ℂ (b i j) (k5Transition i j x)) →
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k →
      let z := k5Transition i k x
      let V := sec5TrialTripleDisplacement n C i j k x
      let h := sec5TrialTripleHamiltonian n C i j k
      (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
        V q • highestGenerator n) ∧
      V = -p81ContactVector h z ∧
      (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 z] h) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := S } := by
  intro S holC holD diagonal flatC shift holB trial
  have op (i j : K5Chart) : IsOpen (S i j) := sec5TubeOverlap_open flat δ R i j
  have regular (i j : K5Chart) : S i j ⊆ k5Overlap i j := fun _ hx => hx.2.1
  have body (i j : K5Chart) (x : P9Pt) (hx : x ∈ S i j) :
      (fun q => residue (n + 1) (D.point i j x q)) = k5Transition i j x := by
    rw [← flatC i j x hx]
    funext d
    apply sub_eq_zero.mp
    change residue (n + 1) (D.point i j x d) - residue (n + 1) (C.point i j x d) = 0
    rw [← map_sub, shift i j x hx d, Algebra.smul_def, map_mul, highestGenerator,
      map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero n), mul_zero]
  apply sec5RepairedAtlas_of_paired_triangles flat atlas (n + 1) D δ R positive wide holD diagonal
    body
  intro i j k x ij ik jk
  have transition : k5Transition j k (k5Transition i j x) = k5Transition i k x :=
    (atlas.2.2.1 i j k x (regular i j ij) (regular j k jk)).2.1
  have b12 := holB j k _ jk
  rw [transition] at b12
  obtain ⟨highest, contact, repair⟩ := trial i j k x ij ik jk
  exact sec5TrialRepair_cancels_actual_triple osgood atlas flat nat n inputRule outerRule C D b S
    op holC holD regular flatC shift i j k x ij ik jk (holB i j x ij) b12 (holB i k x ik)
    highest contact repair

private theorem contactVector_zero (x : P9Pt) : p81ContactVector (fun _ => 0) x = 0 := by
  funext d
  fin_cases d <;> simp [p81ContactVector, p9D]

private theorem contactVector_congr_germ {x : P9Pt} {f g : P9Pt → ℂ} (same : f =ᶠ[𝓝 x] g) :
    p81ContactVector f x = p81ContactVector g x := by
  have value : f x = g x := same.self_of_nhds
  have derivative : fderiv ℂ f x = fderiv ℂ g x := same.fderiv_eq
  simp only [p81ContactVector, p9D, value, derivative]

private theorem contactJetLift_constant (basic : T_5_jet_coeff_basic) (N : ℕ) (c t : ℂ) :
    jetLift N (algebraMap ℂ (JetAlgebra N) c) t = c := by
  have polynomial : coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c) = Polynomial.C c := by
    ext m
    change jetCoeff N (algebraMap ℂ (JetAlgebra N) c) m = _
    rw [(basic N).2.2.2.1]
    simp [Polynomial.coeff_C]
  change (coefficientPolynomial N (algebraMap ℂ (JetAlgebra N) c)).eval t = c
  rw [polynomial, Polynomial.eval_C]

private theorem contactPointEval_constant (basic : T_5_jet_coeff_basic) (liftJet : T_6_jet_trunc_lift)
    (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (z : P9Pt) :
    stagePointJetEval N f (fun d => algebraMap ℂ (JetAlgebra N) (z d)) = f z := by
  funext d
  simpa only [stagePointJetEval, contactJetLift_constant basic] using liftJet N (f z d)

private theorem sec5RepairFromCochain_glues [FT13RepairGluingHyp T_5_1_repair_coboundary_target_germ]
    (basic : T_5_jet_coeff_basic) (osgood : T_holo_osgood) (liftJet : T_6_jet_trunc_lift)
    (atlas : T_5_flat_charts_cocycle) (flat : T_5_flat_charts_contact)
    (nat : T_5_contact_bracket_chart_naturality)
    (n : ℕ) (inputRule : Sec5HighestPointInputLaw n) (outerRule : Sec5HighestPointOuterLaw n)
    (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ) (positive : 0 < δ) (wide : 1 < R) :
    let S := sec5TubeOverlap δ R
    let D := sec5RepairFromCochain n P C b
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => C.point i j x d) (S i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ d, C.point i i x d = algebraMap ℂ _ (x d)) →
    (∀ i j, ∀ x ∈ S i j, stagePointJetBody (n + 1) (C.point i j x) = k5Transition i j x) →
    (∀ i j, ∀ x ∈ S i j, AnalyticAt ℂ (b i j) (k5Transition i j x)) →
    (∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let y := k5Transition i j x
      let z := k5Transition i k x
      b j k z + k5Multiplier j k y * b i j y - b i k z = sec5TrialTripleHamiltonian n C i j k z) →
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k →
      let z := k5Transition i k x
      let V := sec5TrialTripleDisplacement n C i j k x
      (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
        V q • highestGenerator n) ∧
      V = -p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := S } := by
  intro S D hol diag body holB pointLaw highestSigned
  let N := n + 1
  have op (i j : K5Chart) : IsOpen (S i j) := sec5TubeOverlap_open flat δ R i j
  have reg (i j : K5Chart) : S i j ⊆ k5Overlap i j := fun _ h => h.2.1
  have bDiag (i : K5Chart) (x : P9Pt) (hx : x ∈ k5Tube δ R) : b i i =ᶠ[𝓝 x] 0 := by
    obtain ⟨regX, idX, _⟩ := atlas.1 i x
    have xS : x ∈ S i i := ⟨hx, regX, idX.symm ▸ hx⟩
    filter_upwards [(op i i).mem_nhds xS] with w hw
    obtain ⟨_, idW, multiplier⟩ := atlas.1 i w
    have composed : generationPointComp N (C.point i i) (C.point i i) w = C.point i i w := by
      change stagePointJetEval N (C.point i i) (C.point i i w) = C.point i i w
      exact (congrArg (stagePointJetEval N (C.point i i)) (funext (diag i w hw.1))).trans
        (contactPointEval_constant basic liftJet N (C.point i i) w)
    have zeroV : sec5TrialTripleDisplacement n C i i i w = 0 := by
      funext d
      change jetCoeff N (generationPointComp N (C.point i i) (C.point i i) w d - C.point i i w d) N =
        (0 : P9Pt) d
      rw [congrFun composed d, sub_self, Pi.zero_apply]
      simp [jetCoeff]
    have zeroH : sec5TrialTripleHamiltonian n C i i i w = 0 := by
      simp [sec5TrialTripleHamiltonian, idW, zeroV, k5Alpha]
    have eq := pointLaw i i i w hw hw (idW.symm ▸ hw)
    change b i i (k5Transition i i w) + k5Multiplier i i (k5Transition i i w) *
      b i i (k5Transition i i w) - b i i (k5Transition i i w) =
        sec5TrialTripleHamiltonian n C i i i (k5Transition i i w) at eq
    rw [idW, multiplier, one_mul, add_sub_cancel_right, zeroH] at eq
    change b i i w = 0
    exact eq
  have vec (i j : K5Chart) (x : P9Pt) (hx : x ∈ S i j) :
      AnalyticAt ℂ (p81ContactVector (b i j) ∘ k5Transition i j) x := by
    have φ : AnalyticAt ℂ (k5Transition i j) x := by
      apply analyticAt_pi_iff.mpr
      intro d
      apply osgood P9Pt (S i j) _ (op i j) _ x hx
      intro z hz
      exact ((hasFDerivAt_apply (𝕜 := ℂ) d (k5Transition i j z)).comp z
        (flat.1 i j z (reg i j hz)).1.hasFDerivAt).differentiableAt.differentiableWithinAt
    exact (contactRepairHamiltonianVector_analyticAt (holB i j x hx)).comp φ
  have holD (i j : K5Chart) (d : Fin 5) : JetHolomorphicOn N (fun x => D.point i j x d) (S i j) := by
    intro r
    let c : ℂ := if r = N then 1 else 0
    have readJ : jetCoeff N (highestGenerator n) r = c := (basic N).2.2.2.2.1 N r le_rfl
    have formula : (fun x => jetCoeff N (D.point i j x d) r) =
        (fun x => jetCoeff N (C.point i j x d) r) +
          (fun x => p81ContactVector (b i j) (k5Transition i j x) d * c) := by
      funext x
      change jetCoeff N (C.point i j x d +
        p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n) r =
          jetCoeff N (C.point i j x d) r + p81ContactVector (b i j) (k5Transition i j x) d * c
      rw [(basic N).1, (basic N).2.1, readJ]
    rw [formula]
    refine (hol i j d r).add ?_
    intro x hx
    exact (((analyticAt_pi_iff.mp (vec i j x hx)) d).fun_mul
      analyticAt_const).differentiableAt.differentiableWithinAt
  have diagD (i : K5Chart) (x : P9Pt) (hx : x ∈ k5Tube δ R) (d : Fin 5) :
      D.point i i x d = algebraMap ℂ (JetAlgebra N) (x d) := by
    change C.point i i x d + p81ContactVector (b i i) (k5Transition i i x) d • highestGenerator n =
      algebraMap ℂ (JetAlgebra (n + 1)) (x d)
    have zero : p81ContactVector (0 : P9Pt → ℂ) x = 0 := contactVector_zero x
    have vv : p81ContactVector (b i i) x = 0 :=
      (contactVector_congr_germ (bDiag i x hx)).trans zero
    rw [diag i x hx d, (atlas.1 i x).2.1, vv, Pi.zero_apply, zero_smul, add_zero]
  apply sec5TrialRepair_glues_paired_tube osgood atlas flat nat n inputRule outerRule C D b
    δ R positive wide hol holD diagD body
    (fun i j x _ d => sec5RepairFromCochain_point_shift n P C b i j x d) holB
  intro i j k x ij ik jk
  obtain ⟨v, signed⟩ := highestSigned i j k x ij ik jk
  have rev := atlas.2.1 i k x (reg i k ik)
  have ki : k5Transition i k x ∈ S k i := ⟨ik.2.2, rev.1, rev.2.symm ▸ ik.1⟩
  exact ⟨v, signed, sec5Repair_coboundary_target_germ flat atlas S op reg
    (sec5TrialTripleHamiltonian n C) b pointLaw i j k x ij ik jk ki⟩

private theorem contactJetLift_highest (n : ℕ) :
    jetLift (n + 1) (highestGenerator n) = fun ε => ε ^ (n + 1) := by
  funext ε
  have rep : highestGenerator n =
      AdjoinRoot.mk (vanishingPolynomial (n + 1)) (Polynomial.X ^ (n + 1)) := by
    rw [map_pow]
    rfl
  have small : (Polynomial.X ^ (n + 1) : Polynomial ℂ).degree <
      (vanishingPolynomial (n + 1)).degree := by
    simp only [vanishingPolynomial, Polynomial.degree_X_pow]
    exact_mod_cast Nat.lt_succ_self (n + 1)
  rw [rep, jetLift, coefficientPolynomial, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic (n + 1))).2 small,
    Polynomial.eval_pow, Polynomial.eval_X]

private theorem contactPointCurve_analytic (N : ℕ) (Z : Fin 5 → JetAlgebra N) :
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 := by
  apply analyticAt_pi_iff.mpr
  intro d
  unfold jetLift
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem contactJetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (same : f =ᶠ[𝓝 0] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [ampTaylorCoeff, same.iteratedDeriv_eq k]

private theorem contactJetTrunc_sub (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    {f g : ℂ → ℂ} (af : AnalyticAt ℂ f 0) (ag : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g := by
  have law := ringJet N (fun _ => (-1 : ℂ)) g analyticAt_const ag
  have neg : jetTrunc N (fun ε => -g ε) = -jetTrunc N g := by
    simpa only [law.2.2, map_neg, map_one, neg_one_mul] using law.2.1
  simp only [sub_eq_add_neg]
  rw [(ringJet N f (fun ε => -g ε) af ag.fun_neg).1, neg]

private theorem contactDifference_firstVariation
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (congrJet : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ) (F : ℂ × P9Pt → ℂ) (X Y : ℂ → P9Pt) (v : P9Pt)
    (aX : AnalyticAt ℂ X 0) (aY : AnalyticAt ℂ Y 0)
    (aF : AnalyticAt ℂ F (0, X 0)) (y0 : Y 0 = X 0)
    (diff : ∀ ε : ℂ, X ε - Y ε = ε ^ (n + 1) • v)
    (lower : jetTrunc n (fun ε => F (ε, X ε)) = jetTrunc n (fun ε => F (ε, Y ε))) :
    jetTrunc (n + 1) (fun ε => F (ε, X ε)) - jetTrunc (n + 1) (fun ε => F (ε, Y ε)) =
      fderiv ℂ F (0, X 0) (0, v) • highestGenerator n := by
  let A := fun ε : ℂ => (ε, X ε)
  let B := fun ε : ℂ => (ε, Y ε)
  let f := fun ε => F (A ε)
  let g := fun ε => F (B ε)
  let D := fderiv ℂ F (0, X 0)
  have aA : AnalyticAt ℂ A 0 := analyticAt_id.prod aX
  have aB : AnalyticAt ℂ B 0 := analyticAt_id.prod aY
  have af : AnalyticAt ℂ f 0 := aF.comp (f := A) aA
  have ag : AnalyticAt ℂ g 0 := aF.comp_of_eq (f := B) aB (Prod.ext rfl y0)
  obtain ⟨h, ah, eq⟩ := (congrJet n f g af ag).mp lower
  have move (ε : ℂ) : A ε - B ε = ε ^ (n + 1) • ((0 : ℂ), v) :=
    Prod.ext (by simp [A, B]) (diff ε)
  have tendA : Tendsto A (𝓝 0) (𝓝 (0, X 0)) := aA.continuousAt.tendsto
  have tendB : Tendsto B (𝓝 0) (𝓝 (0, X 0)) := by
    simpa only [B, y0] using aB.continuousAt.tendsto
  have moveBig : (fun ε => A ε - B ε) =O[𝓝 0] (fun ε => ε ^ (n + 1)) := by
    apply isBigO_of_le' (c := ‖((0 : ℂ), v)‖) (𝓝 0)
    intro ε
    rw [move, norm_smul, mul_comm]
  have lin : (fun ε => f ε - g ε - D (A ε - B ε)) =o[𝓝 0] (fun ε => ε ^ (n + 1)) :=
    (aF.hasStrictFDerivAt.isLittleO.comp_tendsto (tendA.prodMk_nhds tendB)).trans_isBigO moveBig
  have small : Tendsto (fun ε : ℂ => (f ε - g ε - D (A ε - B ε)) / ε ^ (n + 1))
      (𝓝[≠] 0) (𝓝 0) := lin.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have nonzero : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have ratio : (fun ε : ℂ => (f ε - g ε - D (A ε - B ε)) / ε ^ (n + 1))
      =ᶠ[𝓝[≠] 0] fun ε => h ε - D (0, v) := by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds, nonzero] with ε he hz
    rw [he, move, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hz)
  have h0 : h 0 = D (0, v) := by
    have : NeBot (𝓝[≠] (0 : ℂ)) := NormedField.nhdsNE_neBot 0
    have target : Tendsto (fun ε => h ε - D (0, v)) (𝓝[≠] 0) (𝓝 (h 0 - D (0, v))) :=
      (ah.continuousAt.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq small target ratio).symm
  have powA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (n + 1)) 0 := analyticAt_id.pow _
  have powJet : jetTrunc (n + 1) (fun ε : ℂ => ε ^ (n + 1)) = highestGenerator n := by
    rw [← contactJetLift_highest, liftJet]
  change jetTrunc (n + 1) f - jetTrunc (n + 1) g = D (0, v) • highestGenerator n
  rw [← contactJetTrunc_sub ringJet (n + 1) af ag]
  have factor := eq.mono fun ε he => (show f ε - g ε = ε ^ (n + 1) * h ε from he)
  rw [contactJetTrunc_congr (n + 1) factor, (ringJet (n + 1) _ _ powA ah).2.1, powJet,
    mul_comm (highestGenerator n), mul_highestGenerator, res, h0]

private theorem stagePointJetEval_highest_input
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    (compInner : T_6_jet_multivariate_comp_inner) (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (congrJet : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ) (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) {U : Set P9Pt}
    (openU : IsOpen U) (hol : ∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (Z W : Fin 5 → JetAlgebra (n + 1)) (v : P9Pt)
    (retained : stagePointJetBody (n + 1) Z ∈ U)
    (diff : ∀ d, Z d - W d = v d • highestGenerator n) (d : Fin 5) :
    stagePointJetEval (n + 1) f Z d - stagePointJetEval (n + 1) f W d =
      fderiv ℂ (fun z => residue (n + 1) (f z d)) (stagePointJetBody (n + 1) Z) v •
        highestGenerator n := by
  let X := fun ε : ℂ => fun d => jetLift (n + 1) (Z d) ε
  let Y := fun ε : ℂ => fun d => jetLift (n + 1) (W d) ε
  let F := fun p : ℂ × P9Pt => finiteProjectionPolynomial (n + 1) f p d
  have x0 : X 0 = stagePointJetBody (n + 1) Z :=
    funext fun s => jetLift_zero_is_residue _ _
  have aX : AnalyticAt ℂ X 0 := contactPointCurve_analytic _ Z
  have aY : AnalyticAt ℂ Y 0 := contactPointCurve_analytic _ W
  have move (ε : ℂ) : X ε - Y ε = ε ^ (n + 1) • v := by
    funext s
    change jetLift (n + 1) (Z s) ε - jetLift (n + 1) (W s) ε = ε ^ (n + 1) * v s
    have h := congrArg (fun a => jetLift (n + 1) a ε) (diff s)
    change jetLift (n + 1) (Z s - W s) ε = jetLift (n + 1) (v s • highestGenerator n) ε at h
    have scaled : jetLift (n + 1) (v s • highestGenerator n) ε = v s * ε ^ (n + 1) := by
      have liftSmul : jetLift (n + 1) (v s • highestGenerator n) ε =
          v s * jetLift (n + 1) (highestGenerator n) ε := by
        simp only [jetLift, map_smul, Polynomial.eval_smul, smul_eq_mul]
      rw [liftSmul, contactJetLift_highest]
    rw [scaled, mul_comm (v s)] at h
    simpa only [jetLift, map_sub, Polynomial.eval_sub] using h
  have y0 : Y 0 = X 0 := by
    have h := move 0
    rw [zero_pow (Nat.succ_ne_zero n), zero_smul] at h
    exact (sub_eq_zero.mp h).symm
  have lower (s : Fin 5) : restriction n (Z s) = restriction n (W s) := by
    apply sub_eq_zero.mp
    rw [← map_sub, diff s, Algebra.smul_def, map_mul, restriction_highestGenerator, mul_zero]
  have truncLower (a : JetAlgebra (n + 1)) : jetTrunc n (jetLift (n + 1) a) = restriction n a := by
    rw [← reduce n (n + 1) (Nat.le_succ n), liftJet]
  have lowerXY : jetTruncVec n X = jetTruncVec n Y := by
    funext s
    change jetTrunc n (jetLift (n + 1) (Z s)) = jetTrunc n (jetLift (n + 1) (W s))
    rw [truncLower, truncLower, lower s]
  have aF : AnalyticAt ℂ F (0, X 0) :=
    (analyticAt_pi_iff.mp (finiteProjectionPolynomial_analyticAt osgood basic (n + 1)
      f openU hol (X 0) (x0.symm ▸ retained) 0)) d
  have start := contactDifference_firstVariation liftJet res ringJet congrJet n F X Y v
    aX aY aF y0 move (compInner (Fin 5) n F X Y aX aY aF lowerXY)
  let I : P9Pt →L[ℂ] ℂ × P9Pt := ContinuousLinearMap.inr ℂ ℂ P9Pt
  have row : (fun z => residue (n + 1) (f z d)) = F ∘ I :=
    funext fun z => (jetLift_zero_is_residue (n + 1) (f z d)).symm
  have chain := (aF.differentiableAt.hasFDerivAt.comp (X 0) I.hasFDerivAt).fderiv
  have atX : fderiv ℂ (fun z => residue (n + 1) (f z d)) (X 0) v =
      fderiv ℂ F (0, X 0) (0, v) := by
    rw [row]
    exact congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) chain
  rw [x0] at atX
  rw [atX]
  rw [x0] at start
  simpa only [stagePointJetEval, F, X, Y, finiteProjectionPolynomial] using start

private theorem stagePointJetEval_highest_outer
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (n : ℕ)
    (f g : P9Pt → Fin 5 → JetAlgebra (n + 1)) (v : P9Pt → P9Pt) {U : Set P9Pt}
    (openU : IsOpen U)
    (holF : ∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U)
    (holG : ∀ d, JetHolomorphicOn (n + 1) (fun z => g z d) U)
    (Z : Fin 5 → JetAlgebra (n + 1)) (inside : stagePointJetBody (n + 1) Z ∈ U)
    (diff : ∀ w ∈ U, ∀ d, f w d - g w d = v w d • highestGenerator n)
    (d : Fin 5) (holTop : AnalyticAt ℂ (fun w => v w d) (stagePointJetBody (n + 1) Z)) :
    stagePointJetEval (n + 1) f Z d - stagePointJetEval (n + 1) g Z d =
      v (stagePointJetBody (n + 1) Z) d • highestGenerator n := by
  let X := fun ε : ℂ => fun s => jetLift (n + 1) (Z s) ε
  let F := fun p : ℂ × P9Pt => finiteProjectionPolynomial (n + 1) f p d
  let G := fun p : ℂ × P9Pt => finiteProjectionPolynomial (n + 1) g p d
  let A := fun ε => F (ε, X ε)
  let B := fun ε => G (ε, X ε)
  let h := fun ε => v (X ε) d
  have x0 : X 0 = stagePointJetBody (n + 1) Z := funext fun s => jetLift_zero_is_residue _ _
  have aX : AnalyticAt ℂ X 0 := contactPointCurve_analytic _ Z
  have aPair : AnalyticAt ℂ (fun ε => (ε, X ε)) 0 := analyticAt_id.prod aX
  have fJoint : AnalyticAt ℂ F (0, X 0) :=
    (analyticAt_pi_iff.mp (finiteProjectionPolynomial_analyticAt osgood basic _ f openU holF
      (X 0) (x0.symm ▸ inside) 0)) d
  have gJoint : AnalyticAt ℂ G (0, X 0) :=
    (analyticAt_pi_iff.mp (finiteProjectionPolynomial_analyticAt osgood basic _ g openU holG
      (X 0) (x0.symm ▸ inside) 0)) d
  have aA : AnalyticAt ℂ A 0 := fJoint.comp (f := fun ε => (ε, X ε)) aPair
  have aB : AnalyticAt ℂ B 0 := gJoint.comp (f := fun ε => (ε, X ε)) aPair
  have ah : AnalyticAt ℂ h 0 := AnalyticAt.comp_of_eq (f := X) holTop aX x0
  have near : ∀ᶠ ε in 𝓝 0, X ε ∈ U :=
    aX.continuousAt.tendsto.eventually (openU.mem_nhds (x0.symm ▸ inside))
  have read : (fun ε => A ε - B ε) =ᶠ[𝓝 0] (fun ε => ε ^ (n + 1) * h ε) := by
    filter_upwards [near] with ε hε
    have hDiff := congrArg (fun a => jetLift (n + 1) a ε) (diff (X ε) hε d)
    change jetLift (n + 1) (f (X ε) d - g (X ε) d) ε =
      jetLift (n + 1) (v (X ε) d • highestGenerator n) ε at hDiff
    have hLeft : jetLift (n + 1) (f (X ε) d - g (X ε) d) ε = A ε - B ε := by
      simp only [A, B, F, G, finiteProjectionPolynomial, jetLift, map_sub, Polynomial.eval_sub]
    have hRight : jetLift (n + 1) (v (X ε) d • highestGenerator n) ε =
        h ε * jetLift (n + 1) (highestGenerator n) ε := by
      simp only [h, jetLift, map_smul, Polynomial.eval_smul, smul_eq_mul]
    rw [hLeft, hRight, contactJetLift_highest] at hDiff
    exact hDiff.trans (mul_comm _ _)
  have aPow : AnalyticAt ℂ (fun ε : ℂ => ε ^ (n + 1)) 0 := analyticAt_id.pow _
  have top : jetTrunc (n + 1) (fun ε : ℂ => ε ^ (n + 1)) = highestGenerator n := by
    rw [← contactJetLift_highest, liftJet]
  change jetTrunc (n + 1) A - jetTrunc (n + 1) B = _
  rw [← contactJetTrunc_sub ringJet (n + 1) aA aB, contactJetTrunc_congr (n + 1) read,
    (ringJet (n + 1) _ _ aPow ah).2.1, top, mul_comm (highestGenerator n), mul_highestGenerator,
    res]
  change v (X 0) d • highestGenerator n = _
  rw [x0]

private theorem sec5HighestPointInputLaw_proof
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    (compInner : T_6_jet_multivariate_comp_inner) (liftJet : T_6_jet_trunc_lift)
    (res : T_6_jet_trunc_residue) (reduce : T_6_jet_trunc_truncate)
    (ringJet : T_6_jet_trunc_ring_hom) (congrJet : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ) : Sec5HighestPointInputLaw n := by
  intro f U op hol Z W v inside diff d
  exact stagePointJetEval_highest_input osgood basic compInner liftJet res reduce ringJet congrJet
    n f op hol Z W v inside diff d

private theorem sec5HighestPointOuterLaw_proof
    (osgood : T_holo_osgood) (basic : T_5_jet_coeff_basic)
    (liftJet : T_6_jet_trunc_lift) (res : T_6_jet_trunc_residue)
    (ringJet : T_6_jet_trunc_ring_hom) (n : ℕ) : Sec5HighestPointOuterLaw n := by
  intro f g v U op holF holG Z inside diff d analytic
  exact stagePointJetEval_highest_outer osgood basic liftJet res ringJet n f g v op holF holG Z
    inside diff d analytic

private theorem appendixCCechMultiplierNonzero (i j : K5Chart) (z : P9Pt) (valid : z ∈ k5Overlap i j) :
    k5Multiplier i j z ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := valid
  unfold k5Multiplier
  apply mul_ne_zero
  · split
    · exact one_ne_zero
    · rename_i h
      exact inv_ne_zero (h₁ h)
  · split
    · exact one_ne_zero
    · rename_i h
      exact inv_ne_zero (h₂ h)

@[expose] public section

theorem S_5_ft13_repair_gluing_v1_v1
    (h_germ : T_5_1_repair_coboundary_target_germ)
    (h_nat : T_5_contact_bracket_chart_naturality)
    (h_coc : T_5_flat_charts_cocycle)
    (h_flt : T_5_flat_charts_contact)
    (h_jcb : T_5_jet_coeff_basic)
    (h_jct : T_5_jet_coeff_truncate)
    (h_mci : T_6_jet_multivariate_comp_inner)
    (h_eqc : T_6_jet_trunc_eq_iff_congruent)
    (h_tlf : T_6_jet_trunc_lift)
    (h_tre : T_6_jet_trunc_residue)
    (h_trg : T_6_jet_trunc_ring_hom)
    (h_ttr : T_6_jet_trunc_truncate)
    (h_osg : T_holo_osgood) :
    T_5_ft13_repair_gluing_v1 := by
  have : FT13RepairGluingHyp T_5_1_repair_coboundary_target_germ := ⟨h_germ⟩
  exact ⟨
    hamiltonianLogSlice_coeff h_jcb,
    generationLogAction_nilpotent h_jcb,
    generationPointFromLog_restriction h_jcb h_jct,
    sec5RepairFromCochain_log_restriction,
    sec5RepairFromCochain_independent_point h_jcb h_jct,
    sec5TubeOverlap_open h_flt,
    sec5RepairedAtlas_of_paired_triangles h_flt h_coc,
    jetLift_zero_is_residue,
    fun {X κ} _ _ _ _ N D {U} openU field x hx ε =>
      finiteProjectionPolynomial_analyticAt h_osg h_jcb N D openU field x hx ε,
    contactJetLift_constant h_jcb,
    contactPointEval_constant h_jcb h_tlf,
    sec5RepairFromCochain_glues h_jcb h_osg h_tlf h_coc h_flt h_nat,
    contactPointCurve_analytic,
    contactJetTrunc_congr,
    contactJetTrunc_sub h_trg,
    sec5HighestPointInputLaw_proof h_osg h_jcb h_mci h_tlf h_tre h_ttr h_trg h_eqc,
    sec5HighestPointOuterLaw_proof h_osg h_jcb h_tlf h_tre h_trg,
    appendixCCechMultiplierNonzero⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
