module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_directional_exp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_nilexp_derivation_mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology

private theorem moserDirExp_spatialDeriv_coeff (basic : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (f : E → JetAlgebra N) (x v : E) (r : ℕ) (hr : r ≤ N) :
    jetCoeff N (finiteSpatialJetDerivative N f x v) r = fderiv ℂ (fun y => jetCoeff N (f y) r) x v := by
  have sum (s : Finset ℕ) (c : ℕ → JetAlgebra N) :
      jetCoeff N (∑ i ∈ s, c i) r = ∑ i ∈ s, jetCoeff N (c i) r := by
    simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]
  rw [finiteSpatialJetDerivative, sum, Finset.sum_eq_single r]
  · rw [(basic N).2.1, (basic N).2.2.2.2.1 _ _ hr, ite_eq_left rfl, mul_one]
  · intro i hi ne
    rw [(basic N).2.1, (basic N).2.2.2.2.1 _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      ite_eq_right (Ne.symm ne), mul_zero]
  · intro miss
    exact (miss (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).elim

private theorem moserDirExp_spatialDeriv_mul (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (f g : E → JetAlgebra N) (x v : E)
    (df : ∀ i ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (f y) i) x)
    (dg : ∀ i ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (g y) i) x) :
    finiteSpatialJetDerivative N (fun y => f y * g y) x v =
      finiteSpatialJetDerivative N f x v * g x + f x * finiteSpatialJetDerivative N g x v := by
  apply (basic N).2.2.2.2.2
  intro r hr
  rw [moserDirExp_spatialDeriv_coeff basic N _ x v r hr, (basic N).1, product _ _ _ _ hr,
    product _ _ _ _ hr, ← Finset.sum_add_distrib]
  let F := fun i (y : E) => jetCoeff N (f y) i
  let G := fun i (y : E) => jetCoeff N (g y) i
  have values : (fun y => jetCoeff N (f y * g y) r) =
      fun y => ∑ i ∈ Finset.range (r + 1), F i y * G (r - i) y :=
    funext fun y => product _ _ _ _ hr
  rw [values]
  have limits {i : ℕ} (hi : i ∈ Finset.range (r + 1)) : i ≤ N ∧ r - i ≤ N := by
    have := Finset.mem_range.mp hi
    omega
  have term (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :=
    ((df i (limits hi).1).hasFDerivAt).fun_mul ((dg (r - i) (limits hi).2).hasFDerivAt)
  have D := (HasFDerivAt.fun_sum (u := Finset.range (r + 1)) term).fderiv
  rw [D, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [moserDirExp_spatialDeriv_coeff basic N f x v i (limits hi).1,
      moserDirExp_spatialDeriv_coeff basic N g x v (r - i) (limits hi).2]
  simp [smul_eq_mul, mul_comm, add_comm]

private theorem moserDirExp_coeffSum {ι : Type} (N k : ℕ) (s : Finset ι) (f : ι → JetAlgebra N) :
    jetCoeff N (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff N (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem moserDirExp_logSlice_coeff (basic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (c : ℕ → ℕ → ℂ) :
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r = hamiltonianLogSlice N r c := by
  simp only [moserDirExp_coeffSum, hamiltonianLogSlice]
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

private theorem moserDirExp_logSlice_spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N r : ℕ) (f : ℕ → ℕ → E → ℂ) (x v : E)
    (hol : ∀ i < N, ∀ j ≤ N, AnalyticAt ℂ (f i j) x) :
    let F := fun z => hamiltonianLogSlice N r (fun i j => f i j z)
    AnalyticAt ℂ F x ∧ fderiv ℂ F x v =
      hamiltonianLogSlice N r (fun i j => fderiv ℂ (f i j) x v) := by
  intro F
  classical
  let g := fun i j (z : E) => if r = i + 1 + j then f i j z else 0
  have component (i j : ℕ) (hi : i ∈ Finset.range N) (hj : j ∈ Finset.range (N + 1)) :
      AnalyticAt ℂ (g i j) x := by
    by_cases h : r = i + 1 + j
    · simpa only [g, ite_eq_left h] using hol i (Finset.mem_range.mp hi) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · simpa only [g, ite_eq_right h] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) x)
  constructor
  · exact (Finset.range N).analyticAt_fun_sum fun i hi =>
      (Finset.range (N + 1)).analyticAt_fun_sum fun j hj => component i j hi hj
  · have df := HasFDerivAt.fun_sum (u := Finset.range N) (fun i hi =>
        HasFDerivAt.fun_sum (u := Finset.range (N + 1)) (fun j hj => (component i j hi hj).differentiableAt.hasFDerivAt))
    have d := congrArg (fun B : E →L[ℂ] ℂ => B v) df.fderiv
    change fderiv ℂ F x v = _ at d
    rw [d]
    simp only [_root_.sum_apply, hamiltonianLogSlice]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r = i + 1 + j <;> simp [g, h]

private theorem moserDirExp_log_expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) (f : E → JetAlgebra N) (x : E) :
    finiteDirectionalLog N V f x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ _ (fderiv ℂ (fun y => jetCoeff N (f y) j) x (V i x)) * parameter N ^ (i + 1 + j) := by
  unfold finiteDirectionalLog finiteSpatialJetDerivative
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, pow_add]
  ring

private theorem moserDirExp_log_regular (basic : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) (V : ℕ → E → E)
    (f : E → JetAlgebra N) (x : E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (hf : ∀ j ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) j) x) (r : ℕ) (hr : r ≤ N) :
    AnalyticAt ℂ (fun y => jetCoeff N (finiteDirectionalLog N V f y) r) x := by
  let c := fun i j (y : E) => fderiv ℂ (fun z => jetCoeff N (f z) j) y (V i y)
  have eqn (y : E) : jetCoeff N (finiteDirectionalLog N V f y) r =
      hamiltonianLogSlice N r (fun i j => c i j y) := by
    rw [moserDirExp_log_expand]
    exact moserDirExp_logSlice_coeff basic N r hr _
  simp only [eqn]
  exact (moserDirExp_logSlice_spatial N r c x 0 (fun i hi j hj =>
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((hf j hj).fderiv.prod (hv i hi)))).1

private theorem moserDirExp_log_mul (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) (V : ℕ → E → E)
    (f g : E → JetAlgebra N) (x : E)
    (hf : ∀ j ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (f y) j) x)
    (hg : ∀ j ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (g y) j) x) :
    finiteDirectionalLog N V (fun y => f y * g y) x =
      finiteDirectionalLog N V f x * g x + f x * finiteDirectionalLog N V g x := by
  unfold finiteDirectionalLog
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [moserDirExp_spatialDeriv_mul basic product N f g x (V i x) hf hg]
  ring

private theorem moserDirExp_log_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (V : ℕ → E → E) {f g : E → JetAlgebra N} {x : E}
    (agree : f =ᶠ[𝓝 x] g) : finiteDirectionalLog N V f =ᶠ[𝓝 x] finiteDirectionalLog N V g := by
  filter_upwards [eventually_eventually_nhds.mpr agree] with y hy
  unfold finiteDirectionalLog finiteSpatialJetDerivative
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : (fun z => jetCoeff N (f z) j) =ᶠ[𝓝 y] (fun z => jetCoeff N (g z) j) :=
    hy.mono fun z hz => congrArg (fun a => jetCoeff N a j) hz
  rw [e.fderiv_eq]

private theorem moserDirExp_log_add (basic : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) (V : ℕ → E → E)
    (f g : E → JetAlgebra N) (x : E)
    (hf : ∀ j ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (f y) j) x)
    (hg : ∀ j ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (g y) j) x) :
    finiteDirectionalLog N V (f + g) x = finiteDirectionalLog N V f x + finiteDirectionalLog N V g x := by
  simp only [finiteDirectionalLog, finiteSpatialJetDerivative, Pi.add_apply, (basic N).1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [((hf j hj').hasFDerivAt.fun_add (hg j hj').hasFDerivAt).fderiv, _root_.add_apply, add_smul]

private theorem moserDirExp_log_smul (basic : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ) (V : ℕ → E → E)
    (c : ℂ) (f : E → JetAlgebra N) (x : E)
    (hf : ∀ j ≤ N, DifferentiableAt ℂ (fun y => jetCoeff N (f y) j) x) :
    finiteDirectionalLog N V (c • f) x = c • finiteDirectionalLog N V f x := by
  simp only [finiteDirectionalLog, finiteSpatialJetDerivative, Pi.smul_apply, (basic N).2.1, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul_comm, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have fr := ((hf j hj').hasFDerivAt.const_smul c).fderiv
  change fderiv ℂ (fun y => c * jetCoeff N (f y) j) x = _ at fr
  rw [fr, _root_.smul_apply, smul_smul, smul_eq_mul]

private theorem moserDirExp_log_nilpotent (basic : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ)
    (V : ℕ → E → E) (f : E → JetAlgebra N) :
    (finiteDirectionalLog N V)^[N + 1] f = 0 := by
  have low (m : ℕ) : ∀ x r, r ≤ N → r < m →
      jetCoeff N (((finiteDirectionalLog N V)^[m]) f x) r = 0 := by
    induction m with
    | zero => intro x r _ h; exact (Nat.not_lt_zero _ h).elim
    | succ m ih =>
      intro x r hr hlo
      rw [Function.iterate_succ_apply', moserDirExp_log_expand, moserDirExp_logSlice_coeff basic N r hr]
      unfold hamiltonianLogSlice
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      by_cases fits : r = i + 1 + j
      · rw [ite_eq_left fits]
        have vanish : (fun y => jetCoeff N (((finiteDirectionalLog N V)^[m]) f y) j) = (fun _ : E => (0 : ℂ)) :=
          funext fun y => ih y j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega)
        change fderiv ℂ (fun y => jetCoeff N (((finiteDirectionalLog N V)^[m]) f y) j) x (V i x) = 0
        rw [vanish]
        simp
      · rw [ite_eq_right fits]
  funext x
  apply (basic N).2.2.2.2.2
  intro r hr
  simpa only [Pi.zero_apply, jetCoeff, map_zero, Polynomial.coeff_zero] using low (N + 1) x r hr (Nat.lt_succ_of_le hr)

section GermExp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def moserDirExp_germRing (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (x : E) : Subring (Germ (𝓝 x) (JetAlgebra N)) where
  carrier := {g | ∃ f : E → JetAlgebra N,
    (∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x) ∧ Germ.ofFun f = g}
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, rfl⟩
  neg_mem' := by
    rintro a ⟨f, hf, rfl⟩
    refine ⟨-f, ?_, rfl⟩
    intro i hi
    have eqn (y : E) : jetCoeff N (-f y) i = -jetCoeff N (f y) i := by simp [jetCoeff]
    change AnalyticAt ℂ (fun y => jetCoeff N (-f y) i) x
    simp only [eqn]
    exact (hf i hi).neg
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, rfl⟩
    intro i hi
    change AnalyticAt ℂ (fun y => jetCoeff N (f y + g y) i) x
    simp only [(basic N).1]
    exact (hf i hi).fun_add (hg i hi)
  mul_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, rfl⟩
    intro i hi
    change AnalyticAt ℂ (fun y => jetCoeff N (f y * g y) i) x
    simp only [product N _ _ i hi]
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (hf j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi)).fun_mul
      (hg (i - j) ((Nat.sub_le i j).trans hi))

private abbrev MoserDirExpGerm (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (x : E) := ↥(moserDirExp_germRing basic product N x)

private def moserDirExp_germMk (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (f : E → JetAlgebra N)
    (hf : ∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x) :
    MoserDirExpGerm basic product N x := ⟨Germ.ofFun f, ⟨f, hf, rfl⟩⟩

private instance moserDirExp_germAlgebra (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (x : E) : Algebra ℂ (MoserDirExpGerm basic product N x) :=
  (show ℂ →+* MoserDirExpGerm basic product N x from
    { toFun := fun c => moserDirExp_germMk basic product N (fun _ => algebraMap ℂ _ c)
        (fun _ _ => analyticAt_const)
      map_zero' := by apply Subtype.ext; apply Germ.coe_eq.mpr; exact .of_forall fun _ => map_zero (algebraMap ℂ (JetAlgebra N))
      map_one' := by apply Subtype.ext; apply Germ.coe_eq.mpr; exact .of_forall fun _ => map_one (algebraMap ℂ (JetAlgebra N))
      map_add' := fun c d => by apply Subtype.ext; apply Germ.coe_eq.mpr; exact .of_forall fun _ => map_add _ _ _
      map_mul' := fun c d => by apply Subtype.ext; apply Germ.coe_eq.mpr; exact .of_forall fun _ => map_mul _ _ _ }).toAlgebra

private theorem moserDirExp_germRep (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a : MoserDirExpGerm basic product N x) :
    ∃ f : E → JetAlgebra N, ∃ hf, moserDirExp_germMk basic product N f hf = a := by
  obtain ⟨f, h, e⟩ := a.property
  exact ⟨f, h, Subtype.ext e⟩

private def moserDirExp_rep (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a : MoserDirExpGerm basic product N x) :=
  (moserDirExp_germRep basic product N a).choose

private theorem moserDirExp_rep_analytic (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a : MoserDirExpGerm basic product N x) :
    ∀ i ≤ N, AnalyticAt ℂ (fun z => jetCoeff N (moserDirExp_rep basic product N a z) i) x :=
  (moserDirExp_germRep basic product N a).choose_spec.choose

private theorem moserDirExp_repRead (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a : MoserDirExpGerm basic product N x) :
    Germ.ofFun (moserDirExp_rep basic product N a) = a.val :=
  congrArg Subtype.val (moserDirExp_germRep basic product N a).choose_spec.choose_spec

private theorem moserDirExp_germEq_of_reps (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a b : MoserDirExpGerm basic product N x) {f g : E → JetAlgebra N}
    (ea : a.val = Germ.ofFun f) (eb : b.val = Germ.ofFun g) (agree : f =ᶠ[𝓝 x] g) : a = b :=
  Subtype.ext (ea.trans (agree.germ_eq.trans eb.symm))

private theorem moserDirExp_scaleRep (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} {a : MoserDirExpGerm basic product N x} {f : E → JetAlgebra N}
    (e : a.val = Germ.ofFun f) (c : ℂ) : (c • a).val = Germ.ofFun (c • f) := by
  rw [Algebra.smul_def c a]
  change Germ.ofFun (fun _ : E => algebraMap ℂ (JetAlgebra N) c) * a.val = _
  rw [e]
  apply Germ.coe_eq.mpr
  exact .of_forall fun y => (Algebra.smul_def c (f y)).symm

private theorem moserDirExp_nearbyRegular (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (a : MoserDirExpGerm basic product N x) :
    ∀ᶠ y in 𝓝 x, ∀ j ≤ N, DifferentiableAt ℂ (fun z => jetCoeff N (moserDirExp_rep basic product N a z) j) y := by
  have near : ∀ j ∈ Finset.range (N + 1), ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ (fun z => jetCoeff N (moserDirExp_rep basic product N a z) j) y :=
    fun j hj => ((moserDirExp_rep_analytic basic product N a j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).eventually_analyticAt).mono
      fun _ hy => hy.differentiableAt
  filter_upwards [(Filter.eventually_all_finset (Finset.range (N + 1))).mpr near] with y hy j hj
  exact hy j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private def moserDirExp_germLog (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (a : MoserDirExpGerm basic product N x) : MoserDirExpGerm basic product N x :=
  moserDirExp_germMk basic product N
    (finiteDirectionalLog N V (moserDirExp_rep basic product N a))
    (moserDirExp_log_regular basic N V _ x hv (moserDirExp_rep_analytic basic product N a))

private def moserDirExp_germLogEnd (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x) :
    Module.End ℂ (MoserDirExpGerm basic product N x) where
  toFun := moserDirExp_germLog basic product N V hv
  map_add' a b := by
    let f := moserDirExp_rep basic product N a
    let g := moserDirExp_rep basic product N b
    have rep : moserDirExp_rep basic product N (a + b) =ᶠ[𝓝 x] f + g :=
      Germ.coe_eq.mp ((moserDirExp_repRead basic product N _).trans (congrArg₂ (· + ·)
        (moserDirExp_repRead basic product N a).symm (moserDirExp_repRead basic product N b).symm))
    apply moserDirExp_germEq_of_reps basic product N _ _ rfl
      (show _ = Germ.ofFun (fun z => finiteDirectionalLog N V f z + finiteDirectionalLog N V g z) from rfl)
    filter_upwards [moserDirExp_log_congr N V rep, moserDirExp_nearbyRegular basic product N a,
      moserDirExp_nearbyRegular basic product N b] with y he ha hb
    exact he.trans (moserDirExp_log_add basic N V f g y ha hb)
  map_smul' c a := by
    let f := moserDirExp_rep basic product N a
    have rep : moserDirExp_rep basic product N (c • a) =ᶠ[𝓝 x] c • f :=
      Germ.coe_eq.mp ((moserDirExp_repRead basic product N _).trans
        (moserDirExp_scaleRep basic product N (moserDirExp_repRead basic product N a).symm c))
    apply moserDirExp_germEq_of_reps basic product N _ _ rfl
      (moserDirExp_scaleRep basic product N rfl c)
    filter_upwards [moserDirExp_log_congr N V rep, moserDirExp_nearbyRegular basic product N a] with y he ha
    exact he.trans (moserDirExp_log_smul basic N V c f y ha)

private theorem moserDirExp_germLog_leibniz (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (a b : MoserDirExpGerm basic product N x) :
    moserDirExp_germLogEnd basic product N V hv (a * b) =
      moserDirExp_germLogEnd basic product N V hv a * b +
        a * moserDirExp_germLogEnd basic product N V hv b := by
  let f := moserDirExp_rep basic product N a
  let g := moserDirExp_rep basic product N b
  have rep : moserDirExp_rep basic product N (a * b) =ᶠ[𝓝 x] f * g :=
    Germ.coe_eq.mp ((moserDirExp_repRead basic product N _).trans (congrArg₂ (· * ·)
      (moserDirExp_repRead basic product N a).symm (moserDirExp_repRead basic product N b).symm))
  have rhs : (moserDirExp_germLogEnd basic product N V hv a * b +
      a * moserDirExp_germLogEnd basic product N V hv b).val =
      Germ.ofFun (fun y => finiteDirectionalLog N V f y * g y + f y * finiteDirectionalLog N V g y) :=
    congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (moserDirExp_repRead basic product N b).symm)
      (congrArg₂ (· * ·) (moserDirExp_repRead basic product N a).symm rfl)
  apply moserDirExp_germEq_of_reps basic product N _ _ rfl rhs
  filter_upwards [moserDirExp_log_congr N V rep, moserDirExp_nearbyRegular basic product N a,
    moserDirExp_nearbyRegular basic product N b] with y he ha hb
  exact he.trans (moserDirExp_log_mul basic product N V f g y ha hb)

private theorem moserDirExp_germLog_pow_rep (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (m : ℕ) (a : MoserDirExpGerm basic product N x) :
    ((moserDirExp_germLogEnd basic product N V hv ^ m) a).val =
      Germ.ofFun (((finiteDirectionalLog N V)^[m]) (moserDirExp_rep basic product N a)) := by
  induction m with
  | zero => exact (moserDirExp_repRead basic product N a).symm
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    exact (moserDirExp_log_congr N V (Germ.coe_eq.mp
      ((moserDirExp_repRead basic product N _).trans ih))).germ_eq

private theorem moserDirExp_germLog_pow_mk (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (m : ℕ) (f : E → JetAlgebra N) (hf) :
    ((moserDirExp_germLogEnd basic product N V hv ^ m) (moserDirExp_germMk basic product N f hf)).val =
      Germ.ofFun (((finiteDirectionalLog N V)^[m]) f) := by
  let a := moserDirExp_germMk basic product N f hf
  have start : moserDirExp_rep basic product N a =ᶠ[𝓝 x] f :=
    Germ.coe_eq.mp (moserDirExp_repRead basic product N a)
  apply (moserDirExp_germLog_pow_rep basic product N V hv m a).trans
  apply Germ.coe_eq.mpr
  induction m with
  | zero => exact start
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact moserDirExp_log_congr N V ih

private theorem moserDirExp_germLog_nilpotent (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) {x : E} (V : ℕ → E → E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x) :
    moserDirExp_germLogEnd basic product N V hv ^ (N + 1) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have e := moserDirExp_germLog_pow_rep basic product N V hv (N + 1) a
  rw [moserDirExp_log_nilpotent basic N V] at e
  exact e

private def moserDirExp_germCenter (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (x : E) : MoserDirExpGerm basic product N x →+* JetAlgebra N where
  toFun a := a.val.liftOn (fun f => f x) (fun _ _ eq => eq.self_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := moserDirExp_germRep basic product N a
    obtain ⟨g, hg, rfl⟩ := moserDirExp_germRep basic product N b
    rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := moserDirExp_germRep basic product N a
    obtain ⟨g, hg, rfl⟩ := moserDirExp_germRep basic product N b
    rfl

private theorem moserDirExp_germExp_read (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (V : ℕ → E → E) (x : E) (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (f : E → JetAlgebra N) (hf) :
    moserDirExp_germCenter basic product N x
      ((nilExp (N + 1) (-moserDirExp_germLogEnd basic product N V hv))
        (moserDirExp_germMk basic product N f hf)) = finiteDirectionalExp N V f x := by
  let R := MoserDirExpGerm basic product N x
  let D := moserDirExp_germLogEnd basic product N V hv
  let a := moserDirExp_germMk basic product N f hf
  let ev := moserDirExp_germCenter basic product N x
  have signed (n : ℕ) : ((-D) ^ n) a = ((-1 : ℂ) ^ n) • (D ^ n) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (-D), pow_succ' D, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
        ih, map_smul, pow_succ]
      simp
  have scale (c : ℂ) (z : R) : ev (c • z) = c • ev z := by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    rfl
  unfold nilExp finiteDirectionalExp
  rw [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  change ev (((n.factorial : ℂ)⁻¹) • ((-D) ^ n) a) = _
  rw [signed, scale, scale, smul_smul, div_eq_mul_inv, mul_comm]
  apply congrArg
  exact congrArg (fun y : Germ (𝓝 x) (JetAlgebra N) =>
    y.liftOn (fun g => g x) (fun _ _ h => h.self_of_nhds))
    (moserDirExp_germLog_pow_mk basic product N V hv n f hf)

private theorem moserDirExp_exp_add (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (N : ℕ) (V : ℕ → E → E) (x : E)
    (hv : ∀ i < N, AnalyticAt ℂ (V i) x) (f g : E → JetAlgebra N)
    (hf : ∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x)
    (hg : ∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (g y) i) x) :
    finiteDirectionalExp N V (f + g) x = finiteDirectionalExp N V f x + finiteDirectionalExp N V g x := by
  let a := moserDirExp_germMk basic product N f hf
  let b := moserDirExp_germMk basic product N g hg
  let op := nilExp (N + 1) (-moserDirExp_germLogEnd basic product N V hv)
  have hfg (j : ℕ) (hj : j ≤ N) : AnalyticAt ℂ (fun y => jetCoeff N ((f + g) y) j) x := by
    simp only [Pi.add_apply, (basic N).1]
    exact (hf j hj).fun_add (hg j hj)
  have m : a + b = moserDirExp_germMk basic product N (f + g) hfg := rfl
  have eq := congrArg (moserDirExp_germCenter basic product N x) (op.map_add a b)
  rw [m, map_add] at eq
  exact (moserDirExp_germExp_read basic product N V x hv (f + g) hfg).symm.trans
    (eq.trans (congrArg₂ (· + ·) (moserDirExp_germExp_read basic product N V x hv f hf)
      (moserDirExp_germExp_read basic product N V x hv g hg)))

private theorem moserDirExp_negExp_mul (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (exp : T_5_nilexp_derivation_mul) (N : ℕ) {x : E} (V : ℕ → E → E)
    (hv : ∀ i < N, AnalyticAt ℂ (V i) x)
    (a b : MoserDirExpGerm basic product N x) :
    (nilExp (N + 1) (-moserDirExp_germLogEnd basic product N V hv)) (a * b) =
      (nilExp (N + 1) (-moserDirExp_germLogEnd basic product N V hv)) a *
      (nilExp (N + 1) (-moserDirExp_germLogEnd basic product N V hv)) b := by
  apply exp (MoserDirExpGerm basic product N x) (-moserDirExp_germLogEnd basic product N V hv) (N + 1)
  · intro p q
    change -(moserDirExp_germLogEnd basic product N V hv (p * q)) = _
    rw [moserDirExp_germLog_leibniz basic product N V hv]
    simp only [LinearMap.neg_apply, neg_add_rev, neg_mul, mul_neg, add_comm]
  · have negNil {A : Type} [Ring A] (d : A) (n : ℕ) (hn : d ^ n = 0) : (-d) ^ n = 0 := by
      rw [neg_pow, hn, mul_zero]
    exact negNil (moserDirExp_germLogEnd basic product N V hv) (N + 1)
      (moserDirExp_germLog_nilpotent basic product N V hv)

private theorem moserDirExp_exp_mul (basic : T_5_jet_coeff_basic) (product : T_5_jet_coeff_mul)
    (exp : T_5_nilexp_derivation_mul) (N : ℕ) (V : ℕ → E → E) (x : E)
    (hv : ∀ i < N, AnalyticAt ℂ (V i) x) (f g : E → JetAlgebra N)
    (hf : ∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (f y) i) x)
    (hg : ∀ i ≤ N, AnalyticAt ℂ (fun y => jetCoeff N (g y) i) x) :
    finiteDirectionalExp N V (f * g) x = finiteDirectionalExp N V f x * finiteDirectionalExp N V g x := by
  let a := moserDirExp_germMk basic product N f hf
  let b := moserDirExp_germMk basic product N g hg
  have hfg (j : ℕ) (hj : j ≤ N) : AnalyticAt ℂ (fun y => jetCoeff N ((f * g) y) j) x := by
    simp only [Pi.mul_apply, product N _ _ j hj]
    apply Finset.analyticAt_fun_sum
    intro i hi
    exact (hf i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj)).fun_mul (hg _ ((Nat.sub_le _ _).trans hj))
  have m : a * b = moserDirExp_germMk basic product N (f * g) hfg := rfl
  have eq := congrArg (moserDirExp_germCenter basic product N x)
    (moserDirExp_negExp_mul basic product exp N V hv a b)
  rw [m, map_mul, moserDirExp_germExp_read] at eq
  exact eq.trans (congrArg₂ (· * ·) (moserDirExp_germExp_read basic product N V x hv f hf)
    (moserDirExp_germExp_read basic product N V x hv g hg))

end GermExp

theorem S_5_moser_directional_exp_v1_v1
    (basic : T_5_jet_coeff_basic)
    (product : T_5_jet_coeff_mul)
    (exp : T_5_nilexp_derivation_mul) :
    T_5_moser_directional_exp_v1 :=
  ⟨moserDirExp_spatialDeriv_coeff basic,
   moserDirExp_logSlice_coeff basic,
   moserDirExp_logSlice_spatial,
   moserDirExp_log_expand,
   moserDirExp_exp_add basic product,
   moserDirExp_exp_mul basic product exp⟩

end ProjectiveTwistorEinsteinGerms.Cards
