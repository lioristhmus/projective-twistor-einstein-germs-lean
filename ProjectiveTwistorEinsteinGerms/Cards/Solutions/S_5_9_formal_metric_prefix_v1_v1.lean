module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_formal_metric_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_coeff_records_determine_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Formal.PrescribedMetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-D Helper Card D4a (`T_5_9_formal_metric_prefix_v1`)

1. **Formal metric finite-prefix determination**:
   - Constructs `FreeLists (JetAlgebra N)` `U₁, U₂` matching `G₁, G₂` via `mixedRecordLinearEquiv`
     so `∀ r ≤ R, U₁ r = U₂ r` and `FreeRecordsOver G_k (generationFormalLambda N Λ) U_k`.
   - Applies `T_a_4_coeff_records_determine_formal_metric` + `FormalPrescribedMetric.candidate_eq_realization`
     to identify `G_k = recurrenceGram (completedOperator U_k Λ_J)`.
   - Shows by induction on `n` that `originalEvaluation U_k Λ_J (polynomialStage n ...)` depends
     only on `U_k r` for `r < n`, hence `completedC U_k Λ_J r` agrees for `r ≤ R`, hence
     `PowerSeries.coeff k (completedOperator U_k Λ_J i j)` agrees for `k ≤ R`.
   - Since `FormalJacobi.coefficients K v 0 = 0`, `FormalJacobi.coefficients K v (m + 1)` for
     `m ≤ R + 2` reads `PowerSeries.coeff k K` only for `k ≤ m - 2 ≤ R`, so `recurrenceReadout`
     and `recurrenceGram` agree on every multi-index `d` with `d.degree ≤ R + 2`.
2. **Spatial Taylor-jet transfer**:
   - Uses `ActualSpinTaylor.taylor_direction` + `MvPowerSeries.coeff_pderiv` to express iterated
     basis partial derivatives at `0` as a constant multiple of `MvPowerSeries.coeff d (matrixTaylor g h)`.
   - Commutes `iteratedFDeriv ℂ m` with `jetCoeff N (jetTrunc N ·) l` via `T_6_jet_coeff_spatial_deriv`,
     matching all basis tuples of length `m ≤ D`, and concludes full `iteratedFDeriv ℂ m` equality
     by multilinear basis expansion.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor PlaneWaves CoordinateFields Amplitude FiniteCurvature
open FormalNormalMetric FormalOriginalCompletedCurvature FormalPrescribedMetric
open FormalActualJacobiRecovery FormalOrderedCurvatureUniqueness FormalOrderedCovariantTaylor
open Filter Metric
open scoped Topology BigOperators

/-! ## Part 1: Formal metric finite-prefix determination -/

private theorem p59_polynomialRightHandSide_eval_eq
    {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U₁ U₂ : FreeLists R)
    (r : ℕ) (F : PolynomialRawFamily)
    (hUr : U₁ r = U₂ r)
    (hF : ∀ w a b c d, originalEvaluation U₁ Λ (F w a b c d) = originalEvaluation U₂ Λ (F w a b c d))
    (row : Row r) :
    originalEvaluation U₁ Λ (polynomialRightHandSide r F row) =
      originalEvaluation U₂ Λ (polynomialRightHandSide r F row) := by
  rcases row with ar | row
  · simp [polynomialRightHandSide]
  rcases row with ⟨v, b, c⟩ | row
  · by_cases hr : r = 0 <;>
      simp [polynomialRightHandSide, hr, cosmologicalVariable, originalEvaluation, originalAssignment]
  rcases row with br | row
  · simp [polynomialRightHandSide]
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · simp only [polynomialRightHandSide, substituteRaw]
    have hcomp : ∀ (U : FreeLists R) (p : OrderedCurvature.Poly),
        originalEvaluation U Λ (MvPolynomial.aeval
          (fun x : OrderedCurvature.Variable =>
            F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3)) p) =
        MvPolynomial.aeval
          (fun x : OrderedCurvature.Variable =>
            originalEvaluation U Λ
              (F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3))) p :=
      fun U p => MvPolynomial.comp_aeval_apply _ (originalEvaluation U Λ) p
    rw [hcomp U₁, hcomp U₂]
    congr 2
    funext x
    exact hF x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3)
  · simp only [polynomialRightHandSide, map_add, map_mul, originalRecordVariable,
      cosmologicalVariable, originalEvaluation, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      originalAssignment, hUr]

private theorem p59_polynomialSynthesis_eval_eq
    {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U₁ U₂ : FreeLists R)
    (r : ℕ) (b : Row r → RecordPolynomial)
    (hb : ∀ row, originalEvaluation U₁ Λ (b row) = originalEvaluation U₂ Λ (b row))
    (v : Fin r → Index) (a c d e : Index) :
    originalEvaluation U₁ Λ (polynomialSynthesis r b v a c d e) =
      originalEvaluation U₂ Λ (polynomialSynthesis r b v a c d e) := by
  classical
  let _ := Fintype.ofFinite (Row r)
  simp only [polynomialSynthesis, map_sum, map_mul]
  refine Finset.sum_congr rfl fun row _ => ?_
  rw [hb row]
  simp only [originalEvaluation, MvPolynomial.aeval_C]

private theorem p59_polynomialStage_eval_eq
    {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U₁ U₂ : FreeLists R) :
    ∀ (n : ℕ), (∀ r < n, U₁ r = U₂ r) →
      ∀ w a b c d,
        originalEvaluation U₁ Λ (polynomialStage n w a b c d) =
          originalEvaluation U₂ Λ (polynomialStage n w a b c d) := by
  intro n
  induction n with
  | zero =>
    intro _ w a b c d
    change originalEvaluation U₁ Λ 0 = originalEvaluation U₂ Λ 0
    simp
  | succ n ih =>
    intro hU w a b c d
    have hprev := ih fun r hr => hU r (Nat.lt_succ_of_lt hr)
    have hUn : U₁ n = U₂ n := hU n (Nat.lt_succ_self n)
    change originalEvaluation U₁ Λ (polynomialReplaceTop n (polynomialStage n)
        (polynomialSynthesis n (polynomialRightHandSide n (polynomialStage n))) w a b c d) =
      originalEvaluation U₂ Λ (polynomialReplaceTop n (polynomialStage n)
        (polynomialSynthesis n (polynomialRightHandSide n (polynomialStage n))) w a b c d)
    unfold polynomialReplaceTop
    split_ifs with hw
    · exact p59_polynomialSynthesis_eval_eq Λ U₁ U₂ n _
        (p59_polynomialRightHandSide_eval_eq Λ U₁ U₂ n _ hUn hprev) _ a b c d
    · exact hprev w a b c d

private theorem p59_completedC_eq_of_prefix
    {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U₁ U₂ : FreeLists R) (k : ℕ)
    (hU : ∀ r ≤ k, U₁ r = U₂ r) :
    ∀ r ≤ k, ∀ v, completedC U₁ Λ r v = completedC U₂ Λ r v := by
  intro r hr v
  unfold completedC polynomialCandidate
  exact p59_polynomialSynthesis_eval_eq Λ U₁ U₂ r _
    (p59_polynomialRightHandSide_eval_eq Λ U₁ U₂ r _ (hU r hr)
      (p59_polynomialStage_eval_eq Λ U₁ U₂ r fun j hj => hU j (hj.le.trans hr)))
    _ _ _ _ _

private theorem p59_powerSeries_mul_coeff_eq {A : Type*} [Semiring A]
    {f₁ f₂ g₁ g₂ : PowerSeries A} {n : ℕ}
    (hf : ∀ m ≤ n, PowerSeries.coeff m f₁ = PowerSeries.coeff m f₂)
    (hg : ∀ m ≤ n, PowerSeries.coeff m g₁ = PowerSeries.coeff m g₂) :
    PowerSeries.coeff n (f₁ * g₁) = PowerSeries.coeff n (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private theorem p59_completedOperator_coeff_eq
    {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U₁ U₂ : FreeLists R) (k : ℕ)
    (hU : ∀ r ≤ k, U₁ r = U₂ r) :
    ∀ n ≤ k, ∀ i j : Index,
      PowerSeries.coeff n (completedOperator U₁ Λ i j) =
        PowerSeries.coeff n (completedOperator U₂ Λ i j) := by
  have hC := p59_completedC_eq_of_prefix Λ U₁ U₂ k hU
  have hpres : ∀ n ≤ k, ∀ w,
      PowerSeries.coeff n (prescribedSeries (completedC U₁ Λ) w) =
        PowerSeries.coeff n (prescribedSeries (completedC U₂ Λ) w) := by
    intro n hn w
    rw [prescribedSeries_coeff, prescribedSeries_coeff]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hC n hn]
  have hlow : ∀ n ≤ k, ∀ i j : Index,
      PowerSeries.coeff n (prescribedLower (completedC U₁ Λ) i j) =
        PowerSeries.coeff n (prescribedLower (completedC U₂ Λ) i j) := by
    intro n hn i j
    unfold prescribedLower
    simp only [map_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    refine p59_powerSeries_mul_coeff_eq (fun m hm => ?_) (fun _ _ => rfl)
    exact p59_powerSeries_mul_coeff_eq
      (fun p hp => hpres p (hp.trans (hm.trans hn)) _) (fun _ _ => rfl)
  intro n hn i j
  unfold completedOperator prescribedOperator
  simp only [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact p59_powerSeries_mul_coeff_eq (fun _ _ => rfl) (fun p hp => hlow p (hp.trans hn) m j)

private theorem p59_jacobi_coefficients_eq
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (K₁ K₂ : Index → Index → PowerSeries (Series R)) (k : ℕ)
    (hK : ∀ n ≤ k, ∀ i j : Index, PowerSeries.coeff n (K₁ i j) = PowerSeries.coeff n (K₂ i j))
    (v : Index → Series R) :
    ∀ m ≤ k + 3, FormalJacobi.coefficients K₁ v m = FormalJacobi.coefficients K₂ v m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => simp [FormalJacobi.coefficients]
    | 1 => simp [FormalJacobi.coefficients]
    | n + 2 =>
      funext i
      rw [FormalJacobi.coefficients_step, FormalJacobi.coefficients_step]
      congr 2
      unfold FormalJacobi.convolution
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hrn : r = n
      · subst hrn
        simp only [Nat.sub_self, FormalJacobi.coefficients, Pi.zero_apply, mul_zero]
      · have hrlt : r < n := Nat.lt_of_le_of_ne hrle hrn
        have hrk : r ≤ k := by omega
        have hsub : n - r < n + 2 := by omega
        have hsubk : n - r ≤ k + 3 := by omega
        rw [hK r hrk i j, ih (n - r) hsub hsubk]

private theorem p59_recurrenceGram_coeff_eq
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (K₁ K₂ : FormalParallelTransport.TimeMatrix R) (M : ℕ)
    (hK : ∀ n ≤ M, ∀ i j : Index, PowerSeries.coeff n (K₁ i j) = PowerSeries.coeff n (K₂ i j))
    (i j : Index) (d : Index →₀ ℕ) (hd : d.degree ≤ M + 2) :
    MvPowerSeries.coeff d (recurrenceGram K₁ i j) =
      MvPowerSeries.coeff d (recurrenceGram K₂ i j) := by
  have hread : ∀ (a b : Index) (e : Index →₀ ℕ), e.degree ≤ M + 2 →
      MvPowerSeries.coeff e (recurrenceReadout K₁ a b) =
        MvPowerSeries.coeff e (recurrenceReadout K₂ a b) := by
    intro a b e he
    rw [recurrenceReadout_coeff, recurrenceReadout_coeff]
    have h1 := FormalJacobi.series_coeff (R := Series R) (fun u v : Index => K₁ u v)
      (fun m => MvPowerSeries.C (FormalActualVariationGram.initialBasis (R := R) b m))
      (e.degree + 1) a
    have h2 := FormalJacobi.series_coeff (R := Series R) (fun u v : Index => K₂ u v)
      (fun m => MvPowerSeries.C (FormalActualVariationGram.initialBasis (R := R) b m))
      (e.degree + 1) a
    have hj := congrFun (p59_jacobi_coefficients_eq (fun u v => K₁ u v) (fun u v => K₂ u v) M hK
      (fun m => MvPowerSeries.C (FormalActualVariationGram.initialBasis (R := R) b m))
      (e.degree + 1) (by omega)) a
    exact congrArg (MvPowerSeries.coeff e) (h1.trans (hj.trans h2.symm))
  simp only [recurrenceGram, Matrix.mul_apply, Matrix.transpose_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  have hp1_deg : p.1.degree ≤ M + 2 := by
    have hsum := congrArg Finsupp.degree hp_eq
    rw [map_add] at hsum; omega
  have hp2_deg : p.2.degree ≤ M + 2 := by
    have hsum := congrArg Finsupp.degree hp_eq
    rw [map_add] at hsum; omega
  rw [hread m j p.2 hp2_deg]
  congr 1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_eq : q.1 + q.2 = p.1 := Finset.mem_antidiagonal.mp hq
  have hq1_deg : q.1.degree ≤ M + 2 := by
    have hsum := congrArg Finsupp.degree hq_eq
    rw [map_add] at hsum; omega
  rw [hread a i q.1 hq1_deg]

private theorem p59_formal_metric_prefix
    (hA4 : T_a_4_coeff_records_determine_formal_metric)
    (N R : ℕ) (Λ : ℂ) (a₁ a₂ : OriginalInputRep)
    (G₁ G₂ : FormalNormalMetric.Metric (JetAlgebra N))
    (hG₁ : IsFiniteGenerationMetric N Λ a₁ G₁)
    (hG₂ : IsFiniteGenerationMetric N Λ a₂ G₂)
    (hEq : ∀ r ≤ R, generationPlus a₁ r = generationPlus a₂ r ∧
      generationMinus a₁ r = generationMinus a₂ r)
    (i j : Index) (d : Index →₀ ℕ) (hd : d.degree ≤ R + 2) :
    MvPowerSeries.coeff d (G₁ i j) = MvPowerSeries.coeff d (G₂ i j) := by
  let ΛJ : JetAlgebra N := generationFormalLambda N Λ
  let U₁ : FreeLists (JetAlgebra N) := fun r =>
    ((mixedRecordLinearEquiv (JetAlgebra N) (r + 4) r).symm
        (fun p => recordOver G₁ ΛJ r (0, p)),
      (mixedRecordLinearEquiv (JetAlgebra N) r (r + 4)).symm
        (fun p => recordOver G₁ ΛJ r (1, (p.2, p.1))))
  let U₂ : FreeLists (JetAlgebra N) := fun r =>
    ((mixedRecordLinearEquiv (JetAlgebra N) (r + 4) r).symm
        (fun p => recordOver G₂ ΛJ r (0, p)),
      (mixedRecordLinearEquiv (JetAlgebra N) r (r + 4)).symm
        (fun p => recordOver G₂ ΛJ r (1, (p.2, p.1))))
  have hU₁ : FreeRecordsOver G₁ ΛJ U₁ := by
    rintro r ⟨t, k⟩
    match t with
    | 0 => simp [U₁, originalAssignment, mixedComponent_inverse]
    | 1 => simp [U₁, originalAssignment, mixedComponent_inverse]
  have hU₂ : FreeRecordsOver G₂ ΛJ U₂ := by
    rintro r ⟨t, k⟩
    match t with
    | 0 => simp [U₂, originalAssignment, mixedComponent_inverse]
    | 1 => simp [U₂, originalAssignment, mixedComponent_inverse]
  have hUpref : ∀ r ≤ R, U₁ r = U₂ r := by
    intro r hr
    have hrec : ∀ p : ProjectionRow r, recordOver G₁ ΛJ r p = recordOver G₂ ΛJ r p := fun p => by
      rw [hG₁.2.2.2 r p, hG₂.2.2.2 r p]
      rcases p with ⟨t, k⟩
      simp only [originalAssignment, (hEq r hr).1, (hEq r hr).2]
    exact Prod.ext
      (congrArg (mixedRecordLinearEquiv (JetAlgebra N) (r + 4) r).symm (funext fun p => hrec (0, p)))
      (congrArg (mixedRecordLinearEquiv (JetAlgebra N) r (r + 4)).symm (funext fun p => hrec (1, (p.2, p.1))))
  have hC₁ : HasCompletedCurvature G₁ U₁ ΛJ :=
    (hA4 (JetAlgebra N) U₁ ΛJ).2 G₁ hG₁.1 hG₁.2.1 hG₁.2.2.1 hU₁
  have hC₂ : HasCompletedCurvature G₂ U₂ ΛJ :=
    (hA4 (JetAlgebra N) U₂ ΛJ).2 G₂ hG₂.1 hG₂.2.1 hG₂.2.2.1 hU₂
  have hG₁_eq : G₁ = candidateMetric U₁ ΛJ :=
    (candidate_eq_realization G₁ hG₁.1 hG₁.2.1 U₁ ΛJ hC₁).symm
  have hG₂_eq : G₂ = candidateMetric U₂ ΛJ :=
    (candidate_eq_realization G₂ hG₂.1 hG₂.2.1 U₂ ΛJ hC₂).symm
  rw [hG₁_eq, hG₂_eq]
  exact p59_recurrenceGram_coeff_eq (completedOperator U₁ ΛJ) (completedOperator U₂ ΛJ) R
    (p59_completedOperator_coeff_eq ΛJ U₁ U₂ R hUpref) i j d hd

/-! ## Part 2: Spatial Taylor-jet transfer from `matrixTaylor` to `SpatialJetEqAtMarkV2` -/

private def p59_listToFinsupp : List Index → (Index →₀ ℕ)
  | [] => 0
  | i :: rest => Finsupp.single i 1 + p59_listToFinsupp rest

private theorem p59_listToFinsupp_degree (l : List Index) :
    (p59_listToFinsupp l).degree = l.length := by
  induction l with
  | nil => simp [p59_listToFinsupp]
  | cons i rest ih =>
    simp only [p59_listToFinsupp, map_add, Finsupp.degree_single, List.length_cons, ih]
    omega

private def p59_pderivCoeffFactor : List Index → (Index →₀ ℕ) → ℂ
  | [], _ => 1
  | i :: rest, a => ((a i : ℂ) + 1) * p59_pderivCoeffFactor rest (a + Finsupp.single i 1)

private theorem p59_coeff_foldr_pderiv (l : List Index) :
    ∀ (P : MvPowerSeries Index ℂ) (a : Index →₀ ℕ),
      MvPowerSeries.coeff a (l.foldr (fun q P => MvPowerSeries.pderiv q P) P) =
        p59_pderivCoeffFactor l a * MvPowerSeries.coeff (a + p59_listToFinsupp l) P := by
  induction l with
  | nil => intro P a; simp [p59_pderivCoeffFactor, p59_listToFinsupp]
  | cons i rest ih =>
    intro P a
    change MvPowerSeries.coeff a (MvPowerSeries.pderiv i (rest.foldr (fun q P => MvPowerSeries.pderiv q P) P)) = _
    rw [MvPowerSeries.coeff_pderiv, ih P (a + Finsupp.single i 1)]
    simp only [p59_pderivCoeffFactor, p59_listToFinsupp]
    rw [add_assoc]
    ring

private def p59_idxPD (i : Index) (f : Point → ℂ) (x : Point) : ℂ :=
  fderiv ℂ f x (Pi.single i (1 : ℂ))

private theorem p59_foldr_idxPD_analytic (l : List Index) :
    ∀ {f : Point → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ (l.foldr p59_idxPD f) 0 := by
  induction l with
  | nil => intro f hf; exact hf
  | cons i rest ih =>
    intro f hf
    exact ActualSpinTaylor.analytic_direction _ (ih hf) (Pi.single i (1 : ℂ))

private theorem p59_foldr_idxPD_taylor (l : List Index) :
    ∀ {f : Point → ℂ} (hf : AnalyticAt ℂ f 0),
      ActualSpinTaylor.taylor (l.foldr p59_idxPD f) (p59_foldr_idxPD_analytic l hf) =
        l.foldr (fun q P => MvPowerSeries.pderiv q P) (ActualSpinTaylor.taylor f hf) := by
  induction l with
  | nil => intro f hf; rfl
  | cons i rest ih =>
    intro f hf
    change ActualSpinTaylor.taylor
        (fun x => fderiv ℂ (rest.foldr p59_idxPD f) x (Pi.single i (1 : ℂ))) _ =
      MvPowerSeries.pderiv i (rest.foldr (fun q P => MvPowerSeries.pderiv q P) (ActualSpinTaylor.taylor f hf))
    rw [ActualSpinTaylor.taylor_direction _ (p59_foldr_idxPD_analytic rest hf) i, ih hf]

private theorem p59_foldr_idxPD_at_zero (l : List Index) {f : Point → ℂ} (hf : AnalyticAt ℂ f 0) :
    l.foldr p59_idxPD f 0 =
      p59_pderivCoeffFactor l 0 * MvPowerSeries.coeff (p59_listToFinsupp l) (ActualSpinTaylor.taylor f hf) := by
  rw [← ActualSpinTaylor.taylor_value (l.foldr p59_idxPD f) (p59_foldr_idxPD_analytic l hf),
    p59_foldr_idxPD_taylor l hf, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    p59_coeff_foldr_pderiv, zero_add]

private theorem p59_iteratedFDeriv_single_idx {U : Set Point} (hU : IsOpen U) :
    ∀ (m : ℕ) (f : Point → ℂ), AnalyticOnNhd ℂ f U →
      ∀ (x : Point), x ∈ U → ∀ (v : Fin m → Index),
        iteratedFDeriv ℂ m f x (fun r => Pi.single (v r) (1 : ℂ)) =
          (List.ofFn v).foldr p59_idxPD f x := by
  intro m
  induction m with
  | zero => intro f _ x _ v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro f hf x hx v
    rw [iteratedFDeriv_succ_apply_left]
    let w : Fin m → Point := fun r => Pi.single (M := fun _ : Index => ℂ) (v r.succ) (1 : ℂ)
    have hDiff : DifferentiableAt ℂ (iteratedFDeriv ℂ m f) x :=
      ((hf x hx).contDiffAt (n := (⊤ : WithTop ℕ∞))).differentiableAt_iteratedFDeriv (by simp)
    have hcomp := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => Point) ℂ w).hasFDerivAt.comp x
      hDiff.hasFDerivAt
    have hstep : fderiv ℂ (iteratedFDeriv ℂ m f) x (Pi.single (M := fun _ : Index => ℂ) (v 0) (1 : ℂ)) w =
        p59_idxPD (v 0) (fun y => iteratedFDeriv ℂ m f y w) x :=
      (congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single (M := fun _ : Index => ℂ) (v 0) (1 : ℂ)))
        hcomp.fderiv).symm
    have heqOn : Set.EqOn (fun y => iteratedFDeriv ℂ m f y w)
        ((List.ofFn (fun r : Fin m => v r.succ)).foldr p59_idxPD f) U :=
      fun y hy => ih f hf y hy (fun r => v r.succ)
    have hpd_congr : p59_idxPD (v 0) (fun y => iteratedFDeriv ℂ m f y w) x =
        p59_idxPD (v 0) ((List.ofFn (fun r : Fin m => v r.succ)).foldr p59_idxPD f) x :=
      congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single (M := fun _ : Index => ℂ) (v 0) (1 : ℂ)))
        (heqOn.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
    change (fderiv ℂ (iteratedFDeriv ℂ m f) x (Pi.single (M := fun _ : Index => ℂ) (v 0) (1 : ℂ)))
      (Fin.tail (fun r : Fin (m + 1) => Pi.single (M := fun _ : Index => ℂ) (v r) (1 : ℂ))) = _
    have htail : Fin.tail (fun r : Fin (m + 1) => Pi.single (M := fun _ : Index => ℂ) (v r) (1 : ℂ)) = w := rfl
    rw [htail, hstep, hpd_congr]
    simp [List.ofFn_succ]

private theorem p59_multilinear_eq_of_single_idx {m : ℕ}
    (T₁ T₂ : ContinuousMultilinearMap ℂ (fun _ : Fin m => Point) ℂ)
    (hT : ∀ v : Fin m → Index,
      T₁ (fun r => Pi.single (v r) (1 : ℂ)) = T₂ (fun r => Pi.single (v r) (1 : ℂ))) :
    T₁ = T₂ := by
  have hzero : T₁ - T₂ = 0 := by
    ext w
    simp only [zero_apply]
    have hrec : ∀ (k : ℕ) (hk : k ≤ m) (u : Fin m → Point),
        (∀ r : Fin m, k ≤ r.1 → ∃ j : Index, u r = Pi.single j (1 : ℂ)) →
        (T₁ - T₂) u = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ u hu
        have hall : ∀ r : Fin m, ∃ j : Index, u r = Pi.single j (1 : ℂ) :=
          fun r => hu r (Nat.zero_le _)
        choose v hv using hall
        rw [show u = fun r => Pi.single (v r) (1 : ℂ) from funext hv]
        change T₁ (fun r => Pi.single (v r) (1 : ℂ)) - T₂ (fun r => Pi.single (v r) (1 : ℂ)) = 0
        rw [hT v, sub_self]
      | succ k ih =>
        intro hk u hu
        let idx : Fin m := ⟨k, hk⟩
        have hdecomp : u idx = ∑ j : Index, u idx j • Pi.single (M := fun _ : Index => ℂ) j (1 : ℂ) := by
          funext a
          simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
        rw [← Function.update_eq_self idx u, hdecomp]
        change (T₁ - T₂).toMultilinearMap (Function.update u idx
          (∑ j : Index, u idx j • Pi.single (M := fun _ : Index => ℂ) j (1 : ℂ))) = 0
        rw [(T₁ - T₂).toMultilinearMap.map_update_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [(T₁ - T₂).toMultilinearMap.map_update_smul, smul_eq_mul]
        have hz : (T₁ - T₂) (Function.update u idx (Pi.single (M := fun _ : Index => ℂ) j (1 : ℂ))) = 0 := by
          refine ih (Nat.le_of_succ_le hk) _ fun r hr => ?_
          by_cases hri : r = idx
          · subst hri; exact ⟨j, by simp [Function.update]⟩
          · have hr' : k + 1 ≤ r.1 := by
              have : r.1 ≠ k := fun h => hri (Fin.ext h)
              omega
            simpa [Function.update, hri] using hu r hr'
        change u idx j * (T₁ - T₂) (Function.update u idx (Pi.single (M := fun _ : Index => ℂ) j (1 : ℂ))) = 0
        rw [hz, mul_zero]
    exact hrec m le_rfl w fun r hr => absurd hr (not_le_of_gt r.2)
  exact sub_eq_zero.mp hzero

private theorem p59_metric_spatial_jet_from_formal
    (hSpD : T_6_jet_coeff_spatial_deriv)
    (hRing : T_6_jet_trunc_ring_hom)
    (hOsg : T_holo_osgood)
    (N D : ℕ) (g₁ g₂ : ℂ → MetricField)
    (G₁ G₂ : FormalNormalMetric.Metric (JetAlgebra N))
    (hg₁ : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 i j) (0, 0))
    (hg₂ : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 i j) (0, 0))
    (hRead₁ : ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g₁ ε) h) ∧
      MvPowerSeries.coeff d (G₁ i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j)))
    (hRead₂ : ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g₂ ε) h) ∧
      MvPowerSeries.coeff d (G₂ i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j)))
    (hGeq : ∀ i j (d : Index →₀ ℕ), d.degree ≤ D →
      MvPowerSeries.coeff d (G₁ i j) = MvPowerSeries.coeff d (G₂ i j))
    (i j : Index) :
    SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => g₁ ε x i j))
      (fun x => jetTrunc N (fun ε => g₂ ε x i j)) := by
  have hev₁ : ∀ᶠ u : ℂ × Point in 𝓝 (0, 0), AnalyticAt ℂ (fun p : ℂ × Point => g₁ p.1 p.2 i j) u :=
    (hg₁ i j).eventually_analyticAt
  have hev₂ : ∀ᶠ u : ℂ × Point in 𝓝 (0, 0), AnalyticAt ℂ (fun p : ℂ × Point => g₂ p.1 p.2 i j) u :=
    (hg₂ i j).eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev₁.and hev₂)
  have hAn₁ : AnalyticOnNhd ℂ (fun u : ℂ × Point => g₁ u.1 u.2 i j) (ball (0 : ℂ) r ×ˢ ball (0 : Point) r) := by
    intro u hu
    refine (hball u ?_).1
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hu.1) (Metric.mem_ball.mp hu.2)
  have hAn₂ : AnalyticOnNhd ℂ (fun u : ℂ × Point => g₂ u.1 u.2 i j) (ball (0 : ℂ) r ×ˢ ball (0 : Point) r) := by
    intro u hu
    refine (hball u ?_).2
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hu.1) (Metric.mem_ball.mp hu.2)
  obtain ⟨hHol₁, hCom₁⟩ := hSpD Point (ball 0 r) r (fun u => g₁ u.1 u.2 i j) N isOpen_ball hr hAn₁
  obtain ⟨hHol₂, hCom₂⟩ := hSpD Point (ball 0 r) r (fun u => g₂ u.1 u.2 i j) N isOpen_ball hr hAn₂
  refine ⟨fun l _ => ⟨hOsg Point (ball 0 r) _ isOpen_ball (hHol₁ l) 0 (mem_ball_self hr),
    hOsg Point (ball 0 r) _ isOpen_ball (hHol₂ l) 0 (mem_ball_self hr)⟩, ?_⟩
  intro l _ m hm
  refine p59_multilinear_eq_of_single_idx _ _ fun v => ?_
  rw [hCom₁ m 0 (mem_ball_self hr) (fun k => Pi.single (v k) (1 : ℂ)) l,
    hCom₂ m 0 (mem_ball_self hr) (fun k => Pi.single (v k) (1 : ℂ)) l]
  let d : Index →₀ ℕ := p59_listToFinsupp (List.ofFn v)
  have hd_deg : d.degree ≤ D := by
    dsimp [d]; rw [p59_listToFinsupp_degree, List.length_ofFn]; exact hm
  obtain ⟨H₁, hH₁_ev, hH₁_eq⟩ := hRead₁ i j d
  obtain ⟨H₂, hH₂_ev, hH₂_eq⟩ := hRead₂ i j d
  let c : ℂ := p59_pderivCoeffFactor (List.ofFn v) 0
  have hlink : ∀ (g : ℂ → MetricField) (H : ℂ → FormalNormalMetric.Metric ℂ),
      AnalyticOnNhd ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (ball (0 : ℂ) r ×ˢ ball (0 : Point) r) →
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g ε) h) →
      jetTrunc N (fun ε => iteratedFDeriv ℂ m (fun y => g ε y i j) 0 (fun k => Pi.single (v k) (1 : ℂ))) =
        algebraMap ℂ (JetAlgebra N) c * jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j)) := by
    intro g H hAn hHev
    have hev_eq : (fun ε => iteratedFDeriv ℂ m (fun y => g ε y i j) 0 (fun k => Pi.single (v k) (1 : ℂ))) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => c * MvPowerSeries.coeff d (H ε i j) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr), hHev] with ε hε ⟨h, hHε⟩
      have hgx : AnalyticOnNhd ℂ (fun y : Point => g ε y i j) (ball 0 r) := fun y hy =>
        AnalyticAt.comp (g := fun u : ℂ × Point => g u.1 u.2 i j) (f := fun y : Point => (ε, y))
          (hAn (ε, y) ⟨hε, hy⟩) (analyticAt_const.prod analyticAt_id)
      rw [p59_iteratedFDeriv_single_idx isOpen_ball m _ hgx 0 (mem_ball_self hr) v,
        p59_foldr_idxPD_at_zero (List.ofFn v) (hgx 0 (mem_ball_self hr)), hHε]
      change c * MvPowerSeries.coeff d (ActualSpinTaylor.taylor (fun y => g ε y i j) (hgx 0 (mem_ball_self hr))) =
        c * MvPowerSeries.coeff d (ActualSpinTaylor.taylor (fun y => g ε y i j) (h i j))
      exact congrArg (fun S => c * MvPowerSeries.coeff d S) (ActualSpinTaylor.taylor_germ_eq _ _ (hgx 0 (mem_ball_self hr)) (h i j) Filter.EventuallyEq.rfl)
    have hcoeff_an : AnalyticAt ℂ (fun ε => MvPowerSeries.coeff d (H ε i j)) 0 := by
      -- Express `MvPowerSeries.coeff d (H ε i j)` near `0` via `c⁻¹ * iteratedFDeriv` (since `c ≠ 0`)!
      have hc_ne : c ≠ 0 := by
        have hfac_ne : ∀ (ls : List Index) (a : Index →₀ ℕ), p59_pderivCoeffFactor ls a ≠ 0 := by
          intro ls
          induction ls with
          | nil => intro _; simp [p59_pderivCoeffFactor]
          | cons q rest ih =>
            intro a
            simp only [p59_pderivCoeffFactor]
            exact mul_ne_zero (Nat.cast_add_one_ne_zero (a q)) (ih _)
        exact hfac_ne (List.ofFn v) 0
      have hfd_an : AnalyticAt ℂ (fun ε => iteratedFDeriv ℂ m (fun y => g ε y i j) 0
          (fun k => Pi.single (v k) (1 : ℂ))) 0 := by
        -- From `AnalyticOnNhd` on `ball 0 r ×ˢ ball 0 r`, `iteratedFDeriv` in `y` at `0` is analytic in `ε`!
        have hstep_an : ∀ (ls : List Index),
            AnalyticOnNhd ℂ (fun u : ℂ × Point => ls.foldr p59_idxPD (fun y => g u.1 y i j) u.2)
              (ball (0 : ℂ) r ×ˢ ball (0 : Point) r) := by
          intro ls
          induction ls with
          | nil => exact hAn
          | cons q rest ih =>
            intro u hu
            have hFd := (ih u hu).fderiv
            have hcomp := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))).analyticAt _ |>.comp hFd
            refine hcomp.congr ?_
            filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hu] with w hw
            have hslice : HasFDerivAt (fun y : Point => (w.1, y))
                ((0 : Point →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ Point)) w.2 :=
              (hasFDerivAt_const (𝕜 := ℂ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) w.2)
            have h1 := ((ih w hw).differentiableAt.hasFDerivAt.comp w.2 hslice).fderiv
            have hv := congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))) h1
            simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              zero_apply, ContinuousLinearMap.id_apply, List.foldr_cons, p59_idxPD] using hv.symm
        refine (AnalyticAt.comp (g := fun u : ℂ × Point => (List.ofFn v).foldr p59_idxPD (fun y => g u.1 y i j) u.2)
          (f := fun ε : ℂ => (ε, (0 : Point)))
          (hstep_an (List.ofFn v) (0, 0) ⟨mem_ball_self hr, mem_ball_self hr⟩)
          (analyticAt_id.prod analyticAt_const)).congr ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with ε hε
        have hgx : AnalyticOnNhd ℂ (fun y : Point => g ε y i j) (ball 0 r) := fun y hy =>
          AnalyticAt.comp (g := fun u : ℂ × Point => g u.1 u.2 i j) (f := fun y : Point => (ε, y))
            (hAn (ε, y) ⟨hε, hy⟩) (analyticAt_const.prod analyticAt_id)
        exact (p59_iteratedFDeriv_single_idx isOpen_ball m _ hgx 0 (mem_ball_self hr) v).symm
      refine ((analyticAt_const (v := c⁻¹)).mul hfd_an).congr ?_
      filter_upwards [hev_eq] with ε hε
      dsimp only [Pi.mul_apply]
      rw [hε, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have htr_ev : jetTrunc N (fun ε => iteratedFDeriv ℂ m (fun y => g ε y i j) 0 (fun k => Pi.single (v k) (1 : ℂ))) =
        jetTrunc N (fun ε => c * MvPowerSeries.coeff d (H ε i j)) := by
      unfold jetTrunc jetTruncPoly
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ampTaylorCoeff]
      rw [hev_eq.iteratedDeriv_eq]
    rw [htr_ev, (hRing N (fun _ => c) (fun ε => MvPowerSeries.coeff d (H ε i j))
      analyticAt_const hcoeff_an).2.1,
      (hRing N (fun _ => c) (fun ε => MvPowerSeries.coeff d (H ε i j))
        analyticAt_const hcoeff_an).2.2 c]
  rw [hlink g₁ H₁ hAn₁ hH₁_ev, hlink g₂ H₂ hAn₂ hH₂_ev, ← hH₁_eq, ← hH₂_eq, hGeq i j d hd_deg]

theorem S_5_9_formal_metric_prefix_v1_v1
    (h_1 : T_a_4_coeff_records_determine_formal_metric)
    (h_2 : T_6_jet_coeff_spatial_deriv)
    (h_3 : T_6_jet_trunc_ring_hom)
    (h_4 : T_holo_osgood) :
    T_5_9_formal_metric_prefix_v1 :=
  ⟨fun N R Λ a₁ a₂ G₁ G₂ hG₁ hG₂ hEq i j d hd =>
      p59_formal_metric_prefix h_1 N R Λ a₁ a₂ G₁ G₂ hG₁ hG₂ hEq i j d hd,
    fun N D g₁ g₂ G₁ G₂ hg₁ hg₂ hR₁ hR₂ hGeq i j =>
      p59_metric_spatial_jet_from_formal h_2 h_3 h_4 N D g₁ g₂ G₁ G₂ hg₁ hg₂ hR₁ hR₂ hGeq i j⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
