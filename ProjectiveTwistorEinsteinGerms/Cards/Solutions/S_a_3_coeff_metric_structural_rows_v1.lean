module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_metric_structural_rows
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_2_formal_origin_native_symmetries

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature TensorCurvature
open FiniteCurvature

/-! ### The complex rows, from the ordered-curvature conditions -/

theorem S_a_3_coeff_metric_structural_rows_v1.word_update_last {n : ℕ}
    (v : Fin (n + 1) → Index) (a : Index) :
    List.ofFn (Function.update v (Fin.last n) a) =
      List.ofFn (fun i : Fin n => v (Fin.castSucc i)) ++ [a] := by
  have hr : (fun i : Fin n => Function.update v (Fin.last n) a (Fin.castSucc i)) =
      (fun i : Fin n => v (Fin.castSucc i)) := by
    funext i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [List.ofFn_succ', hr, Function.update_self, List.concat_eq_append]

theorem S_a_3_coeff_metric_structural_rows_v1.word_coordinate (r : ℕ) (F : RawFamily)
    (w : List Index) (q : Fin 4 → Index) (hw : w.length = r) :
    wordCoordinate w q (atOrderJet r F) = F w (q 0) (q 1) (q 2) (q 3) := by
  rw [wordCoordinate_apply]
  simp only [liftTop]
  rw [dite_eq_left_of_eq_true (eq_true hw)]
  simp only [atOrderJet, ofFn_tupleOfWord]

theorem S_a_3_coeff_metric_structural_rows_v1.alg_row {r : ℕ} {F : RawFamily}
    (hA : AlgebraicAt r F) (x : AlgebraicRow r) :
    coefficientMap r (atOrderJet r F) (.inl x) = 0 := by
  rcases x with ⟨t, v, q⟩
  have ha := hA (List.ofFn v) (by simp)
  fin_cases t
  · change F (List.ofFn v) (q 1) (q 0) (q 2) (q 3) +
      F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
    rw [ha.first_swap, neg_add_cancel]
  · change F (List.ofFn v) (q 0) (q 1) (q 3) (q 2) +
      F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
    rw [ha.last_swap, neg_add_cancel]
  · change F (List.ofFn v) (q 2) (q 3) (q 0) (q 1) -
      F (List.ofFn v) (q 0) (q 1) (q 2) (q 3) = 0
    rw [ha.pair_swap, sub_self]
  · exact ha.bianchi (q 0) (q 1) (q 2) (q 3)

theorem S_a_3_coeff_metric_structural_rows_v1.bianchi_row {r : ℕ} {F : RawFamily}
    (hB : InnermostBianchiAt r F) (x : BianchiRow r) :
    coefficientMap r (atOrderJet r F) (.inr (.inr (.inl x))) = 0 := by
  rcases x with ⟨i, v, q⟩
  cases r with
  | zero => exact Fin.elim0 i.val
  | succ n =>
    have hi : i.val = Fin.last n := by
      apply Fin.ext
      change i.val.val = n
      have hh := i.property
      omega
    change F (List.ofFn (Function.update v i.val (q 0))) (q 1) (q 2) (q 3) (q 4) +
      F (List.ofFn (Function.update v i.val (q 1))) (q 2) (q 0) (q 3) (q 4) +
      F (List.ofFn (Function.update v i.val (q 2))) (q 0) (q 1) (q 3) (q 4) = 0
    rw [hi, S_a_3_coeff_metric_structural_rows_v1.word_update_last,
      S_a_3_coeff_metric_structural_rows_v1.word_update_last,
      S_a_3_coeff_metric_structural_rows_v1.word_update_last]
    exact hB _ (q 0) (q 1) (q 2) (q 3) (q 4) (by simp)

theorem S_a_3_coeff_metric_structural_rows_v1.comm_row {r : ℕ} {F : RawFamily}
    (hC : CommutatorAt r F) (x : CommutatorRow r) :
    coefficientMap r (atOrderJet r F) (.inr (.inr (.inr (.inl x)))) =
      evaluate F (correction (List.ofFn x.2.1) (List.ofFn x.2.2.1) x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2) := by
  rcases x with ⟨ps, pre, suf, a, b, q⟩
  have hr := ps.property
  change wordCoordinate _ _ (atOrderJet r F) - wordCoordinate _ _ (atOrderJet r F) =
    evaluate F (correction (List.ofFn pre) (List.ofFn suf) a b q)
  have h₁ : (List.ofFn pre ++ a :: b :: List.ofFn suf).length = r := by
    simp only [List.length_append, List.length_cons, List.length_ofFn]
    omega
  have h₂ : (List.ofFn pre ++ b :: a :: List.ofFn suf).length = r := by
    simp only [List.length_append, List.length_cons, List.length_ofFn]
    omega
  rw [S_a_3_coeff_metric_structural_rows_v1.word_coordinate r F _ q h₁,
    S_a_3_coeff_metric_structural_rows_v1.word_coordinate r F _ q h₂]
  exact hC _ _ a b q (by simpa only [List.length_ofFn] using hr)

/-! ### Over `ℂ`: the base-changed matrix and the origin family -/

theorem S_a_3_coeff_metric_structural_rows_v1.over_complex (r : ℕ) (J : Jet r)
    (row : Row r) : coefficientMapOver r J row = coefficientMap r J row := by
  have hJ : J = ∑ w : CoeffJetSlot r,
      (J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) • unitJet r w := by
    funext v a b c d
    simp [unitJet, Finset.sum_apply]
  conv_rhs => rw [hJ]
  rw [map_sum, Finset.sum_apply, coefficientMapOver]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Algebra.algebraMap_self_apply]

/-- The ordered-curvature family of a complex formal metric (as in Lemma 3.2). -/
def S_a_3_coeff_metric_structural_rows_v1.fam (g : FormalNormalMetric.Metric ℂ) : Family :=
  fun s => tensor (r := s) (fun (v : Fin s → Index) (a b c d : Index) =>
    MvPowerSeries.constantCoeff
      (FormalOrderedCovariantJets.curvatureJet g s (Sum.elim v ![a, b, c, d])))

theorem S_a_3_coeff_metric_structural_rows_v1.raw_eq (g : FormalNormalMetric.Metric ℂ) :
    originRawOver g = rawOfFamily (S_a_3_coeff_metric_structural_rows_v1.fam g) := by
  funext w a b c d
  have h1 := rawOfFamily_ofFn (S_a_3_coeff_metric_structural_rows_v1.fam g) w.get
  rw [List.ofFn_get] at h1
  rw [h1]
  simp only [S_a_3_coeff_metric_structural_rows_v1.fam, components_tensor]
  rfl

theorem S_a_3_coeff_metric_structural_rows_v1.complex_rows
    (hN : T_3_2_formal_origin_native_symmetries) (g : FormalNormalMetric.Metric ℂ)
    (hm : FormalNormalMetric.IsMarkedMetric g) (r : ℕ) :
    (∀ x : AlgebraicRow r,
      coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inl x) = 0) ∧
    (∀ x : BianchiRow r,
      coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inr (.inl x))) = 0) ∧
    (∀ x : CommutatorRow r,
      coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inr (.inr (.inl x)))) =
        evaluateOver (originRawOver g)
          (correction (List.ofFn x.2.1) (List.ofFn x.2.2.1) x.2.2.2.1 x.2.2.2.2.1
            x.2.2.2.2.2)) := by
  unfold T_3_2_formal_origin_native_symmetries at hN
  obtain ⟨ha, hb, hc⟩ := hN g hm r
  have hfam : familyTensor (rawOfFamily (S_a_3_coeff_metric_structural_rows_v1.fam g)) =
      S_a_3_coeff_metric_structural_rows_v1.fam g :=
    familyOfRaw_rawOfFamily (S_a_3_coeff_metric_structural_rows_v1.fam g)
  have hraw := S_a_3_coeff_metric_structural_rows_v1.raw_eq g
  have hA : AlgebraicAt r (originRawOver g) := by
    rw [hraw]
    exact (familyAlgebraic_iff _ r).mp (by rw [hfam]; exact ha)
  have hB : InnermostBianchiAt r (originRawOver g) := by
    rw [hraw]
    exact (familyInnermost_iff _ r).mp (by rw [hfam]; exact hb)
  have hC : CommutatorAt r (originRawOver g) := by
    rw [hraw]
    exact (familyCommutator_iff _ r).mp (by rw [familyOfRaw_rawOfFamily]; exact hc)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [S_a_3_coeff_metric_structural_rows_v1.over_complex]
    exact S_a_3_coeff_metric_structural_rows_v1.alg_row hA x
  · rw [S_a_3_coeff_metric_structural_rows_v1.over_complex]
    exact S_a_3_coeff_metric_structural_rows_v1.bianchi_row hB x
  · rcases x with ⟨ps, pre, suf, a, b, q⟩
    rw [S_a_3_coeff_metric_structural_rows_v1.over_complex]
    exact S_a_3_coeff_metric_structural_rows_v1.comm_row hC ⟨ps, pre, suf, a, b, q⟩

/-! ### The universal marked formal metric -/

/-- Coefficient variables: a symmetric index pair and a nonzero multi-index. -/
abbrev S_a_3_coeff_metric_structural_rows_v1.Var : Type := Sym2 Index × (Index →₀ ℕ)

/-- The universal marked formal metric over `ℂ[Var]`. -/
def S_a_3_coeff_metric_structural_rows_v1.univ :
    FormalNormalMetric.Metric (MvPolynomial S_a_3_coeff_metric_structural_rows_v1.Var ℂ) :=
  fun i j => (fun d => if d = 0 then algebraMap ℂ _ (metric i j)
    else MvPolynomial.X (s(i, j), d) :
      MvPowerSeries Index (MvPolynomial S_a_3_coeff_metric_structural_rows_v1.Var ℂ))

theorem S_a_3_coeff_metric_structural_rows_v1.univ_marked :
    FormalNormalMetric.IsMarkedMetric S_a_3_coeff_metric_structural_rows_v1.univ := by
  refine ⟨fun i j => ?_, ?_⟩
  · funext d
    change (if d = 0 then _ else _) = (if d = 0 then _ else _)
    rw [metric_symmetric i j, Sym2.eq_swap]
  · funext i j
    change (if (0 : Index →₀ ℕ) = 0 then algebraMap ℂ
      (MvPolynomial S_a_3_coeff_metric_structural_rows_v1.Var ℂ) (metric i j)
        else MvPolynomial.X (s(i, j), 0)) =
        algebraMap ℂ _ (metric i j)
    simp

/-- The coefficient evaluation of a symmetric formal metric. -/
def S_a_3_coeff_metric_structural_rows_v1.psi {R : Type} [CommRing R] [Algebra ℂ R]
    (g : FormalNormalMetric.Metric R) (hsym : ∀ i j, g i j = g j i) :
    MvPolynomial S_a_3_coeff_metric_structural_rows_v1.Var ℂ →ₐ[ℂ] R :=
  MvPolynomial.aeval (fun p => Sym2.lift
    ⟨fun i j => MvPowerSeries.coeff p.2 (g i j),
      fun i j => congrArg (MvPowerSeries.coeff p.2) (hsym i j)⟩ p.1)

theorem S_a_3_coeff_metric_structural_rows_v1.map_univ {R : Type} [CommRing R]
    [Algebra ℂ R] (g : FormalNormalMetric.Metric R) (hm : FormalNormalMetric.IsMarkedMetric g) :
    FormalMetricNaturality.mapMetric (S_a_3_coeff_metric_structural_rows_v1.psi g hm.1)
      S_a_3_coeff_metric_structural_rows_v1.univ = g := by
  funext i j
  refine MvPowerSeries.ext (fun d => ?_)
  change S_a_3_coeff_metric_structural_rows_v1.psi g hm.1
      (if d = 0 then algebraMap ℂ _ (metric i j) else MvPolynomial.X (s(i, j), d)) =
    MvPowerSeries.coeff d (g i j)
  by_cases hd : d = 0
  · subst hd
    have h0 := congrFun (congrFun hm.2 i) j
    change MvPowerSeries.constantCoeff (g i j) = algebraMap ℂ R (metric i j) at h0
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    rw [h0]
    simp
  · simp [hd, S_a_3_coeff_metric_structural_rows_v1.psi]

/-! ### Naturality of the rows -/

theorem S_a_3_coeff_metric_structural_rows_v1.raw_map {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (ψ : S →ₐ[ℂ] R) (G : FormalNormalMetric.Metric S)
    (hG : FormalNormalMetric.IsMarkedMetric G) :
    originRawOver (FormalMetricNaturality.mapMetric ψ G) =
      fun w a b c d => ψ (originRawOver G w a b c d) := by
  funext w a b c d
  change MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
      (FormalMetricNaturality.mapMetric ψ G) w.length (Sum.elim w.get ![a, b, c, d])) =
    ψ (MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet G w.length
      (Sum.elim w.get ![a, b, c, d])))
  rw [← FormalMetricNaturality.mapSeries_curvatureJet ψ G hG.2]
  rfl

theorem S_a_3_coeff_metric_structural_rows_v1.lhs_map {R S : Type} [CommRing R]
    [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (ψ : S →ₐ[ℂ] R)
    (G : FormalNormalMetric.Metric S) (hG : FormalNormalMetric.IsMarkedMetric G) (r : ℕ)
    (row : Row r) :
    ψ (coefficientMapOver r (atOrderJetOver r (originRawOver G)) row) =
      coefficientMapOver r
        (atOrderJetOver r (originRawOver (FormalMetricNaturality.mapMetric ψ G))) row := by
  rw [S_a_3_coeff_metric_structural_rows_v1.raw_map ψ G hG]
  simp only [coefficientMapOver, atOrderJetOver, map_sum, map_mul, AlgHom.commutes]

theorem S_a_3_coeff_metric_structural_rows_v1.rhs_map {R S : Type} [CommRing R]
    [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (ψ : S →ₐ[ℂ] R)
    (G : FormalNormalMetric.Metric S) (hG : FormalNormalMetric.IsMarkedMetric G)
    (p : Poly) :
    ψ (evaluateOver (originRawOver G) p) =
      evaluateOver (originRawOver (FormalMetricNaturality.mapMetric ψ G)) p := by
  rw [S_a_3_coeff_metric_structural_rows_v1.raw_map ψ G hG]
  exact MvPolynomial.comp_aeval_apply
    (fun x : Variable =>
      originRawOver G x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3)) ψ p

/-! ### The universal rows, by complex points -/

theorem S_a_3_coeff_metric_structural_rows_v1.univ_rows
    (hN : T_3_2_formal_origin_native_symmetries) (r : ℕ) :
    (∀ x : AlgebraicRow r, coefficientMapOver r
      (atOrderJetOver r (originRawOver S_a_3_coeff_metric_structural_rows_v1.univ))
        (.inl x) = 0) ∧
    (∀ x : BianchiRow r, coefficientMapOver r
      (atOrderJetOver r (originRawOver S_a_3_coeff_metric_structural_rows_v1.univ))
        (.inr (.inr (.inl x))) = 0) ∧
    (∀ x : CommutatorRow r, coefficientMapOver r
      (atOrderJetOver r (originRawOver S_a_3_coeff_metric_structural_rows_v1.univ))
        (.inr (.inr (.inr (.inl x)))) =
      evaluateOver (originRawOver S_a_3_coeff_metric_structural_rows_v1.univ)
        (correction (List.ofFn x.2.1) (List.ofFn x.2.2.1) x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2)) := by
  have hU := S_a_3_coeff_metric_structural_rows_v1.univ_marked
  have hpt : ∀ ρ : S_a_3_coeff_metric_structural_rows_v1.Var → ℂ,
      FormalNormalMetric.IsMarkedMetric (FormalMetricNaturality.mapMetric
        (MvPolynomial.aeval ρ) S_a_3_coeff_metric_structural_rows_v1.univ) :=
    fun ρ => FormalMetricNaturality.mapMetric_isMarked _ _ hU
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · apply MvPolynomial.funext
    intro ρ
    have h := S_a_3_coeff_metric_structural_rows_v1.lhs_map (MvPolynomial.aeval ρ)
      S_a_3_coeff_metric_structural_rows_v1.univ hU r (.inl x)
    rw [(S_a_3_coeff_metric_structural_rows_v1.complex_rows hN _ (hpt ρ) r).1 x] at h
    rw [map_zero]
    exact h
  · apply MvPolynomial.funext
    intro ρ
    have h := S_a_3_coeff_metric_structural_rows_v1.lhs_map (MvPolynomial.aeval ρ)
      S_a_3_coeff_metric_structural_rows_v1.univ hU r (.inr (.inr (.inl x)))
    rw [(S_a_3_coeff_metric_structural_rows_v1.complex_rows hN _ (hpt ρ) r).2.1 x] at h
    rw [map_zero]
    exact h
  · apply MvPolynomial.funext
    intro ρ
    have h := S_a_3_coeff_metric_structural_rows_v1.lhs_map (MvPolynomial.aeval ρ)
      S_a_3_coeff_metric_structural_rows_v1.univ hU r (.inr (.inr (.inr (.inl x))))
    rw [(S_a_3_coeff_metric_structural_rows_v1.complex_rows hN _ (hpt ρ) r).2.2 x] at h
    have h' := S_a_3_coeff_metric_structural_rows_v1.rhs_map (MvPolynomial.aeval ρ)
      S_a_3_coeff_metric_structural_rows_v1.univ hU
      (correction (List.ofFn x.2.1) (List.ofFn x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    exact h.trans h'.symm

theorem S_a_3_coeff_metric_structural_rows_v1
    (h₁ : T_3_2_formal_origin_native_symmetries) : T_a_3_coeff_metric_structural_rows := by
  unfold T_a_3_coeff_metric_structural_rows
  intro R _ _ g hm Λ U r
  have hU := S_a_3_coeff_metric_structural_rows_v1.univ_marked
  have hg := S_a_3_coeff_metric_structural_rows_v1.map_univ g hm
  obtain ⟨hA, hB, hC⟩ := S_a_3_coeff_metric_structural_rows_v1.univ_rows h₁ r
  set ψ := S_a_3_coeff_metric_structural_rows_v1.psi g hm.1
  rw [← hg]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← S_a_3_coeff_metric_structural_rows_v1.lhs_map ψ _ hU, hA x, map_zero]
    rfl
  · rw [← S_a_3_coeff_metric_structural_rows_v1.lhs_map ψ _ hU, hB x, map_zero]
    rfl
  · rcases x with ⟨ps, pre, suf, a, b, q⟩
    rw [← S_a_3_coeff_metric_structural_rows_v1.lhs_map ψ _ hU, hC ⟨ps, pre, suf, a, b, q⟩,
      S_a_3_coeff_metric_structural_rows_v1.rhs_map ψ _ hU]
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
