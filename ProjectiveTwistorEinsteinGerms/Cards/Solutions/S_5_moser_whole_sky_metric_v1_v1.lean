module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_whole_sky_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_read_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_scalar_graph_cech_orientation
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude Matrix Set
open scoped Topology

private theorem mwsm_spatialCoefficientAt (commute : T_6_amp_coeff_spatial_deriv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℂ × E → ℂ} {x : E} (hol : AnalyticAt ℂ f (0, x)) (m : ℕ) :
    AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => f (ε, y)) m) x := by
  obtain ⟨r, pos, h⟩ := hol.exists_ball_analyticOnNhd
  have box : AnalyticOnNhd ℂ f (ball (0 : ℂ) r ×ˢ ball x r) := by
    apply h.mono
    intro u hu
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hu.1) (mem_ball.mp hu.2)
  exact (commute E (ball x r) r f isOpen_ball pos box).1 m x (mem_ball_self pos)

private theorem mwsm_coefficientExpansion (N : ℕ) (a : JetAlgebra N) (ε : ℂ) :
    jetLift N a ε = ∑ m ∈ Finset.range (N + 1), jetCoeff N a m * ε ^ m := by
  apply Polynomial.eval_eq_sum_range'
  by_cases eq : coefficientPolynomial N a = 0
  · simp [eq]
  · exact (Polynomial.natDegree_lt_iff_degree_lt eq).mpr (coefficientPolynomial_degree_lt N a)

private theorem mwsm_jetGerm (m : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc m f = jetTrunc m g := by
  have coeff (j : ℕ) : ampTaylorCoeff f j = ampTaylorCoeff g j :=
    congrArg (fun a : ℂ => (j.factorial : ℂ)⁻¹ • a) (h.iteratedDeriv_eq j)
  unfold jetTrunc jetTruncPoly
  simp_rw [coeff]

private theorem mwsm_partialAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1, p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ), v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

private theorem mwsm_threeRoots (a b c : ℂ)
    (h : ∀ z : ℂ, z ∈ ({-1, 0, 1} : Set ℂ) → a + b * z + c * z ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := h 0 (by simp)
  have hp := h 1 (by simp)
  have hm := h (-1) (by simp)
  norm_num at h₀ hp hm
  exact ⟨h₀, by linear_combination (hp - hm) / 2, by linear_combination (hp + hm) / 2 - h₀⟩

private theorem mwsm_nineSamplesKillSection (sections : T_p1p1_cech_H0) (R : ℝ) (large : 1 < R)
    (g : P1P1Chart → ℂ × ℂ → ℂ) (hol : IsP1P1Cochain0 R g) (glue : IsP1P1Cocycle0 2 2 R g)
    (samples : ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      g (false, false) (u, v) = 0) : ∀ σ p, p ∈ p1p1ChartDomain R → g σ p = 0 := by
  obtain ⟨C, rep⟩ := sections 2 2 R g large hol glue
  let row := fun (i : ℕ) (v : ℂ) => C i 0 + C i 1 * v + C i 2 * v ^ 2
  have small (v : ℂ) (hv : v ∈ ({-1, 0, 1} : Set ℂ)) : ‖v‖ < R := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h | h <;> subst v <;> norm_num <;> linarith
  have eqn (v : ℂ) (hv : v ∈ ({-1, 0, 1} : Set ℂ)) (u : ℂ) (hu : u ∈ ({-1, 0, 1} : Set ℂ)) :
      row 0 v + row 1 v * u + row 2 v * u ^ 2 = 0 := by
    have mem : (u, v) ∈ p1p1ChartDomain R := ⟨⟨small u hu, False.elim⟩, small v hv, False.elim⟩
    have h := (rep (false, false) (u, v) mem).symm.trans (samples u v hu hv)
    norm_num [p1p1PolyChart, Finset.sum_range_succ] at h
    dsimp [row]
    linear_combination h
  have zeros (i : Fin 3) : C i 0 = 0 ∧ C i 1 = 0 ∧ C i 2 = 0 := by
    apply mwsm_threeRoots
    intro v hv
    have h := mwsm_threeRoots _ _ _ (eqn v hv)
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  intro σ p hp
  rw [rep σ p hp]
  obtain ⟨a, b, c⟩ := zeros 0
  obtain ⟨d, e, f⟩ := zeros 1
  obtain ⟨i, j, k⟩ := zeros 2
  norm_num at a b c d e f i j k
  norm_num [p1p1PolyChart, Finset.sum_range_succ, a, b, c, d, e, f, i, j, k]

private theorem mwsm_finiteQuadricFromLeadingOverlap (sections : T_p1p1_cech_H0)
    (basic : T_5_jet_coeff_basic) (N : ℕ) (R : ℝ) (large : 1 < R)
    (Q : P1P1Chart → ℂ × ℂ → JetAlgebra N)
    (hol : ∀ k ≤ N, IsP1P1Cochain0 R (fun σ p => jetCoeff N (Q σ p) k))
    (overlap : ∀ k ≤ N, (∀ j < k, ∀ σ p, p ∈ p1p1ChartDomain R → jetCoeff N (Q σ p) j = 0) →
      IsP1P1Cocycle0 2 2 R (fun σ p => jetCoeff N (Q σ p) k))
    (samples : ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      Q (false, false) (u, v) = 0) : ∀ σ p, p ∈ p1p1ChartDomain R → Q σ p = 0 := by
  have zero (k : ℕ) : jetCoeff N 0 k = 0 := by simpa using (basic N).2.2.2.1 0 k
  have all (k : ℕ) : k ≤ N → ∀ σ p, p ∈ p1p1ChartDomain R → jetCoeff N (Q σ p) k = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro bound
      apply mwsm_nineSamplesKillSection sections R large _ (hol k bound)
        (overlap k bound (fun j hj => ih j hj (hj.le.trans bound)))
      intro u v hu hv
      rw [samples u v hu hv, zero]
  intro σ p hp
  exact (basic N).2.2.2.2.2 _ _ (fun k hk => (all k hk σ p hp).trans (zero k).symm)

private theorem mwsm_firstCoefficientAlongNativeDirection (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift) (ringJet : T_6_jet_trunc_ring_hom)
    (basic : T_5_jet_coeff_basic) (mul : T_5_jet_coeff_mul)
    (k : ℕ) (F : ℂ × (ℂ × ℂ) → ℂ) (a : ℂ → ℂ × ℂ) (ha : AnalyticAt ℂ a 0)
    (hf : AnalyticAt ℂ F (0, a 0))
    (lower : ∀ᶠ y in 𝓝 (a 0), ∀ j < k, ampTaylorCoeff (fun e => F (e, y)) j = 0) :
    ampTaylorCoeff (fun e => F (e, a e)) k = ampTaylorCoeff (fun e => F (e, a 0)) k := by
  let f := fun y => ampTaylorCoeff (fun e => F (e, y)) k
  let t := parameter k ^ k
  have atF := mwsm_spatialCoefficientAt commute hf k
  have atT : AnalyticAt ℂ (jetLift k t) 0 := by
    unfold jetLift
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have extract (g : ℂ → ℂ) (j : ℕ) (hj : j ≤ k) :
      jetCoeff k (jetTrunc k g) j = ampTaylorCoeff g j := by simpa [hj] using reads k g j
  have mon (g : ℂ → ℂ) (ag : AnalyticAt ℂ g 0) (j : ℕ) (hj : j ≤ k) :
      ampTaylorCoeff (fun e => g e * jetLift k t e) j = if j = k then g 0 else 0 := by
    rw [← extract _ j hj, (ringJet k _ _ ag atT).2.1, liftJet, mul k _ _ j hj]
    by_cases equal : j = k
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, t, (basic k).2.2.2.2.1 k k le_rfl]
        rw [extract _ 0 (Nat.zero_le _)]
        simp [ampTaylorCoeff]
      · intro b hb nz
        have diff : k - b ≠ k := by
          have le : b ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
          omega
        simp [t, (basic k).2.2.2.2.1 k _ le_rfl, diff]
      · simp
    · rw [ite_eq_right equal]
      apply Finset.sum_eq_zero
      intro b _
      have diff : j - b ≠ k := by omega
      simp [t, (basic k).2.2.2.2.1 k _ le_rfl, diff]
  let model := fun z : ℂ × (ℂ × ℂ) => f z.2 * jetLift k t z.1
  have am : AnalyticAt ℂ model (0, a 0) :=
    ((atF.comp (f := @Prod.snd ℂ (ℂ × ℂ)) (x := ((0 : ℂ), a 0)) analyticAt_snd).fun_mul
      (atT.comp (f := @Prod.fst ℂ (ℂ × ℂ)) (x := ((0 : ℂ), a 0)) analyticAt_fst))
  have law := outer (ℂ × ℂ) k F model a ha hf am (by
    filter_upwards [lower] with y zero j hj
    change _ = ampTaylorCoeff (fun e => f y * jetLift k t e) j
    rw [mon (fun _ => f y) analyticAt_const j hj]
    split_ifs with h
    · subst j; rfl
    · exact zero j (lt_of_le_of_ne hj h))
  have read := congrArg (fun v => jetCoeff k v k) law
  simp only [extract _ k le_rfl] at read
  exact read.trans (by simpa [model, f] using mon (fun e => f (a e)) (atF.comp ha) k le_rfl)

private theorem mwsm_finiteNativeEnergyFromSixEdges (cover : T_5_cech_overlap_transport)
    (readComp : T_p1p1_cech_read_comp) (sections : T_p1p1_cech_H0)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (outer : T_6_jet_multivariate_comp_outer) (liftJet : T_6_jet_trunc_lift)
    (ringJet : T_6_jet_trunc_ring_hom) (basic : T_5_jet_coeff_basic) (mul : T_5_jet_coeff_mul)
    (orientCech : T_5_scalar_graph_cech_orientation)
    (N : ℕ) (R : ℝ) (big : 1 < R) (Q : P1P1Chart → ℂ × ℂ → JetAlgebra N)
    (ind : P1P1Chart → P1P1Chart → Prop) (orient : ∀ σ τ, σ ≠ τ → ind σ τ ∨ ind τ σ)
    (hol : ∀ σ p, p ∈ p1p1ChartDomain R →
      AnalyticAt ℂ (fun z : ℂ × (ℂ × ℂ) => jetLift N (Q σ z.2) z.1) (0, p))
    (contact : ∀ σ τ, ind σ τ → ∀ p ∈ p1p1Overlap R σ τ,
      ∃ (z : P9Pt) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N), (z 2, z 4) = p ∧
        z ∈ k5Overlap σ.swap τ.swap ∧ AnalyticAt ℂ a 0 ∧ a 0 = p1p1Coord σ τ p ∧
        a 0 ∈ p1p1ChartDomain R ∧ residue N c = k5Multiplier σ.swap τ.swap z ∧
        jetTrunc N (fun e => jetLift N (Q τ (a e)) e) = c ^ 2 * Q σ p)
    (samples : ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      Q (false, false) (u, v) = 0) :
    ∀ σ p, p ∈ p1p1ChartDomain R → Q σ p = 0 := by
  let F := fun σ (z : ℂ × (ℂ × ℂ)) => jetLift N (Q σ z.2) z.1
  have read (σ p j) (hj : j ≤ N) : ampTaylorCoeff (fun e => F σ (e, p)) j = jetCoeff N (Q σ p) j := by
    have eq := congrArg (fun a => jetCoeff N a j) (liftJet N (Q σ p))
    have ex : jetCoeff N (jetTrunc N (jetLift N (Q σ p))) j = ampTaylorCoeff (jetLift N (Q σ p)) j := by
      simpa [hj] using reads N _ j
    exact ex.symm.trans eq
  have op : IsOpen (p1p1ChartDomain R) := by
    have a := isOpen_lt (continuous_norm.comp (continuous_fst : Continuous (@Prod.fst ℂ ℂ))) (continuous_const (y := R))
    have b := isOpen_lt (continuous_norm.comp (continuous_snd : Continuous (@Prod.snd ℂ ℂ))) (continuous_const (y := R))
    simpa [p1p1ChartDomain, p1p1Domain, Set.ofPred_and] using a.inter b
  apply mwsm_finiteQuadricFromLeadingOverlap sections basic N R big Q _ _ samples
  · intro j hj σ p hp
    have h := mwsm_spatialCoefficientAt commute (hol σ p hp) j
    have eq : (fun y => ampTaylorCoeff (fun e => F σ (e, y)) j) = fun y => jetCoeff N (Q σ y) j :=
      funext (fun y => read σ y j hj)
    exact (eq ▸ (show AnalyticAt ℂ (fun y => ampTaylorCoeff (fun e => F σ (e, y)) j) p from h)).differentiableAt.differentiableWithinAt
  · intro k hk lower
    let top := fun σ p => jetCoeff N (Q σ p) k
    have forward (σ τ : P1P1Chart) (ii : ind σ τ) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
        p1p1Read 2 2 σ τ (top τ) p = top σ p := by
      obtain ⟨z, a, c, zp, ok, ha, a₀, domain, body, glue⟩ := contact σ τ ii p hp
      have leading := mwsm_firstCoefficientAlongNativeDirection commute reads outer liftJet ringJet
        basic mul k (F τ) a ha (hol τ _ domain) (by
          filter_upwards [op.mem_nhds domain] with y hy j hj
          rw [read τ y j (hj.le.trans hk)]
          exact lower j hj τ y hy)
      have scal := congrArg (fun v => jetCoeff N v k) glue
      have movingCoeff : jetCoeff N (jetTrunc N (fun e => F τ (e, a e))) k =
          ampTaylorCoeff (fun e => F τ (e, a e)) k := by simpa [hk] using reads N _ k
      rw [movingCoeff, mul N _ _ k hk] at scal
      change ampTaylorCoeff (fun e => F τ (e, a e)) k = _ at scal
      rw [leading, read τ _ k hk, a₀, Finset.sum_eq_single 0] at scal
      · have r0 : jetCoeff N (c ^ 2) 0 = residue N (c ^ 2) := by
          have eq := residue_mk N (coefficientPolynomial N (c ^ 2))
          rw [coefficientPolynomial_represents N (c ^ 2)] at eq
          simpa only [jetCoeff, Polynomial.coeff_zero_eq_eval_zero] using eq.symm
        simp only [Nat.sub_zero, r0, map_pow, body] at scal
        have unit := (orientCech σ τ z ok (fun _ _ => 0) (fun _ => 0)).1
        rw [zp] at unit
        have square : p1p1Mult 2 2 σ τ p = (p1p1Mult 1 1 σ τ p) ^ 2 := by
          by_cases h : σ.1 = τ.1 <;> by_cases l : σ.2 = τ.2 <;>
            simp [p1p1Mult, p1FactorMult, h, l]; ring
        change p1p1Mult 2 2 σ τ p * jetCoeff N (Q τ (p1p1Coord σ τ p)) k = jetCoeff N (Q σ p) k
        rw [scal, square]
        calc
          _ = (p1p1Mult 1 1 σ τ p * k5Multiplier σ.swap τ.swap z) ^ 2 * jetCoeff N (Q σ p) k := by ring
          _ = _ := by rw [unit]; ring
      · intro b hb nz
        have hb' := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        have lt : k - b < k := by omega
        have here : p ∈ p1p1ChartDomain R := ⟨⟨hp.1.1, False.elim⟩, ⟨hp.2.1, False.elim⟩⟩
        rw [lower _ lt σ p here, mul_zero]
      · simp
    intro σ τ p hp
    apply sub_eq_zero.mpr
    change p1p1Read 2 2 σ τ (top τ) p = top σ p
    by_cases same : σ = τ
    · subst τ
      simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
    rcases orient σ τ same with ii | jj
    · exact forward σ τ ii p hp
    have self : p ∈ p1p1Overlap R σ σ := ⟨⟨hp.1.1, fun h => (h rfl).elim⟩, ⟨hp.2.1, fun h => (h rfl).elim⟩⟩
    have back := (cover R σ τ σ p big hp self).1
    have triple : p ∈ p1p1Overlap3 R σ τ σ :=
      ⟨⟨hp.1.1, fun h => hp.1.2 (h.resolve_right fun ne => ne rfl)⟩,
       ⟨hp.2.1, fun h => hp.2.2 (h.resolve_right fun ne => ne rfl)⟩⟩
    have comp := readComp 2 2 R σ τ σ (top σ) p triple
    change p1p1Mult 2 2 σ τ p * p1p1Read 2 2 τ σ (top σ) (p1p1Coord σ τ p) = _ at comp
    rw [forward τ σ jj _ back] at comp
    exact comp.trans (by simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord])

private theorem mwsm_energyJetAlong (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (N : ℕ) (F : ℂ × E → ℂ) (a : ℂ → E)
    (ha : AnalyticAt ℂ a 0) (hf : AnalyticAt ℂ F (0, a 0)) :
    jetTrunc N (fun e => F (e, a e)) =
      jetTrunc N (fun e => jetLift N (jetTrunc N (fun t => F (t, a e))) e) := by
  have extract (f : ℂ → ℂ) (j : ℕ) (hj : j ≤ N) : jetCoeff N (jetTrunc N f) j = ampTaylorCoeff f j := by
    simpa [hj] using reads N f j
  let P := fun z : ℂ × E => jetLift N (jetTrunc N (fun t => F (t, z.2))) z.1
  apply outer E N F P a ha hf
  · dsimp only [P]
    simp only [mwsm_coefficientExpansion]
    apply Finset.analyticAt_fun_sum
    intro m hm
    have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simp only [extract _ m hm']
    exact ((mwsm_spatialCoefficientAt commute hf m).comp (f := @Prod.snd ℂ E)
      (x := ((0 : ℂ), a 0)) analyticAt_snd).fun_mul (analyticAt_fst.pow m)
  · exact Eventually.of_forall fun y k hk => by
      have equal := congrArg (fun j => jetCoeff N j k) (liftJet N (jetTrunc N (fun t => F (t, y))))
      simpa only [extract _ k hk, P] using equal.symm

private theorem mwsm_energySum {ι : Type} (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (s : Finset ι) (f : ι → ℂ → ℂ) (hol : ∀ i, AnalyticAt ℂ (f i) 0) :
    jetTrunc N (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (ringJet N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  | @insert b t h ih =>
    simp only [Finset.sum_insert h]
    rw [(ringJet N _ _ (hol b) (Finset.analyticAt_fun_sum t fun i _ => hol i)).1, ih]

private theorem mwsm_truncateQuadratic {ι : Type} [Fintype ι] [DecidableEq ι]
    (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ)
    (M : ℂ → Matrix ι ι ℂ) (L : ℂ → ι → ℂ)
    (hm : ∀ i j, AnalyticAt ℂ (fun e => M e i j) 0)
    (hl : ∀ i, AnalyticAt ℂ (fun e => L e i) 0) :
    jetTrunc N (fun e => dotProduct (L e) ((M e).mulVec (L e))) =
      let A := fun i => jetTrunc N (fun e => L e i)
      let B : Matrix ι ι (JetAlgebra N) := fun i j => jetTrunc N (fun e => M e i j)
      dotProduct A (B.mulVec A) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec]
  have row i := Finset.analyticAt_fun_sum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    (hm i j).fun_mul (hl j)
  rw [mwsm_energySum ringJet N Finset.univ (fun i e => L e i * ∑ j, M e i j * L e j)
    (fun i => (hl i).fun_mul (row i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [(ringJet N _ _ (hl i) (row i)).2.1, mwsm_energySum ringJet N Finset.univ
    (fun j e => M e i j * L e j) (fun j => (hm i j).fun_mul (hl j))]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (ringJet N _ _ (hm i j) (hl j)).2.1

private theorem mwsm_nativeEnergyFromIndexedContactRows {ι : Type} [Fintype ι] [DecidableEq ι]
    (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift) (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (M : ℂ → Matrix ι ι ℂ)
    (src : ℂ → ι → ℂ) (dst : ℂ × (ℂ × ℂ) → ι → ℂ)
    (a : ℂ → ℂ × ℂ) (c : JetAlgebra N)
    (hm : ∀ i j, AnalyticAt ℂ (fun e => M e i j) 0)
    (hs : ∀ i, AnalyticAt ℂ (fun e => src e i) 0)
    (hd : ∀ i, AnalyticAt ℂ (fun z => dst z i) (0, a 0))
    (ha : AnalyticAt ℂ a 0)
    (rows : ∀ i, jetTrunc N (fun e => dst (e, a e) i) = c * jetTrunc N (fun e => src e i)) :
    let E := fun z : ℂ × (ℂ × ℂ) => dotProduct (dst z) ((M z.1).mulVec (dst z))
    jetTrunc N (fun e => jetLift N (jetTrunc N (fun t => E (t, a e))) e) =
      c ^ 2 * jetTrunc N (fun e => dotProduct (src e) ((M e).mulVec (src e))) := by
  intro E
  have line : AnalyticAt ℂ (fun e => (e, a e)) 0 := analyticAt_id.prod ha
  have ae : AnalyticAt ℂ E (0, a 0) := by
    dsimp only [E, Matrix.mulVec, dotProduct]
    apply Finset.analyticAt_fun_sum
    intro i _
    apply (hd i).fun_mul
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((hm i j).comp (f := @Prod.fst ℂ (ℂ × ℂ)) (x := ((0 : ℂ), a 0)) analyticAt_fst).fun_mul (hd j)
  rw [← mwsm_energyJetAlong commute reads outer liftJet N E a ha ae]
  change jetTrunc N (fun e => dotProduct (dst (e, a e)) ((M e).mulVec (dst (e, a e)))) = _
  rw [mwsm_truncateQuadratic ringJet N M (fun e => dst (e, a e)) hm
      (fun i => (hd i).comp (f := fun e : ℂ => (e, a e)) line),
    mwsm_truncateQuadratic ringJet N M src hm hs]
  let B : Matrix ι ι (JetAlgebra N) := fun i j => jetTrunc N (fun e => M e i j)
  let u : ι → JetAlgebra N := fun i => jetTrunc N (fun e => src e i)
  let v : ι → JetAlgebra N := fun i => jetTrunc N (fun e => dst (e, a e) i)
  change dotProduct v (B.mulVec v) = c ^ 2 * dotProduct u (B.mulVec u)
  have p : v = c • u := funext rows
  rw [p, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, pow_two, mul_assoc]

private def mwsm_pairDirection (p : ℂ × ℂ) : K5Dir := ![p.1, p.2]

private theorem mwsm_directionMapHolomorphic (p : ℂ × ℂ) : AnalyticAt ℂ mwsm_pairDirection p := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd

private theorem mwsm_partialInNativeChart (F : ℂ × (Point × K5Dir) → ℂ) (x : Point)
    (q : ℂ → K5Dir) (aq : AnalyticAt ℂ q 0) (hf : AnalyticAt ℂ F (0, x, q 0)) (l : Index) :
    (fun e => trialSkyCovector (fun y => F (e, y)) (x, q e) l) =ᶠ[𝓝 (0 : ℂ)]
      fun e => fderiv ℂ (fun y => F (e, y, q e)) x (Pi.single l 1) := by
  have path : AnalyticAt ℂ (fun e : ℂ => (e, x, q e)) 0 :=
    analyticAt_id.prod (analyticAt_const.prod aq)
  filter_upwards [path.continuousAt.tendsto.eventually hf.eventually_analyticAt] with e he
  have joint := (AnalyticAt.comp (g := F) (f := fun z : Point × K5Dir => (e, z)) he
    (analyticAt_const.prod analyticAt_id)).differentiableAt
  have chain := joint.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x (q e))
  exact (congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single l 1)) chain.fderiv).symm

private theorem mwsm_nativeQuadraticPolynomialHolomorphic (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (N : ℕ) (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ)
    (G : ℂ → Point → Matrix Index Index ℂ) (x : Point) (σ : P1P1Chart) (p : ℂ × ℂ)
    (hs : AnalyticAt ℂ (F σ) (0, x, ![p.1, p.2]))
    (hm : ∀ i j, AnalyticAt ℂ (fun e => G e x i j) 0) :
    AnalyticAt ℂ (fun z : ℂ × (ℂ × ℂ) => jetLift N (nativeSkyQuadratic N F G x σ z.2) z.1) (0, p) := by
  let E := fun z : ℂ × (ℂ × ℂ) => trialSkyEnergy (fun y => F σ (z.1, y)) (G z.1 x) (x, mwsm_pairDirection z.2)
  have path : AnalyticAt ℂ (fun z : ℂ × (ℂ × ℂ) => (z.1, x, mwsm_pairDirection z.2)) (0, p) :=
    analyticAt_fst.prod (analyticAt_const.prod ((mwsm_directionMapHolomorphic p).comp
      (f := @Prod.snd ℂ (ℂ × ℂ)) (x := ((0 : ℂ), p)) analyticAt_snd))
  have row (i : Index) : AnalyticAt ℂ (fun z : ℂ × (ℂ × ℂ) =>
      trialSkyCovector (fun y => F σ (z.1, y)) (x, mwsm_pairDirection z.2) i) (0, p) :=
    AnalyticAt.comp (g := fun b : ℂ × (Point × K5Dir) => trialSkyCovector (fun y => F σ (b.1, y)) b.2 i)
      (mwsm_partialAnalytic (F := F σ) hs (Pi.single i 1, 0))
      (f := fun z : ℂ × (ℂ × ℂ) => (z.1, x, mwsm_pairDirection z.2)) path
  have analytic : AnalyticAt ℂ E (0, p) := by
    dsimp only [E, trialSkyEnergy, Matrix.mulVec, dotProduct]
    apply Finset.analyticAt_fun_sum
    intro i _
    apply (row i).fun_mul
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((hm i j).comp (f := @Prod.fst ℂ (ℂ × ℂ)) (x := ((0 : ℂ), p)) analyticAt_fst).fun_mul (row j)
  simp only [mwsm_coefficientExpansion]
  apply Finset.analyticAt_fun_sum
  intro m hm'
  have bound := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
  have ex (q) : jetCoeff N (nativeSkyQuadratic N F G x σ q) m = ampTaylorCoeff (fun e => E (e, q)) m := by
    change jetCoeff N (jetTrunc N (fun e => E (e, q))) m = _
    simpa [bound] using reads N (fun e => E (e, q)) m
  simp only [ex]
  exact ((mwsm_spatialCoefficientAt commute analytic m).comp (f := @Prod.snd ℂ (ℂ × ℂ))
    (x := ((0 : ℂ), p)) analyticAt_snd).fun_mul (analyticAt_fst.pow m)

private theorem mwsm_physicalChartQuadraticAtMovingDirection (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift) (ringJet : T_6_jet_trunc_ring_hom)
    (N : ℕ) (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ)
    (G : ℂ → Point → Matrix Index Index ℂ) (x : Point) (σ τ : P1P1Chart)
    (p : ℂ × ℂ) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N)
    (ha : AnalyticAt ℂ a 0) (hs : AnalyticAt ℂ (F σ) (0, x, ![p.1, p.2]))
    (hd : AnalyticAt ℂ (F τ) (0, x, ![(a 0).1, (a 0).2]))
    (hm : ∀ i j, AnalyticAt ℂ (fun e => G e x i j) 0)
    (rows : ∀ l : Index,
      jetTrunc N (fun e => fderiv ℂ (fun y => F τ (e, y, ![(a e).1, (a e).2])) x (Pi.single l 1)) =
        c * jetTrunc N (fun e => fderiv ℂ (fun y => F σ (e, y, ![p.1, p.2])) x (Pi.single l 1))) :
    jetTrunc N (fun e => jetLift N (nativeSkyQuadratic N F G x τ (a e)) e) =
      c ^ 2 * nativeSkyQuadratic N F G x σ p := by
  let src := fun e => trialSkyCovector (fun y => F σ (e, y)) (x, mwsm_pairDirection p)
  let dst := fun z : ℂ × (ℂ × ℂ) => trialSkyCovector (fun y => F τ (z.1, y)) (x, mwsm_pairDirection z.2)
  apply mwsm_nativeEnergyFromIndexedContactRows commute reads outer liftJet ringJet N
    (fun e => G e x) src dst a c hm
  · intro i
    exact AnalyticAt.comp (g := fun b : ℂ × (Point × K5Dir) => trialSkyCovector (fun y => F σ (b.1, y)) b.2 i)
      (mwsm_partialAnalytic (F := F σ) hs (Pi.single i 1, 0))
      (f := fun e : ℂ => (e, x, mwsm_pairDirection p)) (analyticAt_id.prod analyticAt_const)
  · intro i
    have dir := (mwsm_directionMapHolomorphic (a 0)).comp
      (f := @Prod.snd ℂ (ℂ × ℂ)) (x := ((0 : ℂ), a 0)) analyticAt_snd
    exact AnalyticAt.comp (g := fun b : ℂ × (Point × K5Dir) => trialSkyCovector (fun y => F τ (b.1, y)) b.2 i)
      (mwsm_partialAnalytic (F := F τ) hd (Pi.single i 1, 0))
      (f := fun z : ℂ × (ℂ × ℂ) => (z.1, x, mwsm_pairDirection z.2))
      (analyticAt_fst.prod (analyticAt_const.prod dir))
  · exact ha
  · intro i
    have ad := (mwsm_directionMapHolomorphic (a 0)).comp ha
    have target := mwsm_partialInNativeChart (F τ) x (fun e => mwsm_pairDirection (a e)) ad hd i
    have source := mwsm_partialInNativeChart (F σ) x (fun _ => mwsm_pairDirection p) analyticAt_const hs i
    exact ((mwsm_jetGerm N target).trans (rows i)).trans (congrArg (c * ·) (mwsm_jetGerm N source).symm)

private theorem mwsm_northSpatial (q : K5Dir) (x : MPt) :
    HasFDerivAt (fun y => (y (0, 0) + q 0 * y (1, 0) + q 1 * y (0, 1) + q 0 * q 1 * y (1, 1)))
      ((ContinuousLinearMap.proj (0, 0) : MPt →L[ℂ] ℂ) +
        q 0 • ContinuousLinearMap.proj (1, 0) + q 1 • ContinuousLinearMap.proj (0, 1) +
        (q 0 * q 1) • ContinuousLinearMap.proj (1, 1)) x := by
  let L : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj (0, 0) +
        q 0 • ContinuousLinearMap.proj (1, 0) + q 1 • ContinuousLinearMap.proj (0, 1) +
        (q 0 * q 1) • ContinuousLinearMap.proj (1, 1)
  have eq : (fun y => (y (0, 0) + q 0 * y (1, 0) + q 1 * y (0, 1) + q 0 * q 1 * y (1, 1))) = (L : MPt → ℂ) := by
    funext y
    simp [L, smul_eq_mul]
  rw [eq]
  exact L.hasFDerivAt

private theorem mwsm_actualMetricGivesNineNativeZeros (trialMetric : T_5_moser_trial_metric_v1)
    (ringJet : T_6_jet_trunc_ring_hom) (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ) (m : ℕ) :
    let f := fun e x q => F (false, false) (e, x, q)
    let G := fun e x => (trialMetricOfGraph f e x)⁻¹
    (∀ j i, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0)) →
    (∀ j i, nineSpinEntries (nineGraphCovectors (f 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) →
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Metric.ball (0 : Point) d, ∀ u v : ℂ,
      u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      AnalyticAt ℂ (F (false, false)) (0, x, ![u, v]) →
      nativeSkyQuadratic m F G x (false, false) (u, v) = 0 := by
  intro f G hol flat
  obtain ⟨_, _, d, pos, check⟩ := trialMetric f hol flat
  refine ⟨d, pos, ?_⟩
  intro x hx u v hu hv analytic
  let q : K5Dir := ![u, v]
  have line : AnalyticAt ℂ (fun e : ℂ => (e, (x, q))) 0 := analyticAt_id.prod analyticAt_const
  apply (mwsm_jetGerm m (g := fun _ => (0 : ℂ)) ?_).trans
  · simpa only [map_zero] using (ringJet m (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
        analyticAt_const analyticAt_const).2.2 0
  filter_upwards [check, line.continuousAt.tendsto.eventually analytic.eventually_analyticAt] with e ok ae
  let g := fun z : Point × K5Dir => F (false, false) (e, z)
  have joint : DifferentiableAt ℂ g (x, q) :=
    (ae.comp (f := fun z : Point × K5Dir => (e, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have chain := joint.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x q)
  have equal : trialSkyCovector g (x, q) = fun i => fderiv ℂ (fun y => f e y q) x (Pi.single i 1) := by
    funext i
    exact (congrArg (fun L : Point →L[ℂ] ℂ => L (Pi.single i 1)) chain.fderiv).symm
  change dotProduct (trialSkyCovector g (x, q)) ((G e x).mulVec (trialSkyCovector g (x, q))) = 0
  rw [equal]
  exact (ok x hx).2.2 u v hu hv

private theorem mwsm_nativeMetricFromNorthernGerms (trialMetric : T_5_moser_trial_metric_v1)
    (ringJet : T_6_jet_trunc_ring_hom) (N : ℕ) (F : P1P1Chart → ℂ × (Point × K5Dir) → ℂ) :
    let f := fun e x q => F (false, false) (e, x, q)
    let G := fun e x => (trialMetricOfGraph f e x)⁻¹
    (∀ j : Fin 9, let u : ℂ × ℂ := nineDirectionGrid j
      AnalyticAt ℂ (fun b : ℂ × MPt => f b.1 b.2 ![u.1, u.2]) (0, 0)) →
    (∀ j : Fin 9, let u : ℂ × ℂ := nineDirectionGrid j
      ∀ᶠ y in 𝓝 (0 : MPt), f 0 y ![u.1, u.2] =
        y (0, 0) + u.1 * y (1, 0) + u.2 * y (0, 1) + u.1 * u.2 * y (1, 1)) →
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ ball (0 : Point) d,
      (∀ i j : Index, AnalyticAt ℂ (fun e => G e x i j) 0) ∧
      ∀ u v : ℂ, u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
        AnalyticAt ℂ (F (false, false)) (0, x, ![u, v]) →
        nativeSkyQuadratic N F G x (false, false) (u, v) = 0 := by
  intro f G analyt central
  have components (j : Fin 9) (i : Index) : AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineGraphCovectors (f b.1) b.2 j i) (0, 0) := by
    let u : ℂ × ℂ := nineDirectionGrid j
    let q : K5Dir := ![u.1, u.2]
    let H := fun b : ℂ × MPt => f b.1 b.2 q
    have ha : AnalyticAt ℂ H (0, 0) := analyt j
    let v : ℂ × MPt := (0, Pi.single i 1)
    have hv := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (f := fderiv ℂ H) ha.fderiv
    apply hv.congr
    filter_upwards [ha.eventually_analyticAt] with b hb
    have deriv := hb.differentiableAt.hasFDerivAt.comp b.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) b.1 b.2)
    exact (congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single i 1)) deriv.fderiv).symm
  have hol (j : Fin 9) (i : Fin 4) : AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0) := by
    fin_cases i <;> apply components
  have flat (j : Fin 9) (i : Fin 4) :
      nineSpinEntries (nineGraphCovectors (f 0) 0 j) i = algebraMap ℚ ℂ (nineFlatCovectors j i) := by
    let u : ℂ × ℂ := nineDirectionGrid j
    let q : K5Dir := ![u.1, u.2]
    have germ : (fun y => f 0 y q) =ᶠ[𝓝 (0 : MPt)]
        (fun y => y (0, 0) + q 0 * y (1, 0) + q 1 * y (0, 1) + q 0 * q 1 * y (1, 1)) := central j
    have eq := germ.fderiv_eq (𝕜 := ℂ)
    change nineSpinEntries (fun v => fderiv ℂ (fun y => f 0 y q) 0 (Pi.single v 1)) i = _
    rw [eq, (mwsm_northSpatial q (0 : MPt)).fderiv]
    have castGrid : u = (algebraMap ℚ ℂ (nineDirectionGrid (K := ℚ) j).1,
        algebraMap ℚ ℂ (nineDirectionGrid (K := ℚ) j).2) := by
      fin_cases j <;> norm_num [u, nineDirectionGrid]
    let Q := nineDirectionGrid (K := ℚ) j
    have a₀ : q 0 = algebraMap ℚ ℂ Q.1 := (congrArg Prod.fst castGrid)
    have a₁ : q 1 = algebraMap ℚ ℂ Q.2 := (congrArg Prod.snd castGrid)
    fin_cases i <;> simp [nineSpinEntries, nineFlatCovectors, smul_eq_mul, a₀, a₁, Q, map_mul]
  obtain ⟨atMark, reg, _⟩ := trialMetric f hol flat
  have det : (trialMetricOfGraph f 0 0).det ≠ 0 := by
    rw [atMark]
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have inv := AnalyticMatrixInverse.analyticAt_inverse_component
    (fun b : ℂ × MPt => trialMetricOfGraph f b.1 b.2) reg det
  have near : ∀ᶠ b : ℂ × MPt in 𝓝 (0, 0), ∀ i j : Index,
      AnalyticAt ℂ (fun z : ℂ × MPt => G z.1 z.2 i j) b :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (inv i j).eventually_analyticAt
  obtain ⟨r, pos, inside⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨s, sp, zeros⟩ := mwsm_actualMetricGivesNineNativeZeros trialMetric ringJet F N hol flat
  refine ⟨min r s, lt_min pos sp, ?_⟩
  intro x hx
  refine ⟨?_, zeros x ((ball_subset_ball (min_le_right _ _)) hx)⟩
  intro i j
  have hr : x ∈ ball (0 : MPt) r := (ball_subset_ball (min_le_left _ _)) hx
  have hpair : ((0 : ℂ), x) ∈ ball ((0 : ℂ), (0 : MPt)) r := by
    simpa only [mem_ball, Prod.dist_eq, dist_self, max_lt_iff] using And.intro pos (mem_ball.mp hr)
  exact (inside hpair i j).comp (f := fun e : ℂ => (e, x)) (analyticAt_id.prod analyticAt_const)

theorem S_5_moser_whole_sky_metric_v1_v1
    (trialMetric : T_5_moser_trial_metric_v1)
    (cover : T_5_cech_overlap_transport)
    (readComp : T_p1p1_cech_read_comp)
    (sections : T_p1p1_cech_H0)
    (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    (outer : T_6_jet_multivariate_comp_outer)
    (liftJet : T_6_jet_trunc_lift)
    (ringJet : T_6_jet_trunc_ring_hom)
    (basic : T_5_jet_coeff_basic)
    (mul : T_5_jet_coeff_mul)
    (orientCech : T_5_scalar_graph_cech_orientation) :
    T_5_moser_whole_sky_metric_v1 := by
  intro N R δ big positive F ind oriented hol central transport f G
  have small (u : ℂ) (hu : u ∈ ({-1, 0, 1} : Set ℂ)) : ‖u‖ < R := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with e | e | e <;> subst u <;> norm_num <;> linarith
  have atNine (j : Fin 9) : let u : ℂ × ℂ := nineDirectionGrid j
      AnalyticAt ℂ (fun b : ℂ × Point => f b.1 b.2 ![u.1, u.2]) (0, 0) := by
    let u : ℂ × ℂ := nineDirectionGrid j
    have bounds : ‖u.1‖ ≤ 1 ∧ ‖u.2‖ ≤ 1 := by fin_cases j <;> norm_num [u, nineDirectionGrid]
    have a := hol 0 (mem_ball_self positive) (false, false) u
      ⟨⟨bounds.1.trans_lt big, False.elim⟩, bounds.2.trans_lt big, False.elim⟩
    exact a.comp (f := fun b : ℂ × Point => (b.1, b.2, ![u.1, u.2]))
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  obtain ⟨s, sp, metric⟩ := mwsm_nativeMetricFromNorthernGerms trialMetric ringJet N F atNine central
  refine ⟨min δ s, lt_min positive sp, min_le_left _ _, ?_⟩
  intro x hx
  have hδ := (ball_subset_ball (min_le_left δ s)) hx
  obtain ⟨analytic, samples⟩ := metric x ((ball_subset_ball (min_le_right δ s)) hx)
  apply mwsm_finiteNativeEnergyFromSixEdges cover readComp sections commute reads outer liftJet
    ringJet basic mul orientCech N R big (nativeSkyQuadratic N F G x) ind oriented
  · intro σ p hp
    exact mwsm_nativeQuadraticPolynomialHolomorphic commute reads N F G x σ p (hol x hδ σ p hp) analytic
  · intro σ τ edge p hp
    obtain ⟨z, a, c, point, valid, ha, angle, domain, res, rows⟩ := transport x hδ σ τ edge p hp
    refine ⟨z, a, c, point, valid, ha, angle, domain, res, ?_⟩
    exact mwsm_physicalChartQuadraticAtMovingDirection commute reads outer liftJet ringJet N F G
      x σ τ p a c ha (hol x hδ σ p ⟨⟨hp.1.1, False.elim⟩, hp.2.1, False.elim⟩)
      (hol x hδ τ _ domain) analytic rows
  · intro u v hu hv
    exact samples u v hu hv (hol x hδ (false, false) (u, v) ⟨⟨small u hu, False.elim⟩, small v hv, False.elim⟩)

end ProjectiveTwistorEinsteinGerms.Cards
