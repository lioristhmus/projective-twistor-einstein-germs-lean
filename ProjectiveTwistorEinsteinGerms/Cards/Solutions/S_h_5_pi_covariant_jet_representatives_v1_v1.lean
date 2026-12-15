module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_jet_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_analytic_polynomial_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_covariant_right_symbols_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_reference_laurent_kernel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_laurent_polynomials_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_drop_shift_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology BigOperators
open Filter Set

private abbrev Polar := Fin (3+2) → ℂ

private def normalize (q : F1PhasePt) : Polar :=
  Fin.append q.1 (fun j : Fin 2 => q.2 j.succ / q.2 0)

private def sectionPoint (x : Polar) : F1PhasePt :=
  (fun j : Fin 3 => x (j.castAdd 2),
    Fin.cases 1 (fun j : Fin 2 => x (Fin.natAdd 3 j)))

private def yL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
private def pL (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem normalizeAn {q : F1PhasePt} (h : q.2 0 ≠ 0) :
    AnalyticAt ℂ normalize q := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (motive := fun i => AnalyticAt ℂ (fun u => normalize u i) q) ?_ ?_ i
  · intro j
    simp only [normalize,Fin.append_left]
    exact (yL j).analyticAt q
  · intro j
    simp only [normalize,Fin.append_right]
    exact ((pL j.succ).analyticAt q).div ((pL 0).analyticAt q) h

private theorem sectionAn (x : Polar) : AnalyticAt ℂ sectionPoint x := by
  have hy : AnalyticAt ℂ (fun z => (sectionPoint z).1) x := by
    rw [analyticAt_pi_iff]
    intro i
    exact (ContinuousLinearMap.proj (i.castAdd 2) : Polar →L[ℂ] ℂ).analyticAt x
  have hp : AnalyticAt ℂ (fun z => (sectionPoint z).2) x := by
    rw [analyticAt_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (Fin.natAdd 3 j) : Polar →L[ℂ] ℂ).analyticAt x
  exact hy.prod hp

private theorem sectionNormalize (q : F1PhasePt) (h : q.2 0 ≠ 0) :
    sectionPoint (normalize q) = (q.1,(q.2 0)⁻¹ • q.2) := by
  apply Prod.ext
  · funext i
    change normalize q (i.castAdd 2) = q.1 i
    rw [normalize,Fin.append_left]
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (1 : ℂ) = (q.2 0)⁻¹ * q.2 0
      exact (inv_mul_cancel₀ h).symm
    · change normalize q (Fin.natAdd 3 j) = (q.2 0)⁻¹ * q.2 j.succ
      rw [normalize,Fin.append_right,div_eq_mul_inv,mul_comm]

private theorem homNormalize {U : Set F1PhasePt} (hC : f1IsConic U)
    (hN : U ⊆ f1ConicSector) (e : ℤ) {f : F1PhasePt → ℂ}
    (hf : f1IsHomog e U f) {q : F1PhasePt} (hq : q ∈ U) :
    f q = q.2 0^e * f (sectionPoint (normalize q)) := by
  have hn : q.2 0 ≠ 0 := hN hq
  have qn := hC q hq _ (inv_ne_zero hn)
  have h := hf _ qn (q.2 0) hn
  simp only [smul_smul,mul_inv_cancel₀ hn,one_smul] at h
  simpa only [sectionNormalize q hn] using h

private def yFactor (x : Polar) (i : Fin (3+2)) (y : F1Coord) : ℂ :=
  Fin.addCases (fun j : Fin 3 => y j - x (j.castAdd 2)) (fun _ : Fin 2 => 1) i

private def pIndex (i : Fin (3+2)) : Fin 3 :=
  Fin.addCases (fun _ : Fin 3 => 0) (fun j : Fin 2 => j.succ) i

private theorem yFactorAn (x : Polar) (i : Fin (3+2)) (q : F1PhasePt) :
    AnalyticAt ℂ (fun u => yFactor x i u.1) q := by
  refine Fin.addCases (motive := fun i => AnalyticAt ℂ (fun u => yFactor x i u.1) q) ?_ ?_ i
  · intro j
    simp only [yFactor,Fin.addCases_left]
    exact ((yL j).analyticAt q).sub (analyticAt_const (v := x (j.castAdd 2)))
  · intro j
    simpa only [yFactor,Fin.addCases_right] using
      (analyticAt_const (𝕜 := ℂ) (x := q) (v := (1 : ℂ)))

private theorem analyticProd {ι : Type} {q : F1PhasePt}
    (s : Finset ι) {F : ι → F1PhasePt → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (F i) q) :
    AnalyticAt ℂ (fun u => ∏ i ∈ s, F i u) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem monomialSplit (x : Polar) {n : ℕ} (σ : Fin n → Fin (3+2)) (q : F1PhasePt) :
    (∏ j : Fin n, (normalize q (σ j)-x (σ j))) =
      (∏ j : Fin n, yFactor x (σ j) q.1) *
        ∏ j ∈ Finset.univ.filter (fun j => 3 ≤ (σ j).val),
          (q.2 (pIndex (σ j)) / q.2 0 - x (σ j)) := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine Fin.addCases (motive := fun i : Fin (3+2) =>
    normalize q i-x i = yFactor x i q.1 * (if (3 : ℕ) ≤ i.val then q.2 (pIndex i)/q.2 0-x i else 1))
    ?_ ?_ (σ j)
  · intro i
    simp [normalize,yFactor,Fin.append_left]
  · intro i
    simp [normalize,yFactor,pIndex,Fin.append_right]

private theorem q0Sum {ι : Type} (s : Finset ι) (F : ι → F1PhasePt → ℂ) :
    f1DropQ0 (fun q => ∑ i ∈ s, F i q) = ∑ i ∈ s, f1DropQ0 (F i) := by
  funext r y p
  by_cases hr : r=0 <;> simp [f1DropQ0,hr,Finset.sum_apply]

private theorem covSum {ι : Type} {U : Set F1PhasePt} {n : ℤ}
    (zero : h5PiCovariantRight U n 0)
    (add : ∀ P Q, h5PiCovariantRight U n P → h5PiCovariantRight U n Q →
      h5PiCovariantRight U n (P+Q))
    {s : Finset ι} {F : ι → F1DropSym}
    (h : ∀ i ∈ s, h5PiCovariantRight U n (F i)) : h5PiCovariantRight U n (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem S_h_5_pi_covariant_jet_representatives_v1_v1 (jet : T_h_5_finite_analytic_jets_v1)
    (poly : T_h_5_analytic_polynomial_jets_v1)
    (cov : T_h_5_pi_covariant_right_symbols_v1)
    (ker : T_h_5_pi_reference_laurent_kernel_v1)
    (laur : T_h_5_pi_laurent_polynomials_v1)
    (shift : T_h_5_pi_drop_shift_v1) : T_h_5_pi_covariant_jet_representatives_v1 := by
  intro U hU hC hN q hq e k f hf hh
  let x := normalize q
  have hn : q.2 0 ≠ 0 := hN hq
  have hs : sectionPoint x ∈ U := by
    change sectionPoint (normalize q) ∈ U
    rw [sectionNormalize q hn]
    exact hC q hq _ (inv_ne_zero hn)
  obtain ⟨a, hP⟩ := poly (3+2) k x (f ∘ sectionPoint) ((hf _ hs).comp (sectionAn x))
  let polynomial (z : Polar) : ℂ :=
    ∑ n ∈ Finset.range (k+1), ∑ σ : Fin n → Fin (3+2),
      a n σ * ∏ j : Fin n, (z (σ j)-x (σ j))
  let g (u : F1PhasePt) := u.2 0^e * polynomial (normalize u)
  have anPow : AnalyticAt ℂ (fun u : F1PhasePt => u.2 0 ^ e) q :=
    (ker.2.1 U false e (fun _ hv => hN hv) 0).1 q hq
  have hAn := normalizeAn hn
  have hc : h5JetEq k q ((f ∘ sectionPoint) ∘ normalize) (polynomial ∘ normalize) :=
    (jet F1PhasePt Polar ℂ).2.2.2.1 k q normalize normalize _ _
      ⟨hAn,hAn,fun _ _ => rfl⟩ hP
  have pair := (jet F1PhasePt ℂ ℂ).2.2.2.2 k q (fun u : F1PhasePt => u.2 0^e)
    (fun u : F1PhasePt => u.2 0^e) _ _ ⟨anPow,anPow,fun _ _ => rfl⟩ hc
  have anMul (v : ℂ × ℂ) : AnalyticAt ℂ (fun z : ℂ × ℂ => z.1*z.2) v :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt v).mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v)
  have jg : h5JetEq k q (fun u => u.2 0^e * f (sectionPoint (normalize u))) g :=
    (jet F1PhasePt (ℂ × ℂ) ℂ).2.2.2.1 k q _ _ _ _ pair
      ⟨anMul _,anMul _,fun _ _ => rfl⟩
  have eq : f =ᶠ[𝓝 q] fun u => u.2 0^e * f (sectionPoint (normalize u)) := by
    filter_upwards [hU.mem_nhds hq] with u hu
    exact homNormalize hC hN e hh hu
  have hjet := (jet F1PhasePt ℂ ℂ).2.1 k q _ _ (hf q hq) eq
  refine ⟨g,?_,⟨hjet.1,jg.2.1,fun j hj => (hjet.2.2 j hj).trans (jg.2.2 j hj)⟩⟩
  let term (n : ℕ) (σ : Fin n → Fin (3+2)) (u : F1PhasePt) :=
    u.2 0^e * (a n σ * ∏ j : Fin n, (normalize u (σ j)-x (σ j)))
  have hg : g = fun u => ∑ n ∈ Finset.range (k+1), ∑ σ : Fin n → Fin (3+2), term n σ u := by
    funext u
    unfold g polynomial term
    simp only [Finset.mul_sum]
  rw [hg,q0Sum]
  obtain ⟨_,_,_,_,add⟩ := cov U hU hC hN
  have zero := shift.2.2.2 U e
  refine covSum zero (add e) (fun n _ => ?_)
  rw [q0Sum]
  refine covSum zero (add e) (fun σ _ => ?_)
  let b (y : F1Coord) := a n σ * ∏ j : Fin n, yFactor x (σ j) y
  have hb : AnalyticOnNhd ℂ (fun u : F1PhasePt => b u.1) U := fun u _ =>
    analyticAt_const.mul (analyticProd Finset.univ (fun j _ => yFactorAn x (σ j) u))
  have ev : term n σ = fun u => b u.1 * (u.2 0^e *
        ∏ j ∈ Finset.univ.filter (fun j => 3≤(σ j).val),
          (u.2 (pIndex (σ j))/u.2 0-x (σ j))) := by
    funext u
    dsimp [term,b]
    rw [monomialSplit]
    ring
  rw [ev]
  exact laur U hU hC hN b hb e (Fin n) _ (pIndex ∘ σ) (x ∘ σ)

end ProjectiveTwistorEinsteinGerms.Cards
end
