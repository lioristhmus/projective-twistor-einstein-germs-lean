module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric

open scoped Topology

private theorem to7Clm_apply_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k (v k) : ι → ℂ) = v k • (Pi.single k 1 : ι → ℂ) := by
    funext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  rw [h, map_smul, smul_eq_mul]

private theorem to7SlopeOuter_eq {ι : Type} [Fintype ι] [DecidableEq ι] (σ f : ℂ × (ι → ℂ) → ℂ)
    (A : ℂ × (ι → ℂ) → Matrix ι ι ℂ) (p : ℂ × (ι → ℂ)) :
    to7SlopeOuter σ f A p = ∑ k, (∑ l, (Matrix.transpose (A p))⁻¹ k l *
      fderiv ℂ (fun y => f (p.1, y)) p.2 (Pi.single l 1)) *
        fderiv ℂ (fun y => σ (p.1, y)) p.2 (Pi.single k 1) := by
  unfold to7SlopeOuter
  rw [to7Clm_apply_sum]
  rfl

private theorem to7Slice {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℂ × E → V} {x : E}
    (h : AnalyticAt ℂ F ((0 : ℂ), x)) : AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) h (analyticAt_id.prod analyticAt_const)

private theorem to7PartialAnalytic {ι : Type} [Fintype ι] {F : ℂ × (ι → ℂ) → ℂ}
    {p₀ : ℂ × (ι → ℂ)} (hF : AnalyticAt ℂ F p₀) (v : ι → ℂ) :
    AnalyticAt ℂ (fun p : ℂ × (ι → ℂ) => fderiv ℂ (fun y => F (p.1, y)) p.2 v) p₀ := by
  have heq : (fun p : ℂ × (ι → ℂ) => fderiv ℂ F p ((0 : ℂ), v)) =ᶠ[𝓝 p₀]
      fun p => fderiv ℂ (fun y => F (p.1, y)) p.2 v := by
    filter_upwards [hF.eventually_analyticAt] with p hp
    have hd : DifferentiableAt ℂ F (p.1, p.2) := hp.differentiableAt
    have hc : HasFDerivAt (fun y => F (p.1, y))
        ((fderiv ℂ F (p.1, p.2)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))) p.2 :=
      hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    rw [hc.fderiv]
    rfl
  refine AnalyticAt.congr ?_ heq
  have hl := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt (fderiv ℂ F p₀)
  exact AnalyticAt.comp (g := ⇑(ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)))
    (f := fderiv ℂ F) hl hF.fderiv

private theorem to7JetOfCoeffs (N : ℕ) {f g : ℂ → ℂ}
    (h : ∀ k ≤ N, ampTaylorCoeff f k = ampTaylorCoeff g k) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem to7CoeffsOfJet (reads : T_6_jet_coeff_trunc_formula) (N : ℕ) {f g : ℂ → ℂ}
    (h : jetTrunc N f = jetTrunc N g) (k : ℕ) (hk : k ≤ N) :
    ampTaylorCoeff f k = ampTaylorCoeff g k := by
  have e := congrArg (fun z => jetCoeff N z k) h
  simp only [reads N f k, reads N g k] at e
  simpa [hk] using e

private theorem to7JetCongrGerm (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc N f = jetTrunc N g := by
  apply to7JetOfCoeffs N
  intro k _
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

private theorem to7JetSum (ring : T_6_jet_trunc_ring_hom)
    (N : ℕ) {κ : Type} (s : Finset κ) (f : κ → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jetTrunc N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using
      (ring N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := (ring N (f a) (fun ε => ∑ i ∈ s, f i ε)
      (hf a (Finset.mem_insert_self a s)) (s.analyticAt_fun_sum hs)).1
    simp only [Finset.sum_insert ha]
    rw [hadd, ih hs]

private theorem to7JetExpand (ring : T_6_jet_trunc_ring_hom) (N : ℕ) {ι : Type} [Fintype ι]
    (a : ι → ι → ℂ → ℂ) (b c : ι → ℂ → ℂ)
    (ha : ∀ k l, AnalyticAt ℂ (a k l) 0) (hb : ∀ l, AnalyticAt ℂ (b l) 0)
    (hc : ∀ k, AnalyticAt ℂ (c k) 0) :
    jetTrunc N (fun ε => ∑ k, (∑ l, a k l ε * b l ε) * c k ε) =
      ∑ k, (∑ l, jetTrunc N (a k l) * jetTrunc N (b l)) * jetTrunc N (c k) := by
  have inner (k : ι) : AnalyticAt ℂ (fun ε => ∑ l, a k l ε * b l ε) 0 :=
    Finset.analyticAt_fun_sum _ fun l _ => (ha k l).fun_mul (hb l)
  have term (k : ι) : AnalyticAt ℂ (fun ε => (∑ l, a k l ε * b l ε) * c k ε) 0 :=
    (inner k).fun_mul (hc k)
  refine (to7JetSum ring N Finset.univ (fun k ε => (∑ l, a k l ε * b l ε) * c k ε)
    (fun k _ => term k)).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (ring N (fun ε => ∑ l, a k l ε * b l ε) (c k) (inner k) (hc k)).2.1.trans ?_
  congr 1
  refine (to7JetSum ring N Finset.univ (fun l ε => a k l ε * b l ε)
    (fun l _ => (ha k l).fun_mul (hb l))).trans ?_
  exact Finset.sum_congr rfl fun l _ => (ring N (a k l) (b l) (ha k l) (hb l)).2.1

private def to7MatJet {ι : Type} (N : ℕ) (f : ℂ → Matrix ι ι ℂ) :
    Matrix ι ι (JetAlgebra N) := fun i j => jetTrunc N (fun ε => f ε i j)

private theorem to7MatJet_mul (ring : T_6_jet_trunc_ring_hom)
    {ι : Type} [Fintype ι] (N : ℕ) (f g : ℂ → Matrix ι ι ℂ)
    (hf : ∀ i j, AnalyticAt ℂ (fun ε => f ε i j) 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0) :
    to7MatJet N (fun ε => f ε * g ε) = to7MatJet N f * to7MatJet N g := by
  ext i j
  change jetTrunc N (fun ε => ∑ k, f ε i k * g ε k j) =
    ∑ k, jetTrunc N (fun ε => f ε i k) * jetTrunc N (fun ε => g ε k j)
  rw [to7JetSum ring N Finset.univ
    (fun k ε => f ε i k * g ε k j) (fun k _ => (hf i k).fun_mul (hg k j))]
  exact Finset.sum_congr rfl fun k _ => (ring N _ _ (hf i k) (hg k j)).2.1

private theorem to7MatJet_one (ring : T_6_jet_trunc_ring_hom)
    {ι : Type} [DecidableEq ι] (N : ℕ) :
    to7MatJet N (fun _ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext i j
  change jetTrunc N (fun _ => (1 : Matrix ι ι ℂ) i j) = (1 : Matrix ι ι _) i j
  rw [(ring N (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem to7InvJets (ring : T_6_jet_trunc_ring_hom) {ι : Type} [Fintype ι]
    [DecidableEq ι] (N : ℕ) (g h : ℂ → Matrix ι ι ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0)
    (hh : ∀ i j, AnalyticAt ℂ (fun ε => h ε i j) 0)
    (hgd : (g 0).det ≠ 0) (hhd : (h 0).det ≠ 0)
    (same : ∀ i j, jetTrunc N (fun ε => g ε i j) = jetTrunc N (fun ε => h ε i j)) :
    ∀ i j, jetTrunc N (fun ε => (g ε)⁻¹ i j) = jetTrunc N (fun ε => (h ε)⁻¹ i j) := by
  have mat : to7MatJet N g = to7MatJet N h := by
    ext i j
    exact same i j
  have hgInv := AnalyticMatrixInverse.analyticAt_inverse_component g hg hgd
  have hhInv := AnalyticMatrixInverse.analyticAt_inverse_component h hh hhd
  have gDet : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hgd
  have hDet : ∀ᶠ ε in 𝓝 (0 : ℂ), (h ε).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det h hh).continuousAt.eventually_ne hhd
  have left : to7MatJet N (fun ε => (g ε)⁻¹) * to7MatJet N g = 1 := by
    rw [← to7MatJet_mul ring N _ _ hgInv hg, ← to7MatJet_one ring N]
    ext i j
    apply to7JetCongrGerm N
    filter_upwards [gDet] with ε hd
    exact congrArg (fun M : Matrix ι ι ℂ => M i j)
      (Matrix.nonsing_inv_mul (g ε) (isUnit_iff_ne_zero.mpr hd))
  have right : to7MatJet N h * to7MatJet N (fun ε => (h ε)⁻¹) = 1 := by
    rw [← to7MatJet_mul ring N _ _ hh hhInv, ← to7MatJet_one ring N]
    ext i j
    apply to7JetCongrGerm N
    filter_upwards [hDet] with ε hd
    exact congrArg (fun M : Matrix ι ι ℂ => M i j)
      (Matrix.mul_nonsing_inv (h ε) (isUnit_iff_ne_zero.mpr hd))
  have inv : to7MatJet N (fun ε => (g ε)⁻¹) = to7MatJet N (fun ε => (h ε)⁻¹) := by
    calc
      _ = _ * (to7MatJet N h * to7MatJet N (fun ε => (h ε)⁻¹)) := by
        rw [right, mul_one]
      _ = _ := by rw [← mat, ← mul_assoc, left, one_mul]
  exact fun i j => congrArg (fun M : Matrix ι ι (JetAlgebra N) => M i j) inv

private theorem to7PartialJets (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) {ι : Type} [Fintype ι] (N : ℕ)
    {U : Set (ι → ℂ)} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) {F G : ℂ × (ι → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ U)) (hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) r ×ˢ U))
    (hj : ∀ y ∈ U, jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y)))
    {x : ι → ℂ} (hx : x ∈ U) (v : ι → ℂ) :
    jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε, y)) x v) =
      jetTrunc N (fun ε => fderiv ℂ (fun y => G (ε, y)) x v) := by
  apply to7JetOfCoeffs N
  intro k hk
  have hcF := (commute (ι → ℂ) U r F hU hr hF).2 k 1 x hx (fun _ => v)
  have hcG := (commute (ι → ℂ) U r G hU hr hG).2 k 1 x hx (fun _ => v)
  simp only [iteratedFDeriv_one_apply] at hcF hcG
  rw [← hcF, ← hcG]
  have heq : (fun y => ampTaylorCoeff (fun ε => F (ε, y)) k) =ᶠ[𝓝 x]
      (fun y => ampTaylorCoeff (fun ε => G (ε, y)) k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact to7CoeffsOfJet reads N (hj y hy) k hk
  rw [heq.fderiv_eq]

/-- The jets of the outer function of the slope agree on `U`. -/
private theorem to7SlopeOuter_jets (ring : T_6_jet_trunc_ring_hom)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ)
    {U : Set (ι → ℂ)} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {σF σB fF fB : ℂ × (ι → ℂ) → ℂ} {AF AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ}
    (aσF : AnalyticOnNhd ℂ σF (ball (0 : ℂ) r ×ˢ U))
    (aσB : AnalyticOnNhd ℂ σB (ball (0 : ℂ) r ×ˢ U))
    (afF : AnalyticOnNhd ℂ fF (ball (0 : ℂ) r ×ˢ U))
    (afB : AnalyticOnNhd ℂ fB (ball (0 : ℂ) r ×ˢ U))
    (aAF : ∀ a b, AnalyticOnNhd ℂ (fun p => AF p a b) (ball (0 : ℂ) r ×ˢ U))
    (aAB : ∀ a b, AnalyticOnNhd ℂ (fun p => AB p a b) (ball (0 : ℂ) r ×ˢ U))
    (jσ : ∀ y ∈ U, jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y)))
    (jf : ∀ y ∈ U, jetTrunc N (fun ε => fF (ε, y)) = jetTrunc N (fun ε => fB (ε, y)))
    (jA : ∀ y ∈ U, ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b))
    {x : ι → ℂ} (hx : x ∈ U) (dF : (AF (0, x)).det ≠ 0) (dB : (AB (0, x)).det ≠ 0) :
    jetTrunc N (fun ε => to7SlopeOuter σF fF AF (ε, x)) =
      jetTrunc N (fun ε => to7SlopeOuter σB fB AB (ε, x)) := by
  have mem : ((0 : ℂ), x) ∈ ball (0 : ℂ) r ×ˢ U := ⟨mem_ball_self hr, hx⟩
  have eF : (fun ε => to7SlopeOuter σF fF AF (ε, x)) = fun ε =>
      ∑ k, (∑ l, (Matrix.transpose (AF (ε, x)))⁻¹ k l *
        fderiv ℂ (fun y => fF (ε, y)) x (Pi.single l 1)) *
          fderiv ℂ (fun y => σF (ε, y)) x (Pi.single k 1) :=
    funext fun ε => to7SlopeOuter_eq σF fF AF (ε, x)
  have eB : (fun ε => to7SlopeOuter σB fB AB (ε, x)) = fun ε =>
      ∑ k, (∑ l, (Matrix.transpose (AB (ε, x)))⁻¹ k l *
        fderiv ℂ (fun y => fB (ε, y)) x (Pi.single l 1)) *
          fderiv ℂ (fun y => σB (ε, y)) x (Pi.single k 1) :=
    funext fun ε => to7SlopeOuter_eq σB fB AB (ε, x)
  have hTF : ∀ a b, AnalyticAt ℂ (fun ε => Matrix.transpose (AF (ε, x)) a b) 0 :=
    fun a b => to7Slice (F := fun p => AF p b a) (aAF b a _ mem)
  have hTB : ∀ a b, AnalyticAt ℂ (fun ε => Matrix.transpose (AB (ε, x)) a b) 0 :=
    fun a b => to7Slice (F := fun p => AB p b a) (aAB b a _ mem)
  have hdTF : (Matrix.transpose (AF (0, x))).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact dF
  have hdTB : (Matrix.transpose (AB (0, x))).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact dB
  have ea := to7InvJets ring N (fun ε => Matrix.transpose (AF (ε, x)))
    (fun ε => Matrix.transpose (AB (ε, x))) hTF hTB hdTF hdTB (fun a b => jA x hx b a)
  rw [eF, eB,
    to7JetExpand ring N (fun k l ε => (Matrix.transpose (AF (ε, x)))⁻¹ k l)
      (fun l ε => fderiv ℂ (fun y => fF (ε, y)) x (Pi.single l 1))
      (fun k ε => fderiv ℂ (fun y => σF (ε, y)) x (Pi.single k 1))
      (AnalyticMatrixInverse.analyticAt_inverse_component _ hTF hdTF)
      (fun l => to7Slice (to7PartialAnalytic (afF _ mem) (Pi.single l 1)))
      (fun k => to7Slice (to7PartialAnalytic (aσF _ mem) (Pi.single k 1))),
    to7JetExpand ring N (fun k l ε => (Matrix.transpose (AB (ε, x)))⁻¹ k l)
      (fun l ε => fderiv ℂ (fun y => fB (ε, y)) x (Pi.single l 1))
      (fun k ε => fderiv ℂ (fun y => σB (ε, y)) x (Pi.single k 1))
      (AnalyticMatrixInverse.analyticAt_inverse_component _ hTB hdTB)
      (fun l => to7Slice (to7PartialAnalytic (afB _ mem) (Pi.single l 1)))
      (fun k => to7Slice (to7PartialAnalytic (aσB _ mem) (Pi.single k 1)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [to7PartialJets commute reads N hU hr aσF aσB jσ hx (Pi.single k 1)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ea k l, to7PartialJets commute reads N hU hr afF afB jf hx (Pi.single l 1)]

/-- The card `T_6_3_to7_slope_outer_jets`. -/
theorem S_6_3_to7_slope_outer_jets_v1
    (h1 : T_6_jet_trunc_ring_hom)
    (h2 : T_6_amp_coeff_spatial_deriv)
    (h3 : T_6_jet_coeff_trunc_formula) :
    T_6_3_to7_slope_outer_jets := by
  unfold T_6_3_to7_slope_outer_jets
  intro ι x_5 x_6 N U hU r hr σF σB fF fB AF AB aσF aσB afF afB aAF aAB jσ jf jA x hx dF dB
  exact @to7SlopeOuter_jets h1 h2 h3 ι x_5 x_6 N U hU r hr σF σB fF fB AF AB aσF aσB afF afB aAF aAB jσ jf jA x hx dF dB

end ProjectiveTwistorEinsteinGerms.Cards
