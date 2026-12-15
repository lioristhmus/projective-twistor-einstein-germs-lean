module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_leading_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2a_leading_and_conj_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

private theorem chosen_radial_derivative_zero {V : Set G1Q} {f : G1ModForm}
    (hf : g1ModIsAnalytic 0 (g1ConeDom V) f) {p : G1ModPt} (hp : p ∈ g1ConeDom V) :
    g1ModDt (g1ModPiece f 0) p = 0 := by
  let g := g1ModPiece f 0
  let leg := fun t : ℂ => (p.1, t)
  let L : ℂ →L[ℂ] G1ModPt := (0 : ℂ →L[ℂ] G1Q).prod (ContinuousLinearMap.id ℂ ℂ)
  have hav : HasFDerivAt leg L p.2 := by
    simpa [leg, L] using (L.hasFDerivAt (x := p.2)).const_add ((p.1, (0 : ℂ)) : G1ModPt)
  have hd := (((hf.2.2.2.1 0).1 p hp).differentiableAt.hasFDerivAt.comp p.2 hav).hasDerivAt
  have hloc : g ∘ leg =ᶠ[𝓝 p.2] fun _ => g p := by
    filter_upwards [isOpen_ne.mem_nhds hp.2] with t ht
    have he := (hf.2.2.2.1 0).2 p hp (t / p.2) (div_ne_zero ht hp.2)
    change g (p.1, t / p.2 * p.2) = (t / p.2) ^ ((0 : ℤ) - ↑(0 : ℕ)) * g p at he
    rw [div_mul_cancel₀ _ hp.2] at he
    simpa using he
  simpa [g1ModDt, g, L] using hd.deriv.symm.trans hloc.deriv_eq

private theorem chosen_leading_leibniz (B : F1ZSym) (j : Fin 2)
    {g : G1ModPt → ℂ} {p : G1ModPt} (hg : AnalyticAt ℂ g p) :
    g2LeadingL0 B (fun z => z.1 j * g z) p - p.1 j * g2LeadingL0 B g p = g2CoeffV B j p.1 * g p := by
  let Q : G1ModPt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.fst ℂ G1Q ℂ)
  have hd (v : G1ModPt) : fderiv ℂ (fun z : G1ModPt => z.1 j * g z) p v =
      v.1 j * g p + p.1 j * fderiv ℂ g p v := by
    have h := congrArg (fun l : G1ModPt →L[ℂ] ℂ => l v)
      (Q.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).fderiv
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h
    change fderiv ℂ (fun z : G1ModPt => z.1 j * g z) p v =
      p.1 j * fderiv ℂ g p v + g p * v.1 j at h
    rw [h]
    ring
  unfold g2LeadingL0 g1ModDq g1ModDt
  rw [hd, hd, hd]
  fin_cases j <;> simp <;> ring

private theorem chosen_const_on_preconnected {V : Set G1Q} (hV : IsOpen V) (hVpc : IsPreconnected V)
    {φ : G1Q → ℂ} (hφ : AnalyticOnNhd ℂ φ V)
    (hD0 : ∀ q ∈ V, ∀ i : Fin 2, fderiv ℂ φ q (Pi.single i 1) = 0) :
    ∀ q₁ ∈ V, ∀ q₂ ∈ V, φ q₁ = φ q₂ := by
  have hfderiv0 : ∀ q ∈ V, fderiv ℂ φ q = 0 := by
    intro q hq
    ext v
    have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
      ext j; fin_cases j <;> simp
    rw [hv, map_add, map_smul, map_smul, hD0 q hq 0, hD0 q hq 1]
    simp
  intro q₁ hq₁ q₂ hq₂
  exact hV.is_const_of_fderiv_eq_zero hVpc hφ.differentiableOn hfderiv0 hq₁ hq₂

theorem S_h_1_chosen_straightening_leading_v1_v1
    (hF1 : T_f_1_local_model_v1) (hG1 : T_g_1_local_model_v1)
    (hG2 : T_g_2a_leading_and_conj_v1) : T_h_1_chosen_straightening_leading_v1 := by
  intro V rZ rTheta B C f hV hVpc hrZ hrTheta U W hf hB hC hCoord hZero hComm
  let g := g1ModPiece f 0
  have hWo : IsOpen W := hV.prod isOpen_ne
  have hg : AnalyticOnNhd ℂ g W := (hf.2.2.2.1 0).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hClose, _⟩ := hF1
  let hAction := hG1.2.2.2.1 V rZ rTheta hV hrZ hrTheta
  have hCact (j : Fin 2) : g1ModIsAnalytic 0 W (g1Act 0 (C j) f) :=
    hAction.1 0 0 (C j) f (hC j) hf
  have hgC (j : Fin 2) : EqOn (g1ModPiece (g1Act 0 (C j) f) 0) (fun p => p.1 j * g p) W := by
    intro p hp
    have h : g1SymTaylorCoeff 0 (C j) 0 0 ![0, 0] p.1 = p.1 j := by
      simpa [g1SymTaylorCoeff, f1Principal, f1ZPiece] using hCoord j p.1 hp.1
    change g1Act 0 (C j) f 0 p.1 p.2 = _
    simp [g1Act, g1ModIterQ, g1ModPiece, h, g]
  have hL0 (k : Fin 2) (p : G1ModPt) (hp : p ∈ W) : g2LeadingL0 (B k) g p = 0 := by
    have hh := ((hG2.1 V rZ rTheta (B k) hV hrZ hrTheta (hB k)).2.1 0 f hf).2.2.2 p hp
    change g1Act 1 (B k) f 1 p.1 p.2 = g2LeadingL0 (B k) g p at hh
    rw [hZero k 1 p hp] at hh
    exact hh.symm
  have hLC (k j : Fin 2) (p : G1ModPt) (hp : p ∈ W) :
      g2LeadingL0 (B k) (fun z => z.1 j * g z) p = (if k = j then 1 else 0) * g p := by
    let a : ℂ := if k = j then 1 else 0
    let P := B k
    let Q := C j
    have hPQ : f1ZIsAnalytic 1 U (f1ZProd 1 0 P Q) := by
      simpa only [add_zero] using hClose.2.2.2.2.2.2.2.1 U 1 0 P Q (hB k).1 (hC j)
    have hQP : f1ZIsAnalytic 1 U (f1ZProd 0 1 Q P) := by
      simpa only [zero_add] using hClose.2.2.2.2.2.2.2.1 U 0 1 Q P (hC j) (hB k).1
    have hNQP := hClose.2.2.2.2.1 U 1 (-1 : ℂ) (f1ZProd 0 1 Q P) hQP
    have hsplit : f1ZComm 1 0 P Q = f1ZAdd (f1ZProd 1 0 P Q) (f1ZSmul (-1) (f1ZProd 0 1 Q P)) := by
      funext m y ξ
      simp [f1ZComm, f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
    have hOne := hClose.2.1 U (hB k).1.2.1 (hB k).1.2.2.1
    have hA := hClose.2.2.2.2.1 U 0 a f1ZOne hOne
    have hCV := hAction.2.2.2.2.2.2.2.1 1 0 0 P Q f (hB k).1 (hC j) hf 1 p hp
    have hVC := hAction.2.2.2.2.2.2.2.1 0 1 0 Q P f (hC j) (hB k).1 hf 1 p hp
    simp only [add_zero] at hCV
    simp only [zero_add] at hVC
    have hZQ : g1Act 0 Q (g1Act 1 P f) 1 p.1 p.2 = 0 := by
      have hq := hAction.2.1 0 Q Q (g1Act 1 P f) (g1ModSmul 0 f)
        (fun _ _ _ => rfl) (fun r z hz => by rw [hZero k r z hz]; simp [g1ModZero, g1ModSmul]) 1 p hp
      rw [hq, hAction.2.2.2.2.2.2.1 0 0 0 Q f (hC j) hf 1 p hp]
      simp [g1ModSmul]
    have hprod : g1TangentAct P (g1Act 0 Q f) 0 p.1 p.2 = a * g p := by
      change g1Act 1 P (g1Act 0 Q f) 1 p.1 p.2 = _
      have hsplitAct := hAction.2.2.2.1 1 0 (f1ZProd 1 0 P Q) (f1ZSmul (-1) (f1ZProd 0 1 Q P)) f hPQ hNQP hf 1 p hp
      have hnegAct := hAction.2.2.2.2.1 1 0 (-1) (f1ZProd 0 1 Q P) f hQP hf 1 p hp
      have hca := hAction.2.1 1 (f1ZComm 1 0 P Q) (f1ZSmul a f1ZOne) f f (hComm k j)
        (fun _ _ _ => rfl) 1 p hp
      have ha0 := (hAction.2.2.2.2.2.2.2.2 0 1 0 (f1ZSmul a f1ZOne) f (by decide) hA hf).2 0 p hp
      have hright := hAction.2.2.2.2.1 0 0 a f1ZOne f hOne hf 0 p hp
      have hone := hAction.2.2.1 0 f hf 0 p hp
      change g1Act 1 (f1ZSmul a f1ZOne) f 1 p.1 p.2 = _ at ha0
      rw [hsplit, hsplitAct] at hca
      simp only [g1ModAdd, hnegAct, g1ModSmul] at hca
      rw [hCV, hVC, hZQ, mul_zero, add_zero, ha0, hright, g1ModSmul, hone] at hca
      exact hca
    have htop := ((hG2.1 V rZ rTheta P hV hrZ hrTheta (hB k)).2.1 0 (g1Act 0 Q f) (hCact j)).2.2.2 p hp
    have hev : g1ModPiece (g1Act 0 (C j) f) 0 =ᶠ[𝓝 p] (fun z => z.1 j * g z) :=
      Filter.eventually_of_mem (hWo.mem_nhds hp) (hgC j)
    rw [hprod] at htop
    unfold g2LeadingL0 g1ModDq g1ModDt at htop ⊢
    rw [hev.fderiv_eq, hgC j hp] at htop
    exact htop.symm
  have hField (k j : Fin 2) (p : G1ModPt) (hp : p ∈ W) (hgn : g p ≠ 0) :
      g2CoeffV (B k) j p.1 = if k = j then 1 else 0 := by
    have he := chosen_leading_leibniz (B k) j (hg p hp)
    rw [hLC k j p hp, hL0 k p hp, mul_zero, sub_zero] at he
    exact mul_right_cancel₀ hgn he.symm
  have hGood (p : G1ModPt) (hp : p ∈ W) (k : Fin 2) (hgn : g p ≠ 0) : g1ModDq k g p = 0 := by
    have hdiv : g2DivV (B k) p.1 = 0 := by
      have hp1 : (p.1, (1 : ℂ)) ∈ W := ⟨hp.1, one_ne_zero⟩
      have hhne : g (p.1, (1 : ℂ)) ≠ 0 := by
        have he := (hf.2.2.2.1 0).2 p hp p.2⁻¹ (inv_ne_zero hp.2)
        change g (p.1, p.2⁻¹ * p.2) = (p.2⁻¹ : ℂ) ^ ((0 : ℤ) - ↑(0 : ℕ)) * g p at he
        rw [inv_mul_cancel₀ hp.2] at he
        simpa [he] using hgn
      have hne' : ∀ᶠ z in 𝓝 (p.1, (1 : ℂ)), g z ≠ 0 :=
        (hg _ hp1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hhne)
      have hE (j : Fin 2) : (fun z : G1ModPt => g2CoeffV (B k) j z.1) =ᶠ[𝓝 (p.1, (1 : ℂ))]
          (fun _ => if k = j then 1 else 0) := by
        filter_upwards [hWo.mem_nhds hp1, hne'] with z hz hzn
        exact hField k j z hz hzn
      unfold g2DivV g1ModDq
      rw [(hE 0).fderiv_eq, (hE 1).fderiv_eq]
      simp
    have h := hL0 k p hp
    have hrad := chosen_radial_derivative_zero hf hp
    unfold g2LeadingL0 at h
    rw [hrad, hdiv, hField k 0 p hp hgn, hField k 1 p hp hgn] at h
    fin_cases k <;> simpa using h
  have hPartial : ∀ p ∈ W, ∀ k, g1ModDq k g p = 0 := by
    intro p hp k
    by_contra hn
    have hDan : AnalyticAt ℂ (g1ModDq k g) p :=
      ((ContinuousLinearMap.apply ℂ ℂ ((Pi.single k 1 : G1Q), (0 : ℂ))).analyticAt _).comp
        (f := fderiv ℂ g) (hg p hp).fderiv
    have hDEv : ∀ᶠ z in 𝓝 p, g1ModDq k g z ≠ 0 :=
      hDan.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn)
    have heq : g =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hWo.mem_nhds hp, hDEv] with z hz hzn
      by_contra hgz
      exact hzn (hGood z hz k hgz)
    exact hn (by unfold g1ModDq; rw [heq.fderiv_eq]; simp)
  have hSlice : AnalyticOnNhd ℂ (fun q : G1Q => g (q, 1)) V := by
    intro q hq
    have hq1 : (q, (1 : ℂ)) ∈ W := ⟨hq, one_ne_zero⟩
    have ha : AnalyticAt ℂ (fun z : G1Q => (z, (1 : ℂ))) q := analyticAt_id.prod analyticAt_const
    exact (hg _ hq1).comp (f := fun z : G1Q => (z, (1 : ℂ))) ha
  have hSlicePartial : ∀ q ∈ V, ∀ k : Fin 2, fderiv ℂ (fun z : G1Q => g (z, 1)) q (Pi.single k 1) = 0 := by
    intro q hq k
    let L : G1Q →L[ℂ] G1ModPt := (ContinuousLinearMap.id ℂ G1Q).prod 0
    have hEmb : HasFDerivAt (fun z : G1Q => (z, (1 : ℂ))) L q := by
      simpa [L] using (L.hasFDerivAt (x := q)).add_const ((0 : G1Q), (1 : ℂ))
    have hq1 : (q, (1 : ℂ)) ∈ W := ⟨hq, one_ne_zero⟩
    have hd := ((hg _ hq1).differentiableAt.hasFDerivAt).comp q hEmb
    change fderiv ℂ (g ∘ fun z : G1Q => (z, (1 : ℂ))) q (Pi.single k 1) = 0
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    exact hPartial (q, 1) hq1 k
  have hSliceConst := chosen_const_on_preconnected hV hVpc hSlice hSlicePartial
  have hToSlice (p : G1ModPt) (hp : p ∈ W) : g p = g (p.1, 1) := by
    have h := (hf.2.2.2.1 0).2 p hp p.2⁻¹ (inv_ne_zero hp.2)
    change g (p.1, p.2⁻¹ * p.2) = (p.2⁻¹ : ℂ) ^ ((0 : ℤ) - ↑(0 : ℕ)) * g p at h
    rw [inv_mul_cancel₀ hp.2] at h
    simpa using h.symm
  refine ⟨hPartial, ?_⟩
  intro p hp p' hp'
  exact (hToSlice p hp).trans ((hSliceConst p.1 hp.1 p'.1 hp'.1).trans (hToSlice p' hp').symm)


end ProjectiveTwistorEinsteinGerms.Cards

end
