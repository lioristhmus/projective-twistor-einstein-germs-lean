module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_root_square_log_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private abbrev SkyCoord := ℂ × ℂ

private def inChange (a b : P1P1Chart) (p : SkyCoord) : Prop :=
  (a.1 ≠ b.1 → p.1 ≠ 0) ∧ (a.2 ≠ b.2 → p.2 ≠ 0)

private theorem factor_comp (a b c : Bool) (z : ℂ) :
    p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z := by
  cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]

private theorem coord_comp (a b c : P1P1Chart) (p : SkyCoord) :
    p1p1Coord b c (p1p1Coord a b p) = p1p1Coord a c p := by
  exact Prod.ext (factor_comp a.1 b.1 c.1 p.1) (factor_comp a.2 b.2 c.2 p.2)

private theorem factor_inChange (a b c : Bool) (z : ℂ)
    (hab : a ≠ b → z ≠ 0) (hac : a ≠ c → z ≠ 0) (hbc : b ≠ c) :
    p1FactorCoord a b z ≠ 0 := by
  by_cases h : a = b
  · simpa [p1FactorCoord, h] using hac (by simpa [h] using hbc)
  · simpa [p1FactorCoord, h] using inv_ne_zero (hab h)

private theorem inChange_intermediate {a b c : P1P1Chart} {p : SkyCoord}
    (hab : inChange a b p) (hac : inChange a c p) :
    inChange b c (p1p1Coord a b p) :=
  ⟨factor_inChange a.1 b.1 c.1 p.1 hab.1 hac.1,
    factor_inChange a.2 b.2 c.2 p.2 hab.2 hac.2⟩

private theorem inChange_comp {a b c : P1P1Chart} {p : SkyCoord}
    (hab : inChange a b p) (hbc : inChange b c (p1p1Coord a b p)) :
    inChange a c p := by
  constructor
  · intro hac
    by_cases h : a.1 = b.1
    · simpa [p1p1Coord, p1FactorCoord, h] using hbc.1 (by simpa [h] using hac)
    · exact hab.1 h
  · intro hac
    by_cases h : a.2 = b.2
    · simpa [p1p1Coord, p1FactorCoord, h] using hbc.2 (by simpa [h] using hac)
    · exact hab.2 h

private theorem inChange_eventually {a b : P1P1Chart} {p : SkyCoord} (h : inChange a b p) :
    ∀ᶠ z in 𝓝 p, inChange a b z := by
  have h1 : ∀ᶠ z : SkyCoord in 𝓝 p, a.1 ≠ b.1 → z.1 ≠ 0 := by
    by_cases he : a.1 = b.1
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    · have hOpen : IsOpen {z : SkyCoord | z.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have hEv : ∀ᶠ z : SkyCoord in 𝓝 p, z.1 ≠ 0 := hOpen.mem_nhds (h.1 he)
      exact hEv.mono fun _ hz _ => hz
  have h2 : ∀ᶠ z : SkyCoord in 𝓝 p, a.2 ≠ b.2 → z.2 ≠ 0 := by
    by_cases he : a.2 = b.2
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    · have hOpen : IsOpen {z : SkyCoord | z.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      have hEv : ∀ᶠ z : SkyCoord in 𝓝 p, z.2 ≠ 0 := hOpen.mem_nhds (h.2 he)
      exact hEv.mono fun _ hz _ => hz
  exact h1.and h2

private theorem coord_analytic {a b : P1P1Chart} {p : SkyCoord} (h : inChange a b p) :
    AnalyticAt ℂ (p1p1Coord a b) p := by
  have h1 : AnalyticAt ℂ (fun z : SkyCoord => p1FactorCoord a.1 b.1 z.1) p := by
    by_cases he : a.1 = b.1
    · simpa [p1FactorCoord, he] using (analyticAt_fst : AnalyticAt ℂ Prod.fst p)
    · simp only [p1FactorCoord, he, ite_false]
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).inv (h.1 he)
  have h2 : AnalyticAt ℂ (fun z : SkyCoord => p1FactorCoord a.2 b.2 z.2) p := by
    by_cases he : a.2 = b.2
    · simpa [p1FactorCoord, he] using (analyticAt_snd : AnalyticAt ℂ Prod.snd p)
    · simp only [p1FactorCoord, he, ite_false]
      exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).inv (h.2 he)
  exact h1.prod h2

private def logDiff (f : SkyCoord → ℂ) (p : SkyCoord) : SkyCoord →L[ℂ] ℂ :=
  (f p)⁻¹ • fderiv ℂ f p

private theorem logDiff_germ {f g : SkyCoord → ℂ} {p : SkyCoord} {c : ℂ}
    (hc : c ≠ 0) (hg : g p ≠ 0) (hGan : AnalyticAt ℂ g p)
    (hEq : f =ᶠ[𝓝 p] fun q => c * g q) :
    logDiff f p = logDiff g p := by
  have hDer := hEq.fderiv_eq (𝕜 := ℂ)
  have hMul : fderiv ℂ (fun q => c * g q) p = c • fderiv ℂ g p :=
    (hGan.differentiableAt.hasFDerivAt.const_smul c).fderiv
  apply ContinuousLinearMap.ext
  intro v
  rw [logDiff, logDiff, hEq.self_of_nhds, hDer]
  change (c * g p)⁻¹ * fderiv ℂ (fun q => c * g q) p v = (g p)⁻¹ * fderiv ℂ g p v
  rw [hMul]
  simp only [smul_apply, smul_eq_mul]
  field_simp

private theorem logDiff_chain {f : SkyCoord → ℂ} {φ : SkyCoord → SkyCoord} {p : SkyCoord}
    (hf : AnalyticAt ℂ f (φ p)) (hφ : AnalyticAt ℂ φ p) (v : SkyCoord) :
    logDiff (f ∘ φ) p v = logDiff f (φ p) (fderiv ℂ φ p v) := by
  rw [logDiff, logDiff, fderiv_comp p hf.differentiableAt hφ.differentiableAt]
  rfl

private theorem logDiff_eval_analytic {f : SkyCoord → ℂ} {p : SkyCoord}
    (h : AnalyticAt ℂ f p) (hne : f p ≠ 0) (v : SkyCoord) :
    AnalyticAt ℂ (fun z => logDiff f z v) p := by
  have he := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
    (f := fderiv ℂ f) h.fderiv
  change AnalyticAt ℂ (f⁻¹ * (fun z => fderiv ℂ f z v)) p
  exact (h.inv hne).mul he

private theorem fd_flip_fst {p : SkyCoord} (hp : p.1 ≠ 0) (v : SkyCoord) :
    fderiv ℂ (fun z : SkyCoord => (z.1⁻¹, z.2)) p v =
      (-(p.1 ^ 2)⁻¹ * v.1, v.2) := by
  have h1 := (hasDerivAt_inv hp).comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
  have h2 := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := p)
  exact congrArg (fun L : SkyCoord →L[ℂ] SkyCoord => L v) (h1.prodMk h2).fderiv

private theorem fd_flip_snd {p : SkyCoord} (hp : p.2 ≠ 0) (v : SkyCoord) :
    fderiv ℂ (fun z : SkyCoord => (z.1, z.2⁻¹)) p v =
      (v.1, -(p.2 ^ 2)⁻¹ * v.2) := by
  have h1 := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := p)
  have h2 := (hasDerivAt_inv hp).comp_hasFDerivAt p
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
  exact congrArg (fun L : SkyCoord →L[ℂ] SkyCoord => L v) (h1.prodMk h2).fderiv

private def chartSign (b : Bool) : ℂ := if b then -1 else 1

theorem S_h_1_root_square_log_descent_v1_v1
    (hNeg : T_p1p1_section_negative) : T_h_1_root_square_log_descent_v1 := by
  classical
  intro ι patch V d hO hA hNZ hCover hCompare
  choose parent hParent using hCover
  let form (a : P1P1Chart) (p : SkyCoord) : SkyCoord →L[ℂ] ℂ :=
    logDiff (d (parent a p) ∘ p1p1Coord a (patch (parent a p))) p
  have hRead (a : P1P1Chart) (p : SkyCoord) (i : ι)
      (hi : inChange a (patch i) p) (hMem : p1p1Coord a (patch i) p ∈ V i) :
      form a p = logDiff (d i ∘ p1p1Coord a (patch i)) p := by
    let j := parent a p
    have hj : inChange a (patch j) p := ⟨(hParent a p).1, (hParent a p).2.1⟩
    have hJM := (hParent a p).2.2
    have hjAn := coord_analytic hj
    have hji := inChange_intermediate hj hi
    obtain ⟨b, hb, hEq⟩ := hCompare j i _ hji.1 hji.2 hJM
      (by simpa only [coord_comp] using hMem)
    have hEq' : d j ∘ p1p1Coord a (patch j) =ᶠ[𝓝 p]
      fun z => b * (d i ∘ p1p1Coord a (patch i)) z := by
      filter_upwards [hEq.comp_tendsto hjAn.continuousAt] with z hz
      simpa only [Function.comp_apply, coord_comp] using hz
    exact logDiff_germ hb (hNZ i _ hMem) ((hA i _ hMem).comp (coord_analytic hi)) hEq'
  have hRegular (a : P1P1Chart) (p v : SkyCoord) : AnalyticAt ℂ (fun z => form a z v) p := by
    let i := parent a p
    have hi : inChange a (patch i) p := ⟨(hParent a p).1, (hParent a p).2.1⟩
    have hMem := (hParent a p).2.2
    have hiAn := coord_analytic hi
    have hMemEv := hiAn.continuousAt.preimage_mem_nhds ((hO i).mem_nhds hMem)
    have hLoc : (fun z => form a z v) =ᶠ[𝓝 p] fun z =>
        logDiff (d i ∘ p1p1Coord a (patch i)) z v := by
      filter_upwards [inChange_eventually hi, hMemEv] with z hzi hzm
      rw [hRead a z i hzi hzm]
    exact (logDiff_eval_analytic ((hA i _ hMem).comp hiAn) (hNZ i _ hMem) v).congr hLoc.symm
  have hBetween (a b : P1P1Chart) (p v : SkyCoord) (hab : inChange a b p) :
      form a p v = form b (p1p1Coord a b p) (fderiv ℂ (p1p1Coord a b) p v) := by
    let q := p1p1Coord a b p
    let i := parent b q
    have hi : inChange b (patch i) q := ⟨(hParent b q).1, (hParent b q).2.1⟩
    have hmi := (hParent b q).2.2
    have haI : inChange a (patch i) p := inChange_comp hab hi
    have hmI : p1p1Coord a (patch i) p ∈ V i := by
      simpa only [q, coord_comp] using hmi
    rw [hRead a p i haI hmI, hRead b q i hi hmi]
    have hCoord : d i ∘ p1p1Coord a (patch i) =
        (d i ∘ p1p1Coord b (patch i)) ∘ p1p1Coord a b :=
      funext fun z => by simp [Function.comp_apply, coord_comp]
    rw [hCoord]
    exact logDiff_chain ((hA i _ hmi).comp (coord_analytic hi)) (coord_analytic hab) v
  let e1 : SkyCoord := (1, 0)
  let e2 : SkyCoord := (0, 1)
  let s1 (i j : Bool) (z : SkyCoord) : ℂ := chartSign i * form (i, j) z e1
  let s2 (i j : Bool) (z : SkyCoord) : ℂ := chartSign j * form (i, j) z e2
  have hFlip1 (j : Bool) (p : SkyCoord) (hp : p.1 ≠ 0) :
      ∀ v : SkyCoord, form (false, j) p v =
        form (true, j) (p.1⁻¹, p.2) (-(p.1 ^ 2)⁻¹ * v.1, v.2) := by
    intro v
    have hOk : inChange (false, j) (true, j) p := ⟨fun _ => hp, fun h => (h rfl).elim⟩
    have h := hBetween (false, j) (true, j) p v hOk
    have he : p1p1Coord (false, j) (true, j) = fun z : SkyCoord => (z.1⁻¹, z.2) :=
      funext fun z => by simp [p1p1Coord, p1FactorCoord]
    rwa [he, fd_flip_fst hp] at h
  have hFlip2 (i : Bool) (p : SkyCoord) (hp : p.2 ≠ 0) :
      ∀ v : SkyCoord, form (i, false) p v =
        form (i, true) (p.1, p.2⁻¹) (v.1, -(p.2 ^ 2)⁻¹ * v.2) := by
    intro v
    have hOk : inChange (i, false) (i, true) p := ⟨fun h => (h rfl).elim, fun _ => hp⟩
    have h := hBetween (i, false) (i, true) p v hOk
    have he : p1p1Coord (i, false) (i, true) = fun z : SkyCoord => (z.1, z.2⁻¹) :=
      funext fun z => by simp [p1p1Coord, p1FactorCoord]
    rwa [he, fd_flip_snd hp] at h
  have hPow (z : ℂ) : z ^ (-2 : ℤ) = (z ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg]
    rfl
  have hZ1 := hNeg (-2) 0 s1 (Or.inl (by decide)) (fun i j z =>
    ((analyticAt_const : AnalyticAt ℂ (fun _ : SkyCoord => chartSign i) z).mul
      (hRegular (i, j) z e1)).differentiableAt)
    (by
      intro j p hp
      have hv : (-(p.1 ^ 2)⁻¹ * e1.1, e1.2) = (-(p.1 ^ 2)⁻¹) • e1 := by simp [e1]
      change chartSign false * form (false, j) p e1 =
        p.1 ^ (-2 : ℤ) * (chartSign true * form (true, j) (p.1⁻¹, p.2) e1)
      rw [hFlip1 j p hp e1, hv, map_smul, hPow]
      simp [chartSign, smul_eq_mul]
    )
    (by
      intro i p hp
      have hv : (e1.1, -(p.2 ^ 2)⁻¹ * e1.2) = e1 := by simp [e1]
      change chartSign i * form (i, false) p e1 =
        p.2 ^ (0 : ℤ) * (chartSign i * form (i, true) (p.1, p.2⁻¹) e1)
      rw [hFlip2 i p hp e1, hv, zpow_zero, one_mul]
    )
  have hZ2 := hNeg 0 (-2) s2 (Or.inr (by decide)) (fun i j z =>
    ((analyticAt_const : AnalyticAt ℂ (fun _ : SkyCoord => chartSign j) z).mul
      (hRegular (i, j) z e2)).differentiableAt)
    (by
      intro j p hp
      have hv : (-(p.1 ^ 2)⁻¹ * e2.1, e2.2) = e2 := by simp [e2]
      change chartSign j * form (false, j) p e2 =
        p.1 ^ (0 : ℤ) * (chartSign j * form (true, j) (p.1⁻¹, p.2) e2)
      rw [hFlip1 j p hp e2, hv, zpow_zero, one_mul]
    )
    (by
      intro i p hp
      have hv : (e2.1, -(p.2 ^ 2)⁻¹ * e2.2) = (-(p.2 ^ 2)⁻¹) • e2 := by simp [e2]
      change chartSign false * form (i, false) p e2 =
        p.2 ^ (-2 : ℤ) * (chartSign true * form (i, true) (p.1, p.2⁻¹) e2)
      rw [hFlip2 i p hp e2, hv, map_smul, hPow]
      simp [chartSign, smul_eq_mul]
    )
  have hs (b : Bool) : chartSign b ≠ 0 := by cases b <;> simp [chartSign]
  have hZero (a : P1P1Chart) (p : SkyCoord) : form a p = 0 := by
    have h1 : form a p e1 = 0 := (mul_eq_zero.mp (hZ1 a.1 a.2 p)).resolve_left (hs a.1)
    have h2 : form a p e2 = 0 := (mul_eq_zero.mp (hZ2 a.1 a.2 p)).resolve_left (hs a.2)
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • e1 + v.2 • e2 := by ext <;> simp [e1, e2]
    calc
      form a p v = form a p (v.1 • e1 + v.2 • e2) := congrArg _ hv
      _ = 0 := by rw [map_add, map_smul, map_smul, h1, h2]; simp
      _ = (0 : SkyCoord →L[ℂ] ℂ) v := rfl
  have hDerZero (i : ι) (p : SkyCoord) (hp : p ∈ V i) : fderiv ℂ (d i) p = 0 := by
    have he : p1p1Coord (patch i) (patch i) = id :=
      funext fun z => by simp [p1p1Coord, p1FactorCoord]
    have h := hRead (patch i) p i ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩ (by simpa [he] using hp)
    rw [hZero, he, Function.comp_id] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (hNZ i p hp))
  intro i p hp
  obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp (hO i) p hp
  have hBall : IsOpen (Metric.ball p r) := Metric.isOpen_ball
  have hPre : IsPreconnected (Metric.ball p r) := (convex_ball p r).isPreconnected
  have hDiff := (hA i).differentiableOn.mono hSub
  have hFD : ∀ z ∈ Metric.ball p r, fderiv ℂ (d i) z = 0 := fun z hz => hDerZero i z (hSub hz)
  filter_upwards [hBall.mem_nhds (Metric.mem_ball_self hr)] with z hz
  exact hBall.is_const_of_fderiv_eq_zero hPre hDiff hFD hz (Metric.mem_ball_self hr)

end ProjectiveTwistorEinsteinGerms.Cards

end
