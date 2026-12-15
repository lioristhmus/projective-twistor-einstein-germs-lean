module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d_flat_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d1_flat_cal_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d2_flat_op_obj_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2d (`S_h_4b2d_flat_and_witnesses_v1_v1`)

Assembles all five concrete anti-vacuity witnesses `(3a)`–`(3e)` of `T_h_4b2d_flat_and_witnesses_v1`
(= `T_h_4b2` Part (3)) from `T_h_4a`, `T_h_4b2a`, `T_h_4b2d1`, and `T_h_4b2d2`:
- `(3a)` flat `Λ = 0` independent operator object `O_flat` (from `T_h_4b2d2`);
- `(3b)` nontrivial unitary cocycle twist `O_twist = h4TwistOpTuple O_flat flatTwistW` via `T_h_4a`;
- `(3c)` distinct full-spin identity comparisons `1` vs `FullSpinGroup.central` via `T_h_4a`;
- `(3d)` moving point-displacing physical comparison `c_mov` (`base x = x + flatV0`, `flatV0 ≠ 0`);
- `(3e)` coupled Lorentz reality involution `IsOpRealStructureV2` with `chartSwap (a, b) = (b, a)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Concrete Flat Definitions & Basic Helpers -/

private abbrev dP9Proj (k : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k

private def dFlatUY (_ : P1P1Chart) : Set P9Pt :=
  {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}

private def dFlatOY (σ τ : P1P1Chart) : Set P9Pt :=
  {y ∈ dFlatUY σ |
    (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧
    (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}

private def dFlatSwapContact (y : P9Pt) : P9Pt :=
  ![y 0, y 4, y 3, y 2, y 1]

private def dFlatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def dFlatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

private def dFlatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else dFlatPhi2) ((if σ.1 = τ.1 then id else dFlatPhi1) y)

private def dFlatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def dFlatAlphaY (_ : P1P1Chart) (y : P9Pt) : P9Pt →L[ℂ] ℂ :=
  dP9Proj 0 + y 2 • dP9Proj 1 + y 3 • dP9Proj 4

private def dFlatSgn (σ : P1P1Chart) : ℂ :=
  (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)

private def dFlatA (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  if σ.1 = τ.1 then
    if σ.2 = τ.2 then 0 else dFlatSgn σ * y 2
  else
    if σ.2 = τ.2 then dFlatSgn σ * y 3 else dFlatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3)

private def dFlatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def dFlatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def dFlatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (dFlatSpin σ.1 q.1) (dFlatSpin σ.2 q.2) x

private def dFlatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (dFlatSpinDeriv σ.1) (dFlatSpin σ.2 q.2) x

private def dFlatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (dFlatSpin σ.1 q.1) (dFlatSpinDeriv σ.2) x

private def dFlatSkyPt (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : P9Pt :=
  ![dFlatSkyF x σ q, q.1, -dFlatSkyD1 x σ q, -dFlatSkyD2 x σ q, q.2]

private def dFlatQ (x : MPt) (a b : Bool) (z : ℂ × ℂ) : P1P1Chart × P9Pt :=
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  ((a', b'), dFlatSkyPt x (a', b') (q1, q2))

private def dFlatTau (x : MPt) (_ _ : Bool) (_ : ℂ × ℂ) (σ : P1P1Chart) : ℂ :=
  x (if σ.1 then 1 else 0, if σ.2 then 1 else 0)

private def dFlatV0 : MPt := Pi.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)

private def dFlatShiftContact (x : MPt) (σ : P1P1Chart) (y : P9Pt) : P9Pt :=
  ![y 0 + dFlatSkyF x σ (y 1, y 4), y 1,
    y 2 - dFlatSkyD1 x σ (y 1, y 4), y 3 - dFlatSkyD2 x σ (y 1, y 4), y 4]

private def dFlatMovAffHom : CalibratedAffineHom P1P1Chart P1P1Chart where
  base := fun x => x + dFlatV0
  Vsrc := dFlatUY
  Vtgt := dFlatUY
  f := fun p => (p.1, dFlatShiftContact dFlatV0 p.1 p.2)
  fInv := fun p => (p.1, dFlatShiftContact (-dFlatV0) p.1 p.2)
  unit := dFlatCY
  shift := fun σ τ y => dFlatA σ τ y + dFlatTau dFlatV0 false false (0, 0) τ

private def dFlatRealAffHom : CalibratedAffineHom P1P1Chart P1P1Chart where
  base := id
  Vsrc := dFlatUY
  Vtgt := dFlatUY
  f := fun p => ((p.1.2, p.1.1), dFlatSwapContact p.2)
  fInv := fun p => ((p.1.2, p.1.1), dFlatSwapContact p.2)
  unit := fun σ τ y => dFlatCY σ (τ.2, τ.1) y
  shift := fun σ τ y => dFlatA σ (τ.2, τ.1) y

private def dFlatPhiPhase (σ τ : P1P1Chart) : F1PhasePt → F1PhasePt :=
  f1ContactSymplect (dFlatPhiY σ τ) (dFlatCY σ τ)

private def dFlatPhaseDom (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector |
    (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
    (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}

private def dFlatSwapM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private def dFlatSwapA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

private def dFlatStraightPhase (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + dFlatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - dFlatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - dFlatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private def dFlatPhase1 (a : Bool) : ℂ := if a then Complex.I else 1
private def dFlatPhase2 (b : Bool) : ℂ := if b then -Complex.I else 1

private def dFlatRootZero (σ τ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  (if σ.1 = τ.1 then 1 else (dFlatPhase1 σ.1 / dFlatPhase1 τ.1) * (q.1)⁻¹) *
  (if σ.2 = τ.2 then 1 else (dFlatPhase2 σ.2 / dFlatPhase2 τ.2) * (q.2)⁻¹)

private def dFlatRootSec (σ τ : P1P1Chart) : OpModSec :=
  fun d q _ => if d = 0 then dFlatRootZero σ τ q else 0

private abbrev dFlatO3Op (i j k : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ dFlatOY i j ∧
    dFlatPhiY i j (f1PhaseToContact q) ∈ dFlatOY j k ∧
    f1PhaseToContact q ∈ dFlatOY i k}

private lemma d_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma d_f1PhaseToContact_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma d_f1ConicSector_open : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)

private lemma d_flatCY_ne_zero {σ τ : P1P1Chart} {y : P9Pt} (hy : y ∈ dFlatOY σ τ) :
    dFlatCY σ τ y ≠ 0 := by
  simp only [dFlatCY]
  refine mul_ne_zero ?_ ?_
  · split_ifs with h1; · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.1 h1; rw [h, norm_zero] at this; linarith
  · split_ifs with h2; · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.2 h2; rw [h, norm_zero] at this; linarith

private lemma d_flatPhiPhase_mem_conic {σ τ : P1P1Chart} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ dFlatOY σ τ) :
    dFlatPhiPhase σ τ q ∈ f1ConicSector :=
  mul_ne_zero (inv_ne_zero (d_flatCY_ne_zero hq.2)) hq.1

private lemma d_f1PhaseToContact_flatPhiPhase {σ τ : P1P1Chart} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ dFlatOY σ τ) :
    f1PhaseToContact (dFlatPhiPhase σ τ q) = dFlatPhiY σ τ (f1PhaseToContact q) :=
  d_f1PhaseToContact_contactToPhase _ (d_flatPhiPhase_mem_conic hq)

private lemma d_flatPhiPhase_hom {σ τ : P1P1Chart} {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    dFlatPhiPhase σ τ (q.1, c • q.2) = ((dFlatPhiPhase σ τ q).1, c • (dFlatPhiPhase σ τ q).2) := by
  simp only [dFlatPhiPhase, f1ContactSymplect, d_f1PhaseToContact_smul hc, f1ContactToPhase,
    Pi.smul_apply, smul_eq_mul]
  ext i <;> fin_cases i <;> simp <;> ring

private lemma d_p1p1Coord_comp (σ τ υ : P1P1Chart) {q : ℂ × ℂ} :
    p1p1Coord τ υ (p1p1Coord σ τ q) = p1p1Coord σ υ q := by
  have hf : ∀ (a b c : Bool) (z : ℂ), p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z :=
    fun a b c z => by cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  exact Prod.ext (hf σ.1 τ.1 υ.1 q.1) (hf σ.2 τ.2 υ.2 q.2)

private lemma d_flatSwapM_mul_self : dFlatSwapM * dFlatSwapM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dFlatSwapM, Matrix.mul_apply, Fin.sum_univ_three]

private lemma d_flatSwapM_inv : dFlatSwapM⁻¹ = dFlatSwapM := by
  have hdet : IsUnit dFlatSwapM.det := by
    have : dFlatSwapM.det = -1 := by
      simp [dFlatSwapM, Matrix.det_fin_three]
    rw [this]; exact isUnit_one.neg
  exact Matrix.inv_eq_right_inv d_flatSwapM_mul_self

private lemma d_flatSwapM_transpose : dFlatSwapM.transpose = dFlatSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dFlatSwapM]

private lemma d_h4LinearBasePhase_swap (q : F1PhasePt) :
    h4LinearBasePhase dFlatSwapM q = (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) := by
  simp only [h4LinearBasePhase, d_flatSwapM_inv, d_flatSwapM_transpose]
  ext i <;> fin_cases i <;> simp [dFlatSwapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma d_h4LinearBaseOp_swap_apply (P : F1ZSym) (d : ℤ) (y p : F1Coord) :
    h4LinearBaseOp dFlatSwapM P d y p = P d ![y 0, y 2, y 1] ![p 0, p 2, p 1] := by
  have h1 : dFlatSwapM.mulVec y = ![y 0, y 2, y 1] := by
    ext i; fin_cases i <;> simp [dFlatSwapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : dFlatSwapM⁻¹.transpose.mulVec p = ![p 0, p 2, p 1] := by
    rw [d_flatSwapM_inv, d_flatSwapM_transpose]
    ext i; fin_cases i <;> simp [dFlatSwapM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [h4LinearBaseOp, h1, h2]

private lemma d_h4LinearBaseOp_swap_invol (P : F1ZSym) :
    h4LinearBaseOp dFlatSwapM (h4LinearBaseOp dFlatSwapM P) = P := by
  funext d y p
  rw [d_h4LinearBaseOp_swap_apply, d_h4LinearBaseOp_swap_apply]
  congr 1 <;> (ext i; fin_cases i <;> rfl)

private lemma d_flatSwapA_det : dFlatSwapA.det ≠ 0 := by
  simp [dFlatSwapA, Matrix.det_fin_two]

private lemma d_flatSwapA_mulVec (q : H3ModQ) : dFlatSwapA.mulVec q = ![q 1, q 0] := by
  ext i; fin_cases i <;> simp [dFlatSwapA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma d_flatSwapM_block :
    Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, dFlatSwapA 0 0, dFlatSwapA 0 1],
      ![0, dFlatSwapA 1 0, dFlatSwapA 1 1]] = dFlatSwapM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dFlatSwapA, dFlatSwapM]

private lemma d_h3Tube_open_conic {V : Set H3ModQ} {rZ rTh : ℝ} (hVo : IsOpen V) :
    IsOpen (h3Tube V rZ rTh) ∧ f1IsConic (h3Tube V rZ rTh) := by
  have hBaseCont : Continuous h3BaseQ := continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hDiv1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) f1ConicSector :=
    (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)).norm
  have hDiv2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) f1ConicSector :=
    (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)).norm
  have hOpen1 : IsOpen (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) :=
    hDiv1.isOpen_inter_preimage d_f1ConicSector_open isOpen_Iio
  have hOpen2 : IsOpen (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh}) :=
    hDiv2.isOpen_inter_preimage d_f1ConicSector_open isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ((f1ConicSector ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) ∩
       (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh})) ∩
      (h3BaseQ ⁻¹' V ∩ {q : F1PhasePt | ‖q.1 0‖ < rZ}) := by
    ext q; simp [h3Tube]; tauto
  refine ⟨?_, fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2⟩⟩
  rw [hEq]
  exact (hOpen1.inter hOpen2).inter
    ((hVo.preimage hBaseCont).inter
      (isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const))

/-! ### Section 2: Unitary Cocycle Twist Witness `flatTwistU` (Clause 3b) -/

private def dPureP0Sym (c : ℕ → ℂ) : F1ZSym :=
  f1OfDrop 0 (fun r _ p => c r * (p 0) ^ (-(r : ℤ)))

private def dFlatTwistU : F1ZSym :=
  dPureP0Sym (fun r => ((r.factorial : ℂ))⁻¹)

private def dFlatTwistUAdj : F1ZSym :=
  dPureP0Sym (fun r => (-1 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹)

private def dFlatTwistW (i j : P1P1Chart) : F1ZSym :=
  if i = (false, false) ∧ j = (true, false) then dFlatTwistU else f1ZOne

private lemma d_iter_zero {X : Type*} {D : (X → ℂ) → (X → ℂ)}
    (hD0 : D (fun _ => 0) = fun _ => 0) (n : ℕ) :
    D^[n] (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hD0]

private lemma d_f1DY_of_pOnly (g : F1Coord → ℂ) (i : Fin 3) :
    f1DY i (fun w : F1PhasePt => g w.2) = fun _ => 0 := by
  funext w
  -- Compute directly via `f1DY` = fderiv along `(Pi.single i 1, 0)`: `g (w.2)` is constant in `w.1`!
  unfold f1DY
  by_cases hdiff : DifferentiableAt ℂ (fun z : F1PhasePt => g z.2) w
  · have hcomp : HasFDerivAt (fun s : ℂ => g (w.1 + s • Pi.single i 1, w.2).2)
        ((fderiv ℂ (fun z : F1PhasePt => g z.2) w).comp
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1, (0 : F1Coord)))) 0 := by
      have hline : HasFDerivAt (fun s : ℂ => (w.1 + s • Pi.single i 1, w.2))
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1, (0 : F1Coord))) 0 := by
        have h1 : HasFDerivAt (fun s : ℂ => (w.1, w.2) + s • (Pi.single i 1, (0 : F1Coord)))
            ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1, (0 : F1Coord))) 0 := by
          simpa using ((hasFDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1, (0 : F1Coord))).const_add (w.1, w.2)
        have heq : (fun s : ℂ => (w.1 + s • Pi.single i 1, w.2)) =
            (fun s : ℂ => (w.1, w.2) + s • (Pi.single i 1, (0 : F1Coord))) := by
          funext s; exact Prod.ext rfl (by simp)
        rw [heq]; exact h1
      have hw0 : (w.1 + (0 : ℂ) • Pi.single i 1, w.2) = w := Prod.ext (by simp) rfl
      have hdiff' : HasFDerivAt (fun z : F1PhasePt => g z.2)
          (fderiv ℂ (fun z : F1PhasePt => g z.2) w) (w.1 + (0 : ℂ) • Pi.single i 1, w.2) :=
        hw0.symm ▸ hdiff.hasFDerivAt
      exact hdiff'.comp (0 : ℂ) hline
    have hconst : HasFDerivAt (fun s : ℂ => g (w.1 + s • Pi.single i 1, w.2).2) (0 : ℂ →L[ℂ] ℂ) 0 :=
      hasFDerivAt_const (𝕜 := ℂ) (g w.2) (0 : ℂ)
    have heq := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) (hcomp.unique hconst)
    simpa using heq
  · simp [fderiv_zero_of_not_differentiableAt hdiff]

private lemma d_f1IterY_of_pOnly (g : F1Coord → ℂ) (α : Fin 3 → ℕ)
    (hα : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0) :
    f1IterY α (fun w : F1PhasePt => g w.2) = fun _ => 0 := by
  have hDY0 : ∀ i : Fin 3, f1DY i (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun i => by
    funext w; simp [f1DY]
  have hkill : ∀ (i : Fin 3) (n : ℕ), n ≠ 0 →
      (f1DY i)^[n] (fun w : F1PhasePt => g w.2) = fun _ => 0 := fun i n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Function.iterate_succ_apply, d_f1DY_of_pOnly, d_iter_zero (hDY0 i)]
  unfold f1IterY
  rcases hα with h0 | h1 | h2
  · rw [hkill 0 (α 0) h0, d_iter_zero (hDY0 1), d_iter_zero (hDY0 2)]
  · by_cases ha0 : α 0 = 0
    · rw [ha0, Function.iterate_zero, id_eq, hkill 1 (α 1) h1, d_iter_zero (hDY0 2)]
    · rw [hkill 0 (α 0) ha0, d_iter_zero (hDY0 1), d_iter_zero (hDY0 2)]
  · by_cases ha0 : α 0 = 0
    · by_cases ha1 : α 1 = 0
      · rw [ha0, ha1, Function.iterate_zero, id_eq, Function.iterate_zero, id_eq, hkill 2 (α 2) h2]
      · rw [ha0, Function.iterate_zero, id_eq, hkill 1 (α 1) ha1, d_iter_zero (hDY0 2)]
    · rw [hkill 0 (α 0) ha0, d_iter_zero (hDY0 1), d_iter_zero (hDY0 2)]

private lemma d_f1ZAdjoint_pureP0 (c : ℕ → ℂ) :
    f1ZAdjoint 0 (dPureP0Sym c) = dPureP0Sym (fun r => (-1 : ℂ) ^ r * c r) := by
  funext d y p
  simp only [f1ZAdjoint, dPureP0Sym, f1OfDrop]
  split_ifs with hd
  · set k : ℕ := (0 - d).toNat
    simp only [f1DropAdjoint]
    have hsum : ∀ r ∈ Finset.range (k + 1),
        f1MultiSum (k - r) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => c r * p 0 ^ (-(r : ℤ)))) r))) (y, p)) =
        if r = k then (-1 : ℂ) ^ k * c k * p 0 ^ (-(k : ℤ)) else 0 := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hneg : f1NegMom (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => c r * p 0 ^ (-(r : ℤ)))) r) =
          fun w : F1PhasePt => ((-1 : ℂ) ^ r * c r * w.2 0 ^ (-(r : ℤ))) := by
        funext w
        simp only [f1NegMom, f1Piece, f1ToDrop, f1OfDrop, zero_sub, neg_nonpos, Nat.cast_nonneg,
          ↓reduceIte, neg_neg, Int.toNat_natCast, Pi.neg_apply, zpow_neg, zpow_natCast]
        rw [neg_eq_neg_one_mul (w.2 0), mul_pow, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
        ring
      rw [hneg]
      by_cases hreq : r = k
      · subst hreq
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
      · simp only [hreq, ↓reduceIte, f1MultiSum]
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have hle : a0 + a1 ≤ k - r := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; omega
        set a2 := k - r - a0 - a1
        have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by omega
        have hkill : f1IterY ![a0, a1, a2] (fun w : F1PhasePt => (-1 : ℂ) ^ r * c r * w.2 0 ^ (-(r : ℤ))) =
            fun _ => 0 :=
          d_f1IterY_of_pOnly (fun p' => (-1 : ℂ) ^ r * c r * p' 0 ^ (-(r : ℤ))) ![a0, a1, a2] (by simpa using hne)
        have hP0 : ∀ α, f1IterP α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun α => by
          unfold f1IterP
          rw [d_iter_zero (by funext w; simp [f1DP]), d_iter_zero (by funext w; simp [f1DP]),
            d_iter_zero (by funext w; simp [f1DP])]
        rw [hkill, hP0]; simp
    rw [Finset.sum_congr rfl hsum]
    simp [Finset.mem_range]
  · rfl

private lemma d_f1ZProd_pureP0 (a b : ℕ → ℂ) :
    f1ZProd 0 0 (dPureP0Sym a) (dPureP0Sym b) =
      dPureP0Sym (fun k => ∑ r ∈ Finset.range (k + 1), a r * b (k - r)) := by
  funext d y p
  simp only [f1ZProd, dPureP0Sym, f1OfDrop, add_zero]
  split_ifs with hd
  · set k : ℕ := (0 - d).toNat
    simp only [f1DropProd]
    have hsum : ∀ r ∈ Finset.range (k + 1),
        (∑ s ∈ Finset.range (k + 1 - r),
          f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => a r * p 0 ^ (-(r : ℤ)))) r) (y, p) *
              f1IterY α (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => b r * p 0 ^ (-(r : ℤ)))) s) (y, p)) =
        a r * b (k - r) * p 0 ^ (-(k : ℤ)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hterm : ∀ s ∈ Finset.range (k + 1 - r),
          (f1MultiSum (k - r - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => a r * p 0 ^ (-(r : ℤ)))) r) (y, p) *
              f1IterY α (f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => b r * p 0 ^ (-(r : ℤ)))) s) (y, p)) =
          if s = k - r then a r * b (k - r) * p 0 ^ (-(k : ℤ)) else 0 := by
        intro s hs
        have hsk : r + s ≤ k := by have := Finset.mem_range.mp hs; omega
        have hBp : f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => b r * p 0 ^ (-(r : ℤ)))) s =
            fun w : F1PhasePt => b s * w.2 0 ^ (-(s : ℤ)) := by
          funext w
          simp only [f1Piece, f1ToDrop, f1OfDrop, zero_sub, neg_nonpos, Nat.cast_nonneg,
            ↓reduceIte, neg_neg, Int.toNat_natCast]
        have hAp : f1Piece (f1ToDrop 0 (f1OfDrop 0 fun r _ p => a r * p 0 ^ (-(r : ℤ)))) r =
            fun w : F1PhasePt => a r * w.2 0 ^ (-(r : ℤ)) := by
          funext w
          simp only [f1Piece, f1ToDrop, f1OfDrop, zero_sub, neg_nonpos, Nat.cast_nonneg,
            ↓reduceIte, neg_neg, Int.toNat_natCast]
        rw [hAp, hBp]
        by_cases hseq : s = k - r
        · subst hseq
          have hsub0 : k - r - (k - r) = 0 := Nat.sub_self _
          rw [hsub0]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
          by_cases hp0 : p 0 = 0
          · cases r with
            | zero => simp [mul_assoc]
            | succ r' =>
                have hk0 : k ≠ 0 := by omega
                simp [hp0, hk0]
          · calc a r * (p 0 ^ r)⁻¹ * (b (k - r) * (p 0 ^ (k - r))⁻¹)
                = a r * b (k - r) * (p 0 ^ r * p 0 ^ (k - r))⁻¹ := by rw [mul_inv]; ring
              _ = a r * b (k - r) * (p 0 ^ (r + (k - r)))⁻¹ := by rw [← pow_add]
              _ = a r * b (k - r) * (p 0 ^ k)⁻¹ := by rw [Nat.add_sub_of_le hrk]
        · simp only [hseq, ↓reduceIte, f1MultiSum]
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have hle : a0 + a1 ≤ k - r - s := by
            have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; omega
          set a2 := k - r - s - a0 - a1
          have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by omega
          rw [d_f1IterY_of_pOnly (fun p' => b s * p' 0 ^ (-(s : ℤ))) ![a0, a1, a2] (by simpa using hne)]
          simp
      rw [Finset.sum_congr rfl hterm]
      have hmem : k - r ∈ Finset.range (k + 1 - r) := Finset.mem_range.mpr (by omega)
      simp [hmem]
    rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul]
  · rfl

private lemma d_flatTwistU_spec (D : Set F1PhasePt) (hDo : IsOpen D) (hDc : f1IsConic D)
    (hDs : D ⊆ f1ConicSector) :
    f1ZIsAnalytic 0 D dFlatTwistU ∧
    f1FirstUnitClass D dFlatTwistU ∧
    f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 dFlatTwistU) dFlatTwistU) f1ZOne ∧
    f1ZEqOn D (f1ZProd 0 0 dFlatTwistU (f1ZAdjoint 0 dFlatTwistU)) f1ZOne := by
  have hAna : f1ZIsAnalytic 0 D dFlatTwistU := by
    refine ⟨fun d hd _ _ => by simp [dFlatTwistU, dPureP0Sym, f1OfDrop, show ¬ d ≤ 0 by omega],
      hDo, hDc, fun r => ?_, fun K hK hKs => ?_⟩
    · have hpeq : f1Piece (f1ToDrop 0 dFlatTwistU) r =
          fun w : F1PhasePt => ((r.factorial : ℂ))⁻¹ * ((w.2 0)⁻¹) ^ r := by
        funext w
        simp [f1Piece, f1ToDrop, dFlatTwistU, dPureP0Sym, f1OfDrop, zpow_neg, zpow_natCast, inv_pow]
      rw [hpeq]
      refine ⟨fun q hq => analyticAt_const.mul
        (((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q).inv (hDs hq)).pow r),
        fun q hq c hc => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, zero_sub, zpow_neg, zpow_natCast, inv_pow,
        mul_inv, mul_pow]
      ring
    · have hcont : ContinuousOn (fun q : F1PhasePt => (q.2 0)⁻¹) K :=
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn.inv₀ fun q hq => hDs (hKs hq)
      obtain ⟨A0, hA0⟩ := hK.exists_bound_of_continuousOn hcont
      refine ⟨1, max A0 1, zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r q hq => ?_⟩
      have hval : f1ToDrop 0 dFlatTwistU r q.1 q.2 = ((r.factorial : ℂ))⁻¹ * ((q.2 0)⁻¹) ^ r := by
        simp [f1ToDrop, dFlatTwistU, dPureP0Sym, f1OfDrop, zpow_neg, zpow_natCast, inv_pow]
      rw [hval, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hrf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hrf_inv : ((r.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrf
      have hpow : ‖(q.2 0)⁻¹‖ ^ r ≤ (max A0 1) ^ r :=
        pow_le_pow_left₀ (norm_nonneg _) (le_trans (hA0 q hq) (le_max_left _ _)) r
      have hApos : 0 ≤ (max A0 1) ^ r := pow_nonneg (le_trans zero_le_one (le_max_right _ _)) r
      calc ((r.factorial : ℝ))⁻¹ * ‖(q.2 0)⁻¹‖ ^ r
          ≤ 1 * (max A0 1) ^ r := mul_le_mul hrf_inv hpow (pow_nonneg (norm_nonneg _) r) zero_le_one
        _ ≤ 1 * (max A0 1) ^ r * (r.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hrf
  have hBinom : ∀ k : ℕ,
      (∑ r ∈ Finset.range (k + 1), (-1 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹ * (((k - r).factorial : ℂ))⁻¹) =
        if k = 0 then 1 else 0 := by
    intro k
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hchoose : ∀ r ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ r * ((r.factorial : ℂ))⁻¹ * (((k - r).factorial : ℂ))⁻¹ =
          ((k.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ r * (1 : ℂ) ^ (k - r) * (k.choose r : ℂ)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hfkr : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      have hch : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
      rw [one_pow, mul_one]
      field_simp [hfk, hfr, hfkr]
      rw [← hch]; ring
    rw [Finset.sum_congr rfl hchoose, ← Finset.mul_sum, ← add_pow (-1 : ℂ) (1 : ℂ) k, neg_add_cancel]
    cases k with
    | zero => simp
    | succ k' => simp
  have hBinom' : ∀ k : ℕ,
      (∑ r ∈ Finset.range (k + 1), ((r.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ (k - r) * (((k - r).factorial : ℂ))⁻¹)) =
        if k = 0 then 1 else 0 := by
    intro k
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hchoose : ∀ r ∈ Finset.range (k + 1),
        ((r.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ (k - r) * (((k - r).factorial : ℂ))⁻¹) =
          ((k.factorial : ℂ))⁻¹ * ((1 : ℂ) ^ r * (-1 : ℂ) ^ (k - r) * (k.choose r : ℂ)) := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hfkr : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      have hch : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
      rw [one_pow, one_mul]
      field_simp [hfk, hfr, hfkr]
      rw [← hch]; ring
    rw [Finset.sum_congr rfl hchoose, ← Finset.mul_sum, ← add_pow (1 : ℂ) (-1 : ℂ) k, add_neg_cancel]
    cases k with
    | zero => simp
    | succ k' => simp
  refine ⟨hAna,
    ⟨hAna.1, fun _ _ => by simp [dFlatTwistU, dPureP0Sym, f1OfDrop]⟩,
    fun d q _ => ?_, fun d q _ => ?_⟩
  · simp only [dFlatTwistU]
    rw [d_f1ZAdjoint_pureP0, d_f1ZProd_pureP0]
    simp only [dPureP0Sym, f1ZOne, f1OfDrop, f1DropOne]
    by_cases hd : d ≤ 0
    · simp only [hd, ↓reduceIte]
      rw [hBinom]
      by_cases hk : (0 - d).toNat = 0
      · simp only [hk, ↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      · simp only [hk, ↓reduceIte, zero_mul]
    · simp only [hd, ↓reduceIte]
  · simp only [dFlatTwistU]
    rw [d_f1ZAdjoint_pureP0, d_f1ZProd_pureP0]
    simp only [dPureP0Sym, f1ZOne, f1OfDrop, f1DropOne]
    by_cases hd : d ≤ 0
    · simp only [hd, ↓reduceIte]
      rw [hBinom']
      by_cases hk : (0 - d).toNat = 0
      · simp only [hk, ↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      · simp only [hk, ↓reduceIte, zero_mul]
    · simp only [hd, ↓reduceIte]

/-! ### Section 3: Pure Antilinear Conjugation Commutation with `h3Act` & `h4GermStdModAct` -/

private def dH3ModConjPure (f : H3ModForm) : H3ModForm :=
  fun r q t => star (f r (conjVec q) (star t))

private lemma d_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  ext k; simp [conjVec]

private lemma d_conjVec_norm {n : ℕ} (v : Fin n → ℂ) : ‖conjVec v‖ = ‖v‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma d_conjPhase_fderiv {g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hg : DifferentiableAt ℂ g (conjVec q.1, conjVec q.2)) (v : F1PhasePt) :
    fderiv ℂ (fun w : F1PhasePt => star (g (conjVec w.1, conjVec w.2))) q v =
      star (fderiv ℂ g (conjVec q.1, conjVec q.2) (conjVec v.1, conjVec v.2)) := by
  set L0 := fderiv ℂ g (conjVec q.1, conjVec q.2)
  let L : F1PhasePt →L[ℂ] ℂ :=
    { toFun := fun u => star (L0 (conjVec u.1, conjVec u.2))
      map_add' := fun u1 u2 => by
        have h : (conjVec (u1 + u2).1, conjVec (u1 + u2).2) =
            (conjVec u1.1, conjVec u1.2) + (conjVec u2.1, conjVec u2.2) := by
          ext k <;> simp [conjVec]
        rw [h, L0.map_add, star_add]
      map_smul' := fun c u => by
        have h : (conjVec (c • u).1, conjVec (c • u).2) =
            star c • (conjVec u.1, conjVec u.2) := by
          ext k <;> simp [conjVec]
        rw [h, L0.map_smul, smul_eq_mul, star_mul', star_star]; rfl
      cont := by
        have hc : Continuous (fun u : F1PhasePt => (conjVec u.1, conjVec u.2)) :=
          (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_fst)).prodMk
            (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_snd))
        exact Complex.continuous_conj.comp (L0.continuous.comp hc) }
  have hfd : HasFDerivAt (fun w : F1PhasePt => star (g (conjVec w.1, conjVec w.2))) L q := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hg0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt)
    have hc0 : Tendsto (fun h : F1PhasePt => (conjVec h.1, conjVec h.2)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : F1PhasePt => (conjVec u.1, conjVec u.2)) :=
        (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_fst)).prodMk
          (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_snd))
      have h0 : (conjVec (0 : F1Coord), conjVec (0 : F1Coord)) = 0 := by ext k <;> simp [conjVec]
      simpa [h0] using hc.tendsto (0 : F1PhasePt)
    have hcomp := hg0.comp_tendsto hc0
    rw [Asymptotics.isLittleO_iff] at hcomp ⊢
    intro c hc
    filter_upwards [hcomp hc] with h hh
    have h1 : (conjVec (q + h).1, conjVec (q + h).2) =
        (conjVec q.1, conjVec q.2) + (conjVec h.1, conjVec h.2) := by
      ext k <;> simp [conjVec]
    have hn : ‖(conjVec h.1, conjVec h.2)‖ = ‖h‖ := by
      simp [Prod.norm_def, d_conjVec_norm]
    have hsub : star (g (conjVec (q + h).1, conjVec (q + h).2)) -
        star (g (conjVec q.1, conjVec q.2)) - L h =
        star (g ((conjVec q.1, conjVec q.2) + (conjVec h.1, conjVec h.2)) -
          g (conjVec q.1, conjVec q.2) - L0 (conjVec h.1, conjVec h.2)) := by
      simp only [h1, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, star_sub]
    rw [hsub, norm_star, ← hn]; exact hh
  rw [hfd.fderiv]; rfl

private lemma d_conjH3_fderiv {g : H3ModPt → ℂ} {qt : H3ModPt}
    (hg : DifferentiableAt ℂ g (conjVec qt.1, star qt.2)) (v : H3ModPt) :
    fderiv ℂ (fun w : H3ModPt => star (g (conjVec w.1, star w.2))) qt v =
      star (fderiv ℂ g (conjVec qt.1, star qt.2) (conjVec v.1, star v.2)) := by
  set L0 := fderiv ℂ g (conjVec qt.1, star qt.2)
  let L : H3ModPt →L[ℂ] ℂ :=
    { toFun := fun u => star (L0 (conjVec u.1, star u.2))
      map_add' := fun u1 u2 => by
        have h : (conjVec (u1 + u2).1, star (u1 + u2).2) =
            (conjVec u1.1, star u1.2) + (conjVec u2.1, star u2.2) :=
          Prod.ext (by ext k; simp [conjVec]) (by simp)
        rw [h, L0.map_add, star_add]
      map_smul' := fun c u => by
        have h : (conjVec (c • u).1, star (c • u).2) =
            star c • (conjVec u.1, star u.2) :=
          Prod.ext (by ext k; simp [conjVec]) (by simp)
        rw [h, L0.map_smul, smul_eq_mul, star_mul', star_star]; rfl
      cont := by
        have hc : Continuous (fun u : H3ModPt => (conjVec u.1, star u.2)) :=
          (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_fst)).prodMk
            (Complex.continuous_conj.comp continuous_snd)
        exact Complex.continuous_conj.comp (L0.continuous.comp hc) }
  have hfd : HasFDerivAt (fun w : H3ModPt => star (g (conjVec w.1, star w.2))) L qt := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hg0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt)
    have hc0 : Tendsto (fun h : H3ModPt => (conjVec h.1, star h.2)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : H3ModPt => (conjVec u.1, star u.2)) :=
        (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_fst)).prodMk
          (Complex.continuous_conj.comp continuous_snd)
      have h0 : (conjVec (0 : H3ModPt).1, star (0 : H3ModPt).2) = (0 : H3ModPt) :=
        Prod.ext (by ext k; simp [conjVec]) (by simp)
      have ht := hc.tendsto (0 : H3ModPt)
      rw [h0] at ht
      exact ht
    have hcomp := hg0.comp_tendsto hc0
    rw [Asymptotics.isLittleO_iff] at hcomp ⊢
    intro c hc
    filter_upwards [hcomp hc] with h hh
    have h1 : (conjVec (qt + h).1, star (qt + h).2) =
        (conjVec qt.1, star qt.2) + (conjVec h.1, star h.2) :=
      Prod.ext (by ext k; simp [conjVec]) (by simp)
    have hn : ‖(conjVec h.1, star h.2)‖ = ‖h‖ := by
      simp [Prod.norm_def, d_conjVec_norm]
    have hsub : star (g (conjVec (qt + h).1, star (qt + h).2)) -
        star (g (conjVec qt.1, star qt.2)) - L h =
        star (g ((conjVec qt.1, star qt.2) + (conjVec h.1, star h.2)) -
          g (conjVec qt.1, star qt.2) - L0 (conjVec h.1, star h.2)) := by
      simp only [h1, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, star_sub]
    rw [hsub, norm_star, ← hn]; exact hh
  rw [hfd.fderiv]; rfl

private lemma d_conj_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E → E) (hJ_add : ∀ x y, J (x + y) = J x + J y)
    (hJ_smul : ∀ (c : ℂ) x, J (c • x) = star c • J x) (hJ_norm : ∀ x, ‖J x‖ = ‖x‖)
    {g : E → ℂ} {q : E} (hg : AnalyticAt ℂ g (J q)) :
    AnalyticAt ℂ (fun w : E => star (g (J w))) q := by
  rcases hg with ⟨p, r, hp⟩
  let conjCMM : ∀ {n : ℕ}, ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ →
      ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ := fun M =>
    MultilinearMap.mkContinuous
      { toFun := fun v => star (M (fun i => J (v i)))
        map_update_add' := fun v i x y => by
          have h : (fun k => J (Function.update v i (x + y) k)) =
              Function.update (fun k => J (v k)) i (J x + J y) := by
            funext k; by_cases hk : k = i <;> simp [hk, hJ_add]
          have hx : (fun k => J (Function.update v i x k)) =
              Function.update (fun k => J (v k)) i (J x) := by
            funext k; by_cases hk : k = i <;> simp [hk]
          have hy : (fun k => J (Function.update v i y k)) =
              Function.update (fun k => J (v k)) i (J y) := by
            funext k; by_cases hk : k = i <;> simp [hk]
          rw [h, hx, hy, M.map_update_add, star_add]
        map_update_smul' := fun v i c x => by
          have h : (fun k => J (Function.update v i (c • x) k)) =
              Function.update (fun k => J (v k)) i (star c • J x) := by
            funext k; by_cases hk : k = i <;> simp [hk, hJ_smul]
          have hx : (fun k => J (Function.update v i x k)) =
              Function.update (fun k => J (v k)) i (J x) := by
            funext k; by_cases hk : k = i <;> simp [hk]
          rw [h, hx, M.map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
      ‖M‖
      (fun v => by
        simp only [MultilinearMap.coe_mk, norm_star]
        simpa only [hJ_norm] using M.le_opNorm (fun i => J (v i)))
  let pbar : FormalMultilinearSeries ℂ E ℂ := fun n => conjCMM (p n)
  refine ⟨pbar, r, hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n =>
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _), hp.r_pos, fun {y} hy => ?_⟩
  have hy' : J y ∈ Metric.eball (0 : E) r := by
    have he : ‖J y‖ₑ = ‖y‖ₑ := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
      exact congrArg ENNReal.ofNNReal (Subtype.ext (hJ_norm y))
    simpa [Metric.mem_eball, edist_zero_right, he] using hy
  have hstar := (hp.hasSum hy').map (starAddEquiv : ℂ ≃+ ℂ) Complex.continuous_conj
  rw [hJ_add]
  exact hstar

private lemma d_conjPhase_analyticAt {g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hg : AnalyticAt ℂ g (conjVec q.1, conjVec q.2)) :
    AnalyticAt ℂ (fun w : F1PhasePt => star (g (conjVec w.1, conjVec w.2))) q :=
  d_conj_analyticAt (fun w : F1PhasePt => (conjVec w.1, conjVec w.2))
    (fun x y => by ext k <;> simp [conjVec])
    (fun c x => by ext k <;> simp [conjVec])
    (fun x => by simp [Prod.norm_def, d_conjVec_norm]) hg

private lemma d_conjH3_analyticAt {g : H3ModPt → ℂ} {qt : H3ModPt}
    (hg : AnalyticAt ℂ g (conjVec qt.1, star qt.2)) :
    AnalyticAt ℂ (fun w : H3ModPt => star (g (conjVec w.1, star w.2))) qt :=
  d_conj_analyticAt (fun w : H3ModPt => (conjVec w.1, star w.2))
    (fun x y => Prod.ext (by ext k; simp [conjVec]) (by simp))
    (fun c x => Prod.ext (by ext k; simp [conjVec]) (by simp))
    (fun x => by simp [Prod.norm_def, d_conjVec_norm]) hg

private lemma d_f1DP_conj_iter {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) (n : ℕ)
    {g : F1PhasePt → ℂ} (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ ((f1DP i)^[n] g) U ∧
    ∀ q ∈ f1ConjPhaseSet U,
      (f1DP i)^[n] (fun w => star (g (conjVec w.1, conjVec w.2))) q =
        star ((f1DP i)^[n] g (conjVec q.1, conjVec q.2)) := by
  induction n generalizing g with
  | zero => exact ⟨hg, fun _ _ => rfl⟩
  | succ k ih =>
      have h1_ana : AnalyticOnNhd ℂ (f1DP i g) U := fun z hz => by
        let ev : (F1PhasePt →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ ((0 : F1Coord), Pi.single i (1 : ℂ))
        exact (ev.analyticAt _).comp (hg z hz).fderiv
      have h1_eq : ∀ q ∈ f1ConjPhaseSet U,
          f1DP i (fun w => star (g (conjVec w.1, conjVec w.2))) q =
            star (f1DP i g (conjVec q.1, conjVec q.2)) := fun q hq => by
        have hsing : (conjVec (0 : F1Coord), conjVec (Pi.single i (1 : ℂ))) = (0, Pi.single i 1) :=
          Prod.ext (by ext j; simp [conjVec]) (by ext j; simp [conjVec, Pi.single_apply])
        simpa [f1DP, hsing] using d_conjPhase_fderiv (hg _ hq).differentiableAt (0, Pi.single i 1)
      have hconj_open : IsOpen (f1ConjPhaseSet U) := hUo.preimage
        ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
          (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd)))
      obtain ⟨hka, hke⟩ := ih h1_ana
      refine ⟨hka, fun q hq => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hloc : ∀ (m : ℕ) {f1 f2 : F1PhasePt → ℂ},
          (∀ z ∈ f1ConjPhaseSet U, f1 z = f2 z) →
          ∀ z ∈ f1ConjPhaseSet U, (f1DP i)^[m] f1 z = (f1DP i)^[m] f2 z := by
        intro m; induction m with
        | zero => intro f1 f2 heq z hz; exact heq z hz
        | succ m' ihm =>
            intro f1 f2 heq z hz
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hev : (f1DP i)^[m'] f1 =ᶠ[𝓝 z] (f1DP i)^[m'] f2 :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨f1ConjPhaseSet U, hconj_open.mem_nhds hz, ihm heq⟩
            simp [f1DP, hev.fderiv_eq]
      rw [hloc k h1_eq q hq]
      exact hke q hq

private lemma d_f1DY_conj_iter {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) (n : ℕ)
    {g : F1PhasePt → ℂ} (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ ((f1DY i)^[n] g) U ∧
    ∀ q ∈ f1ConjPhaseSet U,
      (f1DY i)^[n] (fun w => star (g (conjVec w.1, conjVec w.2))) q =
        star ((f1DY i)^[n] g (conjVec q.1, conjVec q.2)) := by
  induction n generalizing g with
  | zero => exact ⟨hg, fun _ _ => rfl⟩
  | succ k ih =>
      have h1_ana : AnalyticOnNhd ℂ (f1DY i g) U := fun z hz => by
        let ev : (F1PhasePt →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : F1Coord))
        exact (ev.analyticAt _).comp (hg z hz).fderiv
      have h1_eq : ∀ q ∈ f1ConjPhaseSet U,
          f1DY i (fun w => star (g (conjVec w.1, conjVec w.2))) q =
            star (f1DY i g (conjVec q.1, conjVec q.2)) := fun q hq => by
        have hsing : (conjVec (Pi.single i (1 : ℂ)), conjVec (0 : F1Coord)) = (Pi.single i 1, 0) :=
          Prod.ext (by ext j; simp [conjVec, Pi.single_apply]) (by ext j; simp [conjVec])
        simpa [f1DY, hsing] using d_conjPhase_fderiv (hg _ hq).differentiableAt (Pi.single i 1, 0)
      have hconj_open : IsOpen (f1ConjPhaseSet U) := hUo.preimage
        ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
          (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd)))
      obtain ⟨hka, hke⟩ := ih h1_ana
      refine ⟨hka, fun q hq => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hloc : ∀ (m : ℕ) {f1 f2 : F1PhasePt → ℂ},
          (∀ z ∈ f1ConjPhaseSet U, f1 z = f2 z) →
          ∀ z ∈ f1ConjPhaseSet U, (f1DY i)^[m] f1 z = (f1DY i)^[m] f2 z := by
        intro m; induction m with
        | zero => intro f1 f2 heq z hz; exact heq z hz
        | succ m' ihm =>
            intro f1 f2 heq z hz
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hev : (f1DY i)^[m'] f1 =ᶠ[𝓝 z] (f1DY i)^[m'] f2 :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨f1ConjPhaseSet U, hconj_open.mem_nhds hz, ihm heq⟩
            simp [f1DY, hev.fderiv_eq]
      rw [hloc k h1_eq q hq]
      exact hke q hq

private lemma d_h3ModDq_conj_iter {Ω : Set H3ModPt} (hΩo : IsOpen Ω) (i : Fin 2) (n : ℕ)
    {g : H3ModPt → ℂ} (hg : AnalyticOnNhd ℂ g Ω) :
    AnalyticOnNhd ℂ ((h3ModDq i)^[n] g) Ω ∧
    ∀ qt : H3ModPt, (conjVec qt.1, star qt.2) ∈ Ω →
      (h3ModDq i)^[n] (fun w => star (g (conjVec w.1, star w.2))) qt =
        star ((h3ModDq i)^[n] g (conjVec qt.1, star qt.2)) := by
  induction n generalizing g with
  | zero => exact ⟨hg, fun _ _ => rfl⟩
  | succ k ih =>
      have h1_ana : AnalyticOnNhd ℂ (h3ModDq i g) Ω := fun z hz => by
        let ev : (H3ModPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : ℂ))
        exact (ev.analyticAt _).comp (hg z hz).fderiv
      have h1_eq : ∀ qt : H3ModPt, (conjVec qt.1, star qt.2) ∈ Ω →
          h3ModDq i (fun w => star (g (conjVec w.1, star w.2))) qt =
            star (h3ModDq i g (conjVec qt.1, star qt.2)) := fun qt hqt => by
        have hsing : (conjVec (Pi.single i (1 : ℂ)), star (0 : ℂ)) = (Pi.single i 1, 0) :=
          Prod.ext (by ext j; simp [conjVec, Pi.single_apply]) (by simp)
        have hfd := d_conjH3_fderiv (hg _ hqt).differentiableAt (Pi.single i 1, 0)
        simp only [h3ModDq, hsing] at hfd ⊢
        exact hfd
      set Ωc : Set H3ModPt := {w | (conjVec w.1, star w.2) ∈ Ω}
      have hΩco : IsOpen Ωc := hΩo.preimage
        ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
          (Complex.continuous_conj.comp continuous_snd))
      obtain ⟨hka, hke⟩ := ih h1_ana
      refine ⟨hka, fun qt hqt => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hloc : ∀ (m : ℕ) {f1 f2 : H3ModPt → ℂ},
          (∀ z ∈ Ωc, f1 z = f2 z) → ∀ z ∈ Ωc, (h3ModDq i)^[m] f1 z = (h3ModDq i)^[m] f2 z := by
        intro m; induction m with
        | zero => intro f1 f2 heq z hz; exact heq z hz
        | succ m' ihm =>
            intro f1 f2 heq z hz
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hev : (h3ModDq i)^[m'] f1 =ᶠ[𝓝 z] (h3ModDq i)^[m'] f2 :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ωc, hΩco.mem_nhds hz, ihm heq⟩
            simp [h3ModDq, hev.fderiv_eq]
      rw [hloc k h1_eq qt hqt]
      exact hke qt hqt

private lemma d_h3WeylZ_conj_iter {Ω : Set H3ModPt} (hΩo : IsOpen Ω) (hΩt : ∀ qt ∈ Ω, qt.2 ≠ 0)
    (n : ℕ) {g : H3ModPt → ℂ} (hg : AnalyticOnNhd ℂ g Ω) :
    AnalyticOnNhd ℂ (h3WeylZ^[n] g) Ω ∧
    ∀ qt : H3ModPt, (conjVec qt.1, star qt.2) ∈ Ω →
      h3WeylZ^[n] (fun w => star (g (conjVec w.1, star w.2))) qt =
        star (h3WeylZ^[n] g (conjVec qt.1, star qt.2)) := by
  induction n generalizing g with
  | zero => exact ⟨hg, fun _ _ => rfl⟩
  | succ k ih =>
      have h1_ana : AnalyticOnNhd ℂ (h3WeylZ g) Ω := fun z hz => by
        have hdt : AnalyticAt ℂ (h3ModDt g) z :=
          ((ContinuousLinearMap.apply ℂ ℂ ((0 : H3ModQ), (1 : ℂ))).analyticAt _).comp (hg z hz).fderiv
        exact hdt.neg.add
          ((analyticAt_const.div (analyticAt_const.mul analyticAt_snd)
            (mul_ne_zero two_ne_zero (hΩt z hz))).mul (hg z hz))
      have h1_eq : ∀ qt : H3ModPt, (conjVec qt.1, star qt.2) ∈ Ω →
          h3WeylZ (fun w => star (g (conjVec w.1, star w.2))) qt =
            star (h3WeylZ g (conjVec qt.1, star qt.2)) := fun qt hqt => by
        have hsing : (conjVec (0 : H3ModQ), star (1 : ℂ)) = (0, 1) :=
          Prod.ext (by ext j; simp [conjVec]) (by simp)
        have hdt := d_conjH3_fderiv (hg _ hqt).differentiableAt (0, 1)
        have h2 : star (2 : ℂ) = 2 := by simp
        simp only [h3WeylZ, h3ModDt, hsing] at hdt ⊢
        rw [hdt]
        simp only [star_neg, star_add, star_mul', star_div₀, star_one, star_star, h2]
      set Ωc : Set H3ModPt := {w | (conjVec w.1, star w.2) ∈ Ω}
      have hΩco : IsOpen Ωc := hΩo.preimage
        ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
          (Complex.continuous_conj.comp continuous_snd))
      obtain ⟨hka, hke⟩ := ih h1_ana
      refine ⟨hka, fun qt hqt => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hloc : ∀ (m : ℕ) {f1 f2 : H3ModPt → ℂ},
          (∀ z ∈ Ωc, f1 z = f2 z) → ∀ z ∈ Ωc, h3WeylZ^[m] f1 z = h3WeylZ^[m] f2 z := by
        intro m; induction m with
        | zero => intro f1 f2 heq z hz; exact heq z hz
        | succ m' ihm =>
            intro f1 f2 heq z hz
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hev : h3WeylZ^[m'] f1 =ᶠ[𝓝 z] h3WeylZ^[m'] f2 :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ωc, hΩco.mem_nhds hz, ihm heq⟩
            have hval := ihm heq z hz
            simp [h3WeylZ, h3ModDt, hev.fderiv_eq, hval]
      rw [hloc k h1_eq qt hqt]
      exact hke qt hqt

private lemma d_h3Act_conjPure {V : Set H3ModQ} {rZ rTh : ℝ} (hVo : IsOpen V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh) (m d : ℤ) (P : F1ZSym) (f : H3ModForm)
    (hP : f1ZIsAnalytic m (h3Tube V rZ rTh) P)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    ∀ (r : ℕ) (q : H3ModQ) (t : ℂ), q ∈ V → t ≠ 0 →
      dH3ModConjPure (h3Act m (f1ZConj P) (dH3ModConjPure f)) r q t = h3Act m P f r q t := by
  intro r q t hq ht
  have hT_o : IsOpen (h3Tube V rZ rTh) := (d_h3Tube_open_conic hVo).1
  have hΩo : IsOpen (h3ConeDom V) := hf.1
  have hΩt : ∀ qt ∈ h3ConeDom V, qt.2 ≠ 0 := hf.2.2.1
  have hTc_eq : ∀ q' ∈ V, ((![0, conjVec q' 0, conjVec q' 1], ![1, 0, 0]) : F1PhasePt) ∈
      f1ConjPhaseSet (h3Tube V rZ rTh) := fun q' hq' => by
    have hpt : (conjVec (![0, conjVec q' 0, conjVec q' 1] : F1Coord), conjVec (![1, 0, 0] : F1Coord)) =
        (![0, q' 0, q' 1], ![1, 0, 0]) := by
      ext k <;> fin_cases k <;> simp [conjVec]
    change (conjVec _, conjVec _) ∈ h3Tube V rZ rTh
    rw [hpt]
    have hq'eq : (![q' 0, q' 1] : H3ModQ) = q' := by ext k; fin_cases k <;> rfl
    exact ⟨one_ne_zero, by simpa [h3BaseQ, hq'eq] using hq', by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
  have hTay : ∀ l h b0 b1 : ℕ,
      h3SymTaylorCoeff m (f1ZConj P) l h ![b0, b1] (conjVec q) =
        star (h3SymTaylorCoeff m P l h ![b0, b1] q) := by
    intro l h b0 b1
    have hpa : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (h3Tube V rZ rTh) := by
      have heq : f1ZPiece P (m - (l : ℤ)) = f1Piece (f1ToDrop m P) l := rfl
      rw [heq]; exact (hP.2.2.2.1 l).1
    have hp_conj : f1ZPiece (f1ZConj P) (m - (l : ℤ)) =
        fun w : F1PhasePt => star (f1ZPiece P (m - (l : ℤ)) (conjVec w.1, conjVec w.2)) := rfl
    obtain ⟨ha2, he2⟩ := d_f1DP_conj_iter hT_o 2 b1 hpa
    obtain ⟨ha1, he1⟩ := d_f1DP_conj_iter hT_o 1 b0 ha2
    obtain ⟨_, he0⟩ := d_f1DY_conj_iter hT_o 0 h ha1
    have hconj_open : IsOpen (f1ConjPhaseSet (h3Tube V rZ rTh)) := hT_o.preimage
      ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
        (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd)))
    have hlocDP : ∀ (i : Fin 3) (n : ℕ) {f1 f2 : F1PhasePt → ℂ},
        (∀ z ∈ f1ConjPhaseSet (h3Tube V rZ rTh), f1 z = f2 z) →
        ∀ z ∈ f1ConjPhaseSet (h3Tube V rZ rTh), (f1DP i)^[n] f1 z = (f1DP i)^[n] f2 z := by
      intro i n; induction n with
      | zero => intro f1 f2 heq z hz; exact heq z hz
      | succ n' ihn =>
          intro f1 f2 heq z hz
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hev : (f1DP i)^[n'] f1 =ᶠ[𝓝 z] (f1DP i)^[n'] f2 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hconj_open.mem_nhds hz, ihn heq⟩
          simp [f1DP, hev.fderiv_eq]
    have hlocDY : ∀ (i : Fin 3) (n : ℕ) {f1 f2 : F1PhasePt → ℂ},
        (∀ z ∈ f1ConjPhaseSet (h3Tube V rZ rTh), f1 z = f2 z) →
        ∀ z ∈ f1ConjPhaseSet (h3Tube V rZ rTh), (f1DY i)^[n] f1 z = (f1DY i)^[n] f2 z := by
      intro i n; induction n with
      | zero => intro f1 f2 heq z hz; exact heq z hz
      | succ n' ihn =>
          intro f1 f2 heq z hz
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hev : (f1DY i)^[n'] f1 =ᶠ[𝓝 z] (f1DY i)^[n'] f2 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hconj_open.mem_nhds hz, ihn heq⟩
          simp [f1DY, hev.fderiv_eq]
    unfold h3SymTaylorCoeff
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp_conj]
    have hz := hTc_eq q hq
    have hstep1 : ∀ z ∈ f1ConjPhaseSet (h3Tube V rZ rTh),
        (f1DP 1)^[b0] ((f1DP 2)^[b1] fun w => star (f1ZPiece P (m - ↑l) (conjVec w.1, conjVec w.2))) z =
          star ((f1DP 1)^[b0] ((f1DP 2)^[b1] (f1ZPiece P (m - ↑l))) (conjVec z.1, conjVec z.2)) := fun z hzm =>
      (hlocDP 1 b0 he2 z hzm).trans (he1 z hzm)
    have hstep2 := (hlocDY 0 h hstep1 _ hz).trans (he0 _ hz)
    have hpt : (conjVec (![0, conjVec q 0, conjVec q 1] : F1Coord), conjVec (![1, 0, 0] : F1Coord)) =
        (![0, q 0, q 1], ![1, 0, 0]) := by ext k <;> fin_cases k <;> simp [conjVec]
    rw [hstep2, hpt]
    simp [star_mul', star_inv₀]
  have hMod : ∀ (r0 l h b0 b1 : ℕ),
      h3WeylZ^[h] (fun qt => qt.2 ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
        h3ModIterQ ![b0, b1] (h3ModPiece (dH3ModConjPure f) r0) qt) (conjVec q, star t) =
      star (h3WeylZ^[h] (fun qt => qt.2 ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
        h3ModIterQ ![b0, b1] (h3ModPiece f r0) qt) (q, t)) := by
    intro r0 l h b0 b1
    have hfa : AnalyticOnNhd ℂ (h3ModPiece f r0) (h3ConeDom V) := (hf.2.2.2.1 r0).1
    obtain ⟨ha0, he0⟩ := d_h3ModDq_conj_iter hΩo 0 b0 hfa
    obtain ⟨ha1, he1⟩ := d_h3ModDq_conj_iter hΩo 1 b1 ha0
    have hmul_ana : AnalyticOnNhd ℂ (fun qt : H3ModPt =>
        qt.2 ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
          ((h3ModDq 1)^[b1] ((h3ModDq 0)^[b0] (h3ModPiece f r0))) qt) (h3ConeDom V) := fun z hz =>
      (analyticAt_snd.zpow (hΩt z hz)).mul (ha1 z hz)
    obtain ⟨_, heW⟩ := d_h3WeylZ_conj_iter hΩo hΩt h hmul_ana
    set Ωc : Set H3ModPt := {w | (conjVec w.1, star w.2) ∈ h3ConeDom V}
    have hΩco : IsOpen Ωc := hΩo.preimage
      ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
        (Complex.continuous_conj.comp continuous_snd))
    have hlocDq : ∀ (i : Fin 2) (n : ℕ) {f1 f2 : H3ModPt → ℂ},
        (∀ z ∈ Ωc, f1 z = f2 z) → ∀ z ∈ Ωc, (h3ModDq i)^[n] f1 z = (h3ModDq i)^[n] f2 z := by
      intro i n; induction n with
      | zero => intro f1 f2 heq z hz; exact heq z hz
      | succ n' ihn =>
          intro f1 f2 heq z hz
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hev : (h3ModDq i)^[n'] f1 =ᶠ[𝓝 z] (h3ModDq i)^[n'] f2 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ωc, hΩco.mem_nhds hz, ihn heq⟩
          simp [h3ModDq, hev.fderiv_eq]
    have hlocW : ∀ (n : ℕ) {f1 f2 : H3ModPt → ℂ},
        (∀ z ∈ Ωc, f1 z = f2 z) → ∀ z ∈ Ωc, h3WeylZ^[n] f1 z = h3WeylZ^[n] f2 z := by
      intro n; induction n with
      | zero => intro f1 f2 heq z hz; exact heq z hz
      | succ n' ihn =>
          intro f1 f2 heq z hz
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hev : h3WeylZ^[n'] f1 =ᶠ[𝓝 z] h3WeylZ^[n'] f2 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ωc, hΩco.mem_nhds hz, ihn heq⟩
          have hval := ihn heq z hz
          simp [h3WeylZ, h3ModDt, hev.fderiv_eq, hval]
    have hpiece_eq : ∀ z ∈ Ωc,
        z.2 ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
          h3ModIterQ ![b0, b1] (h3ModPiece (dH3ModConjPure f) r0) z =
        star ((conjVec z.1, star z.2).2 ^ (m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)) *
          ((h3ModDq 1)^[b1] ((h3ModDq 0)^[b0] (h3ModPiece f r0))) (conjVec z.1, star z.2)) := by
      intro z hz
      have hpc : h3ModPiece (dH3ModConjPure f) r0 =
          fun w => star (h3ModPiece f r0 (conjVec w.1, star w.2)) := rfl
      simp only [h3ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one, hpc]
      rw [hlocDq 1 b1 he0 z hz, he1 z hz]
      simp [star_mul', star_zpow₀]
    have hqt_mem : (conjVec q, star t) ∈ Ωc := by
      change (conjVec (conjVec q), star (star t)) ∈ h3ConeDom V
      rw [d_conjVec_invol, star_star]; exact ⟨hq, ht⟩
    have hres := (hlocW h hpiece_eq (conjVec q, star t) hqt_mem).trans (heW (conjVec q, star t) hqt_mem)
    have hback : (conjVec (conjVec q), star (star t)) = (q, t) := by
      rw [d_conjVec_invol, star_star]
    rw [hback] at hres
    simpa [h3ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hres
  change star (h3Act m (f1ZConj P) (dH3ModConjPure f) r (conjVec q) (star t)) = h3Act m P f r q t
  unfold h3Act
  simp only [star_sum, star_mul']
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rw [hTay l h b0 (r - r0 - l - h - b0), hMod r0 l h b0 (r - r0 - l - h - b0), star_star, star_star, mul_comm]

private lemma d_opModSecConj_germAct
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U_src U_tgt : Set F1PhasePt} {W_src W_tgt : Set ((ℂ × ℂ) × ℂ)}
    (hUso : IsOpen U_src) (hUsc : f1IsConic U_src) (_hUss : U_src ⊆ f1ConicSector)
    (hUto : IsOpen U_tgt) (hUtc : f1IsConic U_tgt) (_hUts : U_tgt ⊆ f1ConicSector)
    (_hWso : IsOpen W_src) (_hWsc : ∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src)
    (hWto : IsOpen W_tgt) (hWtc : ∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt)
    (hWsub : W_tgt ⊆ W_src)
    (hMaps : Set.MapsTo (h4LinearBasePhase dFlatSwapM) U_tgt U_src)
    (hLiftT : ∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_tgt)
    (m d : ℤ) (P : F1ZSym) (v : OpModSec)
    (hP : f1ZIsAnalytic m U_src P) (hv : opModIsAnalytic d W_src v) :
    opModEqOn W_tgt
      (opModSecConj (h4GermStdModAct (f1ZConj P) (opModSecConj v)))
      (h4GermStdModAct (h4LinearBaseOp dFlatSwapM P) v) := by
  intro deg pt0 hpt0
  -- Find a small radius `ε > 0` around `pt0` such that the three matched balls/tubes sit inside `U_tgt, U_src, W_tgt`!
  set q0_t : H3ModQ := ![pt0.1.1, pt0.1.2]
  set q0_s : H3ModQ := ![pt0.1.2, pt0.1.1]
  set q0_c : H3ModQ := ![star pt0.1.2, star pt0.1.1]
  have hq0_t_mem : ((![0, pt0.1.1, pt0.1.2], ![1, 0, 0]) : F1PhasePt) ∈ U_tgt := by
    have h1 := hLiftT pt0 hpt0
    have h2 := hUtc _ h1 pt0.2⁻¹ (inv_ne_zero (hWtc pt0 hpt0).1)
    have heq : ((![0, pt0.1.1, pt0.1.2], pt0.2⁻¹ • ![pt0.2, 0, 0]) : F1PhasePt) =
        (![0, pt0.1.1, pt0.1.2], ![1, 0, 0]) := by
      ext k <;> fin_cases k <;> simp [inv_mul_cancel₀ (hWtc pt0 hpt0).1]
    rwa [heq] at h2
  have hq0_s_mem : ((![0, pt0.1.2, pt0.1.1], ![1, 0, 0]) : F1PhasePt) ∈ U_src := by
    simpa [d_h4LinearBasePhase_swap] using hMaps hq0_t_mem
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp hUto _ hq0_t_mem
  obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp hUso _ hq0_s_mem
  have hW_open_q : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_tgt} :=
    hWto.preimage ((((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2)))).prodMk continuous_const)
  have hq0_W : q0_t ∈ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_tgt} := by
    have h1 := (hWtc pt0 hpt0).2 pt0.2⁻¹ (inv_ne_zero (hWtc pt0 hpt0).1)
    simpa [q0_t, inv_mul_cancel₀ (hWtc pt0 hpt0).1] using h1
  obtain ⟨r3, hr3, hB3⟩ := Metric.isOpen_iff.mp hW_open_q q0_t hq0_W
  set ε : ℝ := min (min r1 r2) (min r3 (1 / 2))
  have hε : 0 < ε := lt_min (lt_min hr1 hr2) (lt_min hr3 (by norm_num))
  have hε_r1 : ε ≤ r1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_r2 : ε ≤ r2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_r3 : ε ≤ r3 := le_trans (min_le_right _ _) (min_le_left _ _)
  set V_t : Set H3ModQ := Metric.ball q0_t ε
  set V_s : Set H3ModQ := Metric.ball q0_s ε
  set V_c : Set H3ModQ := Metric.ball q0_c ε
  have hTube_t_sub : h3Tube V_t ε ε ⊆ U_tgt := fun q hq => by
    have hscale : ((q.1, (q.2 0)⁻¹ • q.2) : F1PhasePt) ∈ Metric.ball ((![0, pt0.1.1, pt0.1.2], ![1, 0, 0]) : F1PhasePt) r1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_pi_lt_iff hr1]; intro k; fin_cases k
        · simpa [dist_zero_right] using lt_of_lt_of_le hq.2.2.1 hε_r1
        · have hq' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hq.2.1) 0
          exact lt_of_lt_of_le (by simpa [h3BaseQ, q0_t] using hq') hε_r1
        · have hq' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hq.2.1) 1
          exact lt_of_lt_of_le (by simpa [h3BaseQ, q0_t] using hq') hε_r1
      · rw [dist_pi_lt_iff hr1]; intro k; fin_cases k
        · simp [inv_mul_cancel₀ hq.1, hr1]
        · simpa [dist_zero_right, inv_mul_eq_div] using lt_of_lt_of_le hq.2.2.2.1 hε_r1
        · simpa [dist_zero_right, inv_mul_eq_div] using lt_of_lt_of_le hq.2.2.2.2 hε_r1
    have hmem := hUtc _ (hB1 hscale) (q.2 0) hq.1
    simpa [smul_smul, mul_inv_cancel₀ hq.1] using hmem
  have hTube_s_sub : h3Tube V_s ε ε ⊆ U_src := fun q hq => by
    have hscale : ((q.1, (q.2 0)⁻¹ • q.2) : F1PhasePt) ∈ Metric.ball ((![0, pt0.1.2, pt0.1.1], ![1, 0, 0]) : F1PhasePt) r2 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_pi_lt_iff hr2]; intro k; fin_cases k
        · simpa [dist_zero_right] using lt_of_lt_of_le hq.2.2.1 hε_r2
        · have hq' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hq.2.1) 0
          exact lt_of_lt_of_le (by simpa [h3BaseQ, q0_s] using hq') hε_r2
        · have hq' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hq.2.1) 1
          exact lt_of_lt_of_le (by simpa [h3BaseQ, q0_s] using hq') hε_r2
      · rw [dist_pi_lt_iff hr2]; intro k; fin_cases k
        · simp [inv_mul_cancel₀ hq.1, hr2]
        · simpa [dist_zero_right, inv_mul_eq_div] using lt_of_lt_of_le hq.2.2.2.1 hε_r2
        · simpa [dist_zero_right, inv_mul_eq_div] using lt_of_lt_of_le hq.2.2.2.2 hε_r2
    have hmem := hUsc _ (hB2 hscale) (q.2 0) hq.1
    simpa [smul_smul, mul_inv_cancel₀ hq.1] using hmem
  have hMaps_Vt_Vs : Set.MapsTo (fun q : H3ModQ => dFlatSwapA.mulVec q) V_t V_s := fun q hq => by
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hq ⊢
    intro k; fin_cases k
    · simpa [d_flatSwapA_mulVec, q0_s, q0_t] using hq 1
    · simpa [d_flatSwapA_mulVec, q0_s, q0_t] using hq 0
  have hMaps_tube_ts : Set.MapsTo (h4LinearBasePhase dFlatSwapM) (h3Tube V_t ε ε) (h3Tube V_s ε ε) := fun q hq => by
    rw [d_h4LinearBasePhase_swap]
    refine ⟨hq.1, ?_, hq.2.2.1, hq.2.2.2.2, hq.2.2.2.1⟩
    have h := hMaps_Vt_Vs hq.2.1
    simpa [h3BaseQ, d_flatSwapA_mulVec] using h
  have hTube_c_eq : h3Tube V_c ε ε = f1ConjPhaseSet (h3Tube V_s ε ε) := by
    ext q
    simp only [h3Tube, f1ConjPhaseSet, V_c, V_s, Set.mem_ofPred_eq, Metric.mem_ball, dist_pi_lt_iff hε,
      h3BaseQ, conjVec, q0_c, q0_s]
    have hst' : ∀ a b : ℂ, dist ((starRingEnd ℂ) a) b = dist a ((starRingEnd ℂ) b) := fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (a - (starRingEnd ℂ) b), map_sub, Complex.conj_conj]
    constructor
    · rintro ⟨hp0, hq, hz, h1, h2⟩
      refine ⟨by simpa using hp0, fun k => ?_, by simpa using hz,
        by simpa [← star_div₀] using h1, by simpa [← star_div₀] using h2⟩
      fin_cases k
      · simpa [hst'] using hq 0
      · simpa [hst'] using hq 1
    · rintro ⟨hp0, hq, hz, h1, h2⟩
      refine ⟨by simpa using hp0, fun k => ?_, by simpa using hz,
        by simpa [← star_div₀] using h1, by simpa [← star_div₀] using h2⟩
      fin_cases k
      · simpa [hst'] using hq 0
      · simpa [hst'] using hq 1
  set W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
  set W_c : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_c ∧ pt.2 ≠ 0}
  have hWt_sub : W_t ⊆ W_tgt := fun pt hpt => by
    have hb : (![pt.1.1, pt.1.2] : H3ModQ) ∈ Metric.ball q0_t r3 :=
      Metric.ball_subset_ball hε_r3 hpt.1
    have h1 := hB3 hb
    simpa [mul_one] using (hWtc _ h1).2 pt.2 hpt.2
  have hmap_pt : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun k => by
      fin_cases k
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
  have hWto' : IsOpen W_t :=
    (Metric.isOpen_ball.preimage hmap_pt).inter (isOpen_ne.preimage continuous_snd)
  have hWco' : IsOpen W_c :=
    (Metric.isOpen_ball.preimage hmap_pt).inter (isOpen_ne.preimage continuous_snd)
  have hP_s : f1ZIsAnalytic m (h3Tube V_s ε ε) P :=
    hA.2.2.2.2.2.2.2.2.2.2.1 m U_src (h3Tube V_s ε ε) P (d_h3Tube_open_conic Metric.isOpen_ball).1
      (d_h3Tube_open_conic Metric.isOpen_ball).2 hTube_s_sub hP
  have hP_c : f1ZIsAnalytic m (h3Tube V_c ε ε) (f1ZConj P) := by
    rw [hTube_c_eq]; exact hA.2.2.2.2.2.2.2.1 m (h3Tube V_s ε ε) P hP_s
  have hLin := hA.1.1 dFlatSwapA 1 1 d_flatSwapA_det one_ne_zero one_ne_zero
  rw [d_flatSwapM_block] at hLin
  have hP_t : f1ZIsAnalytic m (h3Tube V_t ε ε) (h4LinearBaseOp dFlatSwapM P) :=
    ((hLin.1 (h3Tube V_s ε ε) (h3Tube V_t ε ε) (d_h3Tube_open_conic Metric.isOpen_ball).1
      (d_h3Tube_open_conic Metric.isOpen_ball).2 (fun _ h => h.1)
      (d_h3Tube_open_conic Metric.isOpen_ball).1 (d_h3Tube_open_conic Metric.isOpen_ball).2
      (fun _ h => h.1) hMaps_tube_ts).2.2.2.2.1 m P hP_s).1
  have hv_t : opModIsAnalytic d W_t v :=
    ⟨fun d' hd' z hz => hv.1 d' hd' z (hWsub (hWt_sub hz)),
      hWto'.preimage ((((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd),
      fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ h => h.2,
      fun r => ⟨(hv.2.2.2.2.1 r).1.mono fun z hz => hWsub (hWt_sub hz),
        fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hWsub (hWt_sub hqt)) c hc⟩,
      fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans fun z hz => hWsub (hWt_sub hz))⟩
  have hModPull := hLin.2 V_s V_t ε ε ε ε Metric.isOpen_ball Metric.isOpen_ball hε hε hε hε
    hMaps_Vt_Vs hMaps_tube_ts
  have hDom_t_eq : opModToH3Set W_t = h3ConeDom V_t := by
    ext qt; simp only [opModToH3Set, W_t, h3ConeDom, Set.mem_ofPred_eq]
    have heq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by ext k; fin_cases k <;> rfl
    rw [heq]
  have hDom_c_eq : opModToH3Set W_c = h3ConeDom V_c := by
    ext qt; simp only [opModToH3Set, W_c, h3ConeDom, Set.mem_ofPred_eq]
    have heq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by ext k; fin_cases k <;> rfl
    rw [heq]
  -- Define `f_s := h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)` on `h3ConeDom V_s`!
  have hv_t_h3 : h3ModIsAnalytic d (h3ConeDom V_t) (opModToH3Form d v) := by
    rw [← hDom_t_eq]; exact hv_t.2
  have hMaps_Vs_Vt : Set.MapsTo (fun q : H3ModQ => dFlatSwapA.mulVec q) V_s V_t := fun q hq => by
    rw [Metric.mem_ball, dist_pi_lt_iff hε] at hq ⊢
    intro k; fin_cases k
    · simpa [d_flatSwapA_mulVec, q0_s, q0_t] using hq 1
    · simpa [d_flatSwapA_mulVec, q0_s, q0_t] using hq 0
  have hMaps_tube_st : Set.MapsTo (h4LinearBasePhase dFlatSwapM) (h3Tube V_s ε ε) (h3Tube V_t ε ε) := fun q hq => by
    rw [d_h4LinearBasePhase_swap]
    refine ⟨hq.1, ?_, hq.2.2.1, hq.2.2.2.2, hq.2.2.2.1⟩
    simpa [h3BaseQ, d_flatSwapA_mulVec] using hMaps_Vs_Vt hq.2.1
  have hfs_ana : h3ModIsAnalytic d (h3ConeDom V_s) (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)) :=
    (hLin.2 V_t V_s ε ε ε ε Metric.isOpen_ball Metric.isOpen_ball hε hε hε hε
      hMaps_Vs_Vt hMaps_tube_st).1 d _ hv_t_h3
  have hv_conj_form : opModToH3Form d (opModSecConj v) =
      dH3ModConjPure (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)) := by
    funext r q t
    simp [opModToH3Form, opModSecConj, dH3ModConjPure, h4LinearModPull, d_flatSwapA_mulVec,
      conjAngular, conjVec]
  have hv_c : opModIsAnalytic d W_c (opModSecConj v) := by
    refine ⟨fun d' hd' pt hpt => ?_, ?_⟩
    · have hmem_t : (conjAngular pt.1, star pt.2) ∈ W_t := by
        refine ⟨?_, by simpa using hpt.2⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        have h' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hpt.1)
        have hst : ∀ a b : ℂ, dist ((starRingEnd ℂ) a) b = dist a ((starRingEnd ℂ) b) := fun a b => by
          rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (a - (starRingEnd ℂ) b), map_sub, Complex.conj_conj]
        intro k; fin_cases k
        · simpa [conjAngular, q0_t, q0_c, hst] using h' 1
        · simpa [conjAngular, q0_t, q0_c, hst] using h' 0
      rw [opModSecConj, hv_t.1 d' hd' _ hmem_t, star_zero]
    · rw [hDom_c_eq, hv_conj_form]
      have hconj_map : ∀ qt ∈ h3ConeDom V_c, (conjVec qt.1, star qt.2) ∈ h3ConeDom V_s := fun qt hqt => by
        refine ⟨?_, by simpa using hqt.2⟩
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        have h' := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hqt.1)
        have hst : ∀ a b : ℂ, dist ((starRingEnd ℂ) a) b = dist a ((starRingEnd ℂ) b) := fun a b => by
          rw [dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (a - (starRingEnd ℂ) b), map_sub, Complex.conj_conj]
        intro k; fin_cases k
        · simpa [conjVec, q0_s, q0_c, hst] using h' 0
        · simpa [conjVec, q0_s, q0_c, hst] using h' 1
      refine ⟨Metric.isOpen_ball.prod isOpen_ne,
        fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ h => h.2, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩,
        fun K hK hKs => ?_⟩
      · exact d_conjH3_analyticAt ((hfs_ana.2.2.2.1 r).1 _ (hconj_map qt hqt))
      · have h := (hfs_ana.2.2.2.1 r).2 (conjVec qt.1, star qt.2) (hconj_map qt hqt) (star c) (by simpa using hc)
        simp only [h3ModPiece, dH3ModConjPure] at h ⊢
        rw [star_mul', h, star_mul', star_zpow₀, star_star]
      · set Kc : Set H3ModPt := (fun qt : H3ModPt => (conjVec qt.1, star qt.2)) '' K
        have hconj_cont : Continuous (fun w : H3ModPt => (conjVec w.1, star w.2)) :=
          (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
            (Complex.continuous_conj.comp continuous_snd)
        have hKcs : Kc ⊆ h3ConeDom V_s := by rintro _ ⟨qt, hqt, rfl⟩; exact hconj_map qt (hKs hqt)
        obtain ⟨M, A, hM, hApos, hb⟩ := hfs_ana.2.2.2.2 Kc (hK.image hconj_cont) hKcs
        refine ⟨M, A, hM, hApos, fun r qt hqt => ?_⟩
        simpa [dH3ModConjPure, norm_star] using hb r (conjVec qt.1, star qt.2) ⟨qt, hqt, rfl⟩
  have hOrd_t := hA.1.2.2 V_t ε ε W_t m d (h4LinearBaseOp dFlatSwapM P) v
    Metric.isOpen_ball hε hε hWto' (fun _ h => ⟨h.2, h.1⟩) hP_t hv_t
  have hOrd_c := hA.1.2.2 V_c ε ε W_c m d (f1ZConj P) (opModSecConj v)
    Metric.isOpen_ball hε hε hWco' (fun _ h => ⟨h.2, h.1⟩) hP_c hv_c
  have hpt0_t : pt0 ∈ W_t := ⟨Metric.mem_ball_self hε, (hWtc pt0 hpt0).1⟩
  have hpt0_c : (conjAngular pt0.1, star pt0.2) ∈ W_c := by
    refine ⟨?_, by simpa using (hWtc pt0 hpt0).1⟩
    have heq : (![(conjAngular pt0.1).1, (conjAngular pt0.1).2] : H3ModQ) = q0_c := by
      ext k; fin_cases k <;> rfl
    rw [heq]; exact Metric.mem_ball_self hε
  rw [hOrd_t deg pt0 hpt0_t]
  change star (h4GermStdModAct (f1ZConj P) (opModSecConj v) deg (conjAngular pt0.1) (star pt0.2)) = _
  rw [hOrd_c deg _ hpt0_c]
  simp only [opStdModAct, opModOfH3Form]
  split_ifs with hle
  · set r : ℕ := (m + d - deg).toNat
    have hconj_act := d_h3Act_conjPure Metric.isOpen_ball hε hε m d P
      (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)) hP_s hfs_ana r q0_s pt0.2
      (Metric.mem_ball_self hε) (hWtc pt0 hpt0).1
    have hlin_act := hModPull.2 m d P (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v))
      hP_s hfs_ana r (q0_t, pt0.2) ⟨Metric.mem_ball_self hε, (hWtc pt0 hpt0).1⟩
    have hpull_invol : h4LinearModPull dFlatSwapA 1 1 (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)) =
        opModToH3Form d v := by
      funext r' q' t'
      have hsq : dFlatSwapA.mulVec (dFlatSwapA.mulVec q') = q' := by
        ext k; fin_cases k <;> simp [d_flatSwapA_mulVec]
      simp [h4LinearModPull, hsq]
    rw [hpull_invol] at hlin_act
    have hconj_eq : star (h3Act m (f1ZConj P) (opModToH3Form d (opModSecConj v)) r
        ![(conjAngular pt0.1).1, (conjAngular pt0.1).2] (star pt0.2)) =
        dH3ModConjPure (h3Act m (f1ZConj P) (dH3ModConjPure (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v))))
          r q0_s pt0.2 := by
      rw [hv_conj_form]
      have hqeq : (![(conjAngular pt0.1).1, (conjAngular pt0.1).2] : H3ModQ) = conjVec q0_s := by
        ext k; fin_cases k <;> simp [conjAngular, conjVec, q0_s]
      simp [dH3ModConjPure, hqeq]
    rw [hconj_eq, hconj_act]
    have hpull_val : h4LinearModPull dFlatSwapA 1 1 (h3Act m P (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)))
        r q0_t pt0.2 =
        h3Act m P (h4LinearModPull dFlatSwapA 1 1 (opModToH3Form d v)) r q0_s pt0.2 := by
      have hqeq : dFlatSwapA.mulVec q0_t = q0_s := by ext k; fin_cases k <;> simp [d_flatSwapA_mulVec, q0_t, q0_s]
      simp [h4LinearModPull, hqeq]
    rw [← hpull_val, hlin_act]
  · simp

/-! ### Section 4: Moving Comparison Witness `c_mov` & Reality Involution (Clauses 3d–3e) -/

private lemma d_flatShiftContact_skyPt (x1 x2 : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    dFlatShiftContact x1 σ (dFlatSkyPt x2 σ q) = dFlatSkyPt (x2 + x1) σ q := by
  have hF : dFlatSkyF (x2 + x1) σ q = dFlatSkyF x2 σ q + dFlatSkyF x1 σ q := by
    simp only [dFlatSkyF, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hD1 : dFlatSkyD1 (x2 + x1) σ q = dFlatSkyD1 x2 σ q + dFlatSkyD1 x1 σ q := by
    simp only [dFlatSkyD1, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hD2 : dFlatSkyD2 (x2 + x1) σ q = dFlatSkyD2 x2 σ q + dFlatSkyD2 x1 σ q := by
    simp only [dFlatSkyD2, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ext k; fin_cases k <;> simp [dFlatShiftContact, dFlatSkyPt, hF, hD1, hD2] <;> ring

private lemma d_flatShiftContact_add (x1 x2 : MPt) (σ : P1P1Chart) (y : P9Pt) :
    dFlatShiftContact x1 σ (dFlatShiftContact x2 σ y) = dFlatShiftContact (x1 + x2) σ y := by
  have hF : dFlatSkyF (x1 + x2) σ (y 1, y 4) = dFlatSkyF x1 σ (y 1, y 4) + dFlatSkyF x2 σ (y 1, y 4) := by
    simp only [dFlatSkyF, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hD1 : dFlatSkyD1 (x1 + x2) σ (y 1, y 4) = dFlatSkyD1 x1 σ (y 1, y 4) + dFlatSkyD1 x2 σ (y 1, y 4) := by
    simp only [dFlatSkyD1, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hD2 : dFlatSkyD2 (x1 + x2) σ (y 1, y 4) = dFlatSkyD2 x1 σ (y 1, y 4) + dFlatSkyD2 x2 σ (y 1, y 4) := by
    simp only [dFlatSkyD2, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ext k; fin_cases k <;> simp [dFlatShiftContact, hF, hD1, hD2] <;> ring

private lemma d_flatShiftContact_zero (σ : P1P1Chart) (y : P9Pt) :
    dFlatShiftContact 0 σ y = y := by
  ext k; fin_cases k <;> simp [dFlatShiftContact, dFlatSkyF, dFlatSkyD1, dFlatSkyD2, rayKodModel]

private lemma d_flatShiftContact_toPhase (x : MPt) (σ : P1P1Chart) {q : F1PhasePt} (hp0 : q.2 0 ≠ 0) :
    f1ContactToPhase (dFlatShiftContact x σ (f1PhaseToContact q)) (q.2 0) =
      dFlatStraightPhase x σ q := by
  ext k <;> fin_cases k <;>
    simp [f1ContactToPhase, dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase,
      mul_sub, mul_div_cancel₀ _ hp0, mul_comm]

private lemma d_flatStraightPhase_cont (x : MPt) (σ : P1P1Chart) :
    Continuous (dFlatStraightPhase x σ) := by
  have hspin : ∀ (b : Bool) (k : Fin 2) (i : Fin 3),
      Continuous fun q : F1PhasePt => dFlatSpin b (q.1 i) k := fun b k i => by
    cases b <;> fin_cases k
    · change Continuous fun _ : F1PhasePt => (1 : ℂ); exact continuous_const
    · change Continuous fun q : F1PhasePt => q.1 i; exact (continuous_apply i).comp continuous_fst
    · change Continuous fun q : F1PhasePt => q.1 i; exact (continuous_apply i).comp continuous_fst
    · change Continuous fun _ : F1PhasePt => (1 : ℂ); exact continuous_const
  have hF : Continuous fun q : F1PhasePt => dFlatSkyF x σ (q.1 1, q.1 2) := by
    dsimp only [dFlatSkyF, rayKodModel]
    exact continuous_finsetSum Finset.univ fun (p : FixedTangent.Index) _ =>
      continuous_finsetSum Finset.univ fun (r : FixedTangent.Index) _ =>
        (continuous_const.mul ((hspin σ.1 r.1 1).mul (hspin σ.2 r.2 2))).mul continuous_const
  have hD1 : Continuous fun q : F1PhasePt => dFlatSkyD1 x σ (q.1 1, q.1 2) := by
    dsimp only [dFlatSkyD1, rayKodModel]
    exact continuous_finsetSum Finset.univ fun (p : FixedTangent.Index) _ =>
      continuous_finsetSum Finset.univ fun (r : FixedTangent.Index) _ =>
        (continuous_const.mul (continuous_const.mul (hspin σ.2 r.2 2))).mul continuous_const
  have hD2 : Continuous fun q : F1PhasePt => dFlatSkyD2 x σ (q.1 1, q.1 2) := by
    dsimp only [dFlatSkyD2, rayKodModel]
    exact continuous_finsetSum Finset.univ fun (p : FixedTangent.Index) _ =>
      continuous_finsetSum Finset.univ fun (r : FixedTangent.Index) _ =>
        (continuous_const.mul ((hspin σ.1 r.1 1).mul continuous_const)).mul continuous_const
  refine (continuous_pi fun k : Fin 3 => ?_).prodMk (continuous_pi fun k : Fin 3 => ?_)
  · fin_cases k
    · change Continuous fun q : F1PhasePt => q.1 0 + dFlatSkyF x σ (q.1 1, q.1 2)
      exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).add hF
    · change Continuous fun q : F1PhasePt => q.1 1
      exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · change Continuous fun q : F1PhasePt => q.1 2
      exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  · fin_cases k
    · change Continuous fun q : F1PhasePt => q.2 0
      exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · change Continuous fun q : F1PhasePt => q.2 1 - dFlatSkyD1 x σ (q.1 1, q.1 2) * q.2 0
      exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).sub
        (hD1.mul ((continuous_apply (0 : Fin 3)).comp continuous_snd))
    · change Continuous fun q : F1PhasePt => q.2 2 - dFlatSkyD2 x σ (q.1 1, q.1 2) * q.2 0
      exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).sub
        (hD2.mul ((continuous_apply (0 : Fin 3)).comp continuous_snd))

private lemma d_flatStraightPhase_inv (v : MPt) (σ : P1P1Chart) (q : F1PhasePt) :
    dFlatStraightPhase v σ (dFlatStraightPhase (-v) σ q) = q := by
  have hF : dFlatSkyF v σ (q.1 1, q.1 2) + dFlatSkyF (-v) σ (q.1 1, q.1 2) = 0 := by
    simp [dFlatSkyF, rayKodModel]
  have hD1 : dFlatSkyD1 v σ (q.1 1, q.1 2) + dFlatSkyD1 (-v) σ (q.1 1, q.1 2) = 0 := by
    simp [dFlatSkyD1, rayKodModel]
  have hD2 : dFlatSkyD2 v σ (q.1 1, q.1 2) + dFlatSkyD2 (-v) σ (q.1 1, q.1 2) = 0 := by
    simp [dFlatSkyD2, rayKodModel]
  refine Prod.ext (by ext k; fin_cases k <;> simp [dFlatStraightPhase]; linear_combination hF)
    (by ext k; fin_cases k <;> simp [dFlatStraightPhase]
        · linear_combination -q.2 0 * hD1
        · linear_combination -q.2 0 * hD2)

private lemma d_conjRealAffHom_eq : conjCalibratedAffineHom dFlatRealAffHom = dFlatRealAffHom := by
  dsimp only [conjCalibratedAffineHom, dFlatRealAffHom]
  congr 1
  · funext x; simp [conjBaseMap, LorentzWavePair.sigma_sigma]
  · funext σ; ext y; simp [conjAtlasSets, dFlatUY, conjVec]
  · funext σ; ext y; simp [conjAtlasSets, dFlatUY, conjVec]
  · funext ⟨σ, y⟩; refine Prod.ext rfl ?_
    ext k; fin_cases k <;> simp [conjAtlasPt, dFlatSwapContact, conjVec]
  · funext ⟨σ, y⟩; refine Prod.ext rfl ?_
    ext k; fin_cases k <;> simp [conjAtlasPt, dFlatSwapContact, conjVec]
  · funext σ τ y; simp only [dFlatCY, conjVec]; split_ifs <;> simp
  · funext σ τ y; simp only [dFlatA, dFlatSgn, conjVec]; split_ifs <;> simp

private lemma d_flatRootZero_conj (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    star (dFlatRootZero σ τ (conjAngular q)) = dFlatRootZero (σ.2, σ.1) (τ.2, τ.1) q := by
  have hp1 : ∀ a : Bool, star (dFlatPhase1 a) = dFlatPhase2 a := fun a => by
    cases a <;> simp [dFlatPhase1, dFlatPhase2]
  have hp2 : ∀ b : Bool, star (dFlatPhase2 b) = dFlatPhase1 b := fun b => by
    cases b <;> simp [dFlatPhase1, dFlatPhase2]
  simp only [dFlatRootZero, conjAngular, star_mul']
  rw [mul_comm]
  congr 1
  · by_cases h : σ.2 = τ.2 <;> simp [h, hp2]
  · by_cases h : σ.1 = τ.1 <;> simp [h, hp1]

private lemma d_flatPhaseDom_open (σ τ : P1P1Chart) : IsOpen (dFlatPhaseDom σ τ) := by
  have h1 : IsOpen {q : F1PhasePt | σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)} := by
    by_cases hc : σ.1 = τ.1
    · simp [hc]
    · simp only [hc, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm continuous_const)
  have h2 : IsOpen {q : F1PhasePt | σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2)} := by
    by_cases hc : σ.2 = τ.2
    · simp [hc]
    · simp only [hc, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm continuous_const)
  exact d_f1ConicSector_open.inter (h1.inter h2)

private lemma d_flatPhiPhase_cont (σ τ : P1P1Chart) :
    ContinuousOn (dFlatPhiPhase σ τ) (dFlatPhaseDom σ τ) := by
  have h1ne : ∀ q ∈ dFlatPhaseDom σ τ, σ.1 ≠ τ.1 → q.1 1 ≠ 0 := fun q hq h1 h => by
    rcases hq.2.1 with h' | h'
    · exact h1 h'
    · rw [h, norm_zero] at h'; linarith
  have h2ne : ∀ q ∈ dFlatPhaseDom σ τ, σ.2 ≠ τ.2 → q.1 2 ≠ 0 := fun q hq h2 h => by
    rcases hq.2.2 with h' | h'
    · exact h2 h'
    · rw [h, norm_zero] at h'; linarith
  have hP2C : ContinuousOn f1PhaseToContact f1ConicSector := continuousOn_pi.mpr fun k => by
    fin_cases k
    · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn
    · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn
    · exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
    · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
    · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn
  have hPhi1Cont : ContinuousOn dFlatPhi1 {y : P9Pt | y 1 ≠ 0} := continuousOn_pi.mpr fun k => by
    fin_cases k
    · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
    · exact (continuous_apply 1).continuousOn.inv₀ fun _ h => h
    · exact ((continuous_apply 0).neg.sub ((continuous_apply 1).mul (continuous_apply 2))).continuousOn
    · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 3).continuousOn)
    · exact (continuous_apply 4).continuousOn
  have hPhi2Cont : ContinuousOn dFlatPhi2 {y : P9Pt | y 4 ≠ 0} := continuousOn_pi.mpr fun k => by
    fin_cases k
    · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
    · exact (continuous_apply 1).continuousOn
    · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 2).continuousOn)
    · exact ((continuous_apply 0).neg.sub ((continuous_apply 4).mul (continuous_apply 3))).continuousOn
    · exact (continuous_apply 4).continuousOn.inv₀ fun _ h => h
  have hPhiYCont : ContinuousOn (fun q => dFlatPhiY σ τ (f1PhaseToContact q)) (dFlatPhaseDom σ τ) := by
    have hstep1 : ContinuousOn (fun q => (if σ.1 = τ.1 then id else dFlatPhi1) (f1PhaseToContact q))
        (dFlatPhaseDom σ τ) := by
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte, id_eq]; exact hP2C.mono fun _ h => h.1
      · simp only [h1, ↓reduceIte]
        exact hPhi1Cont.comp (hP2C.mono fun _ h => h.1) fun q hq => by simpa [f1PhaseToContact] using h1ne q hq h1
    by_cases h2 : σ.2 = τ.2
    · simpa [dFlatPhiY, h2] using hstep1
    · simp only [dFlatPhiY, h2, ↓reduceIte]
      refine hPhi2Cont.comp hstep1 fun q hq => ?_
      by_cases h1 : σ.1 = τ.1 <;> simpa [h1, dFlatPhi1, f1PhaseToContact] using h2ne q hq h2
  have hCYCont : ContinuousOn (fun q => dFlatCY σ τ (f1PhaseToContact q)) (dFlatPhaseDom σ τ) := by
    have hc1 : ContinuousOn (fun q : F1PhasePt => if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) (dFlatPhaseDom σ τ) := by
      by_cases h1 : σ.1 = τ.1; · simp only [h1, ↓reduceIte]; exact continuousOn_const
      · simp only [h1, ↓reduceIte]
        exact ((continuous_apply 1).comp continuous_fst).continuousOn.inv₀ fun q hq => h1ne q hq h1
    have hc2 : ContinuousOn (fun q : F1PhasePt => if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹) (dFlatPhaseDom σ τ) := by
      by_cases h2 : σ.2 = τ.2; · simp only [h2, ↓reduceIte]; exact continuousOn_const
      · simp only [h2, ↓reduceIte]
        exact ((continuous_apply 2).comp continuous_fst).continuousOn.inv₀ fun q hq => h2ne q hq h2
    have hCYeq : (fun q => dFlatCY σ τ (f1PhaseToContact q)) =
        (fun q => (if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) * (if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹)) := by
      funext q; simp [dFlatCY, f1PhaseToContact]
    rw [hCYeq]; exact hc1.mul hc2
  have hCYne : ∀ q ∈ dFlatPhaseDom σ τ, dFlatCY σ τ (f1PhaseToContact q) ≠ 0 := fun q hq => by
    simp only [dFlatCY, f1PhaseToContact]
    refine mul_ne_zero ?_ ?_
    · by_cases h1 : σ.1 = τ.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]; exact inv_ne_zero (h1ne q hq h1)
    · by_cases h2 : σ.2 = τ.2
      · simp [h2]
      · simp only [h2, ↓reduceIte]; exact inv_ne_zero (h2ne q hq h2)
  have htCont : ContinuousOn (fun q => (dFlatCY σ τ (f1PhaseToContact q))⁻¹ * q.2 0) (dFlatPhaseDom σ τ) :=
    (hCYCont.inv₀ hCYne).mul ((continuous_apply 0).comp continuous_snd).continuousOn
  refine (continuousOn_pi.mpr fun k => ?_).prodMk (continuousOn_pi.mpr fun k => ?_)
  · fin_cases k
    · exact (continuous_apply (0 : Fin 5)).comp_continuousOn hPhiYCont
    · exact (continuous_apply (1 : Fin 5)).comp_continuousOn hPhiYCont
    · exact (continuous_apply (4 : Fin 5)).comp_continuousOn hPhiYCont
  · fin_cases k
    · exact htCont
    · exact htCont.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiYCont)
    · exact htCont.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiYCont)

/-! ### Section 5: Factored Moving Comparison `(3d)` and Reality Structure `(3e)` Lemmas -/

private def DFlatD2Props
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (O_flat : IndependentOperatorTuple P1P1Chart) : Prop :=
  O_flat =
    { UOp := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ dFlatUY i}
      OOp := fun i j => {q ∈ f1ConicSector | f1PhaseToContact q ∈ dFlatOY i j}
      O3Op := dFlatO3Op
      O4Op := fun i j k l =>
        {q ∈ dFlatO3Op i j k | q ∈ dFlatO3Op i k l ∧ q ∈ dFlatO3Op i j l ∧
          f1ContactSymplect (dFlatPhiY i j) (dFlatCY i j) q ∈ dFlatO3Op j k l}
      phiOp := flatPhiOp
      COp := fun _ _ _ => f1ZOne
      UY := dFlatUY
      OY := dFlatOY
      phiY := dFlatPhiY
      alphaY := dFlatAlphaY
      cY := dFlatCY
      u1Torsor := fun i j =>
        f1UnitOfNeg1 (fun q =>
          dFlatCY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * dFlatA i j (f1PhaseToContact q))
      u1Shift := dFlatA
      Q := dFlatQ
      tau := dFlatTau
      e0 := 1
      beta0 := 1
      modPatch := fun p => p
      modDom := fun _ _ => {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0}
      modAct := fun x σ P v => h4GermStdModAct (flatStraightOp x σ P) v
      tauMod := fun _ σ τ v =>
        h4GermStdModAct (flatPhiOp σ τ (fun d y p => v d (y 1, y 2) (p 0)))
          (fun d q _ => if d = 0 then dFlatRootZero σ τ q else 0)
      rootTrans := fun σ τ _ a b p => dFlatRootZero σ τ (p1p1Coord (a, b) σ p)
      rootSquareId := fun σ τ _ a b p => (dFlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
      baseCanonFactor := fun _ _ _ => 1
      totalCanonCocycle := fun σ τ _ a b p => (dFlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
      coneLocSys := fun _ => f1TrivialConeLocalSystem
      coneFrame := fun _ => 1
      skyFrame := fun _ σ _ => dFlatPhase1 σ.1 * dFlatPhase2 σ.2 } ∧
  (∀ σ τ : P1P1Chart, f1IsSheafLocalOpMap f1ConicSector (dFlatPhaseDom σ τ)
      (flatPhiOp σ τ) (dFlatPhiPhase σ τ)) ∧
  (∀ σ : P1P1Chart, flatPhiOp σ σ = id) ∧
  (∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ dFlatPhaseDom σ τ ∩ dFlatPhaseDom σ υ →
      Set.MapsTo (dFlatPhiPhase σ τ) V_tgt (dFlatPhaseDom τ υ) →
      Set.MapsTo (dFlatPhiPhase σ υ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P)) ∧
  (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ dFlatPhaseDom σ τ →
      Set.MapsTo (fun q => h4LinearBasePhase dFlatSwapM (dFlatPhiPhase σ τ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (h4LinearBaseOp dFlatSwapM P))
        (h4LinearBaseOp dFlatSwapM (flatPhiOp (σ.2, σ.1) (τ.2, τ.1) P))) ∧
  (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ dFlatPhaseDom σ τ →
      Set.MapsTo (dFlatPhiPhase σ τ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhiOp σ τ (f1ZConj P))) (flatPhiOp σ τ P)) ∧
  (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (dFlatStraightPhase x σ)) ∧
  (∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
      f1ZEqOn V (flatStraightOp 0 σ P) P) ∧
  (∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
      Set.MapsTo (dFlatStraightPhase (x + y) σ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P)) ∧
  (∀ (x : MPt) (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ dFlatPhaseDom σ τ →
      Set.MapsTo (fun q => dFlatPhiPhase σ τ (dFlatStraightPhase x σ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatPhiOp σ τ P))
        (flatPhiOp σ τ (flatStraightOp x τ P))) ∧
  IsIndependentOperatorObjectV2 0 O_flat ∧
  h4HasOrder0SymbolLaw O_flat ∧
  h4IsDarbouxCalibratedAffine (opToCalibratedAffine O_flat) ∧
  (∀ x : MPt, OpIsLocallyStandardModuleAtV2 O_flat x) ∧
  (∀ x : MPt, h4HasOrder0SymbolLawAt O_flat x)

private lemma d_flatMov_valid
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    {flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym}
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hProps : DFlatD2Props flatPhiOp flatStraightOp O_flat) :
    IsOpPhysicalComparisonV2 O_flat O_flat (2 : ℝ) (fun _ => 1) id id
      { affHom := dFlatMovAffHom
        spin := 1
        kOp := fun i j P => flatStraightOp (-dFlatV0) j (flatPhiOp j i P)
        TOp := fun _ _ _ _ => f1ZOne
        FMod := fun i j v => O_flat.tauMod 0 j i v } := by
  set c_mov : OpPhysicalComparison P1P1Chart P1P1Chart :=
    { affHom := dFlatMovAffHom
      spin := 1
      kOp := fun i j P => flatStraightOp (-dFlatV0) j (flatPhiOp j i P)
      TOp := fun _ _ _ _ => f1ZOne
      FMod := fun i j v => O_flat.tauMod 0 j i v }
  change IsOpPhysicalComparisonV2 O_flat O_flat (2 : ℝ) (fun _ => 1) id id c_mov
  rcases hProps with ⟨hO_eq,
    hPhiSheaf, _hPhiDiag, hPhiCoc, _hPhiSwap, _hPhiConj,
    hStrSheaf, _hStrZero, hStrGroup, hStrComm,
    hFlatObj, _hFlatSymLaw, _hFlatDarboux, hFlatModAt, _hFlatSymLawAt⟩
  have hQIn : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart dFlatOY (dFlatQ x a b z) σ ↔
        (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
        (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2) :=
    hD1.2.2.2.2.2.1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart dFlatOY (dFlatQ x a b z) σ →
      atlasCoord dFlatPhiY (dFlatQ x a b z) σ = dFlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hPhiSym : ∀ (i j : P1P1Chart) {y : P9Pt}, y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j i :=
    fun i j _ hy => hD1.2.2.1 i j hy
  have hPhiInv : ∀ (i j : P1P1Chart) (y : P9Pt), y ∈ dFlatOY i j → dFlatPhiY j i (dFlatPhiY i j y) = y :=
    fun i j y hy => hD1.2.2.2.1 i j y hy
  have hPhiCoc_cl : ∀ (i j k : P1P1Chart) (y : P9Pt), y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j k →
      y ∈ dFlatOY i k ∧ dFlatPhiY j k (dFlatPhiY i j y) = dFlatPhiY i k y :=
    fun i j k y h1 h2 => hD1.2.2.2.2.1 i j k y h1 h2
  have hCY_coc : ∀ (i j k : P1P1Chart) (y : P9Pt), y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j k →
      dFlatCY j k (dFlatPhiY i j y) * dFlatCY i j y = dFlatCY i k y :=
    fun i j k y h1 h2 => hD1.1.1.2.1.1.2.2 i j k y h1 h2
  have hOpAff_eq : opToCalibratedAffine O_flat =
      { U := dFlatUY, O := dFlatOY, phi := dFlatPhiY, alpha := dFlatAlphaY,
        c := dFlatCY, Q := dFlatQ, a := dFlatA, tau := dFlatTau, e0 := 1, beta0 := 1 } := by
    rw [hO_eq]; rfl
  set x2 : MPt := 0 + dFlatV0
  have hx2_eq : x2 = dFlatV0 := zero_add dFlatV0
  have hbase0 : dFlatMovAffHom.base 0 = x2 := rfl
  have hPhaseMov : ∀ (i j : P1P1Chart) (q : F1PhasePt),
      q ∈ opCompDtgt O_flat O_flat dFlatMovAffHom i j →
      opCompPhaseMap O_flat dFlatMovAffHom i j q =
        dFlatPhiPhase j i (dFlatStraightPhase (-dFlatV0) j q) := by
    intro i j q hq
    have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1.1
    have hOy : dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q) ∈ dFlatOY j i := by
      rw [hO_eq] at hq; exact hq.2.2.1
    have hc_inv : dFlatCY i j (dFlatPhiY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q))) =
        (dFlatCY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)))⁻¹ := by
      have hcc : dFlatCY i j (dFlatPhiY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q))) *
          dFlatCY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)) =
          dFlatCY j j (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)) :=
        hD1.1.1.2.1.1.2.2 j i j _ hOy (hD1.2.2.1 j i hOy)
      have h1 : dFlatCY j j (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)) = 1 := by simp [dFlatCY]
      rw [h1] at hcc
      exact eq_inv_of_mul_eq_one_left hcc
    have hqstr : f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j q) =
        dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q) := by
      rw [← d_flatShiftContact_toPhase (-dFlatV0) j hp0, d_f1PhaseToContact_contactToPhase _ hp0]
    simp only [opCompPhaseMap, dFlatMovAffHom, dFlatPhiPhase, f1ContactSymplect, atlasCoord, hO_eq]
    rw [hqstr]
    change f1ContactToPhase (dFlatPhiY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)))
        (dFlatCY i j (dFlatPhiY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q))) * q.2 0) =
      f1ContactToPhase (dFlatPhiY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)))
        ((dFlatCY j i (dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q)))⁻¹ * q.2 0)
    rw [hc_inv]
  have hKSheaf : ∀ i j, f1IsSheafLocalOpMap (O_flat.UOp i) (opCompDtgt O_flat O_flat dFlatMovAffHom i j)
      (c_mov.kOp i j) (opCompPhaseMap O_flat dFlatMovAffHom i j) := by
    intro i j
    have hComp := hA.2.2.2.2.1 (O_flat.UOp i) (dFlatPhaseDom j i) (opCompDtgt O_flat O_flat dFlatMovAffHom i j)
      (flatPhiOp j i) (flatStraightOp (-dFlatV0) j) (dFlatPhiPhase j i) (dFlatStraightPhase (-dFlatV0) j)
      (d_flatPhaseDom_open j i) (fun _ h _ hc => ⟨mul_ne_zero hc h.1, h.2⟩)
      (d_flatPhiPhase_cont j i) (fun _ _ _ hc => d_flatPhiPhase_hom hc)
      (fun q hq => by
        rw [hO_eq] at hq
        have hp0 : q.2 0 ≠ 0 := hq.1.1
        have hOy : dFlatShiftContact (-dFlatV0) j (f1PhaseToContact q) ∈ dFlatOY j i := hq.2.2.1
        refine ⟨hp0, ?_, ?_⟩
        · by_cases h1 : j.1 = i.1; · exact Or.inl h1
          · exact Or.inr ⟨by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.2.1 h1,
              by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.1.1⟩
        · by_cases h2 : j.2 = i.2; · exact Or.inl h2
          · exact Or.inr ⟨by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.2.2 h2,
              by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.1.2⟩)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf j i V1 V2 h1o h1c (h1s.trans fun _ h => (hFlatObj.2.2.2.2.1 i).1 h) h2o h2c h2s hM)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hStrSheaf (-dFlatV0) j V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c
          (h2s.trans fun _ h => (hFlatObj.2.2.2.2.1 j).1 h.1) hM)
    intro V1 V2 h1o h1c h1s h2o h2c h2s hM
    have hM' : Set.MapsTo (fun q => dFlatPhiPhase j i (dFlatStraightPhase (-dFlatV0) j q)) V2 V1 :=
      fun q hq => by dsimp only; rw [← hPhaseMov i j q (h2s hq)]; exact hM hq
    have hLoc := hComp V1 V2 h1o h1c h1s h2o h2c h2s hM'
    refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1,
      fun q hq => by dsimp only; rw [hPhaseMov i j q (h2s hq)]; exact (hLoc.2.2.2.2.1 m P hP).2 q hq⟩,
      hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
  -- Key sky-coordinate correspondence for `dFlatMovAffHom`!
  have hMovSky_iff : ∀ (i j : P1P1Chart) (q q' : ℂ × ℂ),
      ‖q.1‖ < 2 → ‖q.2‖ < 2 → ‖q'.1‖ < 2 → ‖q'.2‖ < 2 →
      AtlasMapsTo dFlatOY dFlatPhiY dFlatOY dFlatPhiY dFlatUY dFlatMovAffHom.f
        (dFlatQ 0 i.1 i.2 q) (dFlatQ x2 j.1 j.2 q') →
      q = p1p1Coord j i q' ∧ AtlasInChart dFlatOY (dFlatQ 0 i.1 i.2 q) j ∧
      AtlasInChart dFlatOY (dFlatQ x2 j.1 j.2 q') i := by
    intro i j q q' hq1 hq2 hq1' hq2' hmap
    rcases hmap with ⟨p0, hpp0, _, hfp0⟩
    have hin_i : AtlasInChart dFlatOY (dFlatQ 0 i.1 i.2 q) i := (hQIn 0 i.1 i.2 q i).mpr (by simp [hq1, hq2])
    have hin_j : AtlasInChart dFlatOY (dFlatQ x2 j.1 j.2 q') j := (hQIn x2 j.1 j.2 q' j).mpr (by simp [hq1', hq2'])
    have hAt := hD1.1.1
    have hcoord_i : atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 q) i = dFlatSkyPt 0 i q := by
      rw [hQCoord 0 i.1 i.2 q i hin_i]; simp [p1p1Coord, p1FactorCoord]
    have hcoord_j : atlasCoord dFlatPhiY (dFlatQ x2 j.1 j.2 q') j = dFlatSkyPt x2 j q' := by
      rw [hQCoord x2 j.1 j.2 q' j hin_j]; simp [p1p1Coord, p1FactorCoord]
    -- Push `AtlasSame` from `p0` to `(i, dFlatSkyPt 0 i q)` and `(j, dFlatSkyPt x2 j q')`!
    have hp0_to_i : p0.2 ∈ dFlatOY p0.1 i ∧ dFlatPhiY p0.1 i p0.2 = dFlatSkyPt 0 i q := by
      have h1 := hPhiSym _ p0.1 hpp0.1
      have h2 := hPhiInv _ p0.1 _ hpp0.1
      have hcoc := hPhiCoc_cl p0.1 (dFlatQ 0 i.1 i.2 q).1 i p0.2 (by rwa [hpp0.2] at h1) (by rw [← hpp0.2, h2]; exact hin_i)
      exact ⟨hcoc.1, by rw [← hcoc.2, ← hpp0.2, h2]; exact hcoord_i⟩
    have hfq0_in_j : dFlatShiftContact dFlatV0 p0.1 p0.2 ∈ dFlatOY p0.1 j ∧
        dFlatPhiY p0.1 j (dFlatShiftContact dFlatV0 p0.1 p0.2) = dFlatSkyPt x2 j q' := by
      dsimp only [dFlatMovAffHom] at hfp0
      have hcoc := hPhiCoc_cl p0.1 (dFlatQ x2 j.1 j.2 q').1 j (dFlatShiftContact dFlatV0 p0.1 p0.2)
        hfp0.1 (by rw [hfp0.2]; exact hin_j)
      exact ⟨hcoc.1, by rw [← hcoc.2, hfp0.2]; exact hcoord_j⟩
    -- Since `dFlatShiftContact` preserves coordinates `1` and `4`, `p0.2 ∈ dFlatOY p0.1 j`!
    have hp0_in_j : p0.2 ∈ dFlatOY p0.1 j := by
      have := hfq0_in_j.1; simp only [dFlatOY, dFlatUY, dFlatShiftContact, Set.mem_ofPred_eq,
        Matrix.cons_val] at this ⊢; exact this
    have hi_in_j : dFlatSkyPt 0 i q ∈ dFlatOY i j := by
      have h1 := hPhiSym p0.1 i hp0_to_i.1
      have h2 := hPhiInv p0.1 i _ hp0_to_i.1
      rw [hp0_to_i.2] at h1 h2
      exact (hPhiCoc_cl i p0.1 j _ h1 (by rw [h2]; exact hp0_in_j)).1
    -- Check `dFlatPhiY i j (dFlatSkyPt x2 i q) = dFlatSkyPt x2 j q'`!
    have hshift_comm : ∀ (σ τ : P1P1Chart) (y : P9Pt), y ∈ dFlatOY σ τ →
        dFlatPhiY σ τ (dFlatShiftContact dFlatV0 σ y) = dFlatShiftContact dFlatV0 τ (dFlatPhiY σ τ y) := by
      intro σ τ y hy
      -- Extract from `hD1.2.2.2.2.2.2.2.2.2.1` (`IsCalibratedAffinePhysicalArrow` for `dFlatMovAffHom`)!
      have hMapMov := hD1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
      have hsame : AtlasSame dFlatOY dFlatPhiY (σ, y) (τ, dFlatPhiY σ τ y) := ⟨hy, rfl⟩
      have hres := hMapMov.1 (σ, y) (τ, dFlatPhiY σ τ y) hy.1 (hPhiSym σ τ hy).1 hsame
      exact hres.2
    have hphi_eq : dFlatPhiY i j (dFlatSkyPt x2 i q) = dFlatSkyPt x2 j q' := by
      have h1 := hPhiSym p0.1 i hp0_to_i.1
      have h2 := hPhiInv p0.1 i _ hp0_to_i.1
      rw [hp0_to_i.2] at h1 h2
      have hcoc := hPhiCoc_cl i p0.1 j _ h1 (by rw [h2]; exact hp0_in_j)
      have heq1 : dFlatPhiY i j (dFlatSkyPt 0 i q) = dFlatPhiY p0.1 j p0.2 := by
        rw [← hcoc.2, h2]
      calc dFlatPhiY i j (dFlatSkyPt x2 i q)
          = dFlatPhiY i j (dFlatShiftContact dFlatV0 i (dFlatSkyPt 0 i q)) := by
              rw [d_flatShiftContact_skyPt]
        _ = dFlatShiftContact dFlatV0 j (dFlatPhiY i j (dFlatSkyPt 0 i q)) :=
              hshift_comm i j _ hi_in_j
        _ = dFlatShiftContact dFlatV0 j (dFlatPhiY p0.1 j p0.2) := by rw [heq1]
        _ = dFlatPhiY p0.1 j (dFlatShiftContact dFlatV0 p0.1 p0.2) := (hshift_comm p0.1 j _ hp0_in_j).symm
        _ = dFlatSkyPt x2 j q' := hfq0_in_j.2
    have hq'1 : q'.1 = p1FactorCoord i.1 j.1 q.1 := by
      have h := congrFun hphi_eq 1
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
        simp [dFlatPhiY, dFlatPhi1, dFlatPhi2, dFlatSkyPt, p1FactorCoord, h1, h2] at h ⊢ <;> exact h.symm
    have hq'2 : q'.2 = p1FactorCoord i.2 j.2 q.2 := by
      have h := congrFun hphi_eq 4
      by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
        simp [dFlatPhiY, dFlatPhi1, dFlatPhi2, dFlatSkyPt, p1FactorCoord, h1, h2] at h ⊢ <;> exact h.symm
    have hqeq : q' = p1p1Coord i j q := Prod.ext hq'1 hq'2
    have hq_back : q = p1p1Coord j i q' := by
      rw [hqeq, d_p1p1Coord_comp]; simp [p1p1Coord, p1FactorCoord]
    refine ⟨hq_back, (hQIn 0 i.1 i.2 q j).mpr ⟨fun h => by simpa [dFlatSkyPt] using hi_in_j.2.1 h, fun _ => hq1,
      fun h => by simpa [dFlatSkyPt] using hi_in_j.2.2 h, fun _ => hq2⟩, ?_⟩
    refine (hQIn x2 j.1 j.2 q' i).mpr ⟨fun h => ?_, fun _ => hq1', fun h => ?_, fun _ => hq2'⟩
    · have h' : i.1 ≠ j.1 := Ne.symm h
      rw [hq'1]; simp only [p1FactorCoord, h', ↓reduceIte, norm_inv]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have hlo : (1 / 2 : ℝ) < ‖q.1‖ := by simpa [dFlatSkyPt] using hi_in_j.2.1 h'
      exact inv_strictAnti₀ (by linarith) hq1
    · have h' : i.2 ≠ j.2 := Ne.symm h
      rw [hq'2]; simp only [p1FactorCoord, h', ↓reduceIte, norm_inv]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      have hlo : (1 / 2 : ℝ) < ‖q.2‖ := by simpa [dFlatSkyPt] using hi_in_j.2.2 h'
      exact inv_strictAnti₀ (by linarith) hq2
  have hPairToOv : ∀ (i j : P1P1Chart) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      OpCompModPair O_flat O_flat dFlatMovAffHom i j W_src W_tgt →
      OpModOvPair O_flat 0 j i W_src W_tgt := by
    intro i j W_src W_tgt hP
    have hsrc_sub : W_src ⊆ opModDomOv O_flat 0 i j := fun pt hpt => by
      obtain ⟨q', hq't, hmap⟩ := (hP.2.2.1 hpt).2
      have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 := by
        have := (hP.2.2.1 hpt).1.1; rw [hO_eq] at this; exact this
      have hq12' : ‖q'.1‖ < 2 ∧ ‖q'.2‖ < 2 := by
        have := hq't.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hS := hMovSky_iff i j pt.1 q' hq12.1 hq12.2.1 hq12'.1 hq12'.2 (by rw [hO_eq] at hmap; exact hmap)
      have hIn_j := (hQIn 0 i.1 i.2 pt.1 j).mp hS.2.1
      rw [hO_eq]
      refine ⟨hq12,
        fun h h0 => by have := hIn_j.1 h; rw [h0, norm_zero] at this; linarith,
        fun h h0 => by have := hIn_j.2.2.1 h; rw [h0, norm_zero] at this; linarith,
        (hQIn 0 i.1 i.2 pt.1 i).mpr (by simp [hq12.1, hq12.2.1]), hS.2.1, ?_, ?_⟩
      · have hin_i := (hQIn 0 i.1 i.2 pt.1 i).mpr (by simp [hq12.1, hq12.2.1])
        have hcoord : atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i = dFlatSkyPt 0 i pt.1 := by
          rw [hQCoord 0 i.1 i.2 pt.1 i hin_i]; simp [p1p1Coord, p1FactorCoord]
        refine ⟨hq12.2.2, ?_⟩
        change f1PhaseToContact (f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i) pt.2) ∈ dFlatOY i j
        rw [hcoord, d_f1PhaseToContact_contactToPhase _ hq12.2.2]
        exact ⟨⟨hq12.1, hq12.2.1⟩, hIn_j.1, hIn_j.2.2.1⟩
      · have hq'eq : p1p1Coord i j pt.1 = q' := by rw [hS.1, d_p1p1Coord_comp]; simp [p1p1Coord, p1FactorCoord]
        dsimp only [id_eq]
        rw [hq'eq]; exact ⟨hq12'.1, hq12'.2, hq12.2.2⟩
    have htgt_sub : W_tgt ⊆ opModDomOv O_flat 0 j i := fun pt' hpt' => by
      obtain ⟨q, hqs, hmap⟩ := hP.2.2.2.2.2.2 pt' hpt'
      have hq12' : ‖pt'.1.1‖ < 2 ∧ ‖pt'.1.2‖ < 2 ∧ pt'.2 ≠ 0 := by
        have := (hP.2.2.2.2.2.1 hpt').1.1; rw [hO_eq] at this; exact this
      have hq12 : ‖q.1‖ < 2 ∧ ‖q.2‖ < 2 := by
        have := (hP.2.2.1 hqs).1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hS := hMovSky_iff i j q pt'.1 hq12.1 hq12.2 hq12'.1 hq12'.2.1 (by rw [hO_eq] at hmap; exact hmap)
      have hIn_i := (hQIn x2 j.1 j.2 pt'.1 i).mp hS.2.2
      rw [hO_eq]
      refine ⟨hq12',
        fun h h0 => by have := hIn_i.1 h; rw [h0, norm_zero] at this; linarith,
        fun h h0 => by have := hIn_i.2.2.1 h; rw [h0, norm_zero] at this; linarith,
        (hQIn 0 j.1 j.2 pt'.1 j).mpr (by simp [hq12'.1, hq12'.2.1]),
        (hQIn 0 j.1 j.2 pt'.1 i).mpr hIn_i, ?_, ?_⟩
      · have hin_j := (hQIn 0 j.1 j.2 pt'.1 j).mpr (by simp [hq12'.1, hq12'.2.1])
        have hcoord : atlasCoord dFlatPhiY (dFlatQ 0 j.1 j.2 pt'.1) j = dFlatSkyPt 0 j pt'.1 := by
          rw [hQCoord 0 j.1 j.2 pt'.1 j hin_j]; simp [p1p1Coord, p1FactorCoord]
        refine ⟨hq12'.2.2, ?_⟩
        change f1PhaseToContact (f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 j.1 j.2 pt'.1) j) pt'.2) ∈ dFlatOY j i
        rw [hcoord, d_f1PhaseToContact_contactToPhase _ hq12'.2.2]
        exact ⟨⟨hq12'.1, hq12'.2.1⟩, hIn_i.1, hIn_i.2.2.1⟩
      · dsimp only [id_eq]
        rw [← hS.1]; exact ⟨hq12.1, hq12.2, hq12'.2.2⟩
    refine ⟨hP.1, hP.2.1, hsrc_sub, hP.2.2.2.1, hP.2.2.2.2.1, htgt_sub, fun pt' hpt' => ?_⟩
    obtain ⟨q, hqs, hmap⟩ := hP.2.2.2.2.2.2 pt' hpt'
    have hq12' : ‖pt'.1.1‖ < 2 ∧ ‖pt'.1.2‖ < 2 := by
      have := (hP.2.2.2.2.2.1 hpt').1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
    have hq12 : ‖q.1‖ < 2 ∧ ‖q.2‖ < 2 := by
      have := (hP.2.2.1 hqs).1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
    have hS := hMovSky_iff i j q pt'.1 hq12.1 hq12.2 hq12'.1 hq12'.2 (by rw [hO_eq] at hmap; exact hmap)
    have hmp : O_flat.modPatch j = j ∧ O_flat.modPatch i = i := by rw [hO_eq]; exact ⟨rfl, rfl⟩
    rw [hmp.1, hmp.2, ← hS.1]; exact hqs
  refine ⟨by rw [hOpAff_eq]; exact hD1.2.2.2.2.2.2.2.2.2.1, hFlatModAt x2,
    fun ab1 ab2 z i hin => by rw [hO_eq] at hin ⊢; exact (hPhiSym _ i hin).1,
    fun ab1' ab2' z' j hin => by
      rw [hO_eq] at hin ⊢
      refine ⟨(hPhiSym _ j hin).1, fun t' ht' => ⟨ht', ?_⟩⟩
      rw [d_f1PhaseToContact_contactToPhase _ ht']; exact (hPhiSym _ j hin).1,
    hKSheaf, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Normalized unitary TOp = f1ZOne & pairwise overlap descent
    intro i1 i2 j1 j2
    set Dov := opCompDov O_flat O_flat dFlatMovAffHom i1 i2 j1 j2
    have hDov_o : IsOpen Dov := by
      -- `Dov` is open as intersection of preimages of open sets under `f1PhaseToContact` and `dFlatPhiPhase`!
      have hP2C : ContinuousOn f1PhaseToContact f1ConicSector := continuousOn_pi.mpr fun k => by
        fin_cases k
        · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn
        · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn
        · exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
            ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
        · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
            ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
        · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn
      have hO_o := (hFlatObj.1.2.1 j1 j2).1
      have hOY_open : ∀ σ τ, IsOpen (dFlatOY σ τ) := fun σ τ => (hD1.1.1.1.2.1 σ τ).1
      have hDov_eq : Dov = O_flat.OOp j1 j2 ∩
          {q | f1PhaseToContact q ∈ dFlatOY j1 i1} ∩
          {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2} ∩
          {q | dFlatPhiY j1 i1 (f1PhaseToContact q) ∈ dFlatOY i1 i2} := by
        ext q
        simp only [Dov, opCompDov, opCompPhaseMap, dFlatMovAffHom, f1ContactSymplect,
          atlasCoord, AtlasInChart, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hO_eq]
        dsimp only [Set.mem_ofPred_eq]
        have hsh : ∀ σ τ y, dFlatShiftContact (-dFlatV0) σ y ∈ dFlatOY σ τ ↔ y ∈ dFlatOY σ τ := by
          intro σ τ y; simp [dFlatOY, dFlatUY, dFlatShiftContact]
        have hsh_phi : ∀ σ τ y, y ∈ dFlatOY σ τ →
            dFlatPhiY σ τ (dFlatShiftContact (-dFlatV0) σ y) =
              dFlatShiftContact (-dFlatV0) τ (dFlatPhiY σ τ y) := by
          intro σ τ y hy
          have hMapInv := hD1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
          exact (hMapInv.1 (σ, y) (τ, dFlatPhiY σ τ y) hy.1 (hPhiSym σ τ hy).1 ⟨hy, rfl⟩).2
        constructor
        · rintro ⟨hqO, _, _, hin1, hin2, hop1, _⟩
          have h1 : f1PhaseToContact q ∈ dFlatOY j1 i1 := (hsh j1 i1 _).mp hin1
          have h2 : dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2 := (hsh j2 i2 _).mp hin2
          have h3 : dFlatPhiY j1 i1 (f1PhaseToContact q) ∈ dFlatOY i1 i2 := by
            have ht1 : dFlatCY i1 j1 (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q))) * q.2 0 ≠ 0 :=
              hop1.1
            have hmem : f1PhaseToContact (f1ContactToPhase
                (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q)))
                (dFlatCY i1 j1 (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q))) * q.2 0)) ∈
                dFlatOY i1 i2 := hop1.2
            rw [d_f1PhaseToContact_contactToPhase _ ht1, hsh_phi j1 i1 _ h1] at hmem
            exact (hsh i1 i2 _).mp hmem
          exact ⟨⟨⟨hqO, h1⟩, h2⟩, h3⟩
        · rintro ⟨⟨⟨hqO, h1⟩, h2⟩, h3⟩
          have hp0 : q.2 0 ≠ 0 := hqO.1
          have hin1 : dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q) ∈ dFlatOY j1 i1 := (hsh j1 i1 _).mpr h1
          have hin2 : dFlatShiftContact (-dFlatV0) j2 (dFlatPhiY j1 j2 (f1PhaseToContact q)) ∈ dFlatOY j2 i2 := (hsh j2 i2 _).mpr h2
          have hphi1_in : dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q)) ∈ dFlatOY i1 i2 := by
            rw [hsh_phi j1 i1 _ h1]; exact (hsh i1 i2 _).mpr h3
          have hc1 : dFlatCY i1 j1 (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q))) ≠ 0 :=
            d_flatCY_ne_zero (hPhiSym j1 i1 hin1)
          have hc_j12 : dFlatCY j1 j2 (f1PhaseToContact q) ≠ 0 := d_flatCY_ne_zero hqO.2
          have hq2_p0 : (dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc_j12) hp0
          have hq2_c : f1PhaseToContact (f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q))
              ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)) = dFlatPhiY j1 j2 (f1PhaseToContact q) :=
            d_f1PhaseToContact_contactToPhase _ hq2_p0
          have hc2 : dFlatCY i2 j2 (dFlatPhiY j2 i2 (dFlatShiftContact (-dFlatV0) j2 (dFlatPhiY j1 j2 (f1PhaseToContact q)))) ≠ 0 :=
            d_flatCY_ne_zero (hPhiSym j2 i2 hin2)
          have h1_mem : f1PhaseToContact (f1ContactToPhase
              (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q)))
              (dFlatCY i1 j1 (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q))) * q.2 0)) ∈
              dFlatOY i1 i2 := by
            rw [d_f1PhaseToContact_contactToPhase _ (mul_ne_zero hc1 hp0)]; exact hphi1_in
          have h2a_ne : dFlatCY i2 j2 (dFlatPhiY j2 i2 (dFlatShiftContact (-dFlatV0) j2
              (f1PhaseToContact (f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q))
                ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0))))) *
              ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := by
            rw [hq2_c]; exact mul_ne_zero hc2 hq2_p0
          have h2b_mem : f1PhaseToContact (f1ContactToPhase (dFlatPhiY j2 i2 (dFlatShiftContact (-dFlatV0) j2
              (f1PhaseToContact (f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q))
                ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)))))
              (dFlatCY i2 j2 (dFlatPhiY j2 i2 (dFlatShiftContact (-dFlatV0) j2
                (f1PhaseToContact (f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q))
                  ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0))))) *
                ((dFlatCY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0))) ∈ dFlatUY i2 := by
            rw [hq2_c, d_f1PhaseToContact_contactToPhase _ (mul_ne_zero hc2 hq2_p0)]
            exact (hPhiSym j2 i2 hin2).1
          exact ⟨hqO, hqO.2.1, (hPhiSym j1 j2 hqO.2).1, hin1, hin2, ⟨mul_ne_zero hc1 hp0, h1_mem⟩, ⟨h2a_ne, h2b_mem⟩⟩
      rw [hDov_eq]
      have hSub1 : O_flat.OOp j1 j2 ⊆ f1ConicSector := fun _ h => (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 h)
      have hOpen1 : IsOpen (O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) :=
        (hP2C.mono hSub1).isOpen_inter_preimage hO_o (hOY_open j1 i1)
      have hSub2 : O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1} ⊆ dFlatPhaseDom j1 j2 :=
        fun q hq => by
          have hqO : q ∈ O_flat.OOp j1 j2 := hq.1; rw [hO_eq] at hqO
          refine ⟨hqO.1, ?_, ?_⟩
          · by_cases h1 : j1.1 = j2.1; · exact Or.inl h1
            · exact Or.inr ⟨by simpa [f1PhaseToContact] using hqO.2.2.1 h1, by simpa [f1PhaseToContact] using hqO.2.1.1⟩
          · by_cases h2 : j1.2 = j2.2; · exact Or.inl h2
            · exact Or.inr ⟨by simpa [f1PhaseToContact] using hqO.2.2.2 h2, by simpa [f1PhaseToContact] using hqO.2.1.2⟩
      have hCont2 : ContinuousOn (fun q => f1PhaseToContact (dFlatPhiPhase j1 j2 q))
          (O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) :=
        hP2C.comp ((d_flatPhiPhase_cont j1 j2).mono hSub2) fun q hq => by
          have hqO := hq.1; rw [hO_eq] at hqO; exact d_flatPhiPhase_mem_conic ⟨hqO.1, hqO.2⟩
      have hOpen2 : IsOpen ((O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
          {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2}) := by
        have heq : (O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
            {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2} =
            (O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
            {q | f1PhaseToContact (dFlatPhiPhase j1 j2 q) ∈ dFlatOY j2 i2} := by
          ext q; refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
          · have hqO := h.1.1; rw [hO_eq] at hqO
            change f1PhaseToContact (dFlatPhiPhase j1 j2 q) ∈ dFlatOY j2 i2
            rw [d_f1PhaseToContact_flatPhiPhase ⟨hqO.1, hqO.2⟩]; exact h.2
          · have hqO := h.1.1; rw [hO_eq] at hqO
            change dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2
            rw [← d_f1PhaseToContact_flatPhiPhase ⟨hqO.1, hqO.2⟩]; exact h.2
        rw [heq]; exact hCont2.isOpen_inter_preimage hOpen1 (hOY_open j2 i2)
      have hSub3 : (O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
          {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2} ⊆ dFlatPhaseDom j1 i1 := fun q hq => by
        have hqO := hq.1.1; rw [hO_eq] at hqO
        refine ⟨hqO.1, ?_, ?_⟩
        · by_cases h1 : j1.1 = i1.1; · exact Or.inl h1
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hq.1.2.2.1 h1, by simpa [f1PhaseToContact] using hq.1.2.1.1⟩
        · by_cases h2 : j1.2 = i1.2; · exact Or.inl h2
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hq.1.2.2.2 h2, by simpa [f1PhaseToContact] using hq.1.2.1.2⟩
      have hCont3 : ContinuousOn (fun q => f1PhaseToContact (dFlatPhiPhase j1 i1 q))
          ((O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
            {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2}) :=
        hP2C.comp ((d_flatPhiPhase_cont j1 i1).mono hSub3) fun q hq => by
          have hqO := hq.1.1; rw [hO_eq] at hqO; exact d_flatPhiPhase_mem_conic ⟨hqO.1, hq.1.2⟩
      have heq3 : ((O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
          {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2}) ∩
          {q | dFlatPhiY j1 i1 (f1PhaseToContact q) ∈ dFlatOY i1 i2} =
          ((O_flat.OOp j1 j2 ∩ {q | f1PhaseToContact q ∈ dFlatOY j1 i1}) ∩
            {q | dFlatPhiY j1 j2 (f1PhaseToContact q) ∈ dFlatOY j2 i2}) ∩
          {q | f1PhaseToContact (dFlatPhiPhase j1 i1 q) ∈ dFlatOY i1 i2} := by
        ext q; refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
        · have hqO := h.1.1.1; rw [hO_eq] at hqO
          change f1PhaseToContact (dFlatPhiPhase j1 i1 q) ∈ dFlatOY i1 i2
          rw [d_f1PhaseToContact_flatPhiPhase ⟨hqO.1, h.1.1.2⟩]; exact h.2
        · have hqO := h.1.1.1; rw [hO_eq] at hqO
          change dFlatPhiY j1 i1 (f1PhaseToContact q) ∈ dFlatOY i1 i2
          rw [← d_f1PhaseToContact_flatPhiPhase ⟨hqO.1, h.1.1.2⟩]; exact h.2
      rw [heq3]; exact hCont3.isOpen_inter_preimage hOpen2 (hOY_open i1 i2)
    have hDov_c : f1IsConic Dov := fun q hq c hc => by
      have hp0 : q.2 0 ≠ 0 := (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 hq.1)
      have hph_hom : ∀ (i j : P1P1Chart) (z : F1PhasePt),
          opCompPhaseMap O_flat dFlatMovAffHom i j (z.1, c • z.2) =
            ((opCompPhaseMap O_flat dFlatMovAffHom i j z).1, c • (opCompPhaseMap O_flat dFlatMovAffHom i j z).2) := by
        intro i j z
        simp only [opCompPhaseMap, d_f1PhaseToContact_smul hc, f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
        ext k <;> fin_cases k <;> simp <;> ring
      refine ⟨(hFlatObj.1.2.1 j1 j2).2.1 q hq.1 c hc,
        by rw [d_f1PhaseToContact_smul hc]; exact hq.2.1,
        by rw [d_f1PhaseToContact_smul hc]; exact hq.2.2.1,
        by rw [d_f1PhaseToContact_smul hc]; exact hq.2.2.2.1,
        by rw [d_f1PhaseToContact_smul hc]; exact hq.2.2.2.2.1,
        by rw [hph_hom]; exact (hFlatObj.1.2.1 i1 i2).2.1 _ hq.2.2.2.2.2.1 c hc,
        by
          have hsym_hom : f1ContactSymplect (O_flat.phiY j1 j2) (O_flat.cY j1 j2) (q.1, c • q.2) =
              ((f1ContactSymplect (O_flat.phiY j1 j2) (O_flat.cY j1 j2) q).1,
               c • (f1ContactSymplect (O_flat.phiY j1 j2) (O_flat.cY j1 j2) q).2) := by
            rw [hO_eq]; exact d_flatPhiPhase_hom hc
          rw [hsym_hom, hph_hom]; exact (hFlatObj.1.1 i2).2 _ hq.2.2.2.2.2.2 c hc⟩
    have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 Dov hDov_o hDov_c).1
    refine ⟨h1, ⟨h1.1, fun _ _ => by dsimp only [c_mov]; simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
      by dsimp only [c_mov]; rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1,
      by dsimp only [c_mov]; rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1,
      fun V_src V_tgt hVso hVsc hVss hVto hVtc hVts hMaps m P hP => ?_⟩
    -- Prove `flatStraightOp (-dFlatV0) j1 (flatPhiOp j1 i1 (flatPhiOp i1 i2 P)) = flatPhiOp j1 j2 (flatStraightOp (-dFlatV0) j2 (flatPhiOp j2 i2 P))`!
    set V_str : Set F1PhasePt := f1ConicSector ∩ dFlatStraightPhase dFlatV0 j1 ⁻¹' V_tgt
    have hStrCont : Continuous (dFlatStraightPhase dFlatV0 j1) := d_flatStraightPhase_cont dFlatV0 j1
    have hStrInv : ∀ (v : MPt) (σ : P1P1Chart) (q : F1PhasePt),
        dFlatStraightPhase v σ (dFlatStraightPhase (-v) σ q) = q := d_flatStraightPhase_inv
    have hVstro : IsOpen V_str := d_f1ConicSector_open.inter (hVto.preimage hStrCont)
    have hVstrc : f1IsConic V_str := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by
      have hhom : dFlatStraightPhase dFlatV0 j1 (q.1, c • q.2) =
          ((dFlatStraightPhase dFlatV0 j1 q).1, c • (dFlatStraightPhase dFlatV0 j1 q).2) := by
        ext k <;> fin_cases k <;> simp [dFlatStraightPhase] <;> ring
      change dFlatStraightPhase dFlatV0 j1 (q.1, c • q.2) ∈ V_tgt
      rw [hhom]; exact hVtc _ hq.2 c hc⟩
    have hVstr_sub : V_str ⊆ dFlatPhaseDom j1 i1 ∩ dFlatPhaseDom j1 i2 ∧
        V_str ⊆ dFlatPhaseDom j1 j2 ∧
        Set.MapsTo (dFlatPhiPhase j1 i1) V_str (dFlatPhaseDom i1 i2) ∧
        Set.MapsTo (dFlatPhiPhase j1 j2) V_str (dFlatPhaseDom j2 i2) ∧
        Set.MapsTo (dFlatPhiPhase j1 i2) V_str V_src := by
      -- For `q' ∈ V_str`, `q := dFlatStraightPhase dFlatV0 j1 q' ∈ V_tgt ⊆ Dov`, and `q' = dFlatStraightPhase (-dFlatV0) j1 q`!
      have hback : ∀ q' ∈ V_str, dFlatStraightPhase (-dFlatV0) j1 (dFlatStraightPhase dFlatV0 j1 q') = q' :=
        fun q' _ => by simpa [neg_neg] using hStrInv (-dFlatV0) j1 q'
      have hDom_of_OY : ∀ (σ τ : P1P1Chart) (z : F1PhasePt),
          z.2 0 ≠ 0 → f1PhaseToContact z ∈ dFlatOY σ τ → z ∈ dFlatPhaseDom σ τ := fun σ τ z hp0 hOy =>
        ⟨hp0,
          by by_cases h1 : σ.1 = τ.1; · exact Or.inl h1
             · exact Or.inr ⟨by simpa [f1PhaseToContact] using hOy.2.1 h1, by simpa [f1PhaseToContact] using hOy.1.1⟩,
          by by_cases h2 : σ.2 = τ.2; · exact Or.inl h2
             · exact Or.inr ⟨by simpa [f1PhaseToContact] using hOy.2.2 h2, by simpa [f1PhaseToContact] using hOy.1.2⟩⟩
      have hEq_all : ∀ q' ∈ V_str,
          let q := dFlatStraightPhase dFlatV0 j1 q'
          q ∈ V_tgt ∧ q' = dFlatStraightPhase (-dFlatV0) j1 q ∧
          f1PhaseToContact q' ∈ dFlatOY j1 i1 ∧
          f1PhaseToContact q' ∈ dFlatOY j1 j2 ∧
          dFlatPhiY j1 i1 (f1PhaseToContact q') ∈ dFlatOY i1 i2 ∧
          dFlatPhiY j1 j2 (f1PhaseToContact q') ∈ dFlatOY j2 i2 ∧
          dFlatPhiPhase j1 i2 q' = opCompPhaseMap O_flat dFlatMovAffHom i2 j2 (dFlatPhiPhase j1 j2 q) := by
        intro q' hq'
        set q := dFlatStraightPhase dFlatV0 j1 q'
        have hqVt : q ∈ V_tgt := hq'.2
        have hqD : q ∈ opCompDov O_flat O_flat dFlatMovAffHom i1 i2 j1 j2 := hVts hqVt
        have hq'eq : q' = dFlatStraightPhase (-dFlatV0) j1 q := (hback q' hq').symm
        have hp0q : q.2 0 ≠ 0 := hq'.1
        have hq'c : f1PhaseToContact q' = dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q) := by
          rw [hq'eq, ← d_flatShiftContact_toPhase (-dFlatV0) j1 hp0q, d_f1PhaseToContact_contactToPhase _ hp0q]
        have h1 : f1PhaseToContact q' ∈ dFlatOY j1 i1 := by rw [hq'c]; rw [hO_eq] at hqD; exact hqD.2.2.2.1
        have h2 : f1PhaseToContact q' ∈ dFlatOY j1 j2 := by
          rw [hq'c]; rw [hO_eq] at hqD
          simpa [dFlatOY, dFlatUY, dFlatShiftContact] using hqD.1.2
        have h3 : dFlatPhiY j1 i1 (f1PhaseToContact q') ∈ dFlatOY i1 i2 := by
          have hop1 := hqD.2.2.2.2.2.1
          have hqDt : q ∈ opCompDtgt O_flat O_flat dFlatMovAffHom i1 j1 := by
            rw [hO_eq] at hqD hop1 ⊢
            exact ⟨⟨hqD.1.1, hqD.1.2.1⟩, hqD.2.1, hqD.2.2.2.1, ⟨hop1.1, hop1.2.1⟩⟩
          rw [hPhaseMov i1 j1 q hqDt, ← hq'eq] at hop1
          rw [hO_eq] at hop1
          simpa [d_f1PhaseToContact_flatPhiPhase ⟨hq'.1, h1⟩] using hop1.2
        have hsh_phi : ∀ σ τ y, y ∈ dFlatOY σ τ →
            dFlatPhiY σ τ (dFlatShiftContact (-dFlatV0) σ y) =
              dFlatShiftContact (-dFlatV0) τ (dFlatPhiY σ τ y) := by
          intro σ τ y hy
          have hMapInv := hD1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
          exact (hMapInv.1 (σ, y) (τ, dFlatPhiY σ τ y) hy.1 (hPhiSym σ τ hy).1 ⟨hy, rfl⟩).2
        have h4 : dFlatPhiY j1 j2 (f1PhaseToContact q') ∈ dFlatOY j2 i2 := by
          rw [hq'c, hsh_phi j1 j2 _ (by rw [hO_eq] at hqD; exact hqD.1.2)]
          rw [hO_eq] at hqD; exact hqD.2.2.2.2.1
        have h5 : dFlatPhiPhase j1 i2 q' = opCompPhaseMap O_flat dFlatMovAffHom i2 j2 (dFlatPhiPhase j1 j2 q) := by
          have hq2_in : dFlatPhiPhase j1 j2 q ∈ opCompDtgt O_flat O_flat dFlatMovAffHom i2 j2 := by
            have hqO : q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ dFlatOY j1 j2 := by
              rw [hO_eq] at hqD; exact ⟨hqD.1.1, hqD.1.2⟩
            rw [hO_eq] at hqD ⊢
            refine ⟨⟨d_flatPhiPhase_mem_conic hqO, by rw [d_f1PhaseToContact_flatPhiPhase hqO]; exact (hPhiSym j1 j2 hqO.2).1⟩,
              by rw [d_f1PhaseToContact_flatPhiPhase hqO]; exact hqD.2.2.1,
              by rw [d_f1PhaseToContact_flatPhiPhase hqO]; exact hqD.2.2.2.2.1, hqD.2.2.2.2.2.2⟩
          rw [hPhaseMov i2 j2 _ hq2_in]
          have hcomm_ph : dFlatStraightPhase (-dFlatV0) j2 (dFlatPhiPhase j1 j2 q) = dFlatPhiPhase j1 j2 q' := by
            have hqO : q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ dFlatOY j1 j2 := by
              rw [hO_eq] at hqD; exact ⟨hqD.1.1, hqD.1.2⟩
            have hp0' := d_flatPhiPhase_mem_conic hqO
            rw [← d_flatShiftContact_toPhase (-dFlatV0) j2 hp0', d_f1PhaseToContact_flatPhiPhase hqO,
              ← hsh_phi j1 j2 _ hqO.2, ← hq'c]
            have hceq : dFlatCY j1 j2 (f1PhaseToContact q') = dFlatCY j1 j2 (f1PhaseToContact q) := by
              rw [hq'c]; simp [dFlatCY, dFlatShiftContact]
            change f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q')) ((dFlatPhiPhase j1 j2 q).2 0) =
              f1ContactToPhase (dFlatPhiY j1 j2 (f1PhaseToContact q')) ((dFlatCY j1 j2 (f1PhaseToContact q'))⁻¹ * q'.2 0)
            rw [hceq]
            congr 1
          rw [hcomm_ph]
          have hcoc := hPhiCoc_cl j1 j2 i2 (f1PhaseToContact q') h2 h4
          have hc_coc : dFlatCY j2 i2 (dFlatPhiY j1 j2 (f1PhaseToContact q')) *
              dFlatCY j1 j2 (f1PhaseToContact q') = dFlatCY j1 i2 (f1PhaseToContact q') :=
            hCY_coc j1 j2 i2 (f1PhaseToContact q') h2 h4
          have hpc2 : f1PhaseToContact (dFlatPhiPhase j1 j2 q') = dFlatPhiY j1 j2 (f1PhaseToContact q') :=
            d_f1PhaseToContact_flatPhiPhase ⟨hq'.1, h2⟩
          change f1ContactToPhase (dFlatPhiY j1 i2 (f1PhaseToContact q')) ((dFlatCY j1 i2 (f1PhaseToContact q'))⁻¹ * q'.2 0) =
            f1ContactToPhase (dFlatPhiY j2 i2 (f1PhaseToContact (dFlatPhiPhase j1 j2 q')))
              ((dFlatCY j2 i2 (f1PhaseToContact (dFlatPhiPhase j1 j2 q')))⁻¹ * (dFlatPhiPhase j1 j2 q').2 0)
          rw [hpc2, hcoc.2]
          congr 1
          change (dFlatCY j1 i2 (f1PhaseToContact q'))⁻¹ * q'.2 0 =
            (dFlatCY j2 i2 (dFlatPhiY j1 j2 (f1PhaseToContact q')))⁻¹ * ((dFlatCY j1 j2 (f1PhaseToContact q'))⁻¹ * q'.2 0)
          rw [← mul_assoc, ← mul_inv, hc_coc]
        exact ⟨hqVt, hq'eq, h1, h2, h3, h4, h5⟩
      refine ⟨fun q' hq' => ⟨hDom_of_OY j1 i1 q' hq'.1 (hEq_all q' hq').2.2.1,
          hDom_of_OY j1 i2 q' hq'.1 (hPhiCoc_cl j1 i1 i2 _ (hEq_all q' hq').2.2.1 (hEq_all q' hq').2.2.2.2.1).1⟩,
        fun q' hq' => hDom_of_OY j1 j2 q' hq'.1 (hEq_all q' hq').2.2.2.1,
        fun q' hq' => hDom_of_OY i1 i2 _ (d_flatPhiPhase_mem_conic ⟨hq'.1, (hEq_all q' hq').2.2.1⟩)
          (by rw [d_f1PhaseToContact_flatPhiPhase ⟨hq'.1, (hEq_all q' hq').2.2.1⟩]; exact (hEq_all q' hq').2.2.2.2.1),
        fun q' hq' => hDom_of_OY j2 i2 _ (d_flatPhiPhase_mem_conic ⟨hq'.1, (hEq_all q' hq').2.2.2.1⟩)
          (by rw [d_f1PhaseToContact_flatPhiPhase ⟨hq'.1, (hEq_all q' hq').2.2.2.1⟩]; exact (hEq_all q' hq').2.2.2.2.2.1),
        fun q' hq' => by
          have h := hEq_all q' hq'
          rw [h.2.2.2.2.2.2]
          have hM := hMaps h.1
          dsimp only [c_mov] at hM
          rw [hO_eq] at hM ⊢
          exact hM⟩
    have hL_coc : f1ZEqOn V_str (flatPhiOp j1 i1 (flatPhiOp i1 i2 P)) (flatPhiOp j1 i2 P) :=
      hPhiCoc j1 i1 i2 V_src V_str m P hVso hVsc (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 i2).1 h)
        hVstro hVstrc hVstr_sub.1 hVstr_sub.2.2.1 hVstr_sub.2.2.2.2 hP
    have hR_coc : f1ZEqOn V_str (flatPhiOp j1 j2 (flatPhiOp j2 i2 P)) (flatPhiOp j1 i2 P) :=
      hPhiCoc j1 j2 i2 V_src V_str m P hVso hVsc (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 i2).1 h)
        hVstro hVstrc (fun q hq => ⟨hVstr_sub.2.1 hq, (hVstr_sub.1 hq).2⟩)
        hVstr_sub.2.2.2.1 hVstr_sub.2.2.2.2 hP
    have hMaps_str : Set.MapsTo (dFlatStraightPhase (-dFlatV0) j1) V_tgt V_str := fun q hq =>
      ⟨show q ∈ f1ConicSector from (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 (hVts hq).1), by
        change dFlatStraightPhase dFlatV0 j1 (dFlatStraightPhase (-dFlatV0) j1 q) ∈ V_tgt
        rw [hStrInv dFlatV0 j1 q]; exact hq⟩
    have hStrLoc := hStrSheaf (-dFlatV0) j1 V_str V_tgt hVstro hVstrc (fun _ h => h.1) hVto hVtc
      (fun _ h => (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 (hVts h).1)) hMaps_str
    have hStepL := hStrLoc.1 _ _ hL_coc
    have hStepR := hStrLoc.1 _ _ hR_coc
    -- Commute `flatStraightOp (-dFlatV0) j1` across `flatPhiOp j1 j2`!
    set V_mid : Set F1PhasePt := dFlatPhaseDom j2 i2 ∩ dFlatPhiPhase j2 i2 ⁻¹' V_src
    have hVmido : IsOpen V_mid := (d_flatPhiPhase_cont j2 i2).isOpen_inter_preimage (d_flatPhaseDom_open j2 i2) hVso
    have hVmidc : f1IsConic V_mid := fun q hq c hc => ⟨⟨mul_ne_zero hc hq.1.1, hq.1.2⟩, by
      change dFlatPhiPhase j2 i2 (q.1, c • q.2) ∈ V_src
      rw [d_flatPhiPhase_hom hc]; exact hVsc _ hq.2 c hc⟩
    have hP_j2i2 : f1ZIsAnalytic m V_mid (flatPhiOp j2 i2 P) :=
      ((hPhiSheaf j2 i2 V_src V_mid hVso hVsc (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 i2).1 h)
        hVmido hVmidc Set.inter_subset_left (fun _ h => h.2)).2.2.2.2.1 m P hP).1
    have hComm := hStrComm (-dFlatV0) j1 j2 V_mid V_tgt m (flatPhiOp j2 i2 P) hVmido hVmidc
      (fun _ h => h.1.1) hVto hVtc (fun q hq => by
        have hqO := (hVts hq).1; rw [hO_eq] at hqO
        refine ⟨hqO.1, ?_, ?_⟩
        · by_cases h1 : j1.1 = j2.1; · exact Or.inl h1
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hqO.2.2.1 h1, by simpa [f1PhaseToContact] using hqO.2.1.1⟩
        · by_cases h2 : j1.2 = j2.2; · exact Or.inl h2
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hqO.2.2.2 h2, by simpa [f1PhaseToContact] using hqO.2.1.2⟩)
      (fun q hq => by
        have hq' := hMaps_str hq
        refine ⟨hVstr_sub.2.2.2.1 hq', ?_⟩
        have hP' := hVstr_sub.2.2.2.2 hq'
        -- `dFlatPhiPhase j2 i2 (dFlatPhiPhase j1 j2 q') = dFlatPhiPhase j1 i2 q' ∈ V_src`!
        have hqD : q ∈ opCompDov O_flat O_flat dFlatMovAffHom i1 i2 j1 j2 := hVts hq
        have hp0 : q.2 0 ≠ 0 := (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 hqD.1)
        have hq'c : f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q) =
            dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q) := by
          rw [← d_flatShiftContact_toPhase (-dFlatV0) j1 hp0, d_f1PhaseToContact_contactToPhase _ hp0]
        have hsh_phi : ∀ σ τ y, y ∈ dFlatOY σ τ →
            dFlatPhiY σ τ (dFlatShiftContact (-dFlatV0) σ y) =
              dFlatShiftContact (-dFlatV0) τ (dFlatPhiY σ τ y) := by
          intro σ τ y hy
          have hMapInv := hD1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
          exact (hMapInv.1 (σ, y) (τ, dFlatPhiY σ τ y) hy.1 (hPhiSym σ τ hy).1 ⟨hy, rfl⟩).2
        have h2 : f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q) ∈ dFlatOY j1 j2 := by
          rw [hq'c]; rw [hO_eq] at hqD; simpa [dFlatOY, dFlatUY, dFlatShiftContact] using hqD.1.2
        have h4 : dFlatPhiY j1 j2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)) ∈ dFlatOY j2 i2 := by
          rw [hq'c, hsh_phi j1 j2 _ (by rw [hO_eq] at hqD; exact hqD.1.2)]
          rw [hO_eq] at hqD; exact hqD.2.2.2.2.1
        have hcoc := hPhiCoc_cl j1 j2 i2 _ h2 h4
        have hc_coc : dFlatCY j2 i2 (dFlatPhiY j1 j2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q))) *
            dFlatCY j1 j2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)) =
            dFlatCY j1 i2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)) :=
          hCY_coc j1 j2 i2 _ h2 h4
        have heq : dFlatPhiPhase j2 i2 (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q)) =
            dFlatPhiPhase j1 i2 (dFlatStraightPhase (-dFlatV0) j1 q) := by
          have hpc2 : f1PhaseToContact (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q)) =
              dFlatPhiY j1 j2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)) :=
            d_f1PhaseToContact_flatPhiPhase ⟨hp0, h2⟩
          change f1ContactToPhase (dFlatPhiY j2 i2 (f1PhaseToContact (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q))))
              ((dFlatCY j2 i2 (f1PhaseToContact (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q))))⁻¹ *
                (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q)).2 0) =
            f1ContactToPhase (dFlatPhiY j1 i2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)))
              ((dFlatCY j1 i2 (f1PhaseToContact (dFlatStraightPhase (-dFlatV0) j1 q)))⁻¹ *
                (dFlatStraightPhase (-dFlatV0) j1 q).2 0)
          rw [hpc2, hcoc.2]
          congr 1
          change (dFlatCY j2 i2 (dFlatPhiY j1 j2 _))⁻¹ * ((dFlatCY j1 j2 _)⁻¹ * q.2 0) =
            (dFlatCY j1 i2 _)⁻¹ * q.2 0
          rw [← mul_assoc, ← mul_inv, hc_coc]
        change dFlatPhiPhase j2 i2 (dFlatPhiPhase j1 j2 (dFlatStraightPhase (-dFlatV0) j1 q)) ∈ V_src
        rw [heq]; exact hP') hP_j2i2
    have hMain : f1ZEqOn V_tgt (c_mov.kOp i1 j1 (O_flat.phiOp i1 i2 P))
        (O_flat.phiOp j1 j2 (c_mov.kOp i2 j2 P)) := fun deg q hq => by
      have hph_eq : O_flat.phiOp i1 i2 = flatPhiOp i1 i2 ∧ O_flat.phiOp j1 j2 = flatPhiOp j1 j2 := by
        rw [hO_eq]; exact ⟨rfl, rfl⟩
      dsimp only [c_mov]
      rw [hph_eq.1, hph_eq.2]
      exact (hStepL deg q hq).trans ((hStepR deg q hq).symm.trans (hComm deg q hq))
    have hRhs_ana : f1ZIsAnalytic m V_tgt (O_flat.phiOp j1 j2 (c_mov.kOp i2 j2 P)) := by
      have hLhs_ana : f1ZIsAnalytic m V_tgt (c_mov.kOp i1 j1 (O_flat.phiOp i1 i2 P)) := by
        have hP_j1i2 : f1ZIsAnalytic m V_str (flatPhiOp j1 i2 P) :=
          ((hPhiSheaf j1 i2 V_src V_str hVso hVsc (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 i2).1 h)
            hVstro hVstrc (fun q hq => (hVstr_sub.1 hq).2) hVstr_sub.2.2.2.2).2.2.2.2.1 m P hP).1
        have hP_str := (hStrLoc.2.2.2.2.1 m _ hP_j1i2).1
        exact hA.2.2.2.2.2.2.2.2.2.2.2.1 m V_tgt _ _ hP_str (fun deg q hq => by
          have hph_eq : O_flat.phiOp i1 i2 = flatPhiOp i1 i2 := by rw [hO_eq]
          dsimp only [c_mov]
          rw [hph_eq]; exact (hStepL deg q hq).symm)
      exact hA.2.2.2.2.2.2.2.2.2.2.2.1 m V_tgt _ _ hLhs_ana hMain
    have h1V := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hVto hVtc).1
    have hL1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m _ hRhs_ana.1).1
    have hP1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m V_tgt f1ZOne _ h1V hRhs_ana
    have hR1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m _ (by simpa using hP1.1)).2
    intro deg q hq
    dsimp only [c_mov]
    rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hMain deg q hq).trans ((hL1 deg q hq).symm.trans (hR1 deg q hq).symm)
  · -- (3) Triple overlap associator descent (all TOp = COp = f1ZOne)
    intro i1 i2 i3 j1 j2 j3
    dsimp only [c_mov]
    set D3 := opCompD3 O_flat O_flat dFlatMovAffHom i1 i2 i3 j1 j2 j3
    have hCOp_eq : O_flat.COp j1 j2 j3 = f1ZOne ∧ O_flat.COp i1 i2 i3 = f1ZOne := by
      rw [hO_eq]; exact ⟨rfl, rfl⟩
    have hPhi1_j1j2 : f1ZEqOn (O_flat.OOp j1 j2) (O_flat.phiOp j1 j2 f1ZOne) f1ZOne := by
      have hLoc := hFlatObj.2.1 j1 j2 (O_flat.UOp j2) (O_flat.OOp j1 j2)
        (hFlatObj.1.1 j2).1 (hFlatObj.1.1 j2).2 subset_rfl
        (hFlatObj.1.2.1 j1 j2).1 (hFlatObj.1.2.1 j1 j2).2.1 subset_rfl
        (fun q hq => (hFlatObj.1.2.1 j2 j1).2.2 ((hFlatObj.2.2.2.2.2.1 j1 j2).2 hq))
      exact hLoc.2.1
    have hD3_O : D3 ⊆ O_flat.OOp j1 j2 := fun _ h => (hFlatObj.1.2.2.1 j1 j2 j3).2.2.1 h.1
    have hPhi1_D3 : f1ZEqOn D3 (O_flat.phiOp j1 j2 f1ZOne) f1ZOne :=
      fun deg q hq => hPhi1_j1j2 deg q (hD3_O hq)
    have h1_in : f1InFiltration 0 (O_flat.OOp j1 j2) f1ZOne :=
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp j1 j2) (hFlatObj.1.2.1 j1 j2).1 (hFlatObj.1.2.1 j1 j2).2.1).1.1
    have hL : f1ZEqOn (O_flat.OOp j1 j2) (f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (O_flat.phiOp j1 j2 f1ZOne)) f1ZOne) f1ZOne := by
      have h1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp j1 j2) 0 0 f1ZOne f1ZOne
        (O_flat.phiOp j1 j2 f1ZOne) f1ZOne (hFlatObj.1.2.1 j1 j2).1 (fun _ _ _ => rfl) hPhi1_j1j2
      have h11 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp j1 j2) 0 f1ZOne h1_in).1
      have hStep : f1ZEqOn (O_flat.OOp j1 j2) (f1ZProd 0 0 f1ZOne (O_flat.phiOp j1 j2 f1ZOne)) f1ZOne :=
        fun deg q hq => (h1 deg q hq).trans (h11 deg q hq)
      have h2 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp j1 j2) 0 0 _ f1ZOne f1ZOne f1ZOne
        (hFlatObj.1.2.1 j1 j2).1 hStep (fun _ _ _ => rfl)
      exact fun deg q hq => (h2 deg q hq).trans (h11 deg q hq)
    have hR : f1ZEqOn D3 (f1ZProd 0 0 (c_mov.kOp i1 j1 f1ZOne) f1ZOne) f1ZOne := by
      -- Evaluate `c_mov.kOp i1 j1 f1ZOne` on the open conic set `U_k := dFlatStraightPhase (-dFlatV0) j1 ⁻¹' dFlatPhaseDom j1 i1`!
      set U_k : Set F1PhasePt := f1ConicSector ∩ dFlatStraightPhase (-dFlatV0) j1 ⁻¹' dFlatPhaseDom j1 i1
      have hStrCont' : Continuous (dFlatStraightPhase (-dFlatV0) j1) := d_flatStraightPhase_cont (-dFlatV0) j1
      have hUko : IsOpen U_k := d_f1ConicSector_open.inter ((d_flatPhaseDom_open j1 i1).preimage hStrCont')
      have hUkc : f1IsConic U_k := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by
        have hhom : dFlatStraightPhase (-dFlatV0) j1 (q.1, c • q.2) =
            ((dFlatStraightPhase (-dFlatV0) j1 q).1, c • (dFlatStraightPhase (-dFlatV0) j1 q).2) := by
          ext k <;> fin_cases k <;> simp [dFlatStraightPhase] <;> ring
        change dFlatStraightPhase (-dFlatV0) j1 (q.1, c • q.2) ∈ dFlatPhaseDom j1 i1
        rw [hhom]; exact ⟨mul_ne_zero hc hq.2.1, hq.2.2⟩⟩
      have hD3_Uk : D3 ⊆ U_k := fun q hq => by
        have hp0 : q.2 0 ≠ 0 := (hFlatObj.2.2.2.2.1 j1).1 ((hFlatObj.1.2.1 j1 j2).2.2 (hD3_O hq))
        have hOy : dFlatShiftContact (-dFlatV0) j1 (f1PhaseToContact q) ∈ dFlatOY j1 i1 := by
          have := hq.2.2.2.2.1; rw [hO_eq] at this; exact this
        refine ⟨hp0, hp0, ?_, ?_⟩
        · by_cases h1 : j1.1 = i1.1; · exact Or.inl h1
          · exact Or.inr ⟨by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.2.1 h1,
              by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.1.1⟩
        · by_cases h2 : j1.2 = i1.2; · exact Or.inl h2
          · exact Or.inr ⟨by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.2.2 h2,
              by simpa [dFlatShiftContact, f1PhaseToContact, dFlatStraightPhase] using hOy.1.2⟩
      have hPhi1_dom : f1ZEqOn (dFlatPhaseDom j1 i1) (flatPhiOp j1 i1 f1ZOne) f1ZOne :=
        (hPhiSheaf j1 i1 f1ConicSector (dFlatPhaseDom j1 i1) d_f1ConicSector_open
          (fun _ h _ hc => mul_ne_zero hc h) subset_rfl (d_flatPhaseDom_open j1 i1)
          (fun _ h _ hc => ⟨mul_ne_zero hc h.1, h.2⟩) subset_rfl
          (fun q hq => by
            change (dFlatCY j1 i1 (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0
            refine mul_ne_zero (inv_ne_zero ?_) hq.1
            simp only [dFlatCY, f1PhaseToContact]
            refine mul_ne_zero ?_ ?_
            · split_ifs with h1; · exact one_ne_zero
              · rcases hq.2.1 with h' | h'; · exact (h1 h').elim
                · exact inv_ne_zero fun h => by simp at h; rw [h, norm_zero] at h'; linarith
            · split_ifs with h2; · exact one_ne_zero
              · rcases hq.2.2 with h' | h'; · exact (h2 h').elim
                · exact inv_ne_zero fun h => by simp at h; rw [h, norm_zero] at h'; linarith)).2.1
      have hStrLoc_k := hStrSheaf (-dFlatV0) j1 (dFlatPhaseDom j1 i1) U_k (d_flatPhaseDom_open j1 i1)
        (fun _ h _ hc => ⟨mul_ne_zero hc h.1, h.2⟩) (fun _ h => h.1) hUko hUkc (fun _ h => h.1) (fun _ h => h.2)
      have hK1_Uk : f1ZEqOn U_k (c_mov.kOp i1 j1 f1ZOne) f1ZOne := fun deg q hq =>
        (hStrLoc_k.1 _ _ hPhi1_dom deg q hq).trans (hStrLoc_k.2.1 deg q hq)
      have h1_in_Uk := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U_k hUko hUkc).1.1
      have hProd := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_k 0 0 (c_mov.kOp i1 j1 f1ZOne) f1ZOne f1ZOne f1ZOne
        hUko hK1_Uk (fun _ _ _ => rfl)
      have h11 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U_k 0 f1ZOne h1_in_Uk).1
      exact fun deg q hq => (hProd deg q (hD3_Uk hq)).trans (h11 deg q (hD3_Uk hq))
    intro deg q hq
    rw [hCOp_eq.1, hCOp_eq.2]
    exact (hL deg q (hD3_O hq)).trans (hR deg q hq).symm
  · -- (4) Sheaf-local invertible analytic `kOp`-semilinear `FMod i j = O_flat.tauMod 0 j i`
    intro i j
    dsimp only [c_mov]
    have hMod0 := hFlatModAt 0
    obtain ⟨inv', hInv⟩ := hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i
    refine ⟨fun W_src W_tgt hP => hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i W_src W_tgt (hPairToOv i j W_src W_tgt hP),
      ⟨inv', fun W_src W_tgt hBi => by
        have hP1 := hPairToOv i j W_src W_tgt hBi.1
        have hP2 : OpModOvPair O_flat 0 i j W_tgt W_src := by
          refine ⟨hP1.2.2.2.1, hP1.2.2.2.2.1, hP1.2.2.2.2.2.1, hP1.1, hP1.2.1, hP1.2.2.1, fun pt hpt => ?_⟩
          obtain ⟨q', hq't, hmap⟩ := hBi.2 pt hpt
          have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 := by
            have := (hBi.1.2.2.1 hpt).1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
          have hq12' : ‖q'.1‖ < 2 ∧ ‖q'.2‖ < 2 := by
            have := (hBi.1.2.2.2.2.2.1 hq't).1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
          have hS := hMovSky_iff i j pt.1 q' hq12.1 hq12.2 hq12'.1 hq12'.2 (by rw [hO_eq] at hmap; exact hmap)
          have hmp : O_flat.modPatch i = i ∧ O_flat.modPatch j = j := by rw [hO_eq]; exact ⟨rfl, rfl⟩
          have hq'eq : p1p1Coord i j pt.1 = q' := by rw [hS.1, d_p1p1Coord_comp]; simp [p1p1Coord, p1FactorCoord]
          rw [hmp.1, hmp.2, hq'eq]; exact hq't
        exact hInv W_src W_tgt hP1 hP2⟩, ?_⟩
    intro U_src U_tgt W_src W_tgt hPair hLsrc hLtgt hUtgtSub hMapsPhi m d P v hP hv
    have hOv := hPairToOv i j W_src W_tgt hPair
    -- Construct conic open `U_mid ⊆ O_flat.OOp j i` lifting `W_tgt` such that `flatStraightPhase (-dFlatV0) j` maps `U_tgt` into `U_mid`!
    set U_com : Set F1PhasePt := f1ConicSector ∩ dFlatStraightPhase x2 j ⁻¹' U_tgt
    have hStrCont : Continuous (dFlatStraightPhase x2 j) := d_flatStraightPhase_cont x2 j
    have hUcom_o : IsOpen U_com := d_f1ConicSector_open.inter (hLtgt.1.preimage hStrCont)
    have hUcom_c : f1IsConic U_com := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by
      have hhom : dFlatStraightPhase x2 j (q.1, c • q.2) =
          ((dFlatStraightPhase x2 j q).1, c • (dFlatStraightPhase x2 j q).2) := by
        ext k <;> fin_cases k <;> simp [dFlatStraightPhase] <;> ring
      change dFlatStraightPhase x2 j (q.1, c • q.2) ∈ U_tgt
      rw [hhom]; exact hLtgt.2.1 _ hq.2 c hc⟩
    have hStrCancel : ∀ q : F1PhasePt, dFlatStraightPhase (-dFlatV0) j (dFlatStraightPhase x2 j q) = q := fun q => by
      rw [hx2_eq]; simpa [neg_neg] using d_flatStraightPhase_inv (-dFlatV0) j q
    have hUcom_sub_O : U_com ⊆ O_flat.OOp j i := fun q hq => by
      have hDt := hUtgtSub hq.2
      have hq' : dFlatStraightPhase (-dFlatV0) j (dFlatStraightPhase x2 j q) = q := hStrCancel q
      have hOy : dFlatShiftContact (-dFlatV0) j (f1PhaseToContact (dFlatStraightPhase x2 j q)) ∈ dFlatOY j i := by
        rw [hO_eq] at hDt; exact hDt.2.2.1
      have hp0' : (dFlatStraightPhase x2 j q).2 0 ≠ 0 := hq.1
      have hceq : f1PhaseToContact q = dFlatShiftContact (-dFlatV0) j (f1PhaseToContact (dFlatStraightPhase x2 j q)) := by
        conv_lhs => rw [← hq']
        rw [← d_flatShiftContact_toPhase (-dFlatV0) j hp0', d_f1PhaseToContact_contactToPhase _ hp0']
      rw [hO_eq]; exact ⟨hq.1, by rw [hceq]; exact hOy⟩
    have hUcom_maps : Set.MapsTo (dFlatPhiPhase j i) U_com U_src := fun q hq => by
      have hDt := hUtgtSub hq.2
      have hM := hMapsPhi hq.2
      rw [hPhaseMov i j _ hDt, hStrCancel q] at hM
      exact hM
    have hL0_tgt : OpModDomLiftsInto O_flat 0 j U_com W_tgt := by
      refine ⟨hUcom_o, hUcom_c, fun q hq => (hFlatObj.1.2.1 j i).2.2 (hUcom_sub_O hq),
        hLtgt.2.2.2.1, hLtgt.2.2.2.2.1, fun pt hpt => by have := hLtgt.2.2.2.2.2.1 hpt; rw [hO_eq] at this ⊢; exact this,
        fun pt hpt => ?_⟩
      have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 := by
        have := hLtgt.2.2.2.2.2.1 hpt; rw [hO_eq] at this; exact this
      have hin0 : AtlasInChart O_flat.OY (O_flat.Q 0 (O_flat.modPatch j).1 (O_flat.modPatch j).2 pt.1) j := by
        rw [hO_eq]; exact (hQIn 0 j.1 j.2 pt.1 j).mpr (by simp [hq12.1, hq12.2.1])
      refine ⟨hin0, hq12.2.2, ?_⟩
      have hin_x2 := (hLtgt.2.2.2.2.2.2 pt hpt).1
      have hmem_tgt := (hLtgt.2.2.2.2.2.2 pt hpt).2
      rw [hbase0] at hin_x2 hmem_tgt
      have hc0 : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch j).1 (O_flat.modPatch j).2 pt.1) j =
          dFlatSkyPt 0 j pt.1 := by
        rw [hO_eq] at hin0 ⊢; rw [hQCoord 0 j.1 j.2 pt.1 j hin0]; simp [p1p1Coord, p1FactorCoord]
      have hcx2 : atlasCoord O_flat.phiY (O_flat.Q x2 (O_flat.modPatch j).1 (O_flat.modPatch j).2 pt.1) j =
          dFlatSkyPt x2 j pt.1 := by
        rw [hO_eq] at hin_x2 ⊢; rw [hQCoord x2 j.1 j.2 pt.1 j hin_x2]; simp [p1p1Coord, p1FactorCoord]
      rw [hc0]; rw [hcx2] at hmem_tgt
      have hstr_eq : dFlatStraightPhase x2 j (f1ContactToPhase (dFlatSkyPt 0 j pt.1) pt.2) =
          f1ContactToPhase (dFlatSkyPt x2 j pt.1) pt.2 := by
        have h0 : (f1ContactToPhase (dFlatSkyPt 0 j pt.1) pt.2).2 0 = pt.2 := rfl
        rw [← d_flatShiftContact_toPhase x2 j hq12.2.2, d_f1PhaseToContact_contactToPhase _ hq12.2.2,
          d_flatShiftContact_skyPt, zero_add, h0]
      change dFlatStraightPhase x2 j (f1ContactToPhase (dFlatSkyPt 0 j pt.1) pt.2) ∈ U_tgt
      rw [hstr_eq]; exact hmem_tgt
    -- Step 1: `O_flat.tauMod 0 j i (O_flat.modAct 0 i P v) = O_flat.modAct 0 j (flatPhiOp j i P) (O_flat.tauMod 0 j i v)`!
    have hStep1 : opModEqOn W_tgt (O_flat.tauMod 0 j i (O_flat.modAct 0 i P v))
        (O_flat.modAct 0 j (O_flat.phiOp j i P) (O_flat.tauMod 0 j i v)) :=
      hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i U_src U_com W_src W_tgt hOv hLsrc hL0_tgt
        hUcom_sub_O (by rw [hO_eq]; exact hUcom_maps) m d P v hP hv
    -- Step 2: `O_flat.modAct 0 j (flatPhiOp j i P) w = O_flat.modAct x2 j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P)) w`!
    have hP_phi : f1ZIsAnalytic m U_com (flatPhiOp j i P) :=
      ((hPhiSheaf j i U_src U_com hLsrc.1 hLsrc.2.1 (hLsrc.2.2.1.trans fun _ h => (hFlatObj.2.2.2.2.1 i).1 h)
        hUcom_o hUcom_c (fun q hq => by
          have hO := hUcom_sub_O hq; rw [hO_eq] at hO
          refine ⟨hO.1, ?_, ?_⟩
          · by_cases h1 : j.1 = i.1; · exact Or.inl h1
            · exact Or.inr ⟨by simpa [f1PhaseToContact] using hO.2.2.1 h1, by simpa [f1PhaseToContact] using hO.2.1.1⟩
          · by_cases h2 : j.2 = i.2; · exact Or.inl h2
            · exact Or.inr ⟨by simpa [f1PhaseToContact] using hO.2.2.2 h2, by simpa [f1PhaseToContact] using hO.2.1.2⟩)
        hUcom_maps).2.2.2.2.1 m P hP).1
    have hGroup : f1ZEqOn U_com (flatStraightOp x2 j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P)))
        (flatStraightOp 0 j (flatPhiOp j i P)) := by
      have h0eq : x2 + (-dFlatV0) = 0 := by rw [hx2_eq, add_neg_cancel]
      have hG := hStrGroup x2 (-dFlatV0) j U_com U_com m (flatPhiOp j i P) hUcom_o hUcom_c
        (fun _ h => h.1) hUcom_o hUcom_c (fun _ h => h.1)
        (fun q hq => by
          rw [h0eq]
          have h0 : dFlatStraightPhase 0 j q = q := by
            ext k <;> fin_cases k <;> simp [dFlatStraightPhase, dFlatSkyF, dFlatSkyD1, dFlatSkyD2, rayKodModel]
          simpa [h0] using hq) hP_phi
      simpa [h0eq] using hG
    have hLift_com : ∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_com := fun pt hpt => by
      have h := (hL0_tgt.2.2.2.2.2.2 pt hpt).2
      have hin0 := (hL0_tgt.2.2.2.2.2.2 pt hpt).1
      have hc0 : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch j).1 (O_flat.modPatch j).2 pt.1) j =
          dFlatSkyPt 0 j pt.1 := by
        rw [hO_eq] at hin0 ⊢; rw [hQCoord 0 j.1 j.2 pt.1 j hin0]; simp [p1p1Coord, p1FactorCoord]
      rw [hc0] at h
      have heq : f1ContactToPhase (dFlatSkyPt 0 j pt.1) pt.2 = (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) := by
        ext k <;> fin_cases k <;> simp [f1ContactToPhase, dFlatSkyPt, dFlatSkyF, dFlatSkyD1, dFlatSkyD2, rayKodModel]
      rwa [heq] at h
    have hStd := hA.2.2.1 U_com W_tgt hUcom_o hUcom_c hLtgt.2.2.2.1 hLtgt.2.2.2.2.1 hLift_com
    have hw_ana : opModIsAnalytic d W_tgt (O_flat.tauMod 0 j i v) :=
      (hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i W_src W_tgt hOv).2.2.2 d v hv
    have hP_zero : f1ZIsAnalytic m U_com (flatStraightOp 0 j (flatPhiOp j i P)) :=
      ((hStrSheaf 0 j U_com U_com hUcom_o hUcom_c (fun _ h => h.1) hUcom_o hUcom_c (fun _ h => h.1)
        (fun q hq => by
          have h0 : dFlatStraightPhase 0 j q = q := by
            ext k <;> fin_cases k <;> simp [dFlatStraightPhase, dFlatSkyF, dFlatSkyD1, dFlatSkyD2, rayKodModel]
          simpa [h0] using hq)).2.2.2.2.1 m _ hP_phi).1
    have hP_rhs : f1ZIsAnalytic m U_com (flatStraightOp x2 j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P))) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.1 m U_com _ _ hP_zero (fun deg q hq => (hGroup deg q hq).symm)
    have hStep2 : opModEqOn W_tgt (h4GermStdModAct (flatStraightOp 0 j (flatPhiOp j i P)) (O_flat.tauMod 0 j i v))
        (h4GermStdModAct (flatStraightOp x2 j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P))) (O_flat.tauMod 0 j i v)) :=
      hStd.1 m d _ _ _ _ hP_zero hP_rhs hw_ana hw_ana (fun deg q hq => (hGroup deg q hq).symm) (fun _ _ _ => rfl)
    intro deg pt hpt
    have h1 := hStep1 deg pt hpt
    have h2 := hStep2 deg pt hpt
    have hma : O_flat.modAct 0 j (O_flat.phiOp j i P) = h4GermStdModAct (flatStraightOp 0 j (flatPhiOp j i P)) ∧
        O_flat.modAct (dFlatMovAffHom.base 0) j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P)) =
          h4GermStdModAct (flatStraightOp x2 j (flatStraightOp (-dFlatV0) j (flatPhiOp j i P))) := by
      rw [hbase0, hO_eq]; exact ⟨rfl, rfl⟩
    rw [hma.1] at h1; rw [hma.2]; exact h1.trans h2
  · -- (5) Module overlap descent `tauMod j1 i1 (tauMod i1 i2 v) = modAct x2 j1 f1ZOne (tauMod j1 j2 (tauMod j2 i2 v))`
    intro i1 i2 j1 j2 W_src W_ov hWsc hWss hWovc hWovs hMaps d v hv
    dsimp only [c_mov] at hWss hWovs hMaps ⊢
    rw [hbase0] at hMaps ⊢
    have hMod0 := hFlatModAt 0
    have hModX2 := hFlatModAt x2
    -- First eliminate `O_flat.modAct x2 j1 f1ZOne` via `(hModX2)`'s `(2c)`!
    -- Both `O_flat.tauMod 0 j1 i1 (O_flat.tauMod 0 i1 i2 v)` and `O_flat.tauMod 0 j1 j2 (O_flat.tauMod 0 j2 i2 v)` equal `O_flat.tauMod 0 j1 i2 v`!
    have hWsrc_ov : W_src ⊆ opModDomOv O_flat 0 i2 i1 ∩ opModDomOv O_flat 0 i2 j2 := fun pt hpt => by
      refine ⟨(hWss hpt).2, ?_⟩
      obtain ⟨q', hq't, hmap⟩ := (hWss hpt).1.2
      have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 := by
        have := (hWss hpt).1.1.1; rw [hO_eq] at this; exact this
      have hq12' : ‖q'.1‖ < 2 ∧ ‖q'.2‖ < 2 := by
        have := hq't.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hS := hMovSky_iff i2 j2 pt.1 q' hq12.1 hq12.2.1 hq12'.1 hq12'.2 (by rw [hO_eq] at hmap; exact hmap)
      have hIn_j2 := (hQIn 0 i2.1 i2.2 pt.1 j2).mp hS.2.1
      rw [hO_eq]
      refine ⟨hq12,
        fun h h0 => by have := hIn_j2.1 h; rw [h0, norm_zero] at this; linarith,
        fun h h0 => by have := hIn_j2.2.2.1 h; rw [h0, norm_zero] at this; linarith,
        (hQIn 0 i2.1 i2.2 pt.1 i2).mpr (by simp [hq12.1, hq12.2.1]), hS.2.1, ?_, ?_⟩
      · have hin_i2 := (hQIn 0 i2.1 i2.2 pt.1 i2).mpr (by simp [hq12.1, hq12.2.1])
        have hcoord : atlasCoord dFlatPhiY (dFlatQ 0 i2.1 i2.2 pt.1) i2 = dFlatSkyPt 0 i2 pt.1 := by
          rw [hQCoord 0 i2.1 i2.2 pt.1 i2 hin_i2]; simp [p1p1Coord, p1FactorCoord]
        refine ⟨hq12.2.2, ?_⟩
        rw [hcoord, d_f1PhaseToContact_contactToPhase _ hq12.2.2]
        exact ⟨⟨hq12.1, hq12.2.1⟩, hIn_j2.1, hIn_j2.2.2.1⟩
      · have hq'eq : p1p1Coord i2 j2 pt.1 = q' := by rw [hS.1, d_p1p1Coord_comp]; simp [p1p1Coord, p1FactorCoord]
        rw [hq'eq]; exact ⟨hq12'.1, hq12'.2, hq12.2.2⟩
    have hOv_iff : ∀ (σ τ : P1P1Chart) (pt : (ℂ × ℂ) × ℂ),
        pt ∈ opModDomOv O_flat 0 σ τ ↔
          ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 ∧
          (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖) := by
      intro σ τ pt; rw [hO_eq]; simp only [opModDomOv, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2, ht⟩, _, _, _, hin2, _, _⟩
        have h := (hQIn 0 σ.1 σ.2 pt.1 τ).mp hin2; exact ⟨h1, h2, ht, h.1, h.2.2.1⟩
      · rintro ⟨h1, h2, ht, hlo1, hlo2⟩
        have hin1 := (hQIn 0 σ.1 σ.2 pt.1 σ).mpr (by simp [h1, h2])
        have hin2 := (hQIn 0 σ.1 σ.2 pt.1 τ).mpr ⟨hlo1, fun _ => h1, hlo2, fun _ => h2⟩
        have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 σ.1 σ.2 pt.1) σ = dFlatSkyPt 0 σ pt.1 := by
          rw [hQCoord 0 σ.1 σ.2 pt.1 σ hin1]; simp [p1p1Coord, p1FactorCoord]
        refine ⟨⟨h1, h2, ht⟩,
          fun h h0 => by have := hlo1 h; rw [h0, norm_zero] at this; linarith,
          fun h h0 => by have := hlo2 h; rw [h0, norm_zero] at this; linarith,
          hin1, hin2, ⟨ht, by rw [hc1, d_f1PhaseToContact_contactToPhase _ ht]; exact ⟨⟨h1, h2⟩, hlo1, hlo2⟩⟩,
          ⟨by by_cases hs1 : σ.1 = τ.1; · simpa [p1p1Coord, p1FactorCoord, hs1] using h1
              · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
                rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo1 hs1),
           by by_cases hs2 : σ.2 = τ.2; · simpa [p1p1Coord, p1FactorCoord, hs2] using h2
              · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
                rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo2 hs2), ht⟩⟩
    have hWov_in : ∀ pt' ∈ W_ov,
        (p1p1Coord j1 i2 pt'.1, pt'.2) ∈ W_src ∧
        pt' ∈ opModDom3 O_flat 0 j1 i1 i2 ∧
        pt' ∈ opModDom3 O_flat 0 j1 j2 i2 := by
      intro pt' hpt'
      have hD := hWovs hpt'
      obtain ⟨q1, hq1s, hmap1⟩ := hD.2.1.2
      have hq12' : ‖pt'.1.1‖ < 2 ∧ ‖pt'.1.2‖ < 2 ∧ pt'.2 ≠ 0 := by
        have := hD.1.1.1; rw [hO_eq] at this; exact this
      have hq1_12 : ‖q1.1‖ < 2 ∧ ‖q1.2‖ < 2 := by
        have := hq1s.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hS1 := hMovSky_iff i1 j1 q1 pt'.1 hq1_12.1 hq1_12.2 hq12'.1 hq12'.2.1 (by rw [hO_eq] at hmap1; exact hmap1)
      have hmem_src : (p1p1Coord j1 i2 pt'.1, pt'.2) ∈ W_src := by
        have h := hMaps pt' hpt' q1 hmap1
        have hmp : O_flat.modPatch i1 = i1 ∧ O_flat.modPatch i2 = i2 := by rw [hO_eq]; exact ⟨rfl, rfl⟩
        rw [hmp.1, hmp.2, hS1.1, d_p1p1Coord_comp] at h
        exact h
      have hsrc_in := hWsrc_ov hmem_src
      have hcoc_j1i2 : dFlatShiftContact (-dFlatV0) j1 (dFlatSkyPt x2 j1 pt'.1) ∈ dFlatOY j1 i2 := by
        have hDov_pt := hD.1.2.2.2.2.2
        have hin_j1 := hD.1.1.2.1
        rw [hbase0, hO_eq] at hDov_pt hin_j1
        have hcj1 : atlasCoord dFlatPhiY (dFlatQ x2 j1.1 j1.2 pt'.1) j1 = dFlatSkyPt x2 j1 pt'.1 := by
          rw [hQCoord x2 j1.1 j1.2 pt'.1 j1 hin_j1]; simp [p1p1Coord, p1FactorCoord]
        rw [hcj1] at hDov_pt
        simp only [opCompDov, opCompPhaseMap, dFlatMovAffHom, atlasCoord, AtlasInChart,
          d_f1PhaseToContact_contactToPhase _ hq12'.2.2, Set.mem_ofPred_eq] at hDov_pt
        have h1' : dFlatShiftContact (-dFlatV0) j1 (dFlatSkyPt x2 j1 pt'.1) ∈ dFlatOY j1 i1 := hDov_pt.2.2.2.1
        have hphi1 : dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (dFlatSkyPt x2 j1 pt'.1)) ∈ dFlatOY i1 i2 := by
          have hop1 := hDov_pt.2.2.2.2.2.1
          have ht : dFlatCY i1 j1 (dFlatPhiY j1 i1 (dFlatShiftContact (-dFlatV0) j1 (dFlatSkyPt x2 j1 pt'.1))) *
              (f1ContactToPhase (dFlatSkyPt x2 j1 pt'.1) pt'.2).2 0 ≠ 0 := hop1.1
          have h2 := hop1.2
          rw [d_f1PhaseToContact_contactToPhase _ ht] at h2
          exact h2
        exact (hPhiCoc_cl j1 i1 i2 _ h1' hphi1).1
      have hpt'_in_i2 : AtlasInChart dFlatOY (dFlatQ 0 j1.1 j1.2 pt'.1) i2 := by
        have hIn_s : ‖(p1p1Coord j1 i2 pt'.1).1‖ < 2 ∧ ‖(p1p1Coord j1 i2 pt'.1).2‖ < 2 := by
          have := hsrc_in.1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
        refine (hQIn 0 j1.1 j1.2 pt'.1 i2).mpr ⟨fun h => ?_, fun _ => hq12'.1, fun h => ?_, fun _ => hq12'.2.1⟩
        · have h1 := hIn_s.1; simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, norm_inv] at h1
          have hne : pt'.1.1 ≠ 0 := fun hz => by
            have hlo := hcoc_j1i2.2.1 h; simp [dFlatShiftContact, dFlatSkyPt, hz] at hlo; linarith
          simpa [one_div] using inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr hne)) h1
        · have h2 := hIn_s.2; simp only [p1p1Coord, p1FactorCoord, h, ↓reduceIte, norm_inv] at h2
          have hne : pt'.1.2 ≠ 0 := fun hz => by
            have hlo := hcoc_j1i2.2.2 h; simp [dFlatShiftContact, dFlatSkyPt, hz] at hlo; linarith
          simpa [one_div] using inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr hne)) h2
      have hpt'_in_i1 : AtlasInChart dFlatOY (dFlatQ 0 j1.1 j1.2 pt'.1) i1 :=
        (hQIn 0 j1.1 j1.2 pt'.1 i1).mpr ((hQIn x2 j1.1 j1.2 pt'.1 i1).mp hS1.2.2)
      have hpt'_in_j2 : AtlasInChart dFlatOY (dFlatQ 0 j1.1 j1.2 pt'.1) j2 :=
        (hQIn 0 j1.1 j1.2 pt'.1 j2).mpr ((hQIn x2 j1.1 j1.2 pt'.1 j2).mp (by have := hD.1.2.2.2.1; rw [hbase0, hO_eq] at this; exact this))
      have hOv3 : ∀ m : P1P1Chart, AtlasInChart dFlatOY (dFlatQ 0 j1.1 j1.2 pt'.1) m →
          pt' ∈ opModDom3 O_flat 0 j1 m i2 := fun m hm => by
        have hIm := (hQIn 0 j1.1 j1.2 pt'.1 m).mp hm
        have hI2 := (hQIn 0 j1.1 j1.2 pt'.1 i2).mp hpt'_in_i2
        have hin_j1 := (hQIn 0 j1.1 j1.2 pt'.1 j1).mpr (by simp [hq12'.1, hq12'.2.1])
        have hcj1 : atlasCoord dFlatPhiY (dFlatQ 0 j1.1 j1.2 pt'.1) j1 = dFlatSkyPt 0 j1 pt'.1 := by
          rw [hQCoord 0 j1.1 j1.2 pt'.1 j1 hin_j1]; simp [p1p1Coord, p1FactorCoord]
        have hOy1 : dFlatSkyPt 0 j1 pt'.1 ∈ dFlatOY j1 m := ⟨⟨hq12'.1, hq12'.2.1⟩, hIm.1, hIm.2.2.1⟩
        have hOy2 : dFlatSkyPt 0 j1 pt'.1 ∈ dFlatOY j1 i2 := ⟨⟨hq12'.1, hq12'.2.1⟩, hI2.1, hI2.2.2.1⟩
        have hOym2 : dFlatPhiY j1 m (dFlatSkyPt 0 j1 pt'.1) ∈ dFlatOY m i2 := by
          have h1 := hPhiSym j1 m hOy1; have h2 := hPhiInv j1 m _ hOy1
          exact (hPhiCoc_cl m j1 i2 _ h1 (by rw [h2]; exact hOy2)).1
        have hov_j1m : pt' ∈ opModDomOv O_flat 0 j1 m :=
          (hOv_iff j1 m pt').mpr ⟨hq12'.1, hq12'.2.1, hq12'.2.2, hIm.1, hIm.2.2.1⟩
        have hov_j1i2 : pt' ∈ opModDomOv O_flat 0 j1 i2 :=
          (hOv_iff j1 i2 pt').mpr ⟨hq12'.1, hq12'.2.1, hq12'.2.2, hI2.1, hI2.2.2.1⟩
        have h1lt : ‖(p1p1Coord j1 m pt'.1).1‖ < 2 := by
          by_cases h1 : j1.1 = m.1
          · simpa [p1p1Coord, p1FactorCoord, h1] using hq12'.1
          · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
            rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hIm.1 h1)
        have h2lt : ‖(p1p1Coord j1 m pt'.1).2‖ < 2 := by
          by_cases h2 : j1.2 = m.2
          · simpa [p1p1Coord, p1FactorCoord, h2] using hq12'.2.1
          · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
            rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hIm.2.2.1 h2)
        have h1lo : m.1 ≠ i2.1 → (1 / 2 : ℝ) < ‖(p1p1Coord j1 m pt'.1).1‖ := fun hmi => by
          by_cases h1 : j1.1 = m.1
          · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]; exact hI2.1 (h1.symm ▸ hmi)
          · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hIm.1 h1]) hq12'.1
        have h2lo : m.2 ≠ i2.2 → (1 / 2 : ℝ) < ‖(p1p1Coord j1 m pt'.1).2‖ := fun hmi => by
          by_cases h2 : j1.2 = m.2
          · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]; exact hI2.2.2.1 (h2.symm ▸ hmi)
          · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hIm.2.2.1 h2]) hq12'.2.1
        have hov_mi2 : (p1p1Coord j1 m pt'.1, pt'.2) ∈ opModDomOv O_flat 0 m i2 :=
          (hOv_iff m i2 _).mpr ⟨h1lt, h2lt, hq12'.2.2, h1lo, h2lo⟩
        refine ⟨⟨hov_j1m, hov_j1i2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hO_eq]; intro h h0; have := hI2.1 h; rw [h0, norm_zero] at this; linarith
        · rw [hO_eq]; intro h h0; have := hI2.2.2.1 h; rw [h0, norm_zero] at this; linarith
        · rw [hO_eq]; intro h h0; have := h1lo h; rw [h0, norm_zero] at this; linarith
        · rw [hO_eq]; intro h h0; have := h2lo h; rw [h0, norm_zero] at this; linarith
        · rw [hO_eq]; exact hpt'_in_i2
        · rw [hO_eq]
          refine ⟨hq12'.2.2, ?_, ?_, ?_⟩ <;> rw [hcj1, d_f1PhaseToContact_contactToPhase _ hq12'.2.2]
          · exact hOy1
          · exact hOym2
          · exact hOy2
        · have hmp : O_flat.modPatch j1 = j1 ∧ O_flat.modPatch m = m := by rw [hO_eq]; exact ⟨rfl, rfl⟩
          rw [hmp.1, hmp.2]; exact hov_mi2
      exact ⟨hmem_src, hOv3 i1 hpt'_in_i1, hOv3 j2 hpt'_in_j2⟩
    -- Shrink `W_src` to `W_src' := W_src ∩ opModDomOv O_flat 0 i2 j1` (open & conic)!
    have hOv_i2j1_eq : opModDomOv O_flat 0 i2 j1 = {pt : (ℂ × ℂ) × ℂ |
        ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 ∧
        (i2.1 ≠ j1.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (i2.2 ≠ j1.2 → (1 / 2 : ℝ) < ‖pt.1.2‖)} := by
      ext pt; exact hOv_iff i2 j1 pt
    have hOv_i2j1_oc : IsOpen (opModDomOv O_flat 0 i2 j1) ∧
        (∀ pt ∈ opModDomOv O_flat 0 i2 j1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opModDomOv O_flat 0 i2 j1) := by
      rw [hOv_i2j1_eq]
      have ho1 : IsOpen {pt : (ℂ × ℂ) × ℂ | i2.1 ≠ j1.1 → (1 / 2 : ℝ) < ‖pt.1.1‖} := by
        by_cases hc : i2.1 = j1.1
        · simp [hc]
        · simp [hc]; exact isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm
      have ho2 : IsOpen {pt : (ℂ × ℂ) × ℂ | i2.2 ≠ j1.2 → (1 / 2 : ℝ) < ‖pt.1.2‖} := by
        by_cases hc : i2.2 = j1.2
        · simp [hc]
        · simp [hc]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst).norm
      exact ⟨(isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter <|
          (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).inter <|
          (isOpen_ne.preimage continuous_snd).inter (ho1.inter ho2),
        fun pt hpt => ⟨hpt.2.2.1, fun c hc => ⟨hpt.1, hpt.2.1, mul_ne_zero hc hpt.2.2.1, hpt.2.2.2⟩⟩⟩
    set W_src' : Set ((ℂ × ℂ) × ℂ) := W_src ∩ opModDomOv O_flat 0 i2 j1
    have hWsc' : IsOpen W_src' ∧ (∀ pt ∈ W_src', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src') :=
      ⟨hWsc.1.inter hOv_i2j1_oc.1, fun pt hpt =>
        ⟨(hWsc.2 pt hpt.1).1, fun c hc => ⟨(hWsc.2 pt hpt.1).2 c hc, (hOv_i2j1_oc.2 pt hpt.2).2 c hc⟩⟩⟩
    have hv' : opModIsAnalytic d W_src' v :=
      ⟨fun k hk pt hpt => hv.1 k hk pt hpt.1,
       hWsc'.1.preimage ((((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
         ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd),
       fun qt hqt c hc => (hWsc'.2 _ hqt).2 c hc, fun qt hqt => (hWsc'.2 _ hqt).1,
       fun r => ⟨(hv.2.2.2.2.1 r).1.mono (fun _ h => h.1), fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt hqt.1 c hc⟩,
       fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans fun _ h => h.1)⟩
    have hMaps_src' : ∀ pt' ∈ W_ov, (p1p1Coord (O_flat.modPatch j1) (O_flat.modPatch i2) pt'.1, pt'.2) ∈ W_src' := by
      intro pt' hpt'
      have hmp : O_flat.modPatch j1 = j1 ∧ O_flat.modPatch i2 = i2 := by rw [hO_eq]; exact ⟨rfl, rfl⟩
      rw [hmp.1, hmp.2]
      refine ⟨(hWov_in pt' hpt').1, (hOv_iff i2 j1 _).mpr ?_⟩
      have hOv := (hOv_iff j1 i2 pt').mp (hWov_in pt' hpt').2.1.1.2
      refine ⟨by by_cases h1 : j1.1 = i2.1; · simpa [p1p1Coord, p1FactorCoord, h1] using hOv.1
                 · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
                   rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hOv.2.2.2.1 h1),
        by by_cases h2 : j1.2 = i2.2; · simpa [p1p1Coord, p1FactorCoord, h2] using hOv.2.1
           · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
             rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hOv.2.2.2.2 h2),
        hOv.2.2.1,
        fun h => by
          have h' := Ne.symm h
          simp only [p1p1Coord, p1FactorCoord, h', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by linarith [hOv.2.2.2.1 h']) hOv.1,
        fun h => by
          have h' := Ne.symm h
          simp only [p1p1Coord, p1FactorCoord, h', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by linarith [hOv.2.2.2.2 h']) hOv.2.1⟩
    have hCoc1 := hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 i1 i2 W_src' W_ov hWsc'
      (fun pt hpt => ⟨(hWsrc_ov hpt.1).1, hpt.2⟩)
      hWovc (fun pt' hpt' => (hWov_in pt' hpt').2.1) hMaps_src' d v hv'
    have hCoc2 := hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 i2 W_src' W_ov hWsc'
      (fun pt hpt => ⟨(hWsrc_ov hpt.1).2, hpt.2⟩)
      hWovc (fun pt' hpt' => (hWov_in pt' hpt').2.2) hMaps_src' d v hv'
    have hCOp_eq : O_flat.COp j1 i1 i2 = f1ZOne ∧ O_flat.COp j1 j2 i2 = f1ZOne := by
      rw [hO_eq]; exact ⟨rfl, rfl⟩
    have hTauEq : opModEqOn W_ov
        (O_flat.tauMod 0 j1 i1 (O_flat.tauMod 0 i1 i2 v))
        (O_flat.tauMod 0 j1 j2 (O_flat.tauMod 0 j2 i2 v)) := fun deg pt hpt => by
      have h1 := hCoc1 deg pt hpt
      have h2 := hCoc2 deg pt hpt
      rw [hCOp_eq.1] at h1; rw [hCOp_eq.2] at h2
      exact h1.trans h2.symm
    have hPair_j1i2 : OpModOvPair O_flat 0 j1 i2 W_src' W_ov :=
      ⟨hWsc'.1, hWsc'.2, fun _ h => h.2, hWovc.1, hWovc.2,
        fun pt' hpt' => (hWov_in pt' hpt').2.1.1.2, hMaps_src'⟩
    have hTau12_ana : opModIsAnalytic d W_ov (O_flat.tauMod 0 j1 i2 v) :=
      (hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 i2 W_src' W_ov hPair_j1i2).2.2.2 d v hv'
    have hLift0 : OpModDomLiftsInto O_flat 0 j1 (O_flat.UOp j1) W_ov := by
      refine ⟨(hFlatObj.1.1 j1).1, (hFlatObj.1.1 j1).2, subset_rfl, hWovc.1, hWovc.2,
        fun pt' hpt' => (hPair_j1i2.2.2.2.2.2.1 hpt').1, fun pt' hpt' => ?_⟩
      have hOv := hPair_j1i2.2.2.2.2.2.1 hpt'
      exact ⟨hOv.2.2.2.1, (hFlatObj.1.2.1 j1 i2).2.2 hOv.2.2.2.2.2.1⟩
    have hOne0 := hMod0.2.2.2.2.2.2.1 j1 (O_flat.UOp j1) W_ov d (O_flat.tauMod 0 j1 i2 v) hLift0 hTau12_ana
    have hEq12 : opModEqOn W_ov (O_flat.tauMod 0 j1 i2 v) (O_flat.tauMod 0 j1 j2 (O_flat.tauMod 0 j2 i2 v)) :=
      fun deg pt hpt => by
        have h2 := hCoc2 deg pt hpt; rw [hCOp_eq.2] at h2
        exact (hOne0 deg pt hpt).symm.trans h2.symm
    have hRHS_ana : opModIsAnalytic d W_ov (O_flat.tauMod 0 j1 j2 (O_flat.tauMod 0 j2 i2 v)) := by
      have hWoH3 : IsOpen (opModToH3Set W_ov) := hWovc.1.preimage <|
        (((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
          ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd
      refine ⟨fun k hk pt hpt => (hEq12 k pt hpt).symm.trans (hTau12_ana.1 k hk pt hpt),
        hTau12_ana.2.1, hTau12_ana.2.2.1, hTau12_ana.2.2.2.1, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩,
        fun K hK hKs => ?_⟩
      · refine ((hTau12_ana.2.2.2.2.1 r).1 qt hqt).congr ?_
        exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W_ov, hWoH3.mem_nhds hqt,
          fun w hw => hEq12 (d - r) ((w.1 0, w.1 1), w.2) hw⟩
      · have h1 := (hTau12_ana.2.2.2.2.1 r).2 qt hqt c hc
        have h2 : ((qt.1 0, qt.1 1), c * qt.2) ∈ W_ov := hTau12_ana.2.2.1 _ hqt c hc
        simpa [h3ModPiece, opModToH3Form, hEq12 (d - r) _ hqt, hEq12 (d - r) _ h2] using h1
      · obtain ⟨M, A, hM, hA', hbd⟩ := hTau12_ana.2.2.2.2.2 K hK hKs
        exact ⟨M, A, hM, hA', fun r qt hqt => by
          simpa [opModToH3Form, hEq12 (d - r) _ (hKs hqt)] using hbd r qt hqt⟩
    have hLiftX2 : OpModDomLiftsInto O_flat x2 j1 (O_flat.UOp j1) W_ov :=
      ⟨(hFlatObj.1.1 j1).1, (hFlatObj.1.1 j1).2, subset_rfl, hWovc.1, hWovc.2,
        fun pt' hpt' => (hWovs hpt').1.1.1,
        fun pt' hpt' => ⟨(hWovs hpt').1.1.2.1, (hWovs hpt').1.1.2.2.1⟩⟩
    have hOneX2 := hModX2.2.2.2.2.2.2.1 j1 (O_flat.UOp j1) W_ov d _ hLiftX2 hRHS_ana
    intro deg pt hpt
    have htauX2 : O_flat.tauMod x2 j1 j2 = O_flat.tauMod 0 j1 j2 := by rw [hO_eq]
    rw [htauX2]
    exact (hTauEq deg pt hpt).trans (hOneX2 deg pt hpt).symm
  · -- (6) Universal whole-parameter cone/sky half-form framing
    dsimp only [c_mov]
    refine ⟨fun _ _ _ => 1, Filter.Eventually.of_forall fun x => ?_, ?_, ?_⟩
    · rw [hO_eq]
      refine ⟨one_ne_zero, one_ne_zero, ⟨fun _ _ _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩,
        fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp [f1TrivialConeLocalSystem]⟩, one_mul 1⟩
    · refine ⟨(false, false), (false, false), (0, 0), (0, 0), ?_, ?_, ?_, ?_⟩
      · rw [hO_eq]; exact (hQIn 0 false false (0, 0) (false, false)).mpr (by simp)
      · rw [hO_eq]; simp [dFlatMovAffHom, dFlatUY, hQCoord 0 false false (0, 0) (false, false) ((hQIn 0 false false (0, 0) (false, false)).mpr (by simp)), dFlatSkyPt, p1p1Coord, p1FactorCoord]
      · rw [hbase0, hO_eq]
        refine ⟨dFlatQ 0 false false (0, 0), ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]⟩,
          by simp [dFlatMovAffHom, dFlatQ, dFlatUY, dFlatSkyPt], ?_⟩
        have hfq : dFlatMovAffHom.f (dFlatQ 0 false false (0, 0)) = dFlatQ x2 false false (0, 0) := by
          simp [dFlatMovAffHom, dFlatQ, d_flatShiftContact_skyPt, x2]
        rw [hfq]; exact ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]⟩
      · have hin2 : AtlasInChart dFlatOY (dFlatQ x2 false false (0, 0)) (false, false) :=
          (hQIn x2 false false (0, 0) (false, false)).mpr (by simp)
        have hcoord2 : atlasCoord dFlatPhiY (dFlatQ x2 false false (0, 0)) (false, false) =
            dFlatSkyPt x2 (false, false) (0, 0) := by
          rw [hQCoord x2 false false (0, 0) (false, false) hin2]; simp [p1p1Coord, p1FactorCoord]
        have hdtgt : f1ContactToPhase (dFlatSkyPt x2 (false, false) (0, 0)) 1 ∈
            opCompDtgt O_flat O_flat dFlatMovAffHom (false, false) (false, false) := by
          rw [hO_eq]
          refine ⟨⟨one_ne_zero, by rw [d_f1PhaseToContact_contactToPhase _ one_ne_zero]; simp [dFlatUY, dFlatSkyPt]⟩,
            by rw [d_f1PhaseToContact_contactToPhase _ one_ne_zero]; simp [dFlatMovAffHom, dFlatUY, dFlatSkyPt],
            by rw [d_f1PhaseToContact_contactToPhase _ one_ne_zero]; simp [AtlasInChart, dFlatMovAffHom, dFlatOY, dFlatUY, dFlatShiftContact, dFlatSkyPt],
            ⟨by simp [f1ConicSector, opCompPhaseMap, dFlatMovAffHom, dFlatCY, f1ContactToPhase], by
              simp only [opCompPhaseMap, dFlatMovAffHom, dFlatCY, ↓reduceIte, mul_one, one_mul,
                atlasCoord, dFlatPhiY, id_eq, d_f1PhaseToContact_contactToPhase _ one_ne_zero]
              simp [f1ContactToPhase, f1PhaseToContact, dFlatUY, dFlatShiftContact, dFlatSkyPt]⟩⟩
        rw [hO_eq] at hdtgt ⊢
        refine ⟨⟨by simp, by dsimp only; rw [hbase0]; exact hin2, by dsimp only; rw [hbase0, hcoord2]; exact hdtgt⟩, (0, 0), ?_, ?_⟩
        · have hin0 : AtlasInChart dFlatOY (dFlatQ 0 false false (0, 0)) (false, false) :=
            (hQIn 0 false false (0, 0) (false, false)).mpr (by simp)
          have hcoord0 : atlasCoord dFlatPhiY (dFlatQ 0 false false (0, 0)) (false, false) =
              dFlatSkyPt 0 (false, false) (0, 0) := by
            rw [hQCoord 0 false false (0, 0) (false, false) hin0]; simp [p1p1Coord, p1FactorCoord]
          refine ⟨by simp, hin0, by rw [hcoord0]; simp [dFlatMovAffHom, dFlatUY, dFlatSkyPt],
            by rw [hcoord0]; simp [AtlasInChart, dFlatMovAffHom, dFlatOY, dFlatUY, dFlatShiftContact, dFlatSkyPt], ?_⟩
          rw [hcoord0]
          have hshift : dFlatShiftContact dFlatV0 (false, false) (dFlatSkyPt 0 (false, false) (0, 0)) =
              dFlatSkyPt x2 (false, false) (0, 0) := d_flatShiftContact_skyPt dFlatV0 0 (false, false) (0, 0)
          simpa [dFlatMovAffHom, atlasCoord, dFlatPhiY, dFlatCY, hshift] using hdtgt
        · rw [hbase0]
          refine ⟨dFlatQ 0 false false (0, 0), ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]⟩,
            by simp [dFlatMovAffHom, dFlatQ, dFlatUY, dFlatSkyPt], ?_⟩
          have hfq : dFlatMovAffHom.f (dFlatQ 0 false false (0, 0)) = dFlatQ x2 false false (0, 0) := by
            simp [dFlatMovAffHom, dFlatQ, d_flatShiftContact_skyPt, x2]
          rw [hfq]; exact ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]⟩
    · intro i j q0 q0' hini _ hmap hdtgt
      rw [hbase0] at hmap ⊢
      have hq0'_12 : ‖q0'.1‖ < 2 ∧ ‖q0'.2‖ < 2 := by
        have := hdtgt.1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hq0_12 : ‖q0.1‖ < 2 ∧ ‖q0.2‖ < 2 := by
        rw [hO_eq] at hini; have := (hQIn 0 i.1 i.2 q0 i).mp hini; exact ⟨this.2.1 rfl, this.2.2.2 rfl⟩
      have hS := hMovSky_iff i j q0 q0' hq0_12.1 hq0_12.2 hq0'_12.1 hq0'_12.2 (by rw [hO_eq] at hmap; exact hmap)
      have hMod0 := hFlatModAt 0
      have hIn_i := (hQIn x2 j.1 j.2 q0' i).mp hS.2.2
      have hpt'_ov : (q0', (1 : ℂ)) ∈ opModDomOv O_flat 0 j i := by
        rw [hO_eq]
        refine ⟨⟨hq0'_12.1, hq0'_12.2, one_ne_zero⟩,
          fun h h0 => by have := hIn_i.1 h; rw [h0, norm_zero] at this; linarith,
          fun h h0 => by have := hIn_i.2.2.1 h; rw [h0, norm_zero] at this; linarith,
          (hQIn 0 j.1 j.2 q0' j).mpr (by simp [hq0'_12.1, hq0'_12.2]),
          (hQIn 0 j.1 j.2 q0' i).mpr hIn_i, ?_, ?_⟩
        · have hin_j := (hQIn 0 j.1 j.2 q0' j).mpr (by simp [hq0'_12.1, hq0'_12.2])
          have hcj : atlasCoord dFlatPhiY (dFlatQ 0 j.1 j.2 q0') j = dFlatSkyPt 0 j q0' := by
            rw [hQCoord 0 j.1 j.2 q0' j hin_j]; simp [p1p1Coord, p1FactorCoord]
          refine ⟨one_ne_zero, ?_⟩
          rw [hcj, d_f1PhaseToContact_contactToPhase _ one_ne_zero]
          exact ⟨⟨hq0'_12.1, hq0'_12.2⟩, hIn_i.1, hIn_i.2.2.1⟩
        · rw [← hS.1]; exact ⟨hq0_12.1, hq0_12.2, one_ne_zero⟩
      -- Use linearity + principal symbol law of `O_flat.tauMod 0 j i`!
      have hSmul := (hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i (opModDomOv O_flat 0 i j) (opModDomOv O_flat 0 j i) ?_).2.2.1
        0 (O_flat.coneFrame 0 * O_flat.skyFrame 0 i q0) opModGen0 ?_ 0 (q0', 1) hpt'_ov
      · have hPrin := hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i q0' 1 hpt'_ov
        change opModPrincipal 0 (O_flat.tauMod 0 j i (opModSmul (O_flat.coneFrame 0 * O_flat.skyFrame 0 i q0) opModGen0)) q0' 1 = _
        simp only [opModPrincipal] at hPrin ⊢
        rw [hSmul]
        simp only [opModSmul, hPrin]
        have hcoord0 : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch i).1 (O_flat.modPatch i).2 q0) i =
            dFlatSkyPt 0 i q0 := by
          rw [hO_eq] at hini ⊢; rw [hQCoord 0 i.1 i.2 q0 i hini]; simp [p1p1Coord, p1FactorCoord]
        rw [hcoord0]
        rw [hO_eq]
        simp only [dFlatMovAffHom, dFlatCY, dFlatSkyPt, dFlatRootZero, p1p1Coord, p1FactorCoord,
          one_mul, mul_one, hS.1]
        have hp1 : ∀ c, dFlatPhase1 c ≠ 0 := fun c => by cases c <;> simp [dFlatPhase1, Complex.I_ne_zero]
        have hp2 : ∀ c, dFlatPhase2 c ≠ 0 := fun c => by cases c <;> simp [dFlatPhase2, Complex.I_ne_zero]
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2
        · simp [h1, h2]
        · have hq2ne : q0'.2 ≠ 0 := fun hz => by
            have := hIn_i.2.2.1 (Ne.symm h2); rw [hz, norm_zero] at this; linarith
          simp [h1, h2, Ne.symm h2]
          field_simp [hp2 i.2, hp2 j.2, hq2ne]
        · have hq1ne : q0'.1 ≠ 0 := fun hz => by
            have := hIn_i.1 (Ne.symm h1); rw [hz, norm_zero] at this; linarith
          simp [h1, h2, Ne.symm h1]
          field_simp [hp1 i.1, hp1 j.1, hq1ne]
        · have hq1ne : q0'.1 ≠ 0 := fun hz => by
            have := hIn_i.1 (Ne.symm h1); rw [hz, norm_zero] at this; linarith
          have hq2ne : q0'.2 ≠ 0 := fun hz => by
            have := hIn_i.2.2.1 (Ne.symm h2); rw [hz, norm_zero] at this; linarith
          simp [h1, h2, Ne.symm h1, Ne.symm h2]
          field_simp [hp1 i.1, hp1 j.1, hp2 i.2, hp2 j.2, hq1ne, hq2ne]
      · -- `OpModOvPair O_flat 0 j i (opModDomOv O_flat 0 i j) (opModDomOv O_flat 0 j i)`
        have hOv_oc : ∀ σ τ, IsOpen (opModDomOv O_flat 0 σ τ) ∧
            (∀ pt ∈ opModDomOv O_flat 0 σ τ, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opModDomOv O_flat 0 σ τ) := by
          intro σ τ
          have hEq : opModDomOv O_flat 0 σ τ = {pt : (ℂ × ℂ) × ℂ |
              ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 ∧
              (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖)} := by
            ext pt; rw [hO_eq]; simp only [opModDomOv, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨h1, h2, ht⟩, _, _, _, hin2, _, _⟩
              have h := (hQIn 0 σ.1 σ.2 pt.1 τ).mp hin2; exact ⟨h1, h2, ht, h.1, h.2.2.1⟩
            · rintro ⟨h1, h2, ht, hlo1, hlo2⟩
              have hin1 := (hQIn 0 σ.1 σ.2 pt.1 σ).mpr (by simp [h1, h2])
              have hin2 := (hQIn 0 σ.1 σ.2 pt.1 τ).mpr ⟨hlo1, fun _ => h1, hlo2, fun _ => h2⟩
              have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 σ.1 σ.2 pt.1) σ = dFlatSkyPt 0 σ pt.1 := by
                rw [hQCoord 0 σ.1 σ.2 pt.1 σ hin1]; simp [p1p1Coord, p1FactorCoord]
              refine ⟨⟨h1, h2, ht⟩,
                fun h h0 => by have := hlo1 h; rw [h0, norm_zero] at this; linarith,
                fun h h0 => by have := hlo2 h; rw [h0, norm_zero] at this; linarith,
                hin1, hin2, ⟨ht, by rw [hc1, d_f1PhaseToContact_contactToPhase _ ht]; exact ⟨⟨h1, h2⟩, hlo1, hlo2⟩⟩,
                ⟨by by_cases hs1 : σ.1 = τ.1; · simpa [p1p1Coord, p1FactorCoord, hs1] using h1
                    · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
                      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo1 hs1),
                 by by_cases hs2 : σ.2 = τ.2; · simpa [p1p1Coord, p1FactorCoord, hs2] using h2
                    · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
                      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo2 hs2), ht⟩⟩
          rw [hEq]
          have ho1 : IsOpen {pt : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖} := by
            by_cases hc : σ.1 = τ.1; · simp [hc]
            · simp [hc]; exact isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm
          have ho2 : IsOpen {pt : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖} := by
            by_cases hc : σ.2 = τ.2; · simp [hc]
            · simp [hc]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst).norm
          exact ⟨(isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter <|
              (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).inter <|
              (isOpen_ne.preimage continuous_snd).inter (ho1.inter ho2),
            fun pt hpt => ⟨hpt.2.2.1, fun c hc => ⟨hpt.1, hpt.2.1, mul_ne_zero hc hpt.2.2.1, hpt.2.2.2⟩⟩⟩
        refine ⟨(hOv_oc i j).1, (hOv_oc i j).2, subset_rfl, (hOv_oc j i).1, (hOv_oc j i).2, subset_rfl, fun pt hpt => ?_⟩
        have hmp : O_flat.modPatch j = j ∧ O_flat.modPatch i = i := by rw [hO_eq]; exact ⟨rfl, rfl⟩
        rw [hmp.1, hmp.2]
        have h1 := hpt.2.2.2.2.2.2; rw [hO_eq] at h1 hpt ⊢
        have hIn := (hQIn 0 j.1 j.2 pt.1 i).mp hpt.2.2.2.2.1
        have hlo1' : i.1 ≠ j.1 → (1 / 2 : ℝ) < ‖(p1p1Coord j i pt.1).1‖ := fun h => by
          have h' := Ne.symm h
          simp only [p1p1Coord, p1FactorCoord, h', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hIn.1 h']) hpt.1.1
        have hlo2' : i.2 ≠ j.2 → (1 / 2 : ℝ) < ‖(p1p1Coord j i pt.1).2‖ := fun h => by
          have h' := Ne.symm h
          simp only [p1p1Coord, p1FactorCoord, h', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hIn.2.2.1 h']) hpt.1.2.1
        have hin1 := (hQIn 0 i.1 i.2 (p1p1Coord j i pt.1) i).mpr (by simp [h1.1, h1.2.1])
        have hin2 := (hQIn 0 i.1 i.2 (p1p1Coord j i pt.1) j).mpr ⟨hlo1', fun _ => h1.1, hlo2', fun _ => h1.2.1⟩
        have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 (p1p1Coord j i pt.1)) i = dFlatSkyPt 0 i (p1p1Coord j i pt.1) := by
          rw [hQCoord 0 i.1 i.2 _ i hin1]; simp [p1p1Coord, p1FactorCoord]
        refine ⟨h1,
          fun h h0 => by have := hlo1' h; rw [h0, norm_zero] at this; linarith,
          fun h h0 => by have := hlo2' h; rw [h0, norm_zero] at this; linarith,
          hin1, hin2, ⟨h1.2.2, by rw [hc1, d_f1PhaseToContact_contactToPhase _ h1.2.2]; exact ⟨⟨h1.1, h1.2.1⟩, hlo1', hlo2'⟩⟩,
          by rw [d_p1p1Coord_comp]; simpa [p1p1Coord, p1FactorCoord] using hpt.1⟩
      · exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (opModDomOv O_flat 0 i j)
          (by
            have hEq : opModDomOv O_flat 0 i j = {pt : (ℂ × ℂ) × ℂ |
                ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 ∧
                (i.1 ≠ j.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (i.2 ≠ j.2 → (1 / 2 : ℝ) < ‖pt.1.2‖)} := by
              ext pt; rw [hO_eq]; simp only [opModDomOv, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨h1, h2, ht⟩, _, _, _, hin2, _, _⟩
                have h := (hQIn 0 i.1 i.2 pt.1 j).mp hin2; exact ⟨h1, h2, ht, h.1, h.2.2.1⟩
              · rintro ⟨h1, h2, ht, hlo1, hlo2⟩
                have hin1 := (hQIn 0 i.1 i.2 pt.1 i).mpr (by simp [h1, h2])
                have hin2 := (hQIn 0 i.1 i.2 pt.1 j).mpr ⟨hlo1, fun _ => h1, hlo2, fun _ => h2⟩
                have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i = dFlatSkyPt 0 i pt.1 := by
                  rw [hQCoord 0 i.1 i.2 pt.1 i hin1]; simp [p1p1Coord, p1FactorCoord]
                refine ⟨⟨h1, h2, ht⟩,
                  fun h h0 => by have := hlo1 h; rw [h0, norm_zero] at this; linarith,
                  fun h h0 => by have := hlo2 h; rw [h0, norm_zero] at this; linarith,
                  hin1, hin2, ⟨ht, by rw [hc1, d_f1PhaseToContact_contactToPhase _ ht]; exact ⟨⟨h1, h2⟩, hlo1, hlo2⟩⟩,
                  ⟨by by_cases hs1 : i.1 = j.1; · simpa [p1p1Coord, p1FactorCoord, hs1] using h1
                      · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
                        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo1 hs1),
                   by by_cases hs2 : i.2 = j.2; · simpa [p1p1Coord, p1FactorCoord, hs2] using h2
                      · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
                        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hlo2 hs2), ht⟩⟩
            rw [hEq]
            have ho1 : IsOpen {pt : (ℂ × ℂ) × ℂ | i.1 ≠ j.1 → (1 / 2 : ℝ) < ‖pt.1.1‖} := by
              by_cases hc : i.1 = j.1; · simp [hc]
              · simp [hc]; exact isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm
            have ho2 : IsOpen {pt : (ℂ × ℂ) × ℂ | i.2 ≠ j.2 → (1 / 2 : ℝ) < ‖pt.1.2‖} := by
              by_cases hc : i.2 = j.2; · simp [hc]
              · simp [hc]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst).norm
            exact (isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter <|
              (isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).inter <|
              (isOpen_ne.preimage continuous_snd).inter (ho1.inter ho2))
          (fun pt hpt => by
            rw [hO_eq] at hpt ⊢
            exact ⟨hpt.1.2.2, fun c hc => ⟨⟨hpt.1.1, hpt.1.2.1, mul_ne_zero hc hpt.1.2.2⟩,
              hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1,
              ⟨mul_ne_zero hc hpt.2.2.2.2.2.1.1, by
                have hsc : f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i) (c * pt.2) =
                    ((f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i) pt.2).1,
                     c • (f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 i.1 i.2 pt.1) i) pt.2).2) := by
                  ext k <;> fin_cases k <;> simp [f1ContactToPhase] <;> ring
                rw [hsc, d_f1PhaseToContact_smul hc]; exact hpt.2.2.2.2.2.1.2⟩,
              ⟨hpt.2.2.2.2.2.2.1, hpt.2.2.2.2.2.2.2.1, mul_ne_zero hc hpt.2.2.2.2.2.2.2.2⟩⟩⟩)

private lemma d_flatReal_Obar_basics
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    {flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym}
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hProps : DFlatD2Props flatPhiOp flatStraightOp O_flat) :
    let Obar := conjOpTuple O_flat
    (∀ i, Obar.UOp i = O_flat.UOp i) ∧
    Obar.OY = dFlatOY ∧
    Obar.phiY = dFlatPhiY ∧
    (∀ x a b z, Obar.Q x a b z = dFlatRealAffHom.f (dFlatQ x a b z)) := by
  dsimp only
  have hO_eq := hProps.1
  set Obar := conjOpTuple O_flat
  have hObar_UOp : ∀ i, Obar.UOp i = O_flat.UOp i := fun i => by
    ext q; dsimp only [Obar]; rw [hO_eq]
    simp [conjOpTuple, f1ConjPhaseSet, f1ConicSector, f1PhaseToContact, dFlatUY, conjVec]
  have hObar_OY : Obar.OY = dFlatOY := by
    funext σ τ; ext y; dsimp only [Obar]; rw [hO_eq]
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine,
      dFlatOY, dFlatUY, conjVec]
  have hObar_phiY : Obar.phiY = dFlatPhiY := by
    funext σ τ y; dsimp only [Obar]; rw [hO_eq]
    simp only [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, dFlatPhiY]
    have h1 : ∀ z : P9Pt, conjVec (dFlatPhi1 (conjVec z)) = dFlatPhi1 z := fun z => by
      ext j; fin_cases j <;> simp [conjVec, dFlatPhi1]
    have h2 : ∀ z : P9Pt, conjVec (dFlatPhi2 (conjVec z)) = dFlatPhi2 z := fun z => by
      ext j; fin_cases j <;> simp [conjVec, dFlatPhi2]
    by_cases hc1 : σ.1 = τ.1 <;> by_cases hc2 : σ.2 = τ.2
    · simp [hc1, hc2, d_conjVec_invol]
    · simp [hc1, hc2, h2]
    · simp [hc1, hc2, h1]
    · simp only [hc1, hc2, ↓reduceIte]; rw [← d_conjVec_invol (dFlatPhi1 (conjVec y)), h2, h1]
  have hObar_Q : ∀ x a b z, Obar.Q x a b z = dFlatRealAffHom.f (dFlatQ x a b z) := fun x a b z => by
    have hF : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
        star (dFlatSkyF (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
          dFlatSkyF x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
      simp only [dFlatSkyF, rayKodModel, dFlatSpin, LorentzWavePair.sigma, Prod.swap,
        Complex.star_def, map_add, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower,
        Fintype.sum_prod_type]
      cases s1 <;> cases s2 <;> simp <;> ring
    have hD1s : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
        star (dFlatSkyD1 (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
          dFlatSkyD2 x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
      simp only [dFlatSkyD1, dFlatSkyD2, rayKodModel, dFlatSpin, dFlatSpinDeriv,
        LorentzWavePair.sigma, Prod.swap, Complex.star_def, map_add, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.sum_univ_two, FixedTangent.metric,
        FixedTangent.epsilonLower, Fintype.sum_prod_type]
      cases s1 <;> cases s2 <;> simp
    have hD2s : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
        star (dFlatSkyD2 (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
          dFlatSkyD1 x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
      simp only [dFlatSkyD1, dFlatSkyD2, rayKodModel, dFlatSpin, dFlatSpinDeriv,
        LorentzWavePair.sigma, Prod.swap, Complex.star_def, map_add, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Fin.sum_univ_two, FixedTangent.metric,
        FixedTangent.epsilonLower, Fintype.sum_prod_type]
      cases s1 <;> cases s2 <;> simp
    have hn1 : ‖star z.1‖ = ‖z.1‖ := norm_star z.1
    have hn2 : ‖star z.2‖ = ‖z.2‖ := norm_star z.2
    dsimp only [Obar]; rw [hO_eq]
    simp only [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, dFlatRealAffHom,
      dFlatQ, conjAtlasPt, conjAngular, hn1, hn2]
    refine Prod.ext rfl ?_
    have hst1 : (if ‖z.1‖ ≤ 1 then star z.1 else (star z.1)⁻¹) = star (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) := by
      split_ifs <;> simp
    have hst2 : (if ‖z.2‖ ≤ 1 then star z.2 else (star z.2)⁻¹) = star (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹) := by
      split_ifs <;> simp
    rw [hst1, hst2]
    ext k; fin_cases k
    · simpa [conjVec, dFlatSwapContact, dFlatSkyPt] using
        hF (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
          (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹)
    · simp [conjVec, dFlatSwapContact, dFlatSkyPt]
    · simpa [conjVec, dFlatSwapContact, dFlatSkyPt] using
        congrArg Neg.neg (hD1s (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
          (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹))
    · simpa [conjVec, dFlatSwapContact, dFlatSkyPt] using
        congrArg Neg.neg (hD2s (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
          (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹))
    · simp [conjVec, dFlatSwapContact, dFlatSkyPt]
  exact ⟨hObar_UOp, hObar_OY, hObar_phiY, hObar_Q⟩

private lemma d_h4LinearBasePhase_swap_cont : Continuous (h4LinearBasePhase dFlatSwapM) := by
  have heq : h4LinearBasePhase dFlatSwapM = fun q : F1PhasePt => (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1]) :=
    funext d_h4LinearBasePhase_swap
  rw [heq]
  refine (continuous_pi fun k => ?_).prodMk (continuous_pi fun k => ?_)
  · fin_cases k
    · change Continuous fun q : F1PhasePt => q.1 0; exact (continuous_apply (0 : Fin 3)).comp continuous_fst
    · change Continuous fun q : F1PhasePt => q.1 2; exact (continuous_apply (2 : Fin 3)).comp continuous_fst
    · change Continuous fun q : F1PhasePt => q.1 1; exact (continuous_apply (1 : Fin 3)).comp continuous_fst
  · fin_cases k
    · change Continuous fun q : F1PhasePt => q.2 0; exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · change Continuous fun q : F1PhasePt => q.2 2; exact (continuous_apply (2 : Fin 3)).comp continuous_snd
    · change Continuous fun q : F1PhasePt => q.2 1; exact (continuous_apply (1 : Fin 3)).comp continuous_snd

private lemma d_flatReal_op_clauses
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    {flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym}
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hProps : DFlatD2Props flatPhiOp flatStraightOp O_flat) :
    let Obar := conjOpTuple O_flat
    let J_rev := conjCalibratedAffineHom dFlatRealAffHom
    let Dtgt : P1P1Chart → Set F1PhasePt := fun i => opCompDtgt Obar O_flat J_rev i (i.2, i.1)
    let Dsq : P1P1Chart → Set F1PhasePt := fun i => opRealDsqV2 O_flat dFlatRealAffHom (fun p => (p.2, p.1)) i
    (∀ i,
      f1IsSheafLocalOpMap (Obar.UOp i) (Dtgt i) (h4LinearBaseOp dFlatSwapM)
        (opCompPhaseMap Obar J_rev i (i.2, i.1)) ∧
      f1ZIsAnalytic 0 (Dsq i) f1ZOne ∧
      f1FirstUnitClass (Dsq i) f1ZOne ∧
      f1ZEqOn (Dsq i) (f1ZProd 0 0 (f1ZAdjoint 0 f1ZOne) f1ZOne) f1ZOne ∧
      f1ZEqOn (Dsq i) (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 f1ZOne)) f1ZOne ∧
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O_flat.UOp i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq i →
        V_tgt ⊆ V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt
            (h4LinearBaseOp dFlatSwapM (f1ZConj (h4LinearBaseOp dFlatSwapM (f1ZConj P))))
            (f1ZProd m 0 (f1ZProd 0 m f1ZOne P) (f1ZAdjoint 0 f1ZOne))) ∧
      f1ZEqOn (Dsq (i.2, i.1)) (h4LinearBaseOp dFlatSwapM (f1ZConj f1ZOne)) f1ZOne) ∧
    (∀ i j,
      let Dov := opCompDov Obar O_flat J_rev i j (i.2, i.1) (j.2, j.1)
      f1ZIsAnalytic 0 Dov f1ZOne ∧
      f1FirstUnitClass Dov f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 f1ZOne) f1ZOne) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 f1ZOne)) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q =>
          opCompPhaseMap Obar J_rev j (j.2, j.1)
            (f1ContactSymplect (O_flat.phiY (i.2, i.1) (j.2, j.1))
              (O_flat.cY (i.2, i.1) (j.2, j.1)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt
            (h4LinearBaseOp dFlatSwapM (Obar.phiOp i j P))
            (f1ZProd m 0
              (f1ZProd 0 m f1ZOne (O_flat.phiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P)))
              (f1ZAdjoint 0 f1ZOne))) ∧
    (∀ i j k,
      let D3 := opCompD3 Obar O_flat J_rev i j k (i.2, i.1) (j.2, j.1) (k.2, k.1)
      f1ZEqOn D3
        (f1ZProd 0 0
          (f1ZProd 0 0 f1ZOne (O_flat.phiOp (i.2, i.1) (j.2, j.1) f1ZOne))
          (O_flat.COp (i.2, i.1) (j.2, j.1) (k.2, k.1)))
        (f1ZProd 0 0 (h4LinearBaseOp dFlatSwapM (Obar.COp i j k)) f1ZOne)) := by
  dsimp only
  obtain ⟨hObar_UOp, hObar_OY, hObar_phiY, _hObar_Q⟩ := d_flatReal_Obar_basics hProps
  rcases hProps with ⟨hO_eq,
    hPhiSheaf, _hPhiDiag, _hPhiCoc, hPhiSwap, hPhiConj,
    _hStrSheaf, _hStrZero, _hStrGroup, _hStrComm,
    hFlatObj, _hFlatSymLaw, _hFlatDarboux, _hFlatModAt, _hFlatSymLawAt⟩
  have hPhiSym : ∀ (i j : P1P1Chart) {y : P9Pt}, y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j i :=
    fun i j _ hy => hD1.2.2.1 i j hy
  set Obar := conjOpTuple O_flat
  have hJrev : conjCalibratedAffineHom dFlatRealAffHom = dFlatRealAffHom := d_conjRealAffHom_eq
  have hPhaseReal : ∀ (i : P1P1Chart) (q : F1PhasePt), q ∈ f1ConicSector →
      opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) q =
        h4LinearBasePhase dFlatSwapM q := fun i q hp0 => by
    rw [hJrev]
    simp only [opCompPhaseMap, hObar_phiY, dFlatRealAffHom, atlasCoord, dFlatPhiY, dFlatCY,
      ↓reduceIte, id_eq, one_mul]
    rw [d_h4LinearBasePhase_swap]
    ext k <;> fin_cases k <;> simp [f1ContactToPhase, dFlatSwapContact, f1PhaseToContact, mul_div_cancel₀ _ hp0]
  have hDtgt_eq : ∀ i : P1P1Chart,
      opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) = O_flat.UOp (i.2, i.1) := by
    intro i; ext q
    simp only [opCompDtgt, hJrev, hObar_OY, hObar_UOp, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro hq
      have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1
      have hqU : f1PhaseToContact q ∈ dFlatUY (i.2, i.1) := by rw [hO_eq] at hq; exact hq.2
      have hswU : dFlatSwapContact (f1PhaseToContact q) ∈ dFlatUY i := by
        simpa [dFlatUY, dFlatSwapContact] using And.symm hqU
      refine ⟨hq, hqU, ⟨hswU, fun h => (h rfl).elim, fun h => (h rfl).elim⟩, ?_⟩
      rw [← hJrev, hPhaseReal i q hp0, d_h4LinearBasePhase_swap, hO_eq]
      exact ⟨hp0, by simpa [dFlatUY, f1PhaseToContact] using And.symm hqU⟩
  have hDsq_eq : ∀ i : P1P1Chart,
      opRealDsqV2 O_flat dFlatRealAffHom (fun p => (p.2, p.1)) i = O_flat.UOp i := by
    intro i
    have hset : {q ∈ opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i |
        let q1 := opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i q
        q1 ∈ f1ConjPhaseSet (opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1)) ∧
        opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1)
          (conjVec q1.1, conjVec q1.2) = (conjVec q.1, conjVec q.2)} = O_flat.UOp i := by
      ext q
      have hD1' : opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i = O_flat.UOp i := by
        simpa using hDtgt_eq (i.2, i.1)
      rw [hD1', hDtgt_eq i]
      constructor
      · exact fun h => h.1
      · intro hq
        have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1
        have hq1 : opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i q =
            h4LinearBasePhase dFlatSwapM q := by simpa using hPhaseReal (i.2, i.1) q hp0
        refine ⟨hq, ?_, ?_⟩
        · rw [hq1, d_h4LinearBasePhase_swap, hO_eq]
          have hqU : ‖q.1 1‖ < 2 ∧ ‖q.1 2‖ < 2 := by rw [hO_eq] at hq; simpa [dFlatUY, f1PhaseToContact] using hq.2
          exact ⟨by simp [f1ConicSector, conjVec, hp0], by simp [dFlatUY, f1PhaseToContact, conjVec, hqU]⟩
        · have hp0' : (conjVec (h4LinearBasePhase dFlatSwapM q).1, conjVec (h4LinearBasePhase dFlatSwapM q).2) ∈ f1ConicSector := by
            rw [d_h4LinearBasePhase_swap]; simp [f1ConicSector, conjVec, hp0]
          rw [hq1, hPhaseReal i _ hp0', d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]
          ext k <;> fin_cases k <;> simp [conjVec]
    change interior _ = O_flat.UOp i
    rw [hset, (hFlatObj.1.1 i).1.interior_eq]
  have hSwapSheaf : f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (h4LinearBaseOp dFlatSwapM) (h4LinearBasePhase dFlatSwapM) := by
    have h := (hA.1.1 dFlatSwapA 1 1 d_flatSwapA_det one_ne_zero one_ne_zero).1
    rwa [d_flatSwapM_block] at h
  have hLinConj : ∀ (P : F1ZSym), f1ZConj (h4LinearBaseOp dFlatSwapM (f1ZConj P)) = h4LinearBaseOp dFlatSwapM P := fun P => by
    funext d y p
    rw [f1ZConj, d_h4LinearBaseOp_swap_apply, f1ZConj, d_h4LinearBaseOp_swap_apply, star_star]
    congr 1 <;> (ext k; fin_cases k <;> simp [conjVec])
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Sheaf-local `JOp i` and normalized unitary `ZOp i = f1ZOne` on `Dsq i = O_flat.UOp i`
    intro i
    have h1U := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.UOp i) (hFlatObj.1.1 i).1 (hFlatObj.1.1 i).2).1
    refine ⟨fun V1 V2 h1o h1c h1s h2o h2c h2s hM => ?_,
      by rw [hDsq_eq i]; exact h1U,
      by rw [hDsq_eq i]; exact ⟨h1U.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
      by rw [hDsq_eq i, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
         exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1U.1).1,
      by rw [hDsq_eq i, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
         exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1U.1).1,
      fun V_src V_tgt hVso hVsc hVss hVto hVtc hVts hsub m P hP => ?_,
      fun deg q _ => by
        rw [d_h4LinearBaseOp_swap_apply]
        simp [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]
        split_ifs <;> simp⟩
    · have hV1s : V1 ⊆ f1ConicSector := h1s.trans fun _ h => (hFlatObj.2.2.2.2.1 i).1 ((hObar_UOp i) ▸ h)
      have hV2s : V2 ⊆ f1ConicSector := h2s.trans fun _ h => (hFlatObj.2.2.2.2.1 (i.2, i.1)).1 ((hDtgt_eq i) ▸ h)
      have hM' : Set.MapsTo (h4LinearBasePhase dFlatSwapM) V2 V1 := fun q hq => by
        rw [← hPhaseReal i q (hV2s hq)]; exact hM hq
      have hLoc := hSwapSheaf V1 V2 h1o h1c hV1s h2o h2c hV2s hM'
      exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, fun m P hP => ⟨(hLoc.2.2.2.2.1 m P hP).1,
        fun q hq => by dsimp only; rw [hPhaseReal i q (hV2s hq)]; exact (hLoc.2.2.2.2.1 m P hP).2 q hq⟩,
        hLoc.2.2.2.2.2.1, hLoc.2.2.2.2.2.2⟩
    · -- Square identity `JOp (swap i) (f1ZConj (JOp i (f1ZConj P))) = 1 * P * 1^*`
      have hP_Vt : f1ZIsAnalytic m V_tgt P := hA.2.2.2.2.2.2.2.2.2.2.1 m V_src V_tgt P hVto hVtc hsub hP
      have h1V := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hVto hVtc).1
      have hL1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m P hP_Vt.1).1
      have hP1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m V_tgt f1ZOne P h1V hP_Vt
      have hR1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m _ (by simpa using hP1.1)).2
      intro deg q hq
      rw [hLinConj, d_h4LinearBaseOp_swap_invol, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact (hL1 deg q hq).symm.trans (hR1 deg q hq).symm
  · -- (2a) Pairwise overlap descent `JOp i (Obar.phiOp i j P) = 1 * O.phiOp (swap i) (swap j) (JOp j P) * 1^*`
    intro i j
    set Dov := opCompDov Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i j (i.2, i.1) (j.2, j.1)
    have hDov_eq : Dov = O_flat.OOp (i.2, i.1) (j.2, j.1) := by
      ext q
      simp only [Dov, opCompDov, hJrev, hObar_OY, hObar_UOp, Set.mem_ofPred_eq]
      constructor
      · exact fun h => h.1
      · intro hq
        have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1
        have hqO : f1PhaseToContact q ∈ dFlatOY (i.2, i.1) (j.2, j.1) := by rw [hO_eq] at hq; exact hq.2
        have hqO_sw : dFlatSwapContact (f1PhaseToContact q) ∈ dFlatOY i j :=
          ⟨⟨hqO.1.2, hqO.1.1⟩, hqO.2.2, hqO.2.1⟩
        have hq2O := hPhiSym (i.2, i.1) (j.2, j.1) hqO
        have hq2U : dFlatPhiY (i.2, i.1) (j.2, j.1) (f1PhaseToContact q) ∈ dFlatUY (j.2, j.1) := hq2O.1
        have hq2_sw : dFlatSwapContact (dFlatPhiY (i.2, i.1) (j.2, j.1) (f1PhaseToContact q)) ∈ dFlatUY j := by
          simpa [dFlatUY, dFlatSwapContact] using And.symm hq2U
        have hq2_p0 := d_flatPhiPhase_mem_conic ⟨hp0, hqO⟩
        refine ⟨hq, hqO.1, by rw [hO_eq]; exact hq2U,
          ⟨hqO_sw.1, fun h => (h rfl).elim, fun h => (h rfl).elim⟩,
          by rw [hO_eq]; exact ⟨hq2_sw, fun h => (h rfl).elim, fun h => (h rfl).elim⟩,
          ?_, ?_⟩
        · rw [← hJrev, hPhaseReal i q hp0, d_h4LinearBasePhase_swap]
          change (conjVec _, conjVec _) ∈ O_flat.OOp i j
          rw [hO_eq]
          exact ⟨by simp [f1ConicSector, conjVec, hp0],
            ⟨⟨by simpa [f1PhaseToContact, conjVec] using hqO.1.2,
              by simpa [f1PhaseToContact, conjVec] using hqO.1.1⟩,
             fun h => by simpa [f1PhaseToContact, conjVec] using hqO.2.2 h,
             fun h => by simpa [f1PhaseToContact, conjVec] using hqO.2.1 h⟩⟩
        · have hsym : f1ContactSymplect (O_flat.phiY (i.2, i.1) (j.2, j.1)) (O_flat.cY (i.2, i.1) (j.2, j.1)) q ∈ f1ConicSector := by
            rw [hO_eq]; exact hq2_p0
          rw [← hJrev, hPhaseReal j _ hsym, d_h4LinearBasePhase_swap, hO_eq]
          refine ⟨by rw [hO_eq] at hsym; exact hsym, ?_⟩
          have hpc : f1PhaseToContact (dFlatPhiPhase (i.2, i.1) (j.2, j.1) q) =
              dFlatPhiY (i.2, i.1) (j.2, j.1) (f1PhaseToContact q) := d_f1PhaseToContact_flatPhiPhase ⟨hp0, hqO⟩
          have h12 : ‖(dFlatPhiPhase (i.2, i.1) (j.2, j.1) q).1 1‖ < 2 ∧
              ‖(dFlatPhiPhase (i.2, i.1) (j.2, j.1) q).1 2‖ < 2 := by
            have := hq2U; rw [← hpc] at this; simpa [dFlatUY, f1PhaseToContact] using this
          simpa [dFlatUY, f1PhaseToContact, dFlatPhiPhase] using And.symm h12
    have hDo : IsOpen Dov := by rw [hDov_eq]; exact (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).1
    have hDc : f1IsConic Dov := by rw [hDov_eq]; exact (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).2.1
    have h1D := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 Dov hDo hDc).1
    refine ⟨h1D, ⟨h1D.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
      by rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1D.1).1,
      by rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1D.1).1,
      fun V_src V_tgt hVso hVsc hVss hVto hVtc hVts hMaps m P hP => ?_⟩
    -- Prove `h4LinearBaseOp dFlatSwapM (f1ZConj (flatPhiOp i j (f1ZConj P))) = flatPhiOp (swap i) (swap j) (h4LinearBaseOp dFlatSwapM P)`!
    set V_t' : Set F1PhasePt := h4LinearBasePhase dFlatSwapM ⁻¹' V_tgt
    have hSwapCont : Continuous (h4LinearBasePhase dFlatSwapM) := d_h4LinearBasePhase_swap_cont
    have hVt'o : IsOpen V_t' := hVto.preimage hSwapCont
    have hVt'c : f1IsConic V_t' := fun q hq c hc => by
      change h4LinearBasePhase dFlatSwapM (q.1, c • q.2) ∈ V_tgt
      have hhom : h4LinearBasePhase dFlatSwapM (q.1, c • q.2) =
          ((h4LinearBasePhase dFlatSwapM q).1, c • (h4LinearBasePhase dFlatSwapM q).2) := by
        rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]
        ext k <;> fin_cases k <;> simp
      rw [hhom]; exact hVtc _ hq c hc
    have hVt'_dom : V_t' ⊆ dFlatPhaseDom i j := fun q hq => by
      have hD := hVts hq; rw [hDov_eq, hO_eq] at hD
      rw [d_h4LinearBasePhase_swap] at hD
      refine ⟨hD.1, ?_, ?_⟩
      · by_cases h1 : i.1 = j.1; · exact Or.inl h1
        · exact Or.inr ⟨by simpa [f1PhaseToContact] using hD.2.2.2 h1, by simpa [f1PhaseToContact] using hD.2.1.2⟩
      · by_cases h2 : i.2 = j.2; · exact Or.inl h2
        · exact Or.inr ⟨by simpa [f1PhaseToContact] using hD.2.2.1 h2, by simpa [f1PhaseToContact] using hD.2.1.1⟩
    have hSwap_phi_phase : ∀ q ∈ V_t', dFlatPhiPhase i j q =
        h4LinearBasePhase dFlatSwapM (dFlatPhiPhase (i.2, i.1) (j.2, j.1) (h4LinearBasePhase dFlatSwapM q)) := by
      intro q hq
      have hsw_phi : ∀ σ τ y, dFlatPhiY (σ.2, σ.1) (τ.2, τ.1) (dFlatSwapContact y) =
          dFlatSwapContact (dFlatPhiY σ τ y) := by
        intro σ τ y
        have h1 : ∀ z, dFlatPhi1 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi2 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
        have h2 : ∀ z, dFlatPhi2 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi1 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
        have hcomm : ∀ z, dFlatPhi1 (dFlatPhi2 z) = dFlatPhi2 (dFlatPhi1 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2] <;> ring
        rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
        simp only [dFlatPhiY]; by_cases hs1 : s1 = t1 <;> by_cases hs2 : s2 = t2 <;> simp [hs1, hs2, h1, h2, hcomm]
      have hp0 : q.2 0 ≠ 0 := (hVt'_dom hq).1
      have hp2c : f1PhaseToContact (h4LinearBasePhase dFlatSwapM q) = dFlatSwapContact (f1PhaseToContact q) := by
        rw [d_h4LinearBasePhase_swap]; ext k; fin_cases k <;> simp [f1PhaseToContact, dFlatSwapContact]
      have hcy : dFlatCY (i.2, i.1) (j.2, j.1) (dFlatSwapContact (f1PhaseToContact q)) =
          dFlatCY i j (f1PhaseToContact q) := by
        change (if i.2 = j.2 then (1 : ℂ) else (f1PhaseToContact q 4)⁻¹) *
            (if i.1 = j.1 then (1 : ℂ) else (f1PhaseToContact q 1)⁻¹) =
          (if i.1 = j.1 then (1 : ℂ) else (f1PhaseToContact q 1)⁻¹) *
            (if i.2 = j.2 then (1 : ℂ) else (f1PhaseToContact q 4)⁻¹)
        exact mul_comm _ _
      rw [d_h4LinearBasePhase_swap]
      simp only [dFlatPhiPhase, f1ContactSymplect, hp2c, hsw_phi, hcy, f1ContactToPhase]
      have hp0eq : (h4LinearBasePhase dFlatSwapM q).2 0 = q.2 0 := by rw [d_h4LinearBasePhase_swap]; rfl
      rw [hp0eq]
      ext k <;> fin_cases k <;> simp [dFlatSwapContact]
    have hMaps_Vt' : Set.MapsTo (dFlatPhiPhase i j) V_t' V_src := fun q hq => by
      rw [hSwap_phi_phase q hq]
      have hD := hVts hq; rw [hDov_eq] at hD
      have hp0' : (dFlatPhiPhase (i.2, i.1) (j.2, j.1) (h4LinearBasePhase dFlatSwapM q)) ∈ f1ConicSector := by
        rw [hO_eq] at hD; exact d_flatPhiPhase_mem_conic ⟨hD.1, hD.2⟩
      rw [← hPhaseReal j _ hp0']
      have hM := hMaps hq; rw [hO_eq] at hM; exact hM
    have hConj := hPhiConj i j V_src V_t' m P hVso hVsc
      (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 j).1 ((hObar_UOp j) ▸ h))
      hVt'o hVt'c hVt'_dom hMaps_Vt' hP
    have hSwap_eq := hPhiSwap (i.2, i.1) (j.2, j.1) V_src V_tgt m P hVso hVsc
      (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 j).1 ((hObar_UOp j) ▸ h))
      hVto hVtc (fun q hq => by
        have hD := hVts hq; rw [hDov_eq, hO_eq] at hD
        refine ⟨hD.1, ?_, ?_⟩
        · by_cases h1 : i.2 = j.2; · exact Or.inl h1
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hD.2.2.1 h1, by simpa [f1PhaseToContact] using hD.2.1.1⟩
        · by_cases h2 : i.1 = j.1; · exact Or.inl h2
          · exact Or.inr ⟨by simpa [f1PhaseToContact] using hD.2.2.2 h2, by simpa [f1PhaseToContact] using hD.2.1.2⟩)
      (fun q hq => by
        dsimp only
        have hD := hVts hq; rw [hDov_eq, hO_eq] at hD
        have hp0' : dFlatPhiPhase (i.2, i.1) (j.2, j.1) q ∈ f1ConicSector := d_flatPhiPhase_mem_conic ⟨hD.1, hD.2⟩
        rw [← hPhaseReal j _ hp0']
        have hM := hMaps hq; rw [hO_eq] at hM; exact hM) hP
    have hMain : f1ZEqOn V_tgt (h4LinearBaseOp dFlatSwapM (Obar.phiOp i j P))
        (O_flat.phiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P)) := by
      intro deg q hq
      have hq' : h4LinearBasePhase dFlatSwapM q ∈ V_t' := by
        change h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) ∈ V_tgt
        have hsq : h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) = q := by
          rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> rfl
        rwa [hsq]
      have h1 : h4LinearBaseOp dFlatSwapM (f1ZConj (flatPhiOp i j (f1ZConj P))) deg q.1 q.2 =
          h4LinearBaseOp dFlatSwapM (flatPhiOp i j P) deg q.1 q.2 := by
        rw [d_h4LinearBaseOp_swap_apply, d_h4LinearBaseOp_swap_apply]
        have hc := hConj deg (h4LinearBasePhase dFlatSwapM q) hq'
        simpa [d_h4LinearBasePhase_swap] using hc
      have h2 := (hSwap_eq deg q hq).symm
      have hph : Obar.phiOp i j P = f1ZConj (flatPhiOp i j (f1ZConj P)) ∧
          O_flat.phiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P) =
            flatPhiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P) := by
        dsimp only [Obar]; rw [hO_eq]; exact ⟨rfl, rfl⟩
      rw [hph.1, hph.2]; exact h1.trans h2
    have hRhs_ana : f1ZIsAnalytic m V_tgt (O_flat.phiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P)) := by
      have hP_phi : f1ZIsAnalytic m V_t' (flatPhiOp i j P) :=
        ((hPhiSheaf i j V_src V_t' hVso hVsc (hVss.trans fun _ h => (hFlatObj.2.2.2.2.1 j).1 ((hObar_UOp j) ▸ h))
          hVt'o hVt'c hVt'_dom hMaps_Vt').2.2.2.2.1 m P hP).1
      have hP_sw : f1ZIsAnalytic m V_tgt (h4LinearBaseOp dFlatSwapM (flatPhiOp i j P)) :=
        ((hSwapSheaf V_t' V_tgt hVt'o hVt'c (fun _ h => (hVt'_dom h).1) hVto hVtc
          (fun _ h => (hFlatObj.2.2.2.2.1 (i.2, i.1)).1 ((hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).2.2 (hDov_eq ▸ hVts h)))
          (fun q hq => by
            change h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) ∈ V_tgt
            have hsq : h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) = q := by
              rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> rfl
            rwa [hsq])).2.2.2.2.1 m _ hP_phi).1
      exact hA.2.2.2.2.2.2.2.2.2.2.2.1 m V_tgt _ _ hP_sw (fun deg q hq => by
        have hph : O_flat.phiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P) =
            flatPhiOp (i.2, i.1) (j.2, j.1) (h4LinearBaseOp dFlatSwapM P) := by rw [hO_eq]
        rw [hph]; exact (hSwap_eq deg q hq).symm)
    have h1V := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hVto hVtc).1
    have hL1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m _ hRhs_ana.1).1
    have hP1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m V_tgt f1ZOne _ h1V hRhs_ana
    have hR1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt m _ (by simpa using hP1.1)).2
    intro deg q hq
    rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (hMain deg q hq).trans ((hL1 deg q hq).symm.trans (hR1 deg q hq).symm)
  · -- (2b) Triple associator descent (all TOp = COp = f1ZOne)
    intro i j k
    have hCOp : O_flat.COp (i.2, i.1) (j.2, j.1) (k.2, k.1) = f1ZOne ∧ Obar.COp i j k = f1ZOne := by
      dsimp only [Obar]; rw [hO_eq]
      refine ⟨rfl, ?_⟩
      funext deg y p; simp [conjOpTuple, f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
    have hJ1 : h4LinearBaseOp dFlatSwapM f1ZOne = f1ZOne := by
      funext deg y p; rw [d_h4LinearBaseOp_swap_apply]; simp [f1ZOne, f1OfDrop, f1DropOne]
    have hPhi1 : f1ZEqOn (O_flat.OOp (i.2, i.1) (j.2, j.1)) (O_flat.phiOp (i.2, i.1) (j.2, j.1) f1ZOne) f1ZOne :=
      (hFlatObj.2.1 (i.2, i.1) (j.2, j.1) (O_flat.UOp (j.2, j.1)) (O_flat.OOp (i.2, i.1) (j.2, j.1))
        (hFlatObj.1.1 (j.2, j.1)).1 (hFlatObj.1.1 (j.2, j.1)).2 subset_rfl
        (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).1 (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).2.1 subset_rfl
        (fun q hq => (hFlatObj.1.2.1 (j.2, j.1) (i.2, i.1)).2.2 ((hFlatObj.2.2.2.2.2.1 (i.2, i.1) (j.2, j.1)).2 hq))).2.1
    have h1in := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp (i.2, i.1) (j.2, j.1))
      (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).1 (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).2.1).1.1
    have h11 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp (i.2, i.1) (j.2, j.1)) 0 f1ZOne h1in).1
    have hStep1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp (i.2, i.1) (j.2, j.1)) 0 0 f1ZOne f1ZOne
      (O_flat.phiOp (i.2, i.1) (j.2, j.1) f1ZOne) f1ZOne (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).1
      (fun _ _ _ => rfl) hPhi1
    have hStep2 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp (i.2, i.1) (j.2, j.1)) 0 0 _ f1ZOne f1ZOne f1ZOne
      (hFlatObj.1.2.1 (i.2, i.1) (j.2, j.1)).1 (fun deg q hq => (hStep1 deg q hq).trans (h11 deg q hq)) (fun _ _ _ => rfl)
    intro deg q hq
    have hqO : q ∈ O_flat.OOp (i.2, i.1) (j.2, j.1) := (hFlatObj.1.2.2.1 (i.2, i.1) (j.2, j.1) (k.2, k.1)).2.2.1 hq.1
    rw [hCOp.1, hCOp.2, hJ1]
    exact (hStep2 deg q hqO)

private lemma d_flatReal_valid
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    {flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym}
    {O_flat : IndependentOperatorTuple P1P1Chart}
    (hProps : DFlatD2Props flatPhiOp flatStraightOp O_flat) :
    IsOpRealStructureV2 O_flat dFlatRealAffHom (fun p => (p.2, p.1))
      (fun _ => h4LinearBaseOp dFlatSwapM) (fun _ _ => f1ZOne) (fun _ => f1ZOne) (fun _ => id) := by
  obtain ⟨hObar_UOp, hObar_OY, hObar_phiY, hObar_Q⟩ := d_flatReal_Obar_basics hProps
  obtain ⟨hRealOp1, hRealOp2a, hRealOp2b⟩ := d_flatReal_op_clauses hA hD1 hProps
  rcases hProps with ⟨hO_eq,
    hPhiSheaf, _hPhiDiag, _hPhiCoc, hPhiSwap, hPhiConj,
    _hStrSheaf, hStrZero, _hStrGroup, _hStrComm,
    hFlatObj, _hFlatSymLaw, _hFlatDarboux, hFlatModAt, _hFlatSymLawAt⟩
  have hQIn : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart dFlatOY (dFlatQ x a b z) σ ↔
        (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
        (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2) :=
    hD1.2.2.2.2.2.1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart dFlatOY (dFlatQ x a b z) σ →
      atlasCoord dFlatPhiY (dFlatQ x a b z) σ = dFlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hPhiSym : ∀ (i j : P1P1Chart) {y : P9Pt}, y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j i :=
    fun i j _ hy => hD1.2.2.1 i j hy
  have hPhiCoc_cl : ∀ (i j k : P1P1Chart) (y : P9Pt), y ∈ dFlatOY i j → dFlatPhiY i j y ∈ dFlatOY j k →
      y ∈ dFlatOY i k ∧ dFlatPhiY j k (dFlatPhiY i j y) = dFlatPhiY i k y :=
    fun i j k y h1 h2 => hD1.2.2.2.2.1 i j k y h1 h2
  have hOpAff_eq : opToCalibratedAffine O_flat =
      { U := dFlatUY, O := dFlatOY, phi := dFlatPhiY, alpha := dFlatAlphaY,
        c := dFlatCY, Q := dFlatQ, a := dFlatA, tau := dFlatTau, e0 := 1, beta0 := 1 } := by
    rw [hO_eq]; rfl
  set Obar := conjOpTuple O_flat
  have hJrev : conjCalibratedAffineHom dFlatRealAffHom = dFlatRealAffHom := d_conjRealAffHom_eq
  have hPhaseReal : ∀ (i : P1P1Chart) (q : F1PhasePt), q ∈ f1ConicSector →
      opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) q =
        h4LinearBasePhase dFlatSwapM q := fun i q hp0 => by
    rw [hJrev]
    simp only [opCompPhaseMap, hObar_phiY, dFlatRealAffHom, atlasCoord, dFlatPhiY, dFlatCY,
      ↓reduceIte, id_eq, one_mul]
    rw [d_h4LinearBasePhase_swap]
    ext k <;> fin_cases k <;> simp [f1ContactToPhase, dFlatSwapContact, f1PhaseToContact, mul_div_cancel₀ _ hp0]
  have hDtgt_eq : ∀ i : P1P1Chart,
      opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) = O_flat.UOp (i.2, i.1) := by
    intro i; ext q
    simp only [opCompDtgt, hJrev, hObar_OY, hObar_UOp, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro hq
      have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1
      have hqU : f1PhaseToContact q ∈ dFlatUY (i.2, i.1) := by rw [hO_eq] at hq; exact hq.2
      have hswU : dFlatSwapContact (f1PhaseToContact q) ∈ dFlatUY i := by
        simpa [dFlatUY, dFlatSwapContact] using And.symm hqU
      refine ⟨hq, hqU, ⟨hswU, fun h => (h rfl).elim, fun h => (h rfl).elim⟩, ?_⟩
      rw [← hJrev, hPhaseReal i q hp0, d_h4LinearBasePhase_swap, hO_eq]
      exact ⟨hp0, by simpa [dFlatUY, f1PhaseToContact] using And.symm hqU⟩
  have hDsq_eq : ∀ i : P1P1Chart,
      opRealDsqV2 O_flat dFlatRealAffHom (fun p => (p.2, p.1)) i = O_flat.UOp i := by
    intro i
    have hset : {q ∈ opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i |
        let q1 := opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i q
        q1 ∈ f1ConjPhaseSet (opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1)) ∧
        opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1)
          (conjVec q1.1, conjVec q1.2) = (conjVec q.1, conjVec q.2)} = O_flat.UOp i := by
      ext q
      have hD1' : opCompDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i = O_flat.UOp i := by
        simpa using hDtgt_eq (i.2, i.1)
      rw [hD1', hDtgt_eq i]
      constructor
      · exact fun h => h.1
      · intro hq
        have hp0 : q.2 0 ≠ 0 := by rw [hO_eq] at hq; exact hq.1
        have hq1 : opCompPhaseMap Obar (conjCalibratedAffineHom dFlatRealAffHom) (i.2, i.1) i q =
            h4LinearBasePhase dFlatSwapM q := by simpa using hPhaseReal (i.2, i.1) q hp0
        refine ⟨hq, ?_, ?_⟩
        · rw [hq1, d_h4LinearBasePhase_swap, hO_eq]
          have hqU : ‖q.1 1‖ < 2 ∧ ‖q.1 2‖ < 2 := by rw [hO_eq] at hq; simpa [dFlatUY, f1PhaseToContact] using hq.2
          exact ⟨by simp [f1ConicSector, conjVec, hp0], by simp [dFlatUY, f1PhaseToContact, conjVec, hqU]⟩
        · have hp0' : (conjVec (h4LinearBasePhase dFlatSwapM q).1, conjVec (h4LinearBasePhase dFlatSwapM q).2) ∈ f1ConicSector := by
            rw [d_h4LinearBasePhase_swap]; simp [f1ConicSector, conjVec, hp0]
          rw [hq1, hPhaseReal i _ hp0', d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]
          ext k <;> fin_cases k <;> simp [conjVec]
    change interior _ = O_flat.UOp i
    rw [hset, (hFlatObj.1.1 i).1.interior_eq]
  have hSwapSheaf : f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (h4LinearBaseOp dFlatSwapM) (h4LinearBasePhase dFlatSwapM) := by
    have h := (hA.1.1 dFlatSwapA 1 1 d_flatSwapA_det one_ne_zero one_ne_zero).1
    rwa [d_flatSwapM_block] at h
  have hRealSkyEq : ∀ (i : P1P1Chart) (q q' : ℂ × ℂ),
      ‖q.1‖ < 2 → ‖q.2‖ < 2 → ‖q'.1‖ < 2 → ‖q'.2‖ < 2 →
      AtlasMapsTo Obar.OY Obar.phiY O_flat.OY O_flat.phiY dFlatRealAffHom.Vsrc dFlatRealAffHom.f
        (Obar.Q 0 (Obar.modPatch i).1 (Obar.modPatch i).2 q)
        (O_flat.Q 0 (O_flat.modPatch (i.2, i.1)).1 (O_flat.modPatch (i.2, i.1)).2 q') →
      q = q' := by
    intro i q q' hq1 hq2 hq1' hq2' hmap
    have hmp : Obar.modPatch i = (i.2, i.1) ∧ O_flat.modPatch (i.2, i.1) = (i.2, i.1) := by
      dsimp only [Obar]; rw [hO_eq]; exact ⟨rfl, rfl⟩
    rw [hmp.1, hmp.2, hObar_Q, hObar_OY, hObar_phiY, hO_eq] at hmap
    rcases hmap with ⟨p0, hpp0, _, hfp0⟩
    dsimp only [AtlasSame] at hpp0 hfp0
    have hsw_phi : ∀ σ τ y, dFlatPhiY (σ.2, σ.1) (τ.2, τ.1) (dFlatSwapContact y) =
        dFlatSwapContact (dFlatPhiY σ τ y) := by
      intro σ τ y
      have h1 : ∀ z, dFlatPhi1 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi2 z) := fun z => by
        ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
      have h2 : ∀ z, dFlatPhi2 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi1 z) := fun z => by
        ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
      have hcomm : ∀ z, dFlatPhi1 (dFlatPhi2 z) = dFlatPhi2 (dFlatPhi1 z) := fun z => by
        ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2] <;> ring
      rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
      simp only [dFlatPhiY]
      by_cases hs1 : s1 = t1 <;> by_cases hs2 : s2 = t2 <;> simp [hs1, hs2, h1, h2, hcomm]
    have hsw_OY : ∀ σ τ y, dFlatSwapContact y ∈ dFlatOY (σ.2, σ.1) (τ.2, τ.1) ↔ y ∈ dFlatOY σ τ := by
      intro σ τ y; simp [dFlatOY, dFlatUY, dFlatSwapContact]; tauto
    -- Since `dFlatRealAffHom.f` is involutive and equivariant, `AtlasSame dFlatOY dFlatPhiY (dFlatQ 0 i.2 i.1 q) (dFlatQ 0 i.2 i.1 q')`!
    have hsame_qq' : AtlasSame dFlatOY dFlatPhiY (dFlatQ 0 i.2 i.1 q) (dFlatQ 0 i.2 i.1 q') := by
      have h1 : AtlasSame dFlatOY dFlatPhiY (dFlatQ 0 i.2 i.1 q) (dFlatRealAffHom.f p0) := by
        have hs1 : (dFlatRealAffHom.f (dFlatQ 0 i.2 i.1 q)).2 ∈ dFlatOY (dFlatRealAffHom.f (dFlatQ 0 i.2 i.1 q)).1 p0.1 := hpp0.1
        have hmem : (dFlatQ 0 i.2 i.1 q).2 ∈ dFlatOY (dFlatQ 0 i.2 i.1 q).1 (p0.1.2, p0.1.1) := by
          exact (hsw_OY (dFlatQ 0 i.2 i.1 q).1 (p0.1.2, p0.1.1) (dFlatQ 0 i.2 i.1 q).2).mp hs1
        refine ⟨hmem, ?_⟩
        have heq := hpp0.2
        have hsw_inv : ∀ y, dFlatSwapContact (dFlatSwapContact y) = y := fun y => by
          ext k; fin_cases k <;> rfl
        have h2 := congrArg dFlatSwapContact heq
        dsimp only [dFlatRealAffHom] at h2 ⊢
        rw [hsw_phi (dFlatQ 0 i.2 i.1 q).1 (p0.1.2, p0.1.1) (dFlatQ 0 i.2 i.1 q).2, hsw_inv] at h2
        exact h2
      have hcoc := hPhiCoc_cl _ _ _ _ h1.1 (by rw [h1.2]; exact hfp0.1)
      exact ⟨hcoc.1, by rw [← hcoc.2, h1.2, hfp0.2]⟩
    have hin1 := (hQIn 0 i.2 i.1 q (i.2, i.1)).mpr (by simp [hq1, hq2])
    have hin2 := (hQIn 0 i.2 i.1 q' (i.2, i.1)).mpr (by simp [hq1', hq2'])
    have hcoc := hPhiCoc_cl _ _ (i.2, i.1) _ hsame_qq'.1 (by rw [hsame_qq'.2]; exact hin2)
    have heq_sky : dFlatSkyPt 0 (i.2, i.1) q = dFlatSkyPt 0 (i.2, i.1) q' := by
      have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 i.2 i.1 q) (i.2, i.1) = dFlatSkyPt 0 (i.2, i.1) q := by
        rw [hQCoord 0 i.2 i.1 q (i.2, i.1) hin1]; simp [p1p1Coord, p1FactorCoord]
      have hc2 : atlasCoord dFlatPhiY (dFlatQ 0 i.2 i.1 q') (i.2, i.1) = dFlatSkyPt 0 (i.2, i.1) q' := by
        rw [hQCoord 0 i.2 i.1 q' (i.2, i.1) hin2]; simp [p1p1Coord, p1FactorCoord]
      rw [← hc1, ← hc2]; unfold atlasCoord; rw [← hcoc.2, hsame_qq'.2]
    exact Prod.ext (by simpa [dFlatSkyPt] using congrFun heq_sky 1)
      (by simpa [dFlatSkyPt] using congrFun heq_sky 4)
  refine ⟨by rw [hOpAff_eq]; exact hD1.2.2.2.2.2.2.2.2.2.2, fun ⟨a, b⟩ => rfl,
    fun ab1 ab2 z i hin => by
      rw [hJrev]
      change AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i at hin
      change atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ dFlatUY i
      rw [hObar_OY] at hin; rw [hObar_phiY]
      exact (hPhiSym _ i hin).1,
    fun ab1 ab2 z j hin => by
      rw [hJrev]
      rw [hO_eq] at hin ⊢
      exact (hPhiSym _ j hin).1,
    hRealOp1, hRealOp2a, hRealOp2b, ?_, ?_, ?_, ?_⟩
  · -- (3) Sheaf-local invertible analytic framed module real structure `jMod _ = id`
    intro i
    have hPairSub : ∀ W_src W_tgt, OpCompModPair Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) W_src W_tgt →
        W_tgt ⊆ W_src := fun W_src W_tgt hP pt' hpt' => by
      obtain ⟨q, hqs, hmap⟩ := hP.2.2.2.2.2.2 pt' hpt'
      have hq'12 : ‖pt'.1.1‖ < 2 ∧ ‖pt'.1.2‖ < 2 := by
        have := (hP.2.2.2.2.2.1 hpt').1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hq12 : ‖q.1‖ < 2 ∧ ‖q.2‖ < 2 := by
        have := (hP.2.2.1 hqs).1.1; dsimp only [Obar] at this; rw [hO_eq] at this
        simp only [conjOpTuple, opConjModDom, conjAngular, Set.mem_ofPred_eq, norm_star] at this
        exact ⟨this.2.1, this.1⟩
      have hqq' := hRealSkyEq i q pt'.1 hq12.1 hq12.2 hq'12.1 hq'12.2 (by rwa [hJrev] at hmap)
      rw [hqq'] at hqs; exact hqs
    have hBiEq : ∀ W_src W_tgt, OpCompModBiPair Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) i (i.2, i.1) W_src W_tgt →
        W_src = W_tgt := fun W_src W_tgt hBi => by
      refine subset_antisymm (fun pt hpt => ?_) (hPairSub W_src W_tgt hBi.1)
      obtain ⟨q', hq't, hmap⟩ := hBi.2 pt hpt
      have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 := by
        have := (hBi.1.2.2.1 hpt).1.1; dsimp only [Obar] at this; rw [hO_eq] at this
        simp only [conjOpTuple, opConjModDom, conjAngular, Set.mem_ofPred_eq, norm_star] at this
        exact ⟨this.2.1, this.1⟩
      have hq'12 : ‖q'.1‖ < 2 ∧ ‖q'.2‖ < 2 := by
        have := (hBi.1.2.2.2.2.2.1 hq't).1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
      have hqq' := hRealSkyEq i pt.1 q' hq12.1 hq12.2 hq'12.1 hq'12.2 (by rwa [hJrev] at hmap)
      rw [← hqq'] at hq't; exact hq't
    have hMono : ∀ {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec},
        IsOpen W2 → (∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2) →
        W2 ⊆ W1 → opModIsAnalytic d W1 v → opModIsAnalytic d W2 v := fun {d W1 W2 v} h2o h2c hsub hv =>
      ⟨fun d' hd' z hz => hv.1 d' hd' z (hsub hz),
        h2o.preimage ((((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
          ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd),
        fun qt hqt c hc => (h2c _ hqt).2 c hc, fun qt hqt => (h2c _ hqt).1,
        fun r => ⟨(hv.2.2.2.2.1 r).1.mono fun z hz => hsub hz,
          fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
        fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans fun z hz => hsub hz)⟩
    refine ⟨fun W_src W_tgt hP => ⟨fun _ _ _ _ _ heq deg pt hpt => heq deg pt (hPairSub W_src W_tgt hP hpt),
        fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ hv => hMono hP.2.2.2.1 hP.2.2.2.2.1 (hPairSub W_src W_tgt hP) hv⟩,
      ⟨id, fun W_src W_tgt hBi => by
        have hEq := hBiEq W_src W_tgt hBi; subst hEq
        exact ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
          fun _ _ hv => hv, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩,
      fun U_src U_tgt W_src W_tgt hP hLsrc hLtgt hUtgtSub hMapsPhi m d P v hPana hv => ?_,
      fun W_sq hWsqc hWsqSub d v hv => ?_⟩
    · -- Semilinearity: `Obar.modAct 0 i P v = O_flat.modAct 0 (i.2, i.1) (h4LinearBaseOp dFlatSwapM P) v`!
      have hWsub := hPairSub W_src W_tgt hP
      have hU_src_c : U_src ⊆ f1ConicSector := hLsrc.2.2.1.trans fun _ h => (hFlatObj.2.2.2.2.1 i).1 ((hObar_UOp i) ▸ h)
      have hU_tgt_c : U_tgt ⊆ f1ConicSector := hLtgt.2.2.1.trans fun _ h => (hFlatObj.2.2.2.2.1 (i.2, i.1)).1 h
      have hMaps_sw : Set.MapsTo (h4LinearBasePhase dFlatSwapM) U_tgt U_src := fun q hq => by
        rw [← hPhaseReal i q (hU_tgt_c hq)]; exact hMapsPhi hq
      have hLiftT : ∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_tgt := fun pt hpt => by
        have hin := (hLtgt.2.2.2.2.2.2 pt hpt).1
        have hmem := (hLtgt.2.2.2.2.2.2 pt hpt).2
        have hc : atlasCoord O_flat.phiY (O_flat.Q 0 (O_flat.modPatch (i.2, i.1)).1 (O_flat.modPatch (i.2, i.1)).2 pt.1) (i.2, i.1) =
            dFlatSkyPt 0 (i.2, i.1) pt.1 := by
          rw [hO_eq] at hin ⊢; rw [hQCoord 0 i.2 i.1 pt.1 (i.2, i.1) hin]; simp [p1p1Coord, p1FactorCoord]
        rw [hc] at hmem
        have heq : f1ContactToPhase (dFlatSkyPt 0 (i.2, i.1) pt.1) pt.2 = (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) := by
          ext k <;> fin_cases k <;> simp [f1ContactToPhase, dFlatSkyPt, dFlatSkyF, dFlatSkyD1, dFlatSkyD2, rayKodModel]
        rwa [heq] at hmem
      have hCore := d_opModSecConj_germAct hA hLsrc.1 hLsrc.2.1 hU_src_c hLtgt.1 hLtgt.2.1 hU_tgt_c
        hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 subset_rfl hMaps_sw
        hLiftT m d P v hPana (hMono hP.2.2.2.1 hP.2.2.2.2.1 hWsub hv)
      -- Now replace `flatStraightOp 0 i (f1ZConj P)` with `f1ZConj P` and `flatStraightOp 0 (i.2, i.1) (JOp P)` with `JOp P` via `hStrZero`!
      have hP_c_ana : f1ZIsAnalytic m (f1ConjPhaseSet U_src) (f1ZConj P) :=
        hA.2.2.2.2.2.2.2.1 m U_src P hPana
      have hUsrc_co : IsOpen (f1ConjPhaseSet U_src) := hLsrc.1.preimage
        ((continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
          (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd)))
      have hUsrc_cc : f1IsConic (f1ConjPhaseSet U_src) := fun q hq c hc => by
        have heq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) := by
          ext k <;> simp [conjVec]
        change (conjVec q.1, conjVec (c • q.2)) ∈ U_src
        rw [heq]; exact hLsrc.2.1 _ hq (star c) (by simpa using hc)
      have hUsrc_cs : f1ConjPhaseSet U_src ⊆ f1ConicSector := fun q hq => by
        have := hU_src_c hq; simpa [f1ConicSector, conjVec] using this
      have hStr0_c := hStrZero i (f1ConjPhaseSet U_src) m (f1ZConj P) hUsrc_co hUsrc_cc hUsrc_cs hP_c_ana
      have hP_j_ana : f1ZIsAnalytic m U_tgt (h4LinearBaseOp dFlatSwapM P) :=
        ((hSwapSheaf U_src U_tgt hLsrc.1 hLsrc.2.1 hU_src_c hLtgt.1 hLtgt.2.1 hU_tgt_c hMaps_sw).2.2.2.2.1 m P hPana).1
      have hStr0_t := hStrZero (i.2, i.1) U_tgt m (h4LinearBaseOp dFlatSwapM P) hLtgt.1 hLtgt.2.1 hU_tgt_c hP_j_ana
      have hP_c_str : f1ZIsAnalytic m (f1ConjPhaseSet U_src) (flatStraightOp 0 i (f1ZConj P)) :=
        hA.2.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ hP_c_ana (fun deg q hq => (hStr0_c deg q hq).symm)
      have hP_t_str : f1ZIsAnalytic m U_tgt (flatStraightOp 0 (i.2, i.1) (h4LinearBaseOp dFlatSwapM P)) :=
        hA.2.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ hP_j_ana (fun deg q hq => (hStr0_t deg q hq).symm)
      -- Use `hA.2.2.1` on `U_tgt` and `f1ConjPhaseSet U_src`!
      have hStd_t := hA.2.2.1 U_tgt W_tgt hLtgt.1 hLtgt.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hLiftT
      have hLift_c : ∀ pt ∈ opConjModDom W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ f1ConjPhaseSet U_src := by
        intro pt hpt
        have h := hMaps_sw (hLiftT (conjAngular pt.1, star pt.2) hpt)
        rw [d_h4LinearBasePhase_swap] at h
        have heq : (conjVec (![0, pt.1.1, pt.1.2] : F1Coord), conjVec (![pt.2, 0, 0] : F1Coord)) =
            (![0, (conjAngular pt.1).2, (conjAngular pt.1).1], ![star pt.2, 0, 0]) := by
          ext k <;> fin_cases k <;> simp [conjVec, conjAngular]
        change (conjVec _, conjVec _) ∈ U_src; rw [heq]; exact h
      have hWtc_o : IsOpen (opConjModDom W_tgt) := hP.2.2.2.1.preimage
        (((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk
          (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
          (Complex.continuous_conj.comp continuous_snd))
      have hWtc_c : ∀ pt ∈ opConjModDom W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W_tgt :=
        fun pt hpt => ⟨by simpa using (hP.2.2.2.2.1 _ hpt).1, fun c hc => by
          change (conjAngular pt.1, star (c * pt.2)) ∈ W_tgt
          rw [star_mul']; exact (hP.2.2.2.2.1 _ hpt).2 (star c) (by simpa using hc)⟩
      have hv_c_ana : opModIsAnalytic d (opConjModDom W_tgt) (opModSecConj v) := by
        have hv_t := hMono hP.2.2.2.1 hP.2.2.2.2.1 hWsub hv
        refine ⟨fun d' hd' z hz => by simp only [opModSecConj]; rw [hv_t.1 d' hd' (conjAngular z.1, star z.2) hz, star_zero],
          hWtc_o.preimage ((((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
            ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd),
          fun qt hqt c hc => (hWtc_c _ hqt).2 c hc, fun qt hqt => (hWtc_c _ hqt).1,
          fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩,
          fun K hK hKs => ?_⟩
        · -- Analyticity of `opModToH3Form d (opModSecConj v) r`: swap + conj of `hv_t`!
          -- Use `d_conjH3_analyticAt` applied to `fun w => h3ModPiece (opModToH3Form d v) r (![w.1 1, w.1 0], w.2)`!
          have hmap : ((conjVec qt.1 1, conjVec qt.1 0), star qt.2) ∈ W_tgt := hqt
          have hlin_swap : AnalyticAt ℂ (fun w : H3ModPt => h3ModPiece (opModToH3Form d v) r (![w.1 1, w.1 0], w.2))
              (conjVec qt.1, star qt.2) := by
            let Lsw : H3ModPt →L[ℂ] H3ModPt :=
              (ContinuousLinearMap.pi fun k : Fin 2 =>
                match k with
                | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)
                | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)).prod
                (ContinuousLinearMap.snd ℂ H3ModQ ℂ)
            have hLsw_apply : ∀ w : H3ModPt, (![w.1 1, w.1 0], w.2) = Lsw w := fun w =>
              Prod.ext (by ext k; fin_cases k <;> rfl) rfl
            simp_rw [hLsw_apply]
            exact ((hv_t.2.2.2.2.1 r).1 (Lsw (conjVec qt.1, star qt.2)) hmap).comp (Lsw.analyticAt _)
          exact d_conjH3_analyticAt hlin_swap
        · have h := (hv_t.2.2.2.2.1 r).2 (![star (qt.1 1), star (qt.1 0)], star qt.2) hqt (star c) (by simpa using hc)
          simp only [h3ModPiece, opModToH3Form, opModSecConj, conjAngular] at h ⊢
          have h0 : (![star (qt.1 1), star (qt.1 0)] : Fin 2 → ℂ) 0 = star (qt.1 1) := rfl
          have h1 : (![star (qt.1 1), star (qt.1 0)] : Fin 2 → ℂ) 1 = star (qt.1 0) := rfl
          rw [h0, h1] at h
          rw [star_mul', h, star_mul', star_zpow₀, star_star]
        · set Kc : Set H3ModPt := (fun w : H3ModPt => (![star (w.1 1), star (w.1 0)], star w.2)) '' K
          have hc_cont : Continuous (fun w : H3ModPt => (![star (w.1 1), star (w.1 0)], star w.2)) := by
            refine (continuous_pi fun k : Fin 2 => ?_).prodMk (Complex.continuous_conj.comp continuous_snd)
            fin_cases k
            · change Continuous fun w : H3ModPt => star (w.1 1)
              exact Complex.continuous_conj.comp ((continuous_apply (1 : Fin 2)).comp continuous_fst)
            · change Continuous fun w : H3ModPt => star (w.1 0)
              exact Complex.continuous_conj.comp ((continuous_apply (0 : Fin 2)).comp continuous_fst)
          have hKcs : Kc ⊆ opModToH3Set W_tgt := by rintro _ ⟨qt, hqt, rfl⟩; exact hKs hqt
          obtain ⟨M, A, hM, hApos, hb⟩ := hv_t.2.2.2.2.2 Kc (hK.image hc_cont) hKcs
          refine ⟨M, A, hM, hApos, fun r qt hqt => ?_⟩
          simpa [opModToH3Form, opModSecConj, conjAngular, norm_star] using
            hb r (![star (qt.1 1), star (qt.1 0)], star qt.2) ⟨qt, hqt, rfl⟩
      have hStd_c := hA.2.2.1 (f1ConjPhaseSet U_src) (opConjModDom W_tgt) hUsrc_co hUsrc_cc hWtc_o hWtc_c hLift_c
      have hEq_c := hStd_c.1 m d _ _ _ _ hP_c_str hP_c_ana hv_c_ana hv_c_ana hStr0_c (fun _ _ _ => rfl)
      have hEq_t := hStd_t.1 m d _ _ _ _ hP_j_ana hP_t_str (hMono hP.2.2.2.1 hP.2.2.2.2.1 hWsub hv)
        (hMono hP.2.2.2.1 hP.2.2.2.2.1 hWsub hv) (fun deg q hq => (hStr0_t deg q hq).symm) (fun _ _ _ => rfl)
      intro deg pt hpt
      have hsig0 : LorentzWavePair.sigma (0 : MPt) = 0 := by ext k; simp [LorentzWavePair.sigma]
      have h1 : Obar.modAct 0 i P v deg pt.1 pt.2 =
          opModSecConj (h4GermStdModAct (flatStraightOp 0 i (f1ZConj P)) (opModSecConj v)) deg pt.1 pt.2 := by
        change opModSecConj (O_flat.modAct (LorentzWavePair.sigma 0) i (f1ZConj P) (opModSecConj v)) deg pt.1 pt.2 = _
        rw [hsig0, hO_eq]
      have h2 : opModSecConj (h4GermStdModAct (flatStraightOp 0 i (f1ZConj P)) (opModSecConj v)) deg pt.1 pt.2 =
          opModSecConj (h4GermStdModAct (f1ZConj P) (opModSecConj v)) deg pt.1 pt.2 :=
        congrArg star (hEq_c deg (conjAngular pt.1, star pt.2) (by
          change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ W_tgt
          simpa [conjAngular] using hpt))
      have h3 := hCore deg pt hpt
      have h4 := hEq_t deg pt hpt
      have h5 : O_flat.modAct 0 (i.2, i.1) (h4LinearBaseOp dFlatSwapM P) v deg pt.1 pt.2 =
          h4GermStdModAct (flatStraightOp 0 (i.2, i.1) (h4LinearBaseOp dFlatSwapM P)) v deg pt.1 pt.2 := by
        rw [hO_eq]
      change Obar.modAct 0 i P v deg pt.1 pt.2 =
        O_flat.modAct 0 (i.2, i.1) (h4LinearBaseOp dFlatSwapM P) v deg pt.1 pt.2
      rw [h1, h2, h3, h4, h5]
    · -- Module square identity: `opModSecConj (opModSecConj v) = O_flat.modAct 0 i f1ZOne v`!
      have hL : OpModDomLiftsInto O_flat 0 i (O_flat.UOp i) W_sq := by
        refine ⟨(hFlatObj.1.1 i).1, (hFlatObj.1.1 i).2, subset_rfl, hWsqc.1, hWsqc.2,
          fun pt hpt => by have h := (hWsqSub hpt).1.1.1; rw [hJrev] at h; exact h, fun pt hpt => ?_⟩
        have hin := (hWsqSub hpt).2.1
        have hmem := (hWsqSub hpt).2.2.2
        rw [hDsq_eq i] at hmem
        exact ⟨hin, hmem⟩
      have hOne := (hFlatModAt 0).2.2.2.2.2.2.1 i (O_flat.UOp i) W_sq d v hL hv
      intro deg pt hpt
      have hinv : opModSecConj (opModSecConj v) deg pt.1 pt.2 = v deg pt.1 pt.2 := by
        simp [opModSecConj, conjAngular]
      exact hinv.trans (hOne deg pt hpt).symm
  · -- (4) Module overlap descent `Obar.tauMod 0 i j v = O_flat.modAct 0 (i.2, i.1) f1ZOne (O_flat.tauMod 0 (i.2, i.1) (j.2, j.1) v)`!
    intro i j W_src W_ov hWsc hWss hWovc hWovs hMaps d v hv
    have hMod0 := hFlatModAt 0
    -- Eliminate `O_flat.modAct 0 (i.2, i.1) f1ZOne`!
    have hWov_sub_mod : W_ov ⊆ O_flat.modDom 0 (i.2, i.1) := fun pt hpt => by
      have h := (hWovs hpt).1.1.1; rw [hJrev] at h; exact h
    have hWov_in_ov : W_ov ⊆ opModDomOv O_flat 0 (i.2, i.1) (j.2, j.1) := fun pt hpt => by
      have hD := hWovs hpt
      have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 := by
        have := hD.1.1.1; rw [hO_eq] at this; exact this
      have hin2 := hD.1.2.2.2.1; rw [hJrev, hO_eq] at hin2
      have hI2 := (hQIn 0 i.2 i.1 pt.1 (j.2, j.1)).mp hin2
      have hin1 := (hQIn 0 i.2 i.1 pt.1 (i.2, i.1)).mpr (by simp [hq12.1, hq12.2.1])
      have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 i.2 i.1 pt.1) (i.2, i.1) = dFlatSkyPt 0 (i.2, i.1) pt.1 := by
        rw [hQCoord 0 i.2 i.1 pt.1 (i.2, i.1) hin1]; simp [p1p1Coord, p1FactorCoord]
      rw [hO_eq]
      exact ⟨hq12,
        fun h h0 => by have := hI2.1 h; rw [h0, norm_zero] at this; linarith,
        fun h h0 => by have := hI2.2.2.1 h; rw [h0, norm_zero] at this; linarith,
        hin1, hin2, ⟨hq12.2.2, by rw [hc1, d_f1PhaseToContact_contactToPhase _ hq12.2.2]; exact ⟨⟨hq12.1, hq12.2.1⟩, hI2.1, hI2.2.2.1⟩⟩,
        ⟨by by_cases hs1 : i.2 = j.2; · simpa [p1p1Coord, p1FactorCoord, hs1] using hq12.1
            · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
              rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hI2.1 hs1),
         by by_cases hs2 : i.1 = j.1; · simpa [p1p1Coord, p1FactorCoord, hs2] using hq12.2.1
            · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
              rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hI2.2.2.1 hs2), hq12.2.2⟩⟩
    have hPair_sw : OpModOvPair O_flat 0 (i.2, i.1) (j.2, j.1) W_src W_ov := by
      refine ⟨hWsc.1, hWsc.2, ?_, hWovc.1, hWovc.2, hWov_in_ov, fun pt' hpt' => ?_⟩
      · intro pt hpt
        have hov := (hWss hpt).2
        have hq12 : ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0 := by
          have := hov.1; rw [hO_eq] at this
          simp only [conjOpTuple, opConjModDom, conjAngular, Set.mem_ofPred_eq, norm_star] at this
          exact ⟨this.2.1, this.1, by simpa using this.2.2⟩
        have hin2 := hov.2.2.2.2.1
        rw [hObar_OY, hObar_Q] at hin2
        have hmp : Obar.modPatch j = (j.2, j.1) := by dsimp only [Obar]; rw [hO_eq]; rfl
        rw [hmp] at hin2
        have hsw_OY : ∀ σ τ y, dFlatSwapContact y ∈ dFlatOY (σ.2, σ.1) (τ.2, τ.1) ↔ y ∈ dFlatOY σ τ := by
          intro σ τ y; simp [dFlatOY, dFlatUY, dFlatSwapContact]; tauto
        have hin2' : AtlasInChart dFlatOY (dFlatQ 0 j.2 j.1 pt.1) (i.2, i.1) :=
          (hsw_OY _ (i.2, i.1) _).mp hin2
        have hI2 := (hQIn 0 j.2 j.1 pt.1 (i.2, i.1)).mp hin2'
        have hin1 := (hQIn 0 j.2 j.1 pt.1 (j.2, j.1)).mpr (by simp [hq12.1, hq12.2.1])
        have hc1 : atlasCoord dFlatPhiY (dFlatQ 0 j.2 j.1 pt.1) (j.2, j.1) = dFlatSkyPt 0 (j.2, j.1) pt.1 := by
          rw [hQCoord 0 j.2 j.1 pt.1 (j.2, j.1) hin1]; simp [p1p1Coord, p1FactorCoord]
        rw [hO_eq]
        exact ⟨hq12,
          fun h h0 => by have := hI2.1 h; rw [h0, norm_zero] at this; linarith,
          fun h h0 => by have := hI2.2.2.1 h; rw [h0, norm_zero] at this; linarith,
          hin1, hin2', ⟨hq12.2.2, by rw [hc1, d_f1PhaseToContact_contactToPhase _ hq12.2.2]; exact ⟨⟨hq12.1, hq12.2.1⟩, hI2.1, hI2.2.2.1⟩⟩,
          ⟨by by_cases hs1 : j.2 = i.2; · simpa [p1p1Coord, p1FactorCoord, hs1] using hq12.1
              · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
                rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hI2.1 hs1),
           by by_cases hs2 : j.1 = i.1; · simpa [p1p1Coord, p1FactorCoord, hs2] using hq12.2.1
              · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
                rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hI2.2.2.1 hs2), hq12.2.2⟩⟩
      · have hD := hWovs hpt'
        obtain ⟨q1, hq1s, hmap1⟩ := hD.2.1.2
        have hq'12 : ‖pt'.1.1‖ < 2 ∧ ‖pt'.1.2‖ < 2 := by
          have := hD.1.1.1; rw [hO_eq] at this; exact ⟨this.1, this.2.1⟩
        have hq1_12 : ‖q1.1‖ < 2 ∧ ‖q1.2‖ < 2 := by
          have := hq1s.1; rw [hO_eq] at this
          simp only [conjOpTuple, opConjModDom, conjAngular, Set.mem_ofPred_eq, norm_star] at this
          exact ⟨this.2.1, this.1⟩
        have hqq' := hRealSkyEq i q1 pt'.1 hq1_12.1 hq1_12.2 hq'12.1 hq'12.2 (by rwa [hJrev] at hmap1)
        have hbase_real : (conjCalibratedAffineHom dFlatRealAffHom).base 0 = 0 := by rw [hJrev]; rfl
        have hmap1' := hmap1
        rw [hbase_real] at hmap1'
        have h := hMaps pt' hpt' q1 hmap1'
        have hmp : Obar.modPatch i = (i.2, i.1) ∧ Obar.modPatch j = (j.2, j.1) ∧
            O_flat.modPatch (i.2, i.1) = (i.2, i.1) ∧ O_flat.modPatch (j.2, j.1) = (j.2, j.1) := by
          dsimp only [Obar]; rw [hO_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
        rw [hmp.1, hmp.2.1, hqq'] at h; rw [hmp.2.2.1, hmp.2.2.2]; exact h
    have hw_ana : opModIsAnalytic d W_ov (O_flat.tauMod 0 (i.2, i.1) (j.2, j.1) v) :=
      (hMod0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i.2, i.1) (j.2, j.1) W_src W_ov hPair_sw).2.2.2 d v hv
    have hL_ov : OpModDomLiftsInto O_flat 0 (i.2, i.1) (O_flat.UOp (i.2, i.1)) W_ov :=
      ⟨(hFlatObj.1.1 (i.2, i.1)).1, (hFlatObj.1.1 (i.2, i.1)).2, subset_rfl, hWovc.1, hWovc.2, hWov_sub_mod,
        fun pt hpt => ⟨((hMod0.2.1 (i.2, i.1) pt.1 pt.2).mp (hWov_sub_mod hpt)).2,
          hMod0.2.2.1 (i.2, i.1) pt (hWov_sub_mod hpt)⟩⟩
    have hOne := hMod0.2.2.2.2.2.2.1 (i.2, i.1) (O_flat.UOp (i.2, i.1)) W_ov d _ hL_ov hw_ana
    -- Direct 4-line algebraic identity `Obar.tauMod 0 i j v = O_flat.tauMod 0 (i.2, i.1) (j.2, j.1) v` on `W_ov`!
    set Pv : F1ZSym := fun deg y p => v deg (y 1, y 2) (p 0)
    have hPv_conj : (fun deg y p => opModSecConj v deg (y 1, y 2) (p 0)) =
        f1ZConj (h4LinearBaseOp dFlatSwapM Pv) := by
      funext deg y p
      rw [f1ZConj, d_h4LinearBaseOp_swap_apply]
      simp [opModSecConj, conjAngular, conjVec, Pv]
    -- Set `U_src' := {q ∈ f1ConicSector | ((q.1 1, q.1 2), q.2 0) ∈ W_src}` (wait: `Pv` depends only on `(y 1, y 2, p 0)`!)
    set U_src' : Set F1PhasePt := {q ∈ f1ConicSector | ((q.1 1, q.1 2), q.2 0) ∈ W_src}
    set U_sw : Set F1PhasePt := h4LinearBasePhase dFlatSwapM ⁻¹' U_src'
    set U_tgt' : Set F1PhasePt := dFlatPhaseDom (i.2, i.1) (j.2, j.1) ∩ dFlatPhiPhase (i.2, i.1) (j.2, j.1) ⁻¹' U_src'
    set U_tgt_sw : Set F1PhasePt := h4LinearBasePhase dFlatSwapM ⁻¹' U_tgt'
    have hSwapCont : Continuous (h4LinearBasePhase dFlatSwapM) := d_h4LinearBasePhase_swap_cont
    have hUs'o : IsOpen U_src' := d_f1ConicSector_open.inter (hWsc.1.preimage
      ((((continuous_apply (1 : Fin 3)).comp continuous_fst).prodMk
        ((continuous_apply (2 : Fin 3)).comp continuous_fst)).prodMk
        ((continuous_apply (0 : Fin 3)).comp continuous_snd)))
    have hUs'c : f1IsConic U_src' := fun q hq c hc => ⟨mul_ne_zero hc hq.1, (hWsc.2 _ hq.2).2 c hc⟩
    have hPv_ana : f1ZIsAnalytic d U_src' Pv := by
      refine ⟨fun deg hdeg q hq => hv.1 deg hdeg _ hq.2, hUs'o, hUs'c, fun r => ⟨fun q hq => ?_, fun q hq c hc => ?_⟩,
        fun K hK hKs => ?_⟩
      · let Lq : F1PhasePt →L[ℂ] H3ModPt :=
          (ContinuousLinearMap.pi fun k : Fin 2 =>
            match k with
            | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
            | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
            ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        have hEq : f1Piece (f1ToDrop d Pv) r = fun w => h3ModPiece (opModToH3Form d v) r (Lq w) := by
          funext w; simp [f1Piece, f1ToDrop, Pv, h3ModPiece, opModToH3Form, Lq]
        rw [hEq]; exact ((hv.2.2.2.2.1 r).1 (Lq q) hq.2).comp (Lq.analyticAt q)
      · have h := (hv.2.2.2.2.1 r).2 (![q.1 1, q.1 2], q.2 0) hq.2 c hc
        simpa [f1Piece, f1ToDrop, Pv, h3ModPiece, opModToH3Form] using h
      · let Lq : F1PhasePt →L[ℂ] H3ModPt :=
          (ContinuousLinearMap.pi fun k : Fin 2 =>
            match k with
            | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
            | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
            ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        obtain ⟨M, A, hM, hApos, hb⟩ := hv.2.2.2.2.2 (Lq '' K) (hK.image Lq.continuous)
          (by rintro _ ⟨q, hq, rfl⟩; exact (hKs hq).2)
        refine ⟨M, A, hM, hApos, fun r q hq => ?_⟩
        simpa [f1ToDrop, Pv, opModToH3Form, Lq] using hb r (Lq q) ⟨q, hq, rfl⟩
    have hUsw_o : IsOpen U_sw := hUs'o.preimage hSwapCont
    have hUsw_c : f1IsConic U_sw := fun q hq c hc => by
      change h4LinearBasePhase dFlatSwapM (q.1, c • q.2) ∈ U_src'
      have hhom : h4LinearBasePhase dFlatSwapM (q.1, c • q.2) =
          ((h4LinearBasePhase dFlatSwapM q).1, c • (h4LinearBasePhase dFlatSwapM q).2) := by
        rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> simp
      rw [hhom]; exact hUs'c _ hq c hc
    have hUsw_s : U_sw ⊆ f1ConicSector := fun q hq => by
      have h := hq.1; rw [d_h4LinearBasePhase_swap] at h; exact h
    have hUt'o : IsOpen U_tgt' := (d_flatPhiPhase_cont (i.2, i.1) (j.2, j.1)).isOpen_inter_preimage
      (d_flatPhaseDom_open (i.2, i.1) (j.2, j.1)) hUs'o
    have hUt'c : f1IsConic U_tgt' := fun q hq c hc => ⟨⟨mul_ne_zero hc hq.1.1, hq.1.2⟩, by
      change dFlatPhiPhase (i.2, i.1) (j.2, j.1) (q.1, c • q.2) ∈ U_src'
      rw [d_flatPhiPhase_hom hc]; exact hUs'c _ hq.2 c hc⟩
    have hUt_sw_o : IsOpen U_tgt_sw := hUt'o.preimage hSwapCont
    have hUt_sw_c : f1IsConic U_tgt_sw := fun q hq c hc => by
      change h4LinearBasePhase dFlatSwapM (q.1, c • q.2) ∈ U_tgt'
      have hhom : h4LinearBasePhase dFlatSwapM (q.1, c • q.2) =
          ((h4LinearBasePhase dFlatSwapM q).1, c • (h4LinearBasePhase dFlatSwapM q).2) := by
        rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> simp
      rw [hhom]; exact hUt'c _ hq c hc
    have hUt_sw_dom : U_tgt_sw ⊆ dFlatPhaseDom i j := fun q hq => by
      have h := hq.1; rw [d_h4LinearBasePhase_swap] at h
      exact ⟨h.1, h.2.2, h.2.1⟩
    have hSw_phi : ∀ q ∈ U_tgt_sw, dFlatPhiPhase i j q =
        h4LinearBasePhase dFlatSwapM (dFlatPhiPhase (i.2, i.1) (j.2, j.1) (h4LinearBasePhase dFlatSwapM q)) := fun q hq => by
      have hsw_phi : ∀ σ τ y, dFlatPhiY (σ.2, σ.1) (τ.2, τ.1) (dFlatSwapContact y) =
          dFlatSwapContact (dFlatPhiY σ τ y) := by
        intro σ τ y
        have h1 : ∀ z, dFlatPhi1 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi2 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
        have h2 : ∀ z, dFlatPhi2 (dFlatSwapContact z) = dFlatSwapContact (dFlatPhi1 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2, dFlatSwapContact]
        have hcomm : ∀ z, dFlatPhi1 (dFlatPhi2 z) = dFlatPhi2 (dFlatPhi1 z) := fun z => by
          ext k; fin_cases k <;> simp [dFlatPhi1, dFlatPhi2] <;> ring
        rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
        simp only [dFlatPhiY]; by_cases hs1 : s1 = t1 <;> by_cases hs2 : s2 = t2 <;> simp [hs1, hs2, h1, h2, hcomm]
      have hp0 : q.2 0 ≠ 0 := (hUt_sw_dom hq).1
      have hp2c : f1PhaseToContact (h4LinearBasePhase dFlatSwapM q) = dFlatSwapContact (f1PhaseToContact q) := by
        rw [d_h4LinearBasePhase_swap]; ext k; fin_cases k <;> simp [f1PhaseToContact, dFlatSwapContact]
      have hcy : dFlatCY (i.2, i.1) (j.2, j.1) (dFlatSwapContact (f1PhaseToContact q)) =
          dFlatCY i j (f1PhaseToContact q) := by
        change (if i.2 = j.2 then (1 : ℂ) else (f1PhaseToContact q 4)⁻¹) *
            (if i.1 = j.1 then (1 : ℂ) else (f1PhaseToContact q 1)⁻¹) =
          (if i.1 = j.1 then (1 : ℂ) else (f1PhaseToContact q 1)⁻¹) *
            (if i.2 = j.2 then (1 : ℂ) else (f1PhaseToContact q 4)⁻¹)
        exact mul_comm _ _
      rw [d_h4LinearBasePhase_swap]
      simp only [dFlatPhiPhase, f1ContactSymplect, hp2c, hsw_phi, hcy, f1ContactToPhase]
      have hp0eq : (h4LinearBasePhase dFlatSwapM q).2 0 = q.2 0 := by rw [d_h4LinearBasePhase_swap]; rfl
      rw [hp0eq]; ext k <;> fin_cases k <;> simp [dFlatSwapContact]
    have hMaps_sw_usw : Set.MapsTo (dFlatPhiPhase i j) U_tgt_sw U_sw := fun q hq => by
      change h4LinearBasePhase dFlatSwapM (dFlatPhiPhase i j q) ∈ U_src'
      rw [hSw_phi q hq]
      have hsq : ∀ z : F1PhasePt, h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM z) = z := fun z => by
        rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> rfl
      rw [hsq]; exact hq.2
    have hSwPv_ana : f1ZIsAnalytic d U_sw (h4LinearBaseOp dFlatSwapM Pv) :=
      ((hSwapSheaf U_src' U_sw hUs'o hUs'c (fun _ h => h.1) hUsw_o hUsw_c hUsw_s (fun _ h => h)).2.2.2.2.1 d Pv hPv_ana).1
    -- Combine `hPhiConj` on `(U_sw, U_tgt_sw)` and `hPhiSwap` on `(U_src', U_tgt')`!
    have hConj_sw : f1ZEqOn U_tgt_sw (f1ZConj (flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv))))
        (flatPhiOp i j (h4LinearBaseOp dFlatSwapM Pv)) :=
      hPhiConj i j U_sw U_tgt_sw d (h4LinearBaseOp dFlatSwapM Pv) hUsw_o hUsw_c hUsw_s
        hUt_sw_o hUt_sw_c hUt_sw_dom hMaps_sw_usw hSwPv_ana
    have hSwap_eq := hPhiSwap i j U_src' U_tgt_sw d Pv hUs'o hUs'c (fun _ h => h.1)
      hUt_sw_o hUt_sw_c hUt_sw_dom (fun q hq => hMaps_sw_usw hq) hPv_ana
    have hP_phi_sw_ana : f1ZIsAnalytic d U_tgt_sw (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv)) := by
      have hP_phi := ((hPhiSheaf (i.2, i.1) (j.2, j.1) U_src' U_tgt' hUs'o hUs'c (fun _ h => h.1)
        hUt'o hUt'c Set.inter_subset_left (fun _ h => h.2)).2.2.2.2.1 d Pv hPv_ana).1
      exact ((hSwapSheaf U_tgt' U_tgt_sw hUt'o hUt'c (fun _ h => h.1.1) hUt_sw_o hUt_sw_c
        (fun _ h => (hUt_sw_dom h).1) (fun _ h => h)).2.2.2.2.1 d _ hP_phi).1
    have hChain : f1ZEqOn (f1ConjPhaseSet U_tgt_sw)
        (flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv)))
        (f1ZConj (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv))) := by
      intro deg q hq
      have h1 := hConj_sw deg (conjVec q.1, conjVec q.2) hq
      have h2 := hSwap_eq deg (conjVec q.1, conjVec q.2) hq
      have h3 := congrArg star (h1.trans h2)
      simpa [f1ZConj, d_conjVec_invol] using h3
    have hP_phi_ana : f1ZIsAnalytic d U_tgt' (flatPhiOp (i.2, i.1) (j.2, j.1) Pv) :=
      ((hPhiSheaf (i.2, i.1) (j.2, j.1) U_src' U_tgt' hUs'o hUs'c (fun _ h => h.1)
        hUt'o hUt'c Set.inter_subset_left (fun _ h => h.2)).2.2.2.2.1 d Pv hPv_ana).1
    -- Apply `d_opModSecConj_germAct` to `P := h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv)` and `v := dFlatRootSec (i.2, i.1) (j.2, j.1)`!
    have hLift_Ut' : ∀ pt ∈ W_ov, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_tgt' := fun pt hpt => by
      have hOv := hWov_in_ov hpt; rw [hO_eq] at hOv
      have hI2 := (hQIn 0 i.2 i.1 pt.1 (j.2, j.1)).mp hOv.2.2.2.2.1
      refine ⟨⟨hOv.1.2.2,
        if h1 : i.2 = j.2 then Or.inl h1 else Or.inr ⟨by simpa using hI2.1 h1, by simpa using hOv.1.1⟩,
        if h2 : i.1 = j.1 then Or.inl h2 else Or.inr ⟨by simpa using hI2.2.2.1 h2, by simpa using hOv.1.2.1⟩⟩, ?_⟩
      set cfac : ℂ := (if i.2 = j.2 then 1 else pt.1.1) * (if i.1 = j.1 then 1 else pt.1.2)
      have hcfac : cfac ≠ 0 := mul_ne_zero
        (if h1 : i.2 = j.2 then by simp [h1] else by simp only [h1, ↓reduceIte]; exact hOv.2.1 h1)
        (if h2 : i.1 = j.1 then by simp [h2] else by simp only [h2, ↓reduceIte]; exact hOv.2.2.1 h2)
      have heq : dFlatPhiPhase (i.2, i.1) (j.2, j.1) (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
          (![0, (p1p1Coord (i.2, i.1) (j.2, j.1) pt.1).1, (p1p1Coord (i.2, i.1) (j.2, j.1) pt.1).2], ![cfac * pt.2, 0, 0]) := by
        ext k <;> fin_cases k <;> by_cases h1 : i.2 = j.2 <;> by_cases h2 : i.1 = j.1 <;>
          simp [dFlatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact,
            dFlatPhiY, dFlatPhi1, dFlatPhi2, dFlatCY, p1p1Coord, p1FactorCoord, h1, h2, cfac,
            inv_inv, mul_assoc, mul_left_comm]
      change dFlatPhiPhase (i.2, i.1) (j.2, j.1) (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ U_src'
      rw [heq]
      have hmem := hPair_sw.2.2.2.2.2.2 pt hpt
      have hmp : O_flat.modPatch (i.2, i.1) = (i.2, i.1) ∧ O_flat.modPatch (j.2, j.1) = (j.2, j.1) := by
        rw [hO_eq]; exact ⟨rfl, rfl⟩
      rw [hmp.1, hmp.2] at hmem
      exact ⟨mul_ne_zero hcfac hOv.1.2.2, (hWsc.2 _ hmem).2 cfac hcfac⟩
    have hRoot_ana : opModIsAnalytic 0 W_ov (dFlatRootSec (i.2, i.1) (j.2, j.1)) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_ov (dFlatRootZero (i.2, i.1) (j.2, j.1)) hWovc.1 hWovc.2
        fun pt hpt => by
          have hOv := hWov_in_ov hpt; rw [hO_eq] at hOv
          have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.2 = j.2 then (1 : ℂ) else
              (dFlatPhase1 i.2 / dFlatPhase1 j.2) * (q.1)⁻¹) pt.1 := by
            by_cases h1 : i.2 = j.2; · simp only [h1, ↓reduceIte]; exact analyticAt_const
            · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv (hOv.2.1 h1))
          have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.1 = j.1 then (1 : ℂ) else
              (dFlatPhase2 i.1 / dFlatPhase2 j.1) * (q.2)⁻¹) pt.1 := by
            by_cases h2 : i.1 = j.1; · simp only [h2, ↓reduceIte]; exact analyticAt_const
            · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv (hOv.2.2.1 h2))
          exact h1.mul h2
    have hRoot_conj : opModSecConj (dFlatRootSec (i.2, i.1) (j.2, j.1)) = dFlatRootSec i j := by
      funext deg q t
      simp only [opModSecConj, dFlatRootSec]
      split_ifs
      · simpa using d_flatRootZero_conj (i.2, i.1) (j.2, j.1) q
      · simp
    have hCore := d_opModSecConj_germAct hA hUt_sw_o hUt_sw_c (fun _ h => (hUt_sw_dom h).1)
      hUt'o hUt'c (fun _ h => h.1.1) hWovc.1 hWovc.2 hWovc.1 hWovc.2 subset_rfl
      (fun q hq => by
        change h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) ∈ U_tgt'
        have hsq : h4LinearBasePhase dFlatSwapM (h4LinearBasePhase dFlatSwapM q) = q := by
          rw [d_h4LinearBasePhase_swap, d_h4LinearBasePhase_swap]; ext k <;> fin_cases k <;> rfl
        rwa [hsq])
      hLift_Ut' d 0 (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv))
      (dFlatRootSec (i.2, i.1) (j.2, j.1)) hP_phi_sw_ana hRoot_ana
    rw [hRoot_conj, d_h4LinearBaseOp_swap_invol] at hCore
    -- Use `hA.2.2.1` on `f1ConjPhaseSet U_tgt_sw` to replace `flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv))` by `f1ZConj (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv))`!
    have hUc_o : IsOpen (f1ConjPhaseSet U_tgt_sw) := hUt_sw_o.preimage
      ((continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_fst)).prodMk
        (continuous_pi fun k => Complex.continuous_conj.comp ((continuous_apply k).comp continuous_snd)))
    have hUc_c : f1IsConic (f1ConjPhaseSet U_tgt_sw) := fun q hq c hc => by
      have heq : (conjVec q.1, conjVec (c • q.2)) = (conjVec q.1, star c • conjVec q.2) := by ext k <;> simp [conjVec]
      change (conjVec q.1, conjVec (c • q.2)) ∈ U_tgt_sw; rw [heq]; exact hUt_sw_c _ hq (star c) (by simpa using hc)
    have hLift_Uc : ∀ pt ∈ opConjModDom W_ov, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ f1ConjPhaseSet U_tgt_sw := by
      intro pt hpt
      have h := hLift_Ut' (conjAngular pt.1, star pt.2) hpt
      change h4LinearBasePhase dFlatSwapM (conjVec (![0, pt.1.1, pt.1.2] : F1Coord), conjVec (![pt.2, 0, 0] : F1Coord)) ∈ U_tgt'
      rw [d_h4LinearBasePhase_swap]
      have heq : (![conjVec (![0, pt.1.1, pt.1.2] : F1Coord) 0, conjVec (![0, pt.1.1, pt.1.2] : F1Coord) 2,
          conjVec (![0, pt.1.1, pt.1.2] : F1Coord) 1],
          ![conjVec (![pt.2, 0, 0] : F1Coord) 0, conjVec (![pt.2, 0, 0] : F1Coord) 2,
          conjVec (![pt.2, 0, 0] : F1Coord) 1]) = (![0, (conjAngular pt.1).1, (conjAngular pt.1).2], ![star pt.2, 0, 0]) := by
        ext k <;> fin_cases k <;> simp [conjVec, conjAngular]
      rw [heq]; exact h
    have hWov_co : IsOpen (opConjModDom W_ov) := hWovc.1.preimage
      (((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk
        (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
        (Complex.continuous_conj.comp continuous_snd))
    have hWov_cc : ∀ pt ∈ opConjModDom W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W_ov :=
      fun pt hpt => ⟨by simpa using (hWovc.2 _ hpt).1, fun c hc => by
        change (conjAngular pt.1, star (c * pt.2)) ∈ W_ov
        rw [star_mul']; exact (hWovc.2 _ hpt).2 (star c) (by simpa using hc)⟩
    have hRoot_ij_ana : opModIsAnalytic 0 (opConjModDom W_ov) (dFlatRootSec i j) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (opConjModDom W_ov) (dFlatRootZero i j) hWov_co hWov_cc
        fun pt hpt => by
          have hOv := hWov_in_ov hpt; rw [hO_eq] at hOv
          have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.1 = j.1 then (1 : ℂ) else
              (dFlatPhase1 i.1 / dFlatPhase1 j.1) * (q.1)⁻¹) pt.1 := by
            by_cases h1 : i.1 = j.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
            · simp only [h1, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
                have := hOv.2.2.1 h1; simp [conjAngular, h] at this)
          have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.2 = j.2 then (1 : ℂ) else
              (dFlatPhase2 i.2 / dFlatPhase2 j.2) * (q.2)⁻¹) pt.1 := by
            by_cases h2 : i.2 = j.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
            · simp only [h2, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
                have := hOv.2.1 h2; simp [conjAngular, h] at this)
          exact h1.mul h2
    have hRhs_conj_ana : f1ZIsAnalytic d (f1ConjPhaseSet U_tgt_sw)
        (f1ZConj (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv))) :=
      hA.2.2.2.2.2.2.2.1 d U_tgt_sw _ hP_phi_sw_ana
    have hLhs_conj_ana : f1ZIsAnalytic d (f1ConjPhaseSet U_tgt_sw)
        (flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv))) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.1 d _ _ _ hRhs_conj_ana (fun deg q hq => (hChain deg q hq).symm)
    have hStd_uc := hA.2.2.1 (f1ConjPhaseSet U_tgt_sw) (opConjModDom W_ov) hUc_o hUc_c hWov_co hWov_cc hLift_Uc
    have hEq_uc := hStd_uc.1 d 0 _ _ _ _ hLhs_conj_ana hRhs_conj_ana hRoot_ij_ana hRoot_ij_ana hChain (fun _ _ _ => rfl)
    intro deg pt hpt
    have hsig0 : LorentzWavePair.sigma (0 : MPt) = 0 := by ext k; simp [LorentzWavePair.sigma]
    have h1 : Obar.tauMod 0 i j v deg pt.1 pt.2 =
        opModSecConj (h4GermStdModAct (flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv))) (dFlatRootSec i j)) deg pt.1 pt.2 := by
      change opModSecConj (O_flat.tauMod (LorentzWavePair.sigma 0) i j (opModSecConj v)) deg pt.1 pt.2 = _
      rw [hsig0, hO_eq]; dsimp only; rw [hPv_conj]; rfl
    have h2 : opModSecConj (h4GermStdModAct (flatPhiOp i j (f1ZConj (h4LinearBaseOp dFlatSwapM Pv))) (dFlatRootSec i j)) deg pt.1 pt.2 =
        opModSecConj (h4GermStdModAct (f1ZConj (h4LinearBaseOp dFlatSwapM (flatPhiOp (i.2, i.1) (j.2, j.1) Pv))) (dFlatRootSec i j)) deg pt.1 pt.2 :=
      congrArg star (hEq_uc deg (conjAngular pt.1, star pt.2) (by
        change (conjAngular (conjAngular pt.1), star (star pt.2)) ∈ W_ov
        simpa [conjAngular] using hpt))
    have h3 := hCore deg pt hpt
    have h4 : h4GermStdModAct (flatPhiOp (i.2, i.1) (j.2, j.1) Pv) (dFlatRootSec (i.2, i.1) (j.2, j.1)) deg pt.1 pt.2 =
        O_flat.tauMod 0 (i.2, i.1) (j.2, j.1) v deg pt.1 pt.2 := by rw [hO_eq]; rfl
    change Obar.tauMod 0 i j v deg pt.1 pt.2 =
      O_flat.modAct 0 (i.2, i.1) f1ZOne (O_flat.tauMod 0 (i.2, i.1) (j.2, j.1) v) deg pt.1 pt.2
    rw [h1, h2, h3, h4, hOne deg pt hpt]
  · -- (5a) Real framing witness existence: `i = (false, false), q = q' = (0, 0)`
    have hmp0 : Obar.modPatch (false, false) = (false, false) ∧ O_flat.modPatch (false, false) = (false, false) := by
      dsimp only [Obar]; rw [hO_eq]; exact ⟨rfl, rfl⟩
    have hff : dFlatRealAffHom.f (dFlatRealAffHom.f (dFlatQ 0 false false (0, 0))) = dFlatQ 0 false false (0, 0) :=
      Prod.ext rfl (by ext k; fin_cases k <;> rfl)
    refine ⟨(false, false), (0, 0), (0, 0), ?_, ?_, ?_, ?_⟩
    · rw [hmp0.1, hObar_OY, hObar_Q]; simp [AtlasInChart, dFlatRealAffHom, dFlatQ, dFlatOY, dFlatUY, dFlatSwapContact, dFlatSkyPt]
    · rw [hmp0.1, hJrev, hObar_phiY, hObar_Q]; simp [dFlatRealAffHom, dFlatQ, dFlatUY, dFlatSwapContact, dFlatSkyPt, atlasCoord, dFlatPhiY]
    · rw [hmp0.1, hmp0.2, hJrev, hObar_OY, hObar_phiY, hObar_Q, hO_eq]
      refine ⟨dFlatRealAffHom.f (dFlatQ 0 false false (0, 0)),
        ⟨by simp [dFlatRealAffHom, dFlatQ, dFlatOY, dFlatUY, dFlatSwapContact, dFlatSkyPt],
         by simp [dFlatRealAffHom, dFlatQ, dFlatPhiY]⟩,
        by simp [dFlatRealAffHom, dFlatQ, dFlatUY, dFlatSwapContact, dFlatSkyPt], ?_⟩
      rw [hff]
      exact ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]⟩
    · have hdt : ((0, 0), (1 : ℂ)) ∈ opCompModDtgt Obar O_flat (conjCalibratedAffineHom dFlatRealAffHom) (false, false) (false, false) := by
        refine ⟨by rw [hO_eq]; simp, by rw [hO_eq]; exact (hQIn 0 false false (0, 0) (false, false)).mpr (by simp), ?_⟩
        rw [show ((false, false) : P1P1Chart) = ((false, false).2, (false, false).1) from rfl, hDtgt_eq (false, false)]
        rw [hJrev, hO_eq]; dsimp only
        change f1ContactToPhase (atlasCoord dFlatPhiY (dFlatQ 0 false false (0, 0)) (false, false)) 1 ∈
            {q | q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ dFlatUY (false, false)}
        have hin := (hQIn 0 false false (0, 0) (false, false)).mpr (by simp)
        have hc : atlasCoord dFlatPhiY (dFlatQ 0 false false (0, 0)) (false, false) = dFlatSkyPt 0 (false, false) (0, 0) := by
          rw [hQCoord 0 false false (0, 0) (false, false) hin]; simp [p1p1Coord, p1FactorCoord]
        rw [hc]
        exact ⟨one_ne_zero, by rw [d_f1PhaseToContact_contactToPhase _ one_ne_zero]; simp [dFlatUY, dFlatSkyPt]⟩
      refine ⟨hdt, (0, 0), ?_, ?_⟩
      · refine ⟨by dsimp only [Obar]; rw [hO_eq]; simp [conjOpTuple, opConjModDom, conjAngular],
          by rw [hmp0.1, hObar_OY, hObar_Q]; simp [AtlasInChart, dFlatRealAffHom, dFlatQ, dFlatOY, dFlatUY, dFlatSwapContact, dFlatSkyPt],
          by rw [hmp0.1, hJrev, hObar_phiY, hObar_Q]; simp [dFlatRealAffHom, dFlatQ, dFlatUY, dFlatSwapContact, dFlatSkyPt, atlasCoord, dFlatPhiY],
          by rw [hmp0.1, hJrev, hObar_phiY, hObar_Q, hO_eq]; simp [AtlasInChart, dFlatRealAffHom, dFlatQ, dFlatOY, dFlatUY, dFlatSwapContact, dFlatSkyPt, atlasCoord, dFlatPhiY], ?_⟩
        rw [show ((false, false) : P1P1Chart) = ((false, false).2, (false, false).1) from rfl, hDtgt_eq (false, false)]
        rw [hmp0.1, hJrev, hObar_phiY, hObar_Q, hO_eq]
        simp [f1ConicSector, dFlatRealAffHom, dFlatQ, dFlatUY, dFlatSwapContact, dFlatSkyPt, dFlatPhiY, dFlatCY, atlasCoord,
          f1ContactToPhase, f1PhaseToContact]
      · rw [hmp0.1, hmp0.2, hJrev, hObar_OY, hObar_phiY, hObar_Q, hO_eq]
        refine ⟨dFlatRealAffHom.f (dFlatQ 0 false false (0, 0)),
          ⟨by simp [dFlatRealAffHom, dFlatQ, dFlatOY, dFlatUY, dFlatSwapContact, dFlatSkyPt],
           by simp [dFlatRealAffHom, dFlatQ, dFlatPhiY]⟩,
          by simp [dFlatRealAffHom, dFlatQ, dFlatUY, dFlatSwapContact, dFlatSkyPt], ?_⟩
        rw [hff]
        exact ⟨by simp [dFlatQ, dFlatOY, dFlatUY, dFlatSkyPt], by simp [dFlatQ, dFlatPhiY]; rfl⟩
  · -- (5b) Universal real framing identity across all charts `i`!
    intro i q q'
    dsimp only
    intro _ _ _ _
    rw [hJrev, hO_eq]
    simp only [conjOpTuple, dFlatRealAffHom, dFlatCY, ↓reduceIte, mul_one, inv_one, one_mul,
      id_eq, opModPrincipal, opModSmul, opModGen0, star_one, star_mul']
    have hp1 : star (dFlatPhase1 i.1) = dFlatPhase2 i.1 := by cases i.1 <;> simp [dFlatPhase1, dFlatPhase2]
    have hp2 : star (dFlatPhase2 i.2) = dFlatPhase1 i.2 := by cases i.2 <;> simp [dFlatPhase1, dFlatPhase2]
    rw [hp1, hp2]; ring

/-! ### Section 6: Main Assembly Theorem `S_h_4b2d_flat_and_witnesses_v1_v1` -/

/-- Proof of Appendix H.4 Block B2d (`T_h_4b2d_flat_and_witnesses_v1`). -/
theorem S_h_4b2d_flat_and_witnesses_v1_v1
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hD2 : T_h_4b2d2_flat_op_obj_v1) :
    T_h_4b2d_flat_and_witnesses_v1 := by
  rcases hD2 with ⟨flatPhiOp, flatStraightOp, O_flat, hProps⟩
  change DFlatD2Props flatPhiOp flatStraightOp O_flat at hProps
  have hO_eq := hProps.1
  have hFlatObj := hProps.2.2.2.2.2.2.2.2.2.2.1
  have hFlatSymLaw := hProps.2.2.2.2.2.2.2.2.2.2.2.1
  have hFlatDarboux := hProps.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- (3b) Twisted operator object `O_twist = h4TwistOpTuple O_flat dFlatTwistW`.
  set O_twist : IndependentOperatorTuple P1P1Chart := h4TwistOpTuple O_flat dFlatTwistW
  have hTwist_spec : opToCalibratedAffine O_twist = opToCalibratedAffine O_flat ∧
      IsIndependentOperatorObjectV2 0 O_twist := by
    refine hH4a.2.2.2.1 0 P1P1Chart O_flat dFlatTwistW hFlatObj (fun i j => ?_) (fun i => ?_)
    · have hOo : IsOpen (O_flat.OOp i j) := (hFlatObj.1.2.1 i j).1
      have hOc : f1IsConic (O_flat.OOp i j) := (hFlatObj.1.2.1 i j).2.1
      have hOs : O_flat.OOp i j ⊆ f1ConicSector := fun _ h => (hFlatObj.2.2.2.2.1 i).1 ((hFlatObj.1.2.1 i j).2.2 h)
      by_cases hij : i = (false, false) ∧ j = (true, false)
      · rcases hij with ⟨rfl, rfl⟩
        simp only [dFlatTwistW, and_self, ↓reduceIte]
        exact d_flatTwistU_spec (O_flat.OOp _ _) hOo hOc hOs
      · simp only [dFlatTwistW, hij, ↓reduceIte]
        have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.OOp i j) hOo hOc).1
        refine ⟨h1, ⟨h1.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩, ?_, ?_⟩
        · rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1
        · rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1
    · have hne : ¬ (i = (false, false) ∧ i = (true, false)) := fun h => by
        have := h.1.symm.trans h.2; simp at this
      intro d q _; simp [dFlatTwistW, hne]
  have hTwist_COp_ne : ∃ i j k, ∃ q ∈ O_twist.O3Op i j k, O_twist.COp i j k (-1) q.1 q.2 ≠ 0 := by
    set i0 : P1P1Chart := (false, false)
    set j0 : P1P1Chart := (true, false)
    set q0 : F1PhasePt := (![0, 1, 0], ![1, 0, 0])
    have hq0_mem : q0 ∈ O_twist.O3Op i0 j0 i0 := by
      change q0 ∈ O_flat.O3Op i0 j0 i0
      rw [hO_eq]
      refine ⟨one_ne_zero, ⟨⟨by simp [f1PhaseToContact, q0], by simp [f1PhaseToContact, q0]⟩,
        fun _ => by simp [f1PhaseToContact, q0]; norm_num, fun h => (h rfl).elim⟩,
        ⟨⟨by simp [dFlatPhiY, dFlatPhi1, f1PhaseToContact, q0, i0, j0],
          by simp [dFlatPhiY, dFlatPhi1, f1PhaseToContact, q0, i0, j0]⟩,
        fun _ => by simp [dFlatPhiY, dFlatPhi1, f1PhaseToContact, q0, i0, j0]; norm_num,
        fun h => (h rfl).elim⟩,
        ⟨⟨by simp [f1PhaseToContact, q0], by simp [f1PhaseToContact, q0]⟩,
        fun h => (h rfl).elim, fun h => (h rfl).elim⟩⟩
    refine ⟨i0, j0, i0, q0, hq0_mem, ?_⟩
    have hO3o : IsOpen (O_flat.O3Op i0 j0 i0) := (hFlatObj.1.2.2.1 i0 j0 i0).1
    have hO3c : f1IsConic (O_flat.O3Op i0 j0 i0) := (hFlatObj.1.2.2.1 i0 j0 i0).2.1
    have hO3s : O_flat.O3Op i0 j0 i0 ⊆ f1ConicSector := fun _ h =>
      (hFlatObj.2.2.2.2.1 i0).1 ((hFlatObj.1.2.1 i0 j0).2.2 ((hFlatObj.1.2.2.1 i0 j0 i0).2.2.1 h))
    have h1_O3 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) hO3o hO3c).1
    have hU_O3 := (d_flatTwistU_spec (O_flat.O3Op i0 j0 i0) hO3o hO3c hO3s).1
    have hW_ij : dFlatTwistW i0 j0 = dFlatTwistU := by simp [dFlatTwistW, i0, j0]
    have hW_ji : dFlatTwistW j0 i0 = f1ZOne := by simp [dFlatTwistW, i0, j0]
    have hW_ii : dFlatTwistW i0 i0 = f1ZOne := by simp [dFlatTwistW, i0]
    have hCOp_eq : O_flat.COp i0 j0 i0 = f1ZOne := by rw [hO_eq]
    have hPhi1 : f1ZEqOn (O_flat.O3Op i0 j0 i0) (O_flat.phiOp i0 j0 f1ZOne) f1ZOne := by
      have hLoc := hFlatObj.2.1 i0 j0 (O_flat.UOp j0) (O_flat.O3Op i0 j0 i0)
        (hFlatObj.1.1 j0).1 (hFlatObj.1.1 j0).2 subset_rfl hO3o hO3c (hFlatObj.1.2.2.1 i0 j0 i0).2.2.1
        (fun q hq => (hFlatObj.1.2.1 j0 i0).2.2 (hFlatObj.2.2.2.2.2.2.1 i0 j0 i0 hq))
      exact hLoc.2.1
    have hStep1 : f1ZEqOn (O_flat.O3Op i0 j0 i0)
        (f1ZProd 0 0 dFlatTwistU (O_flat.phiOp i0 j0 f1ZOne)) dFlatTwistU := fun deg q hq =>
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 0 dFlatTwistU dFlatTwistU
        (O_flat.phiOp i0 j0 f1ZOne) f1ZOne hO3o (fun _ _ _ => rfl) hPhi1 deg q hq).trans
        ((hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 dFlatTwistU hU_O3.1).2 deg q hq)
    have hStep2 : f1ZEqOn (O_flat.O3Op i0 j0 i0)
        (f1ZProd 0 0 (f1ZProd 0 0 dFlatTwistU (O_flat.phiOp i0 j0 f1ZOne)) f1ZOne) dFlatTwistU := fun deg q hq =>
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 0 _ dFlatTwistU f1ZOne f1ZOne
        hO3o hStep1 (fun _ _ _ => rfl) deg q hq).trans
        ((hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 dFlatTwistU hU_O3.1).2 deg q hq)
    have hStep3 : f1ZEqOn (O_flat.O3Op i0 j0 i0) (O_twist.COp i0 j0 i0) dFlatTwistU := fun deg q hq => by
      change f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (dFlatTwistW i0 j0) (O_flat.phiOp i0 j0 (dFlatTwistW j0 i0)))
        (O_flat.COp i0 j0 i0)) (f1ZAdjoint 0 (dFlatTwistW i0 i0)) deg q.1 q.2 = _
      rw [hW_ij, hW_ji, hW_ii, hCOp_eq, hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 0 _ dFlatTwistU f1ZOne f1ZOne
        hO3o hStep2 (fun _ _ _ => rfl) deg q hq).trans
        ((hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O_flat.O3Op i0 j0 i0) 0 dFlatTwistU hU_O3.1).2 deg q hq)
    rw [hStep3 (-1) q0 hq0_mem]
    simp [dFlatTwistU, dPureP0Sym, f1OfDrop, q0]
  -- (3c) Distinct central spin comparisons.
  have hOpAff_eq : opToCalibratedAffine O_flat =
      { U := dFlatUY, O := dFlatOY, phi := dFlatPhiY, alpha := dFlatAlphaY,
        c := dFlatCY, Q := dFlatQ, a := dFlatA, tau := dFlatTau, e0 := 1, beta0 := 1 } := by
    rw [hO_eq]; rfl
  have hId1 : IsOpPhysicalComparisonV2 O_flat O_flat (2 : ℝ) (fun _ => 1) id id (h4IdOpComparison O_flat 1) :=
    hH4a.2.2.2.2.1 0 P1P1Chart O_flat 2 (fun _ => 1) id id 1 hFlatObj
      (by rw [hOpAff_eq]; exact hD1.2.2.2.2.2.2.2.1)
      (fun i j => by rw [hO_eq]) (fun i j k => by rw [hO_eq]) (fun i j k l => by rw [hO_eq])
  have hIdCentral : IsOpPhysicalComparisonV2 O_flat O_flat (2 : ℝ) (fun _ => 1) id id
      (h4IdOpComparison O_flat FullSpinGroup.central) :=
    hH4a.2.2.2.2.1 0 P1P1Chart O_flat 2 (fun _ => 1) id id FullSpinGroup.central hFlatObj
      (by rw [hOpAff_eq]; exact hD1.2.2.2.2.2.2.2.2.1)
      (fun i j => by rw [hO_eq]) (fun i j k => by rw [hO_eq]) (fun i j k l => by rw [hO_eq])
  have hNotEquiv : ¬ OpPhysicalHomEquivV2 O_flat O_flat
      (h4IdOpComparison O_flat 1) (h4IdOpComparison O_flat FullSpinGroup.central) := by
    rintro ⟨_, hIso⟩
    exact FullSpinGroup.central_ne_one hIso.1.2.symm
  -- (3d) Moving comparison `c_mov`.
  set c_mov : OpPhysicalComparison P1P1Chart P1P1Chart :=
    { affHom := dFlatMovAffHom
      spin := 1
      kOp := fun i j P => flatStraightOp (-dFlatV0) j (flatPhiOp j i P)
      TOp := fun _ _ _ _ => f1ZOne
      FMod := fun i j v => O_flat.tauMod 0 j i v }
  have hcMov_base_ne : c_mov.affHom.base 0 ≠ 0 := by
    intro h
    have h1 := congrFun h ((1 : Fin 2), (1 : Fin 2))
    simp [c_mov, dFlatMovAffHom, dFlatV0] at h1
  have hcMov_valid : IsOpPhysicalComparisonV2 O_flat O_flat (2 : ℝ) (fun _ => 1) id id c_mov :=
    d_flatMov_valid hA hD1 hProps
  have hReal_valid : IsOpRealStructureV2 O_flat dFlatRealAffHom (fun p => (p.2, p.1))
      (fun _ => h4LinearBaseOp dFlatSwapM) (fun _ _ => f1ZOne) (fun _ => f1ZOne) (fun _ => id) :=
    d_flatReal_valid hA hD1 hProps
  -- Assemble all 15 clauses of `T_h_4b2d_flat_and_witnesses_v1`!
  refine ⟨O_flat, O_twist, (2 : ℝ), (fun _ => 1), id, id, c_mov,
    dFlatRealAffHom, (fun _ => h4LinearBaseOp dFlatSwapM), (fun _ _ => f1ZOne), (fun _ => f1ZOne), (fun _ => id),
    hFlatObj, hFlatSymLaw, hFlatDarboux,
    fun i j => by rw [hO_eq],
    fun i j k => by rw [hO_eq],
    fun i j k l => by rw [hO_eq],
    hTwist_spec.1, hTwist_spec.2, hFlatSymLaw, hTwist_COp_ne,
    hId1, hIdCentral, hNotEquiv,
    hcMov_valid, hcMov_base_ne, hReal_valid⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
