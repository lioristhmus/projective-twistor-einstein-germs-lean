module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_first
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_polynomial_second
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_fixed_flat_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Definitions for the Radius-Free S-1 Repair Operator and Unified Presentation `P_main`

Pure definition card collecting the flat-contact bridge (`ft13SympFlip`, `ft13CutPoint`,
`ft13FlatPt`), 4-variable normal Taylor extraction (`ft13NormalPart`, `ft13TripleTube`),
degree-`n` C.1 contour repair (`ft13RepairDegree`), convergent series (`ft13RepairRaw`,
`ft13OverlapTube`, `ft13IsK5CocycleOn`), radius-free repair subspace & bare operator
(`ft13RepairSubspace`, `ft13GermZero`, `ft13GermSection`, `ft13RepairOpFun`), thin repair
contract (`FT13RepairOpSpec`), linear extension (`ft12ExtendRepair`, `ft12WithRepair`,
`ft12DefectOf`), and the concrete unified presentation `ft14MainPresentation` (`P_main`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set
open scoped NNReal

/-! ## Flat-contact coordinate bridge -/

/-- Symplectic spinor flip on `Index → ℂ`, an isometric involution intertwining the flat
sky coordinates with the `wNullFrame` direction conventions. -/
def ft13SympFlip (y : Index → ℂ) : Index → ℂ := fun p =>
  (if p.1 = p.2 then (1 : ℂ) else -1) * y (p.1 + 1, p.2 + 1)

/-- Chart-`σ` polynomial point label in `Index → ℂ` (before symplectic flip). -/
def ft13AmbientLabel (σ : P1P1Chart) (z : P9Pt) : Index → ℂ := fun d =>
  if d.1 = (if σ.1 then 1 else 0) then
    if d.2 = (if σ.2 then 1 else 0) then z 0 + z 4 * z 3 else -z 3
  else if d.2 = (if σ.2 then 1 else 0) then z 1 else 0

/-- The cut point in `Index → ℂ` attached to a contact point `z : P9Pt` in chart `σ.swap`.
Its `wPivot σ` entry vanishes identically. -/
def ft13CutPoint (σ : P1P1Chart) (z : P9Pt) : Index → ℂ :=
  ft13SympFlip (ft13AmbientLabel σ z)

/-- Linear flat contact point `ft13FlatPt σ q y : P9Pt` at angular coordinate `q` and normal
vector `y : Index → ℂ`. -/
def ft13FlatPt (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) : P9Pt :=
  let x := ft13SympFlip y
  let h1 : Fin 2 := if σ.1 then 1 else 0
  let o1 : Fin 2 := if σ.1 then 0 else 1
  let h2 : Fin 2 := if σ.2 then 1 else 0
  let o2 : Fin 2 := if σ.2 then 0 else 1
  ![x (h1, h2) + q.2 * x (h1, o2),
    x (o1, h2) + q.2 * x (o1, o2),
    q.1,
    -(x (h1, o2) + q.1 * x (o1, o2)),
    q.2]

/-! ## 4-variable normal Taylor extraction -/

/-- Pack 4 complex scalars into `Index → ℂ`. -/
def ft13Vec4 (a b c d : ℂ) : Index → ℂ := fun p =>
  match p with
  | (0, 0) => a
  | (0, 1) => b
  | (1, 0) => c
  | (1, 1) => d

/-- Radius-free 4-variable Taylor coefficient at `0` defined by nested 1D `ampTaylorCoeff`. -/
def ft13TaylorCoeff4 (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ) : ℂ :=
  ampTaylorCoeff (fun z00 =>
    ampTaylorCoeff (fun z01 =>
      ampTaylorCoeff (fun z10 =>
        ampTaylorCoeff (fun z11 =>
          F (ft13Vec4 z00 z01 z10 z11)) (e (1, 1))) (e (1, 0))) (e (0, 1))) (e (0, 0))

/-- 4-fold Cauchy circle integral coefficient on the 4-torus of radius `ρ`. -/
def ft13CauchyCoeff4 (ρ : ℝ) (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ) : ℂ :=
  let K (k : ℕ) (w : ℂ) : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹
  circleIntegral (fun w00 => K (e (0, 0)) w00 *
    circleIntegral (fun w01 => K (e (0, 1)) w01 *
      circleIntegral (fun w10 => K (e (1, 0)) w10 *
        circleIntegral (fun w11 => K (e (1, 1)) w11 *
          F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ) 0 ρ

/-- Degree-`m` homogeneous Taylor polynomial of `F` at `0`. -/
def ft13TaylorPoly4 (m : ℕ) (F : (Index → ℂ) → ℂ) : D5Poly :=
  ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
    monomial e (ft13TaylorCoeff4 F e)

/-- Triple-overlap tube in the target chart `k` for `(i, j, k)`: `w ∈ k5Tube δ R` with
`(w 2, w 4) ∈ p1p1Overlap3 R k.swap j.swap i.swap`. -/
def ft13TripleTube (δ R : ℝ) (i j k : K5Chart) : Set P9Pt :=
  {w : P9Pt | w ∈ k5Tube δ R ∧ (w 2, w 4) ∈ p1p1Overlap3 R k.swap j.swap i.swap}

/-- Source-frame pullback of a target-frame K5 3-cochain `h` along `ft13FlatPt σ q y`. -/
def ft13SourceDefect (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (σ τ υ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) : ℂ :=
  (k5Multiplier σ.swap υ.swap (ft13FlatPt σ q y))⁻¹ *
    h σ.swap τ.swap υ.swap (k5Transition σ.swap υ.swap (ft13FlatPt σ q y))

/-- Degree-`m` homogeneous normal polynomial 2-cochain extracted from a K5 3-cochain `h`. -/
def ft13NormalPart (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) :
    P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly :=
  fun σ τ υ q => ft13TaylorPoly4 m (ft13SourceDefect h σ τ υ q)

/-! ## Degree-`n` C.1 contour repair and convergent series -/

/-- The explicit degree-`n` repair of C.1. -/
def ft13RepairDegree (n : ℕ) (r s : ℝ) (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) :
    WChart1 :=
  let a := contactRepairPolynomialFirst (n + 1) s D
  let b := contactRepairPolynomialSecond n s r a
  let u := contactPolynomialLift n b
  fun i j z => a i j z - (p1p1Mult 1 1 i j z • u j (p1p1Coord i j z) - u i z)

/-- Open overlap tube in chart `i` for the `(i, j)` transition of angular radius `r` and normal
radius `δ`. -/
def ft13OverlapTube (δ r : ℝ) (i j : K5Chart) : Set P9Pt :=
  {z : P9Pt | z ∈ k5Tube δ r ∧ (z 2, z 4) ∈ p1p1Overlap r i.swap j.swap}

/-- Target-frame readback of a `WChart1` polynomial 1-cochain to a K5 1-cochain. -/
def ft13ReadBack (S : WChart1) (i j : K5Chart) (w : P9Pt) : ℂ :=
  (k5Multiplier j i w)⁻¹ *
    eval (ft13CutPoint j.swap w) (S i.swap j.swap (p1p1Coord j.swap i.swap (w 2, w 4)))

/-- Raw convergent C.1 repair series starting at normal degree `3` (`ft13RepairDegree (n + 2)`). -/
def ft13RepairRaw (r s : ℝ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (i j : K5Chart) (w : P9Pt) : ℂ :=
  ∑' n : ℕ, ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w

/-- Target-frame K5 2-cocycle condition on `ft13TripleTube δ R`. -/
def ft13IsK5CocycleOn (δ R : ℝ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) : Prop :=
  ∀ i j k l : K5Chart, ∀ z : P9Pt,
    z ∈ k5Overlap i j → z ∈ k5Overlap i k → z ∈ k5Overlap i l →
    k5Transition i l z ∈ ft13TripleTube δ R j k l →
    k5Transition i l z ∈ ft13TripleTube δ R i k l →
    k5Transition i l z ∈ ft13TripleTube δ R i j l →
    k5Transition i k z ∈ ft13TripleTube δ R i j k →
    h j k l (k5Transition i l z) - h i k l (k5Transition i l z) +
      h i j l (k5Transition i l z) -
      k5Multiplier k l (k5Transition i k z) * h i j k (k5Transition i k z) = 0

/-! ## Thin S-1 repair operator interface -/

/-- Triple-overlap tube in target chart `k` (defeq to `ft13TripleTube`). -/
def ft13SuccTripleTube (δ R : ℝ) (i j k : K5Chart) : Set P9Pt :=
  {w : P9Pt | w ∈ k5Tube δ R ∧ (w 2, w 4) ∈ p1p1Overlap3 R k.swap j.swap i.swap}

/-- Open overlap tube in chart `i` (defeq to `ft13OverlapTube`). -/
def ft13SuccOverlapTube (δ r : ℝ) (i j : K5Chart) : Set P9Pt :=
  {z : P9Pt | z ∈ k5Tube δ r ∧ (z 2, z 4) ∈ p1p1Overlap r i.swap j.swap}

/-- Target-frame K5 2-cocycle condition on `ft13SuccTripleTube δ R`
(defeq to `ft13IsK5CocycleOn`). -/
def ft13SuccIsK5CocycleOn (δ R : ℝ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) : Prop :=
  ∀ i j k l : K5Chart, ∀ z : P9Pt,
    z ∈ k5Overlap i j → z ∈ k5Overlap i k → z ∈ k5Overlap i l →
    k5Transition i l z ∈ ft13SuccTripleTube δ R j k l →
    k5Transition i l z ∈ ft13SuccTripleTube δ R i k l →
    k5Transition i l z ∈ ft13SuccTripleTube δ R i j l →
    k5Transition i k z ∈ ft13SuccTripleTube δ R i j k →
    h j k l (k5Transition i l z) - h i k l (k5Transition i l z) +
      h i j l (k5Transition i l z) -
      k5Multiplier k l (k5Transition i k z) * h i j k (k5Transition i k z) = 0

/-- Contract for a radius-free linear S-1 repair operator `(W, K)`. -/
def FT13RepairOpSpec
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) : Prop :=
  (∀ h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ,
    (∃ R δ M : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ M ∧
      (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13SuccTripleTube δ R i j k)) ∧
      (∀ i j k, ∀ w ∈ ft13SuccTripleTube δ R i j k, ‖h i j k w‖ ≤ M) ∧
      ft13SuccIsK5CocycleOn δ R h) → h ∈ W) ∧
  ∀ (h : W) {R_cap : ℝ}, 1 < R_cap →
    (∃ R₀ δ₀ : ℝ, 1 < R₀ ∧ 0 < δ₀ ∧
      ∀ i j k, h.1 i j k ∈ k5CubicGauge (ft13SuccTripleTube δ₀ R₀ i j k)) →
    ∃ r δ : ℝ, 1 < r ∧ r < R_cap ∧ 0 < δ ∧
      let U := ft13SuccOverlapTube δ r
      (∀ i j, IsOpen (U i j)) ∧
      (∀ i j, U i j ⊆ k5Overlap i j) ∧
      (∀ i j, AnalyticOnNhd ℂ (K h i j) (U j i)) ∧
      (∀ i j, K h i j ∈ k5CubicGauge (U j i)) ∧
      (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
        K h j k (k5Transition i k z) +
            k5Multiplier j k (k5Transition i j z) * K h i j (k5Transition i j z) -
          K h i k (k5Transition i k z) =
            h.1 i j k (k5Transition i k z))

/-! ## Radius-free repair subspace, germ section, and bare operator -/

private theorem ft13_tripleTube_mono_def {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR₁ : 0 < R₁)
    (hR : R₁ ≤ R₂) (i j k : K5Chart) :
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k := by
  intro w hw
  refine ⟨⟨hw.1.1.trans_le hδ, hw.1.2.1.trans_le hδ, hw.1.2.2.1.trans_le hδ,
      hw.1.2.2.2.1.trans_le hR, hw.1.2.2.2.2.trans_le hR⟩,
    ⟨⟨hw.2.1.1.trans_le hR, fun h => (inv_anti₀ hR₁ hR).trans_lt (hw.2.1.2 h)⟩,
     ⟨hw.2.2.1.trans_le hR, fun h => (inv_anti₀ hR₁ hR).trans_lt (hw.2.2.2 h)⟩⟩⟩

private theorem ft13_overlapTube_mono_def {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) (i j : K5Chart) :
    ft13OverlapTube δ₁ r₁ i j ⊆ ft13OverlapTube δ₂ r₂ i j := by
  intro z hz
  exact ⟨⟨hz.1.1.trans_le hδ, hz.1.2.1.trans_le hδ, hz.1.2.2.1.trans_le hδ,
      hz.1.2.2.2.1.trans_le hr, hz.1.2.2.2.2.trans_le hr⟩,
    ⟨⟨hz.2.1.1.trans_le hr, fun h => (inv_anti₀ hr₁ hr).trans_lt (hz.2.1.2 h)⟩,
     ⟨hz.2.2.1.trans_le hr, fun h => (inv_anti₀ hr₁ hr).trans_lt (hz.2.2.2 h)⟩⟩⟩

/-- Fixed radius-free `ℂ`-submodule of K5 3-cochains that are bounded, holomorphic, and satisfy
the K5 2-cocycle condition on `ft13TripleTube δ R` for some `1 < R` and `0 < δ`. -/
def ft13RepairSubspace : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) where
  carrier := {h | ∃ R δ M : ℝ, 1 < R ∧ 0 < δ ∧ 0 ≤ M ∧
    (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k)) ∧
    (∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) ∧
    ft13IsK5CocycleOn δ R h}
  zero_mem' := by
    refine ⟨2, 1, 0, by norm_num, zero_lt_one, le_rfl, fun _ _ _ => differentiableOn_const 0,
      fun _ _ _ _ _ => by simp, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _
    simp
  add_mem' := by
    rintro h₁ h₂ ⟨R₁, δ₁, M₁, hR₁, hδ₁, hM₁, hd₁, hb₁, hc₁⟩
      ⟨R₂, δ₂, M₂, hR₂, hδ₂, hM₂, hd₂, hb₂, hc₂⟩
    have hRmin : 1 < min R₁ R₂ := lt_min hR₁ hR₂
    have hR0 : 0 < min R₁ R₂ := zero_lt_one.trans hRmin
    refine ⟨min R₁ R₂, min δ₁ δ₂, M₁ + M₂, hRmin, lt_min hδ₁ hδ₂, add_nonneg hM₁ hM₂, ?_, ?_, ?_⟩
    · intro i j k
      exact ((hd₁ i j k).mono (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) i j k)).add
        ((hd₂ i j k).mono (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) i j k))
    · intro i j k w hw
      exact (norm_add_le _ _).trans (add_le_add
        (hb₁ i j k w (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) i j k hw))
        (hb₂ i j k w (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) i j k hw)))
    · intro i j k l z h1 h2 h3 t1 t2 t3 t4
      have e1 := hc₁ i j k l z h1 h2 h3
        (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) j k l t1)
        (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) i k l t2)
        (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) i j l t3)
        (ft13_tripleTube_mono_def (min_le_left _ _) hR0 (min_le_left _ _) i j k t4)
      have e2 := hc₂ i j k l z h1 h2 h3
        (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) j k l t1)
        (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) i k l t2)
        (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) i j l t3)
        (ft13_tripleTube_mono_def (min_le_right _ _) hR0 (min_le_right _ _) i j k t4)
      change (h₁ j k l _ + h₂ j k l _) - (h₁ i k l _ + h₂ i k l _) + (h₁ i j l _ + h₂ i j l _) -
          k5Multiplier k l _ * (h₁ i j k _ + h₂ i j k _) = 0
      linear_combination e1 + e2
  smul_mem' := by
    rintro c h ⟨R, δ, M, hR, hδ, hM, hd, hb, hc⟩
    refine ⟨R, δ, ‖c‖ * M, hR, hδ, mul_nonneg (norm_nonneg c) hM,
      fun i j k => (hd i j k).const_mul c, ?_, ?_⟩
    · intro i j k w hw
      change ‖c * h i j k w‖ ≤ ‖c‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb i j k w hw) (norm_nonneg c)
    · intro i j k l z h1 h2 h3 t1 t2 t3 t4
      have e := hc i j k l z h1 h2 h3 t1 t2 t3 t4
      change c * h j k l _ - c * h i k l _ + c * h i j l _ -
          k5Multiplier k l _ * (c * h i j k _) = 0
      linear_combination c * e

/-- Fixed radius-free submodule of K5 1-cochains vanishing on `ft13OverlapTube δ r j i` for some
`1 < r` and `0 < δ`. -/
def ft13GermZero : Submodule ℂ (K5Chart → K5Chart → P9Pt → ℂ) where
  carrier := {b | ∃ r δ : ℝ, 1 < r ∧ 0 < δ ∧
    ∀ i j : K5Chart, ∀ w ∈ ft13OverlapTube δ r j i, b i j w = 0}
  zero_mem' := ⟨2, 1, by norm_num, zero_lt_one, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro b₁ b₂ ⟨r₁, δ₁, hr₁, hδ₁, h₁⟩ ⟨r₂, δ₂, hr₂, hδ₂, h₂⟩
    have hrmin : 1 < min r₁ r₂ := lt_min hr₁ hr₂
    have hr0 : 0 < min r₁ r₂ := zero_lt_one.trans hrmin
    refine ⟨min r₁ r₂, min δ₁ δ₂, hrmin, lt_min hδ₁ hδ₂, fun i j w hw => ?_⟩
    change b₁ i j w + b₂ i j w = 0
    rw [h₁ i j w (ft13_overlapTube_mono_def (min_le_left _ _) hr0 (min_le_left _ _) j i hw),
      h₂ i j w (ft13_overlapTube_mono_def (min_le_right _ _) hr0 (min_le_right _ _) j i hw),
      add_zero]
  smul_mem' := by
    rintro c b ⟨r, δ, hr, hδ, hb⟩
    refine ⟨r, δ, hr, hδ, fun i j w hw => ?_⟩
    change c * b i j w = 0
    rw [hb i j w hw, mul_zero]

/-- A `ℂ`-linear right inverse to the quotient map `V → V ⧸ ft13GermZero`. -/
def ft13GermSection :
    ((K5Chart → K5Chart → P9Pt → ℂ) ⧸ ft13GermZero) →ₗ[ℂ]
      (K5Chart → K5Chart → P9Pt → ℂ) := by
  let G := ft13GermZero
  let C := Classical.choose G.exists_isCompl
  have hC : IsCompl G C := Classical.choose_spec G.exists_isCompl
  let qC : C →ₗ[ℂ] ((K5Chart → K5Chart → P9Pt → ℂ) ⧸ G) := (Submodule.mkQ G).comp C.subtype
  have hbij : Function.Bijective qC := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hsub : x.1 - y.1 ∈ G :=
        (Submodule.Quotient.eq (p := G)).mp (by simpa [qC] using hxy)
      have hmem : x.1 - y.1 ∈ G ⊓ C := ⟨hsub, C.sub_mem x.2 y.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · intro q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective G q
      have hv : v ∈ G ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨g, hg, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨⟨c, hc⟩, ?_⟩
      change Submodule.Quotient.mk c = Submodule.Quotient.mk (g + c)
      rw [Submodule.Quotient.eq]
      have : c - (g + c) = -g := by abel
      rw [this]
      exact G.neg_mem hg
  exact C.subtype.comp (LinearEquiv.ofBijective qC hbij).symm.toLinearMap

/-- Canonical outer angular radius chosen for `h ∈ ft13RepairSubspace`. -/
def ft13ChosenR (h : ft13RepairSubspace) : ℝ := Classical.choose h.2

/-- Canonical middle contour radius `(1 + R)/2` for `h ∈ ft13RepairSubspace`. -/
def ft13ChosenS (h : ft13RepairSubspace) : ℝ := (1 + ft13ChosenR h) / 2

/-- Canonical inner contour radius `(1 + s)/2` for `h ∈ ft13RepairSubspace`. -/
def ft13ChosenInner (h : ft13RepairSubspace) : ℝ := (1 + ft13ChosenS h) / 2

/-- Bare underlying function of the radius-free C.1 repair operator on `ft13RepairSubspace`
(proved `ℂ`-linear in `T_5_ft13_repair_op_v1`). -/
def ft13RepairOpFun (h : ft13RepairSubspace) : K5Chart → K5Chart → P9Pt → ℂ :=
  ft13GermSection (Submodule.mkQ ft13GermZero (ft13RepairRaw (ft13ChosenInner h) (ft13ChosenS h) h.1))

/-! ## FT12 repair extension and defect helpers -/

/-- Alias of `Sec5StepRepair`. -/
abbrev FT12StepRepair {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  Sec5StepRepair P a p previous O

/-- A linear repair `K` on a subspace `W` of 3-cochains, extended by zero on a chosen
complement of `W`. -/
def ft12ExtendRepair (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) :
    (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ) :=
  K ∘ₗ Submodule.projectionOnto W (Classical.choose W.exists_isCompl)
    (Classical.choose_spec W.exists_isCompl)

/-- Bare function version of `ft12ExtendRepair` (definitionally equal to `⇑(ft12ExtendRepair W K)`
whenever `⇑K = F`). -/
def ft12ExtendRepairFun (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (F : W → (K5Chart → K5Chart → P9Pt → ℂ)) :
    (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → (K5Chart → K5Chart → P9Pt → ℂ) :=
  fun r => F (Submodule.projectionOnto W (Classical.choose W.exists_isCompl)
    (Classical.choose_spec W.exists_isCompl) r)

/-- `P` with the extended repair. -/
def ft12WithRepair (P : GenerationPresentation)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) : GenerationPresentation :=
  { P with repair := ft12ExtendRepair W K }

/-- The defect read from the point maps of `U` at the target point `z = φ_{ik}(x)`. -/
def ft12DefectOf {N : ℕ} (U : GenerationStage (N + 1)) :
    K5Chart → K5Chart → K5Chart → P9Pt → ℂ :=
  fun i j k z =>
    -k5Alpha z (fun q =>
      jetCoeff (N + 1)
        (generationPointComp (N + 1) (U.point j k) (U.point i j) (k5Transition k i z) q -
          U.point i k (k5Transition k i z) q) (N + 1))

/-! ## Unified concrete generation presentation `ft14MainPresentation` (`P_main`, `R_guard = 3`) -/

/-- The unified concrete generation presentation `P_main`:
* registered flat chart geometry `fixedFlatGenerationPresentation`,
* radius-free linear repair `ft12ExtendRepairFun ft13RepairSubspace ft13RepairOpFun`,
* guarded Appendix C.1 lift correction at guard radius `R = 3`. -/
def ft14MainPresentation : GenerationPresentation :=
  appendixCGuardedC1Presentation
    { fixedFlatGenerationPresentation (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0) with
      repair := ft12ExtendRepairFun ft13RepairSubspace ft13RepairOpFun }
    (by
      intro k i p hp
      have hp' : p.IsHomogeneous k := hp
      refine ⟨?_, fun hk => ?_⟩
      · show pderiv i p ∈ d5Hom (k - 1)
        rw [p.as_sum, map_sum]
        refine Submodule.sum_mem _ fun d hd => ?_
        have hdeg : d.degree = k := by
          by_contra h
          exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
        rw [pderiv_monomial]
        rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
        · rw [h0, Nat.cast_zero, mul_zero, map_zero]
          exact Submodule.zero_mem _
        · show IsHomogeneous _ (k - 1)
          refine isHomogeneous_monomial _ ?_
          have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
          have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single] at h
          omega
      · subst hk
        have hc : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous Index).mpr hp')
        show pderiv i p = 0
        rw [hc, pderiv_C]) 3

end ProjectiveTwistorEinsteinGerms.Cards

end
