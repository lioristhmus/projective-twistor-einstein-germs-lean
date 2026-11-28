module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The explicit potential of Lemma C.1 (proof of Lemma C.1, manuscript 2956–3014)

`T = S − ½ (tr S) η`. Initial data at `t = 0`: the Poisson series
`f = −2ε Σ_j (−1)^j I_1^{2j+2} (∂_2² + ∂_3²)^j T_00(0, y)`
(`eq:gg-linear-source-poisson-series`), `A_ij = δ_ij f`, `A_00 = A_0i = 0`, and `B` from
`eq:gg-linear-source-compatible-data` (symmetric; `B_21 = B_12`, `B_31 = B_13`,
`B_i0 = B_0i`). The trace-reversed potential `h̄` is the sum of the homogeneous-data series
`t^{2j} (−εΔ_y)^j A / (2j)!`, `t^{2j+1} (−εΔ_y)^j B / (2j+1)!` and the source series
`−2ε Σ_{l,j} t^{l+2j+2} / (l+2j+2)! (−εΔ_y)^j ∂_t^l T(0, y)`
(`eq:gg-linear-source-wave-series`). The potential is `G S = h̄ − ½ (tr h̄) η`.

`I_1 g (y) = ∫_0^{y^1} g(…, s, …) ds` is computed along the straight segment from
`y^1 = 0`. Spatial data are functions on `ℂ^4` evaluated at time `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Replace the time coordinate `x^0` by `t`. -/
def c1AtTime (t : ℂ) (x : C1Pt) : C1Pt := Function.update x 0 t

/-- Restriction to the slice `t = 0`, as a function on `ℂ^4` independent of `x^0`. -/
def c1Slice (g : C1Pt → ℂ) : C1Pt → ℂ := fun x => g (c1AtTime 0 x)

/-- Integration in `y^1` from `0` along the straight segment. -/
def c1I1 (g : C1Pt → ℂ) : C1Pt → ℂ :=
  fun x => ∫ s in (0 : ℝ)..1, x 1 * g (Function.update x 1 ((s : ℂ) * x 1))

/-- The tangential Laplacian `∂_2² + ∂_3²`. -/
def c1LapTan (g : C1Pt → ℂ) : C1Pt → ℂ := fun x => c1D 2 (c1D 2 g) x + c1D 3 (c1D 3 g) x

/-- The spatial Laplacian `Δ_y = ∂_1² + ∂_2² + ∂_3²`. -/
def c1LapSpace (g : C1Pt → ℂ) : C1Pt → ℂ := fun x => c1D 1 (c1D 1 g) x + c1LapTan g x

/-- The operator `−εΔ_y`. -/
def c1WaveStep (ε : ℂ) (g : C1Pt → ℂ) : C1Pt → ℂ := fun x => -ε * c1LapSpace g x

/-- The Poisson series `f` for the constraint `Δ_y f = −2ε T_00(0, y)`. -/
def c1PoissonF (ε : ℂ) (T : C1Field) : C1Pt → ℂ :=
  fun x => -2 * ε * ∑' j : ℕ,
    (-1 : ℂ) ^ j * (c1I1^[2 * j + 2] (c1LapTan^[j] (c1Slice (c1Comp T 0 0)))) x

/-- `B_12 = 2 ∫_0^{y^1} T_02(0, s, y^2, y^3) ds`. -/
def c1DataB12 (T : C1Field) : C1Pt → ℂ := fun x => 2 * c1I1 (c1Slice (c1Comp T 0 2)) x

/-- `B_13 = 2 ∫_0^{y^1} T_03(0, s, y^2, y^3) ds`. -/
def c1DataB13 (T : C1Field) : C1Pt → ℂ := fun x => 2 * c1I1 (c1Slice (c1Comp T 0 3)) x

/-- `B_11 = ∫_0^{y^1} (2T_01 − ∂_2 B_12 − ∂_3 B_13)(0, s, y^2, y^3) ds`. -/
def c1DataB11 (T : C1Field) : C1Pt → ℂ :=
  c1I1 (fun x => 2 * c1Slice (c1Comp T 0 1) x - c1D 2 (c1DataB12 T) x
    - c1D 3 (c1DataB13 T) x)

/-- Initial value `A`: `A_ij = δ_ij f`, `A_00 = A_0i = A_i0 = 0`. -/
def c1DataA (ε : ℂ) (T : C1Field) : C1Field :=
  fun x a b => if a = b ∧ a ≠ 0 then c1PoissonF ε T x else 0

/-- Initial velocity `B` (symmetric). -/
def c1DataB (ε : ℂ) (T : C1Field) : C1Field := fun x a b =>
  if a = 0 ∧ b = 0 then 0
  else if a = 0 then -ε * c1D b (c1PoissonF ε T) x
  else if b = 0 then -ε * c1D a (c1PoissonF ε T) x
  else if a = 1 ∧ b = 1 then c1DataB11 T x
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then c1DataB12 T x
  else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then c1DataB13 T x
  else 0

/-- The trace-reversed potential `h̄`: homogeneous-data series plus source series. -/
def c1HBar (ε : ℂ) (T : C1Field) : C1Field := fun x a b =>
  (∑' j : ℕ,
      ((x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataA ε T) a b)) (c1AtTime 0 x)
        + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
          ((c1WaveStep ε)^[j] (c1Comp (c1DataB ε T) a b)) (c1AtTime 0 x)))
  + -2 * ε * ∑' p : ℕ × ℕ,
      (x 0) ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
        ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] (c1Comp T a b)))) (c1AtTime 0 x)

/-- The fixed potential `G S = h̄ − ½ (tr h̄) η` with `T = S − ½ (tr S) η`. -/
def c1Potential (ε : ℂ) (S : C1Field) : C1Field :=
  c1TraceReverse ε (c1HBar ε (c1TraceReverse ε S))

end ProjectiveTwistorEinsteinGerms.Cards
