module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPrimitive

/-!
# Proposition 5.9 Block I-D Helper Card: Finite-Jet Algebra, Composition, Implicit Function, and ODE Propagation

Pure statement card (zero `T_*` / `C_*` imports) providing the unified `(N, D)`-jet propagation
toolkit over `k5LocIdeal S U (D + 1)` used across Block I-D Cards D4b, D4c, and D3:

1. **Algebraic closure**: ring operations (`+`, `-`, `*`), scalar inverse, and matrix inverse
   preserve `(N, D)`-jet equality modulo `k5LocIdeal S U (D + 1)` with zero degree loss.
2. **Spatial derivative (`k5PD`)**: tangential `j ∉ S` preserves `(N, D)` with zero degree loss;
   arbitrary `j` preserves `(N, D - 1)`.
3. **Pullback & moving-argument composition**:
   - Fixed-map pullback along an analytic map preserving the zero locus preserves `k5LocIdeal` with
     zero degree loss.
   - Moving-argument composition `(ε, x) ↦ F_k (ε, φ_k (ε, x))` with `φ₁ (0, ·) = φ₂ (0, ·)`
     preserving the zero locus preserves `(N, D - N)`.
4. **Analytic implicit function**: if `F₁ (ε, x, y₁ (ε, x)) = F₂ (ε, x, y₂ (ε, x))` with
   `y₁ (0, ·) = y₂ (0, ·)` and invertible `y`-Jacobian of `F₁ (0, ·)` along `y₁ (0, ·)`, then
   `(N, D)`-jet equality of `F₁, F₂` implies `(N, D - N * (N + 1))`-jet equality of `y₁, y₂`.
5. **Small-time analytic ODE around `t = 0`**: for any analytic ODE `∂_t u_k = W_k (ε, x, t, u_k)`
   with `u₁ (0, ·) = u₂ (0, ·)` on `U × B(0, ρ)`, `(N, D)`-jet equality of initial data at `t = 0`
   and of `W₁, W₂` implies `(N, D - N * (N + 1))`-jet equality of `u₁, u₂` in the joint ideal
   `S_xt = S ∪ {t}`.
6. **Real-segment `[0, 1]` zero-linearization path ODE (Moser flow)**: for `C(Segment, Fin m → ℂ)`
   analytic path families `Φ₁, Φ₂` solving `Φ_k q = constantPath q.2 + moserPrimitiveFrom t₀ (G_k q)`
   where `G_k q s = V_k (q.1, (s : ℂ), Φ_k q s)` with `V₁ (0, (s : ℂ), ·) = 0` and
   `Φ₁ (0, x) = Φ₂ (0, x) = const x`, `(N, D)`-jet equality of `V₁, V₂` implies
   `(N, D - N * (N + 1))`-jet equality of `Φ₁ · s, Φ₂ · s` at every `s : Segment`.
7. **Radial Euler frame ODE**: for `E_k : ℂ × Point → Matrix Index Index ℂ` with `E_k (ε, 0) = 1`
   and `x · ∇ E_k + Γ_k (x, E_k) = 0`, `(N, D)`-jet equality of `Γ₁, Γ₂` at `0` implies
   `(N, D + 1)`-jet equality of `E₁, E₂` at `0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Amplitude AnalyticRadialLift Metric Set
open scoped Topology BigOperators

/-- Block I-D shared propagation engine: algebraic, derivative, composition, implicit-function,
small-time ODE, Banach-path zero-linearization ODE, and radial-Euler ODE finite-jet lemmas. -/
def T_5_9_jet_ode_implicit_prefix_v1 : Prop :=
  let JetIdealEq : ∀ {p : ℕ}, Finset (Fin p) → Set (Fin p → ℂ) → ℕ → ℕ →
      (ℂ × (Fin p → ℂ) → ℂ) → (ℂ × (Fin p → ℂ) → ℂ) → Prop :=
    fun S U N D f₁ f₂ =>
      ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l) ∈ k5LocIdeal S U (D + 1)
  -- (1) Algebraic closure: add, sub, mul, scalar inverse, matrix inverse
  (∀ (p : ℕ) (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (r : ℝ) (N D : ℕ),
      IsOpen U → 0 < r →
      (∀ f₁ f₂ g₁ g₂ : ℂ × (Fin p → ℂ) → ℂ,
        AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U) →
        AnalyticOnNhd ℂ g₁ (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ g₂ (ball 0 r ×ˢ U) →
        JetIdealEq S U N D f₁ f₂ → JetIdealEq S U N D g₁ g₂ →
        JetIdealEq S U N D (fun u => f₁ u + g₁ u) (fun u => f₂ u + g₂ u) ∧
        JetIdealEq S U N D (fun u => f₁ u - g₁ u) (fun u => f₂ u - g₂ u) ∧
        JetIdealEq S U N D (fun u => f₁ u * g₁ u) (fun u => f₂ u * g₂ u)) ∧
      (∀ f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ,
        AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U) →
        (∀ x ∈ U, f₁ (0, x) ≠ 0 ∧ f₁ (0, x) = f₂ (0, x)) →
        JetIdealEq S U N D f₁ f₂ →
        JetIdealEq S U N D (fun u => (f₁ u)⁻¹) (fun u => (f₂ u)⁻¹)) ∧
      (∀ (n : ℕ) (A₁ A₂ : ℂ × (Fin p → ℂ) → Matrix (Fin n) (Fin n) ℂ),
        (∀ a b, AnalyticOnNhd ℂ (fun u => A₁ u a b) (ball 0 r ×ˢ U)) →
        (∀ a b, AnalyticOnNhd ℂ (fun u => A₂ u a b) (ball 0 r ×ˢ U)) →
        (∀ x ∈ U, (A₁ (0, x)).det ≠ 0 ∧ A₁ (0, x) = A₂ (0, x)) →
        (∀ a b, JetIdealEq S U N D (fun u => A₁ u a b) (fun u => A₂ u a b)) →
        ∀ a b, JetIdealEq S U N D (fun u => (A₁ u)⁻¹ a b) (fun u => (A₂ u)⁻¹ a b))) ∧
  -- (2) Spatial partial derivative `k5PD`
  (∀ (p : ℕ) (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (r : ℝ) (N D : ℕ)
      (f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ),
      IsOpen U → 0 < r →
      AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U) →
      JetIdealEq S U N D f₁ f₂ →
      (∀ j : Fin p, j ∉ S →
        JetIdealEq S U N D
          (fun u => k5PD j (fun y => f₁ (u.1, y)) u.2)
          (fun u => k5PD j (fun y => f₂ (u.1, y)) u.2)) ∧
      (1 ≤ D → ∀ j : Fin p,
        JetIdealEq S U N (D - 1)
          (fun u => k5PD j (fun y => f₁ (u.1, y)) u.2)
          (fun u => k5PD j (fun y => f₂ (u.1, y)) u.2))) ∧
  -- (3) Fixed-map pullback & moving-argument composition
  ((∀ (p q : ℕ) (S : Finset (Fin p)) (T : Finset (Fin q))
      (U : Set (Fin p → ℂ)) (V : Set (Fin q → ℂ)) (φ₀ : (Fin p → ℂ) → (Fin q → ℂ))
      (m : ℕ) (f : (Fin q → ℂ) → ℂ),
      IsOpen U → IsOpen V →
      (∀ j, AnalyticOnNhd ℂ (fun x => φ₀ x j) U) →
      MapsTo φ₀ U V →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, φ₀ x j = 0) →
      f ∈ k5LocIdeal T V m →
      (fun x => f (φ₀ x)) ∈ k5LocIdeal S U m) ∧
   (∀ (p q : ℕ) (S : Finset (Fin p)) (T : Finset (Fin q))
      (U : Set (Fin p → ℂ)) (V : Set (Fin q → ℂ)) (r : ℝ) (N D : ℕ)
      (φ₁ φ₂ : ℂ × (Fin p → ℂ) → (Fin q → ℂ)) (F₁ F₂ : ℂ × (Fin q → ℂ) → ℂ),
      IsOpen U → IsOpen V → 0 < r → N ≤ D →
      (∀ j, AnalyticOnNhd ℂ (fun u => φ₁ u j) (ball 0 r ×ˢ U)) →
      (∀ j, AnalyticOnNhd ℂ (fun u => φ₂ u j) (ball 0 r ×ˢ U)) →
      (∀ u ∈ ball 0 r ×ˢ U, φ₁ u ∈ V ∧ φ₂ u ∈ V) →
      (∀ x ∈ U, φ₁ (0, x) = φ₂ (0, x)) →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, φ₁ (0, x) j = 0) →
      (∀ j, JetIdealEq S U N D (fun u => φ₁ u j) (fun u => φ₂ u j)) →
      AnalyticOnNhd ℂ F₁ (ball 0 r ×ˢ V) → AnalyticOnNhd ℂ F₂ (ball 0 r ×ˢ V) →
      JetIdealEq T V N D F₁ F₂ →
      JetIdealEq S U N (D - N) (fun u => F₁ (u.1, φ₁ u)) (fun u => F₂ (u.1, φ₂ u)))) ∧
  -- (4) Analytic implicit function `(N, D)`-jet uniqueness
  (∀ (p m : ℕ) (S : Finset (Fin p)) (T : Finset (Fin (p + m)))
      (U : Set (Fin p → ℂ)) (V : Set (Fin (p + m) → ℂ)) (r : ℝ) (N D : ℕ)
      (F₁ F₂ : ℂ × (Fin (p + m) → ℂ) → (Fin m → ℂ))
      (y₁ y₂ : ℂ × (Fin p → ℂ) → (Fin m → ℂ)),
      IsOpen U → IsOpen V → 0 < r → N * (N + 1) ≤ D →
      (∀ a, AnalyticOnNhd ℂ (fun u => F₁ u a) (ball 0 r ×ˢ V)) →
      (∀ a, AnalyticOnNhd ℂ (fun u => F₂ u a) (ball 0 r ×ˢ V)) →
      (∀ a, JetIdealEq T V N D (fun u => F₁ u a) (fun u => F₂ u a)) →
      (∀ a, AnalyticOnNhd ℂ (fun u => y₁ u a) (ball 0 r ×ˢ U)) →
      (∀ a, AnalyticOnNhd ℂ (fun u => y₂ u a) (ball 0 r ×ˢ U)) →
      (∀ u ∈ ball 0 r ×ˢ U, Fin.append u.2 (y₁ u) ∈ V ∧ Fin.append u.2 (y₂ u) ∈ V) →
      (∀ x ∈ U, y₁ (0, x) = y₂ (0, x)) →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, Fin.append x (y₁ (0, x)) j = 0) →
      (∀ u ∈ ball 0 r ×ˢ U, F₁ (u.1, Fin.append u.2 (y₁ u)) = F₂ (u.1, Fin.append u.2 (y₂ u))) →
      (∀ x ∈ U, (Matrix.of fun (a b : Fin m) =>
        k5PD (Fin.natAdd p b) (fun w => F₁ (0, w) a) (Fin.append x (y₁ (0, x)))).det ≠ 0) →
      ∀ a : Fin m, JetIdealEq S U N (D - N * (N + 1)) (fun u => y₁ u a) (fun u => y₂ u a)) ∧
  -- (5) Small-time analytic ODE around `t = 0` (lexicographic `(l, j)` induction)
  (∀ (p m : ℕ) (S : Finset (Fin p)) (T : Finset (Fin (p + 1 + m)))
      (U : Set (Fin p → ℂ)) (ρ : ℝ) (V : Set (Fin (p + 1 + m) → ℂ)) (r : ℝ) (N D : ℕ)
      (W₁ W₂ : ℂ × (Fin (p + 1 + m) → ℂ) → (Fin m → ℂ))
      (u₁ u₂ : ℂ × (Fin (p + 1) → ℂ) → (Fin m → ℂ)),
      let S_xt : Finset (Fin (p + 1)) :=
        insert (Fin.last p) (S.map ⟨Fin.castSucc, Fin.castSucc_injective p⟩)
      let U_xt : Set (Fin (p + 1) → ℂ) := {w | Fin.init w ∈ U ∧ w (Fin.last p) ∈ ball 0 ρ}
      IsOpen U → 0 < ρ → IsOpen V → 0 < r → N * (N + 1) ≤ D →
      (∀ a, AnalyticOnNhd ℂ (fun q => W₁ q a) (ball 0 r ×ˢ V)) →
      (∀ a, AnalyticOnNhd ℂ (fun q => W₂ q a) (ball 0 r ×ˢ V)) →
      (∀ a, JetIdealEq T V N D (fun q => W₁ q a) (fun q => W₂ q a)) →
      (∀ a, AnalyticOnNhd ℂ (fun q => u₁ q a) (ball 0 r ×ˢ U_xt)) →
      (∀ a, AnalyticOnNhd ℂ (fun q => u₂ q a) (ball 0 r ×ˢ U_xt)) →
      (∀ q ∈ ball 0 r ×ˢ U_xt, Fin.append q.2 (u₁ q) ∈ V ∧ Fin.append q.2 (u₂ q) ∈ V) →
      (∀ w ∈ U_xt, u₁ (0, w) = u₂ (0, w)) →
      (∀ w ∈ U_xt, (∀ i ∈ S_xt, w i = 0) → ∀ j ∈ T, Fin.append w (u₁ (0, w)) j = 0) →
      (∀ a, JetIdealEq S U N D
        (fun q => u₁ (q.1, Fin.snoc q.2 0) a) (fun q => u₂ (q.1, Fin.snoc q.2 0) a)) →
      (∀ q ∈ ball 0 r ×ˢ U_xt, ∀ a,
        k5PD (Fin.last p) (fun w => u₁ (q.1, w) a) q.2 = W₁ (q.1, Fin.append q.2 (u₁ q)) a ∧
        k5PD (Fin.last p) (fun w => u₂ (q.1, w) a) q.2 = W₂ (q.1, Fin.append q.2 (u₂ q)) a) →
      ∀ a : Fin m, JetIdealEq S_xt U_xt N (D - N * (N + 1)) (fun q => u₁ q a) (fun q => u₂ q a)) ∧
  -- (6) Real-segment zero-linearization Banach path ODE (Moser flow)
  (∀ (p : ℕ) (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (V : Set (Fin p → ℂ)) (r : ℝ)
      (N D : ℕ) (t₀ : Segment)
      (V₁ V₂ : ℂ × ℂ × (Fin p → ℂ) → (Fin p → ℂ))
      (Φ₁ Φ₂ : ℂ × (Fin p → ℂ) → C(Segment, Fin p → ℂ)),
      IsOpen U → IsOpen V → 0 < r → N * (N + 1) ≤ D → U ⊆ V →
      (∀ s : Segment, ∀ a,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin p → ℂ) => V₁ (q.1, ((s : ℝ) : ℂ), q.2) a) (ball 0 r ×ˢ V) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin p → ℂ) => V₂ (q.1, ((s : ℝ) : ℂ), q.2) a) (ball 0 r ×ˢ V) ∧
        (∀ y ∈ V, V₁ (0, ((s : ℝ) : ℂ), y) a = 0) ∧
        JetIdealEq S V N D
          (fun q => V₁ (q.1, ((s : ℝ) : ℂ), q.2) a)
          (fun q => V₂ (q.1, ((s : ℝ) : ℂ), q.2) a)) →
      AnalyticOnNhd ℂ Φ₁ (ball 0 r ×ˢ U) → AnalyticOnNhd ℂ Φ₂ (ball 0 r ×ˢ U) →
      (∀ q ∈ ball 0 r ×ˢ U, ∀ s : Segment, Φ₁ q s ∈ V ∧ Φ₂ q s ∈ V) →
      (∀ x ∈ U, Φ₁ (0, x) = ContinuousMap.const Segment x ∧
        Φ₂ (0, x) = ContinuousMap.const Segment x) →
      (∃ G₁ G₂ : ℂ × (Fin p → ℂ) → C(Segment, Fin p → ℂ),
        AnalyticOnNhd ℂ G₁ (ball 0 r ×ˢ U) ∧ AnalyticOnNhd ℂ G₂ (ball 0 r ×ˢ U) ∧
        (∀ q ∈ ball 0 r ×ˢ U, ∀ s : Segment,
          G₁ q s = V₁ (q.1, ((s : ℝ) : ℂ), Φ₁ q s) ∧
          G₂ q s = V₂ (q.1, ((s : ℝ) : ℂ), Φ₂ q s)) ∧
        (∀ q ∈ ball 0 r ×ˢ U,
          Φ₁ q = ContinuousMap.const Segment q.2 +
            (VolterraPrimitive.primitiveCLM (G₁ q) -
              ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₁ q) t₀)) ∧
          Φ₂ q = ContinuousMap.const Segment q.2 +
            (VolterraPrimitive.primitiveCLM (G₂ q) -
              ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₂ q) t₀)))) →
      ∀ s : Segment, ∀ a : Fin p,
        JetIdealEq S U N (D - N * (N + 1)) (fun q => Φ₁ q s a) (fun q => Φ₂ q s a)) ∧
  -- (7) Radial Euler frame ODE at `0` (`E_k (ε, 0) = 1`, `x · ∇ E_k + Γ_k (x, E_k) = 0`)
  (∀ (ρ r : ℝ) (N D : ℕ)
      (Γ₁ Γ₂ : ℂ × (Fin 4 → ℂ) → Fin 4 → Fin 4 → Fin 4 → ℂ)
      (E₁ E₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      0 < ρ → 0 < r →
      (∀ a b m, AnalyticOnNhd ℂ (fun q => Γ₁ q a b m) (ball 0 r ×ˢ ball 0 ρ)) →
      (∀ a b m, AnalyticOnNhd ℂ (fun q => Γ₂ q a b m) (ball 0 r ×ˢ ball 0 ρ)) →
      (∀ a b m, JetIdealEq Finset.univ (ball 0 ρ) N D
        (fun q => Γ₁ q a b m) (fun q => Γ₂ q a b m)) →
      (∀ m k, AnalyticOnNhd ℂ (fun q => E₁ q m k) (ball 0 r ×ˢ ball 0 ρ)) →
      (∀ m k, AnalyticOnNhd ℂ (fun q => E₂ q m k) (ball 0 r ×ˢ ball 0 ρ)) →
      (∀ ε ∈ ball 0 r, E₁ (ε, 0) = 1 ∧ E₂ (ε, 0) = 1) →
      (∀ ε ∈ ball 0 r, ∀ x ∈ ball (0 : Fin 4 → ℂ) ρ, ∀ m k : Fin 4,
        fderiv ℂ (fun y => E₁ (ε, y) m k) x x +
          ∑ a : Fin 4, ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k = 0 ∧
        fderiv ℂ (fun y => E₂ (ε, y) m k) x x +
          ∑ a : Fin 4, ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k = 0) →
      ∀ m k : Fin 4, JetIdealEq Finset.univ (ball 0 ρ) N (D + 1)
        (fun q => E₁ q m k) (fun q => E₂ q m k))

end ProjectiveTwistorEinsteinGerms.Cards

end
