module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicRepresentationTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicBilinearTransport

open FiniteAtomicMass AtomicMassTransfer AtomicRepresentationTransport
open scoped BigOperators

universe u v w x y z s

variable {ι : Type u} {κ : Type v} {τ : Type w}
variable {M : Type x} {N : Type y} {P : Type z} {Z : Type s}
variable [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]
variable [AddCommMonoid P] [Module ℂ P] [AddCommMonoid Z] [Module ℂ Z]

def secondAt (F : M →ₗ[ℂ] N →ₗ[ℂ] Z) (y : N) : M →ₗ[ℂ] Z where
  toFun x := F x y
  map_add' x x' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c x := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Literal finite atom-pair substitution. Equal target atom labels are
merged by the SAME Finsupp operations used in the original atomic mass. -/
def pairTransport (R : ι → κ → τ →₀ ℂ) (c : ι →₀ ℂ) (d : κ →₀ ℂ) : τ →₀ ℂ :=
  transport (fun i => transport (R i) d) c

theorem coefficientMass_pair_le (R : ι → κ → τ →₀ ℂ) (C : ℝ)
    (hR : ∀ i j, coefficientMass (R i j) ≤ C) (c : ι →₀ ℂ) (d : κ →₀ ℂ) :
    coefficientMass (pairTransport R c d) ≤ (C * coefficientMass d) * coefficientMass c := by
  exact coefficientMass_transport_le _ _
    (fun i => coefficientMass_transport_le (R i) C (hR i) d) c

theorem eval_pair (V : ι → M) (W : κ → N) (T : τ → P) (R : ι → κ → τ →₀ ℂ)
    (E : P →ₗ[ℂ] Z) (F : M →ₗ[ℂ] N →ₗ[ℂ] Z)
    (hR : ∀ i j, E (synthesis T (R i j)) = F (V i) (W j))
    (c : ι →₀ ℂ) (d : κ →₀ ℂ) :
    E (synthesis T (pairTransport R c d)) = F (synthesis V c) (synthesis W d) := by
  have hi (i : ι) : E (synthesis T (transport (R i) d)) = F (V i) (synthesis W d) :=
    eval_transport W T (R i) E (F (V i)) (hR i) d
  exact eval_transport V T (fun i => transport (R i) d) E
    (secondAt F (synthesis W d)) hi c

/-- Pass BOTH original defining infima. The premise is an exact finite
representation for every actual atom pair, not a bound on an assumed
composition map or an independently supplied target-existence field. -/
theorem mass_bilinear_of_eval {α : Type*} (V : ι → M) (W : κ → N) (T : τ → P)
    (R : ι → κ → τ →₀ ℂ) (E : α → P →ₗ[ℂ] Z)
    (F : α → M →ₗ[ℂ] N →ₗ[ℂ] Z)
    (hsep : ∀ x y : P, (∀ a, E a x = E a y) → x = y)
    (hR : ∀ a i j, E a (synthesis T (R i j)) = F a (V i) (W j))
    (C : ℝ) (hC : 0 ≤ C) (hcost : ∀ i j, coefficientMass (R i j) ≤ C)
    (x : atomSpan V) (y : atomSpan W) (z : atomSpan T)
    (hxy : ∀ a, E a z.val = F a x.val y.val) :
    mass T z ≤ C * mass V x * mass W y := by
  have hfinite (c : ι →₀ ℂ) (hc : synthesis V c = x.val)
      (d : κ →₀ ℂ) (hd : synthesis W d = y.val) :
      mass T z ≤ (C * coefficientMass d) * coefficientMass c := by
    have ht : synthesis T (pairTransport R c d) = z.val := by
      apply hsep
      intro a
      calc
        _ = F a (synthesis V c) (synthesis W d) := eval_pair V W T R (E a) (F a) (hR a) c d
        _ = F a x.val y.val := by rw [hc, hd]
        _ = E a z.val := (hxy a).symm
    exact (mass_le_representation T z (pairTransport R c d) ht).trans
      (coefficientMass_pair_le R C hcost c d)
  apply le_mul_mass_of_representations W y _ (C * mass V x)
    (mul_nonneg hC (mass_nonneg V x))
  intro d hd
  have hb := le_mul_mass_of_representations V x (mass T z) (C * coefficientMass d)
    (mul_nonneg hC (coefficientMass_nonneg d)) (fun c hc => hfinite c hc d hd)
  calc
    _ ≤ (C * coefficientMass d) * mass V x := hb
    _ = (C * mass V x) * coefficientMass d := by ring

/-- The actual target coefficient and its mass bound are derived by
synthesizing finite pair representations and separating all observations. -/
theorem exists_bilinear_transfer {α : Type*} (V : ι → M) (W : κ → N) (T : τ → P)
    (R : ι → κ → τ →₀ ℂ) (E : α → P →ₗ[ℂ] Z)
    (F : α → M →ₗ[ℂ] N →ₗ[ℂ] Z)
    (hsep : ∀ x y : P, (∀ a, E a x = E a y) → x = y)
    (hR : ∀ a i j, E a (synthesis T (R i j)) = F a (V i) (W j))
    (C : ℝ) (hC : 0 ≤ C) (hcost : ∀ i j, coefficientMass (R i j) ≤ C)
    (x : atomSpan V) (y : atomSpan W) :
    ∃ z : atomSpan T, (∀ a, E a z.val = F a x.val y.val) ∧
      mass T z ≤ C * mass V x * mass W y := by
  obtain ⟨_, c, hc, _⟩ := costs_nonempty V x
  obtain ⟨_, d, hd, _⟩ := costs_nonempty W y
  let z : atomSpan T := spanSynthesis T (pairTransport R c d)
  have hxy : ∀ a, E a z.val = F a x.val y.val := by
    intro a
    exact (eval_pair V W T R (E a) (F a) (hR a) c d).trans (by rw [hc, hd])
  exact ⟨z, hxy, mass_bilinear_of_eval V W T R E F hsep hR C hC hcost x y z hxy⟩

end ProjectiveTwistorEinsteinGerms.AtomicBilinearTransport
end
