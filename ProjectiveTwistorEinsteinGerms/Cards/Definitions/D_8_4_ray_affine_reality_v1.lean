module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

/-!
# Section 8.4 Blocks LR5–LR6 Definitions: Induced Antiholomorphic Reality on Ray Objects and Proposition 8.1 Contact-Affine Comparisons

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports) defining the induced antiholomorphic
conjugation functors of Proposition 8.4 (manuscript §8.4, L1687–1699) on:
1. Holomorphic ray tuples `S : RayTuple ι` (`conjRayTuple`), ray comparisons `h : RayHom ι κ`
   (`conjRayHom`), and contact-dual translation calibrations `(V, Tcal)` (`conjAtlasSets`,
   `conjVecField`);
2. Proposition 8.1 contact-affine chart comparisons `A : P81SourceComparison` (`conjP81Comparison`,
   `conjP81Ray`, `conjAffinePt`), acting by `(z, τ) ↦ (conjVec z, star τ)` on `P81AffineChart`;
3. Involutive ray reality comparisons `IsRayRealityInvolution S h` (fixed-mark comparison
   `h : S → conjRayTuple S` whose base composition with `conjRayHom h` is the identity germ).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Conjugated complex-linear functional on `ℂ^n`: `(conjCLM L) v = star (L (conjVec v))`. -/
def conjCLM {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ k : Fin n, star (L (Pi.single k 1)) • ContinuousLinearMap.proj (R := ℂ) k

/-- Conjugated atlas point `(i, y) ↦ (i, conjVec y)` in `ι × (Fin n → ℂ)`. -/
def conjAtlasPt {ι : Type} {n : ℕ} (p : ι × (Fin n → ℂ)) : ι × (Fin n → ℂ) :=
  (p.1, conjVec p.2)

/-- Conjugated chartwise sets `i ↦ conjVec ⁻¹' V i`. -/
def conjAtlasSets {ι : Type} {n : ℕ} (V : ι → Set (Fin n → ℂ)) : ι → Set (Fin n → ℂ) :=
  fun i => conjVec ⁻¹' V i

/-- Conjugated chartwise vector field `y ↦ conjVec (T i (conjVec y))`. -/
def conjVecField {ι : Type} {n r : ℕ} (T : ι → (Fin n → ℂ) → (Fin r → ℂ)) :
    ι → (Fin n → ℂ) → (Fin r → ℂ) :=
  fun i y => conjVec (T i (conjVec y))

/-- Conjugated angular coordinate on `ℙ¹ × ℙ¹`, swapping the two `ℙ¹` rulings:
`(z₁, z₂) ↦ (star z₂, star z₁)`. -/
def conjAngular (z : ℂ × ℂ) : ℂ × ℂ :=
  (star z.2, star z.1)

/-- Conjugated base map `x ↦ σ (ψ (σ x))` on `MPt`. -/
def conjBaseMap (ψ : MPt → MPt) : MPt → MPt :=
  fun x => LorentzWavePair.sigma (ψ (LorentzWavePair.sigma x))

/-- The antiholomorphic conjugate ray object `conjRayTuple S` of a ray tuple `S : RayTuple ι`:
conjugates the 5D chart atlas, contact form, contact line, rank-6 tractor bundle, quadratic form,
selected section `I`, and affine line `(Y, T)`, while pulling back the sky family by `σ` on `M`
and swapping the two `ℙ¹` rulings `(a, z.1) ↔ (b, z.2)` with complex conjugation. -/
def conjRayTuple {ι : Type} (S : RayTuple ι) : RayTuple ι :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) =>
    (fun i => conjVec ⁻¹' U i,
     fun i j => conjVec ⁻¹' O i j,
     fun i j y => conjVec (φ i j (conjVec y)),
     fun i y => conjCLM (α i (conjVec y)),
     fun i j y => star (c i j (conjVec y)),
     fun x a b z => conjAtlasPt (Q (LorentzWavePair.sigma x) b a (conjAngular z)),
     fun i j y => conjMat (G i j (conjVec y)),
     fun i y => conjMat (H i (conjVec y)),
     fun i y => conjVec (I i (conjVec y)),
     fun i y => conjVec (Y i (conjVec y)),
     fun i y => conjVec (T i (conjVec y)))

/-- The conjugate ray comparison `conjRayHom h : conjRayTuple S₁ → conjRayTuple S₂` of a ray
morphism `h : RayHom ι κ`. -/
def conjRayHom {ι κ : Type} (h : RayHom ι κ) : RayHom ι κ :=
  match h with
  | (ψ, V, V', f, f', B) =>
    (conjBaseMap ψ,
     conjAtlasSets V,
     conjAtlasSets V',
     fun p => conjAtlasPt (f (conjAtlasPt p)),
     fun q => conjAtlasPt (f' (conjAtlasPt q)),
     fun i j y => conjMat (B i j (conjVec y)))

/-- Antiholomorphic conjugation `(z, τ) ↦ (conjVec z, star τ)` on the Proposition 8.1 calibrated
affine chart `P81AffineChart = P81RayChart × ℂ`. -/
def conjAffinePt (p : P81AffineChart) : P81AffineChart :=
  (conjVec p.1, star p.2)

/-- Conjugation of a partial homeomorphism `K` on `P81RayChart` by `conjVec`. -/
def conjP81Ray (K : OpenPartialHomeomorph P81RayChart P81RayChart) :
    OpenPartialHomeomorph P81RayChart P81RayChart where
  toFun z := conjVec (K (conjVec z))
  invFun w := conjVec (K.symm (conjVec w))
  source := conjVec ⁻¹' K.source
  target := conjVec ⁻¹' K.target
  map_source' z hz := by
    change conjVec (conjVec (K (conjVec z))) ∈ K.target
    have hinv : ∀ v : P81RayChart, conjVec (conjVec v) = v := fun v => by
      funext k; exact star_star (v k)
    rw [hinv]
    exact K.map_source hz
  map_target' w hw := by
    change conjVec (conjVec (K.symm (conjVec w))) ∈ K.source
    have hinv : ∀ v : P81RayChart, conjVec (conjVec v) = v := fun v => by
      funext k; exact star_star (v k)
    rw [hinv]
    exact K.map_target hw
  left_inv' z hz := by
    have hinv : ∀ v : P81RayChart, conjVec (conjVec v) = v := fun v => by
      funext k; exact star_star (v k)
    change conjVec (K.symm (conjVec (conjVec (K (conjVec z))))) = z
    rw [hinv, K.left_inv hz, hinv]
  right_inv' w hw := by
    have hinv : ∀ v : P81RayChart, conjVec (conjVec v) = v := fun v => by
      funext k; exact star_star (v k)
    change conjVec (K (conjVec (conjVec (K.symm (conjVec w))))) = w
    rw [hinv, K.right_inv hw, hinv]
  open_source := K.open_source.preimage (continuous_pi fun k => continuous_star.comp (continuous_apply k))
  open_target := K.open_target.preimage (continuous_pi fun k => continuous_star.comp (continuous_apply k))
  continuousOn_toFun := by
    have hc : Continuous (conjVec (N := 5)) := continuous_pi fun k => continuous_star.comp (continuous_apply k)
    exact hc.continuousOn.comp (K.continuousOn.comp hc.continuousOn (fun _ hz => hz)) (fun _ _ => Set.mem_univ _)
  continuousOn_invFun := by
    have hc : Continuous (conjVec (N := 5)) := continuous_pi fun k => continuous_star.comp (continuous_apply k)
    exact hc.continuousOn.comp (K.symm.continuousOn.comp hc.continuousOn (fun _ hw => hw)) (fun _ _ => Set.mem_univ _)

/-- Conjugated Proposition 8.1 contact-affine chart comparison `(K, d, u) ↦ (K̄, d̄, ū)`. -/
def conjP81Comparison (A : P81SourceComparison) : P81SourceComparison where
  ray := conjP81Ray A.ray
  unit z := star (A.unit (conjVec z))
  shift z := star (A.shift (conjVec z))

/-- An involutive ray reality comparison on `S`: a fixed-mark comparison `h : S → conjRayTuple S`
whose conjugate `conjRayHom h : conjRayTuple S → S` is its base inverse germ (`(conjRayHom h).1 ∘ h.1 =ᶠ id`
and `h.1 ∘ (conjRayHom h).1 =ᶠ id`). -/
def IsRayRealityInvolution {ι : Type} (S : RayTuple ι) (h : RayHom ι ι) : Prop :=
  IsRayComparisonT S (conjRayTuple S) h ∧
  IsRayComparisonT (conjRayTuple S) S (conjRayHom h) ∧
  (fun x => (conjRayHom h).1 (h.1 x)) =ᶠ[𝓝 (0 : MPt)] id ∧
  (fun x => h.1 ((conjRayHom h).1 x)) =ᶠ[𝓝 (0 : MPt)] id

end ProjectiveTwistorEinsteinGerms.Cards

end
