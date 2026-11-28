module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_data
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definition 2.2, reconstruction: `𝒯 = p_* q^* 𝒱`, its connection `D`, `X`, `θ`

The reconstructed bundle is not formed as a direct image. It is read in a holomorphic
family of frames: for `x` near the mark, six sections `E x k` of `𝒱|_{Q_x}`, independent
at every point of `Q_x`, depending holomorphically on `(x, z)`. In such a frame:
* `D = d + A` with `A x l k : T_x M → ℂ` linear; the defining property of `D` is that its
  parallel transport along the `q`-fibers is the evaluation identification: for every
  tangent vector `(v, w)` of `F` killed by `dq`, `D_{(v,w)} E_k = Σ_l A(v)_{lk} E_l`;
* `I|_{Q_x} = Σ ι_k E_k`; `X = Σ ξ_k E_k` is the section lying in `𝒜` at every point;
* `Hm x k l = H(E_k, E_l)` (constant along `Q_x`);
* `θ(v) = D_v X = ∂_v ξ + A(v) ξ`, the curvature `F^D(v, w) = ∂_v A(w) - ∂_w A(v) + [A(v), A(w)]`,
  the `H`-orthogonal projection onto `W_scr = (ℂ I + ℂ X)^⊥` (Gram matrix of `(I, X)` is
  `[[-Λ/3, 1], [1, 0]]`).

`IsRayFrame` collects the frame conditions; the existence of such a frame is the
existence form of the reconstruction (Grauert's base change is used only to prove it,
in Proposition 4.3).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- `θ(v) = D_v X = ∂_v ξ + A(v) ξ` in the frame. -/
def rayTheta (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ))
    (x v : MPt) : Fin 6 → ℂ :=
  fun l => fderiv ℂ ξ x v l + ∑ k, A x l k v * ξ x k

/-- The curvature `F^D(v, w)` of `D = d + A` in the frame, as a matrix. -/
def rayCurv (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (x v w : MPt) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l k =>
    fderiv ℂ (fun y => A y l k) x v w - fderiv ℂ (fun y => A y l k) x w v +
      ∑ m, (A x l m v * A x m k w - A x l m w * A x m k v)

/-- The `H`-orthogonal projection onto `W_scr = (ℂ I + ℂ X)^⊥`:
`u - H(X,u) I - (H(I,u) + (Λ/3) H(X,u)) X`. -/
def rayProj (Λ : ℂ) (Hm : Matrix (Fin 6) (Fin 6) ℂ) (ιI ξ u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  u - bundleForm Hm ξ u • ιI - (bundleForm Hm ιI u + (Λ / 3) * bundleForm Hm ξ u) • ξ

/-- The recovered metric `g(e_a, e_b) = H(θ(e_a), θ(e_b))` in the marked coordinates. -/
def rayMetric (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt) :
    Matrix FixedTangent.Index FixedTangent.Index ℂ :=
  Matrix.of fun a b =>
    bundleForm (Hm x) (rayTheta A ξ x (Pi.single a 1)) (rayTheta A ξ x (Pi.single b 1))

/-- The frame conditions of the reconstruction at the parameter `x`. -/
def IsRayFrameAt {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt) : Prop :=
  (∀ k, IsSkyVecSection O φ G (Q x) 0 0 (E x k)) ∧
  DifferentiableAt ℂ ξ x ∧ (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) ∧
  ∀ a b z i, AtlasInChart O (Q x a b z) i →
    LinearIndependent ℂ (fun k => E x k a b z i) ∧
    (∀ k, DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => E y.1 k a b y.2 i) (x, z)) ∧
    I i (atlasCoord φ (Q x a b z) i) = ∑ k, ιI x k • E x k a b z i ∧
    (∃ t : ℂ, ∑ k, ξ x k • E x k a b z i =
      Y i (atlasCoord φ (Q x a b z) i) + t • T i (atlasCoord φ (Q x a b z) i)) ∧
    (∀ k l, Hm x k l = bundleForm (H i (atlasCoord φ (Q x a b z) i)) (E x k a b z i)
      (E x l a b z i)) ∧
    (∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x, z) (v, w) = 0 →
      ∀ k, fderiv ℂ (fun y : MPt × (ℂ × ℂ) => E y.1 k a b y.2 i) (x, z) (v, w) =
        ∑ l, A x l k v • E x l a b z i)

/-- Regular-normal at `x`: `θ` is injective into `W_scr`, `F^D X = 0`, and the Ricci
contraction of the projected middle curvature vanishes. -/
def IsRegularNormalAt (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt) : Prop :=
  Function.Injective (rayTheta A ξ x) ∧
  (∀ v, bundleForm (Hm x) (ιI x) (rayTheta A ξ x v) = 0 ∧
    bundleForm (Hm x) (ξ x) (rayTheta A ξ x v) = 0) ∧
  (∀ v w, (rayCurv A x v w).mulVec (ξ x) = 0) ∧
  (∀ w u : MPt, ∃ L : Matrix FixedTangent.Index FixedTangent.Index ℂ,
    (∀ v, rayTheta A ξ x (L.mulVec v) =
      rayProj Λ (Hm x) (ιI x) (ξ x) ((rayCurv A x v w).mulVec (rayTheta A ξ x u))) ∧
    L.trace = 0)

end ProjectiveTwistorEinsteinGerms.Cards
