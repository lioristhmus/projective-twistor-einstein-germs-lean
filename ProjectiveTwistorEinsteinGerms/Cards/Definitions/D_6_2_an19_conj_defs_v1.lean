module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import Mathlib.Analysis.Analytic.Basic

/-!
# Chart conjugation and sky-relabeling definitions for ray objects (Section 6.2, version 1)

* `AN19Conj`, `an19O`, `an19Phi`, `an19Pt`, `an19Q`;
* `an19G`, `an19H`, `an19W`, `an19Ray`;
* `an16Flip`, `an16FlipRay`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240–1242, L1274.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The hypotheses on a chart conjugation `M_i : V_i → U_i` with left inverse `J_i`. -/
structure AN19Conj {ι : Type} (U V : ι → Set (Fin 5 → ℂ))
    (M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) : Prop where
  isOpen : ∀ i, IsOpen (V i)
  into : ∀ i, MapsTo (M i) (V i) (U i)
  fwd : ∀ i, ∀ z ∈ V i, AnalyticAt ℂ (M i) z
  inv : ∀ i, ∀ z ∈ V i, AnalyticAt ℂ (J i) (M i z)
  left : ∀ i, ∀ z ∈ V i, J i (M i z) = z

/-- The conjugated overlaps. -/
def an19O {ι : Type} (V : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (M : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    ι → ι → Set (Fin 5 → ℂ) :=
  fun i j => {z | z ∈ V i ∧ M i z ∈ O i j ∧ φ i j (M i z) ∈ M j '' V j}

/-- The conjugated transitions `J_j ∘ φ_ij ∘ M_i`. -/
def an19Phi {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
  fun i j z => J j (φ i j (M i z))

/-- An old atlas point read in the conjugated atlas. -/
def an19Pt {ι : Type} (J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (p : ι × (Fin 5 → ℂ)) :
    ι × (Fin 5 → ℂ) :=
  (p.1, J p.1 p.2)

/-- The conjugated skies. -/
def an19Q {ι : Type} (J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) :
    MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
  fun x a b u => an19Pt J (Q x a b u)

/-- Bundle transitions read through the conjugation. -/
def an19G {ι : Type} {r : ℕ} (M : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin r) (Fin r) ℂ) :
    ι → ι → (Fin 5 → ℂ) → Matrix (Fin r) (Fin r) ℂ :=
  fun i j z => G i j (M i z)

/-- A chartwise matrix read through the conjugation. -/
def an19H {ι : Type} (M : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ :=
  fun i z => H i (M i z)

/-- A chartwise vector read through the conjugation. -/
def an19W {ι : Type} (M : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (I : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) :=
  fun i z => I i (M i z)

/-- The conjugated ray tuple: charts `V`, conjugated overlaps and transitions, the new contact
data `(α', c')`, the skies read through `J`, the bundle data read through `M`. -/
def an19Ray {ι : Type} (V : ι → Set (Fin 5 → ℂ)) (M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c' : ι → ι → (Fin 5 → ℂ) → ℂ)
    (S : RayTuple ι) : RayTuple ι :=
  match S with
  | (_, O, φ, _, _, Q, G, H, I, Y, T) =>
    (V, an19O V O φ M, an19Phi φ M J, α', c', an19Q J Q, an19G M G, an19H M H, an19W M I,
      an19W M Y, an19W M T)

/-- The relabelled incidence `Q x (!a) (!b) (-u)`. -/
def an16Flip {ι : Type} (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) :
    MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ) :=
  fun x a b u => Q x (!a) (!b) (-u)

/-- The relabelled ray tuple. -/
def an16FlipRay {ι : Type} (S : RayTuple ι) : RayTuple ι :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) => (U, O, φ, α, c, an16Flip Q, G, H, I, Y, T)

end ProjectiveTwistorEinsteinGerms.Cards
