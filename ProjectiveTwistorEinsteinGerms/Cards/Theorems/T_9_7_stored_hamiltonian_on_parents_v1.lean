module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped BigOperators

/-- The specified contact parents give the F.4 input-side Hamiltonian
flow for the same stored (A_s) and its inverse. The parents and passive
neighborhood are fixed inputs so that two levels can use one outer parent. -/
def T_9_7_stored_hamiltonian_on_parents_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ (Ω : Set (GenerationParam k)) (p₀ : GenerationParam k),
    IsOpen Ω → p₀ ∈ Ω → Ω ⊆ B.nearby →
    ∀ Rs Re : ℝ, 1 < Rs → 1 < Re → Rs * Re < B.Tc →
    ∀ (i j : K5Chart) (U U' V V' : Set P9Pt),
    IsOpen U → IsOpen U' → IsOpen V → IsOpen V' → U' ⊆ U → V' ⊆ V →
    let R := Rs * Re
    let D := Ω ×ˢ Metric.ball (0 : ℂ) R
    let X := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      storedPoint (B.Y x.1.1 x.1.2) u v x.2
    let c := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      B.Y x.1.1 x.1.2 (.multiplier u v false) x.2
    AnalyticOnNhd ℂ (X i j) (D ×ˢ U) → AnalyticOnNhd ℂ (X j i) (D ×ˢ V) →
    AnalyticOnNhd ℂ (c i j) (D ×ˢ U) → AnalyticOnNhd ℂ (c j i) (D ×ˢ V) →
    (∀ p ∈ Ω,
      EqOn (fun y => X i j ((p, 0), y)) (k5Transition i j) U ∧
      EqOn (fun y => c i j ((p, 0), y)) (k5Multiplier i j) U ∧
      EqOn (fun y => X j i ((p, 0), y)) (k5Transition j i) V ∧
      EqOn (fun y => c j i ((p, 0), y)) (k5Multiplier j i) V) →
    (∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R,
      let S := B.ray p t
      let Read := fun (u v : K5Chart) (G : Set P9Pt) =>
        ∀ z ∈ G,
          let w := X u v ((p, t), z)
          z ∈ S.2.1 u v ∧ S.2.2.1 u v z = w ∧ S.2.2.2.2.1 u v z = c u v ((p, t), z) ∧
          w ∈ S.2.1 v u ∧ X v u ((p, t), w) = z ∧
          c v u ((p, t), w) * c u v ((p, t), z) = 1
      let F := fun z => X i j ((p, t), z)
      let G := fun z => X j i ((p, t), z)
      IsRayObjectT (t * a.label p) S ∧ Read i j U ∧ Read j i V ∧
      MapsTo F U V ∧ MapsTo F U' V' ∧ MapsTo G V' U) →
    let A := fun (u v : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) u v) (B.Y p t (.multiplier u v false))
    let reference := fun (u v : K5Chart) => f1ContactSymplect (k5Transition u v) (k5Multiplier u v)
    let E := ℂ × GenerationParam k
    let Φ := fun (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ := fun (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let ψ := fun (x : ℂ × E × F1PhasePt) => Φ x.1 x.2.1 x.2.2
    let H := fun (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
      ((Φ s μ q).2 r * (fderiv ℂ ψ (s, μ, q) (1, 0, 0)).1 r)
    let T := Metric.ball (0 : ℂ) Rs
    let tube := fun V₀ : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ V₀}
    let U_big := tube U
    let U_tgt := tube U'
    let V_src := tube V'
    let U_src := U_big ∩ (A i j p₀ 0) ⁻¹' V_src
    let M := Metric.ball (0 : ℂ) Re ×ˢ Ω
    f4IsClassicalTubeFlow T M U_src U_tgt U_big H Φ Ψ ∧
    (∀ s ∈ T, ∀ μ ∈ M, ∀ q ∈ U_big,
      H s μ q = ∑ r : Fin 3, (Φ s μ q).2 r * deriv (fun b => (Φ b μ q).1 r) s) ∧
    ∀ s ∈ T, ∀ μ ∈ M,
      let S := B.ray μ.2 (s * μ.1)
      IsRayObjectT ((s * μ.1) * a.label μ.2) S ∧
      (∀ q ∈ U_big, f1PhaseToContact q ∈ S.2.1 i j ∧
        Φ s μ q = reference j i (A i j μ.2 (s * μ.1) q)) ∧
      (∀ q ∈ U_tgt, reference i j (Φ s μ q) = A i j μ.2 (s * μ.1) q) ∧
      (∀ q ∈ V_src, f1PhaseToContact q ∈ S.2.1 j i ∧
        reference j i q ∈ U_src ∧ Ψ s μ (reference j i q) = A j i μ.2 (s * μ.1) q) ∧
      ∀ U₀ : Set P9Pt, MapsTo (fun z => X j i ((μ.2, s * μ.1), z)) V' U₀ →
        MapsTo (Ψ s μ) U_src (tube U₀)

end ProjectiveTwistorEinsteinGerms.Cards

end
