module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_recovered_affine_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Every original central sky point has a cut for the same canonical
frame, flow, and transport of the recovered metric. These witnesses give
the target hits and tractor atlas on the indicated domains. The original
affine evaluation is linear in that very clock on the lifted disc. -/
def T_8_1_recovered_affine_clock : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ (g : MetricField), RayRecoversT S g → IsMarkedEinsteinGerm Λ g →
    ∃ (κ : Type) (S' : RayTuple κ), IsRayObjectT Λ S' ∧ IsCanonicalRayOf Λ g S' ∧
      ∃ (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
        (γ : Point → Point → ℂ → Point) (tr : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
        (ρ R r₁ K Tm : ℝ),
        0 < r₁ ∧ 5 * r₁ ≤ R ∧ 3 * R ≤ Tm ∧ R < ρ ∧ 0 < K ∧
        (∀ x : Point, ‖x‖ < ρ →
          (∀ m n, AnalyticAt ℂ (fun y => g y m n) x) ∧
            (∀ m n, g x m n = g x n m) ∧ (g x).det ≠ 0) ∧
        IsRadialFrameOn g R F ∧ IsGeodesicFlowOn g R K Tm γ ∧
        IsTractorTransportOn Λ g R K Tm γ tr ∧
        (∀ d x z, ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F x).mulVec (nullDir d z)‖ < K) ∧
        (∀ x k t, ‖x‖ < R → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ) ∧
        match S, S' with
        | (U,O,φ,α,_,Q,_,_,_,_,_), (U',O',φ',α',c',Q',G',H',I',Y',T') =>
          (∀ j, U' j = canonChart R (lab j)) ∧
          (∀ x : Point, ‖x‖ < r₁ → ∀ (a b : Bool) (z : ℂ × ℂ),
            (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧ ∃ s τ : ℂ, s ≠ 0 ∧
              canonHitAt F γ Tm x
                ((F x).mulVec (nullDir ((p1Normal a z.1).1,(p1Normal b z.2).1)
                  ((p1Normal a z.1).2,(p1Normal b z.2).2)))
                (lab (Q' x a b z).1) (Q' x a b z).2 s τ) ∧
          (∀ i j w w', w ∈ U' i → w' ∈ U' j →
            (AtlasSame O' φ' (i,w) (j,w') ↔ ∃ b τ, canonHitAt F γ Tm
              (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) ∧
          IsCanonicalRayTractorAtlas Λ g lab F γ tr R K Tm U' O' φ' c' G' H' I' Y' T' ∧
          ∀ (a b : Bool) (z₀ : ℂ × ℂ),
            ∃ P : RayIncidencePatch ι κ,
              P.sourceSpin = (a,b) ∧
              IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z₀ ∧
              ∀ (W : Set MPt), W ∈ 𝓝 (0 : MPt) →
                SourceRecoveredAffineClockAt Λ S g F γ Tm lab W P z₀

end ProjectiveTwistorEinsteinGerms.Cards
