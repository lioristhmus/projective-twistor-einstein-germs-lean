module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Theorem J.6d2 Helper Card: Unconditional Real-Lorentz Curved Paired-Cocycle
Instantiation (`T_j_6d2_lorentz_real_paired_cocycle_v1`)

Pure statement card (single registered definition import `D_j_6_simultaneous_diagram_v1`; zero
`T_*`, `C_*`, or `S_*` imports; strictly 1 public declaration) discharging Scope Note #4 (Theorem J.6
Part V.5a) of the proof of Theorem J.6 for ALL `Λ : ℝ` (including
`Λ = 0`, zero division by `Λ`, zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`):

1. Directly from ANY real `Λ : ℝ` (including `Λ = 0`) and ANY Lorentz-real marked Einstein germ
   `IsMarkedEinsteinGerm (Λ : ℂ) g ∧ IsLorentzRealGerm g` (NO assumed paired-frame, paired-flow,
   or paired-transport hypotheses!), constructs radial frame `F`, geodesic flow `γ`, hit-chart
   atlas, and curved Einstein local-twistor transport `P_LT` solving `j6EinsteinLTConn (Λ : ℂ) g F`,
   proves their `LorentzWavePair.sigma`-symmetry, Schwarz-reflected & real-ray Hermitian
   conservation of `P_LT`, and an unconditional `J6CurvedLorentzPairedCocycle O_hit T_LT T_LT
   Prod.swap ι_ray` globally descending `J_LT : (𝒯_{LT,ray})_y → (𝒯_{LT,ray}^*)_{ι(y)}` across
   every hit-chart overlap.
2. Instantiates the same unconditional curved paired cocycle directly from ANY real-analytic
   Lorentzian Einstein germ `IsMarkedRealLorentzEinsteinGerm Λ gR` (on its unique complexification)
   and from ANY record-real marked Einstein germ `IsLorentzRealRecordPair` (on its fixed-mark
   isometric Lorentz-real representative).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem J.6d2 helper card: unconditional real-Lorentz curved paired-cocycle instantiation
for all `Λ : ℝ` (including `Λ = 0`) from Lorentz-real marked Einstein germs, real-analytic
Lorentzian Einstein germs, and record-real marked Einstein germs. -/
def T_j_6d2_lorentz_real_paired_cocycle_v1 : Prop :=
  let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
    fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
  let CurvedLorentzRealPackage : ℝ → MetricField → Prop := fun Λ g =>
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData g F γ ρ₀ r K Tm ∧
      IsRadialFrameOn g ρ₀ F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn (Λ : ℂ) g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov ((Λ : ℂ) / 6)) = i3InfinityCov ((Λ : ℂ) / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra ((Λ : ℂ) / 6)) =
            i3InfinityContra ((Λ : ℂ) / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ y : Point, ‖y‖ < ρ₀ →
        g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) ∧
        F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y)) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
        γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
          LorentzWavePair.sigma (γ x k t) ∧
        (P_LT x k (star t)).conjTranspose * j7HermitianH *
          P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH) ∧
      (∀ (x k : Point) (t : ℝ), ‖x‖ < r → ‖k‖ < K → ‖(t : ℂ)‖ < Tm →
        LorentzWavePair.sigma x = x → LorentzWavePair.sigma k = k →
        (P_LT x k (t : ℂ)).conjTranspose * j7HermitianH * P_LT x k (t : ℂ) = j7HermitianH) ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ι_ray w ∈ O_hit i.swap j.swap ∧
        φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) ∧
        hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = star (hitTime F γ Tm e φ i j w)) ∧
      J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ∀ Z : Fin 4 → ℂ,
          j7AntilinearDual ((T_LT i j w).mulVec Z) =
            Matrix.vecMul (j7AntilinearDual Z) (T_LT i.swap j.swap (ι_ray w))⁻¹ ∧
          j7AntilinearDualComp (j7AntilinearDual Z) = Z)
  (∀ (Λ : ℝ) (g : MetricField),
    IsMarkedEinsteinGerm (Λ : ℂ) g →
    IsLorentzRealGerm g →
    CurvedLorentzRealPackage Λ g) ∧
  (∀ (Λ : ℝ) (gR : RealMetricField),
    IsMarkedRealLorentzEinsteinGerm Λ gR →
    ∃ g : MetricField,
      IsMarkedEinsteinGerm (Λ : ℂ) g ∧
      IsLorentzRealGerm g ∧
      IsComplexificationOf g gR ∧
      CurvedLorentzRealPackage Λ g) ∧
  (∀ (Λ : ℝ) (g : MetricField),
    IsMarkedEinsteinGerm (Λ : ℂ) g →
    IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
    ∃ h : MetricField,
      IsMarkedEinsteinGerm (Λ : ℂ) h ∧
      IsLorentzRealGerm h ∧
      FixedMarkIsometric g h ∧
      FixedMarkIsometric h g ∧
      CurvedLorentzRealPackage Λ h)

end ProjectiveTwistorEinsteinGerms.Cards

end
