module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- On each preassigned object the particular β and its actual θ
give a chartwise descent of the original normal spin transport. The
forms below use the selected tractor. The common disk can depend on
the auxiliary scale. The cocycle, flags and sky trivializations are
chosen independently of that scale. -/
def T_j_6_theta_selected_bundle_v6 : Prop :=
  ∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (Can : J6eCanonicalModelAssignment) (B : J6eObjectBetaEntry Λ O root Can),
    let M := Can Λ B.gE B.hgE
    let C := opToCalibratedAffine O
    let θ := B.data.h_theta
    IsValidJ6eObjectBetaEntry Λ O root Can B →
    IsValidJ6eCanonicalModelData Λ B.gE M →
    let C₁ := opToCalibratedAffine B.data.Q_FO
    B.data.h_Qtheta = h4CompAffHom M.C_can (h4CompAffHom C B.data.h_FO_from θ) M.h_can_to ∧
    B.data.h_beta = h4CompAffHom C₁ B.data.h_FO_to B.data.h_Qtheta ∧
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData B.gE F γ ρ₀ r K Tm ∧
      IsRadialFrameOn B.gE ρ₀ F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ B.gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        let w' := φ i j w
        let κ_i := p1Spinor i.1 (w 3)
        let π_i := p1Spinor i.2 (w 4)
        let κ_j := p1Spinor j.1 (w' 3)
        let π_j := p1Spinor j.2 (w' 4)
        (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = hitSpeed F γ Tm e φ i j w ∧
          (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
          Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
          (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
        j3PullbackTwoForm (T_LT i j w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6) ∧
        ∀ v : MPt,
          j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
            (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
          (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
      (∀ x : Point, ‖x‖ < r / 5 →
        let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
          let br := skyBranch F γ Tm r x (a, b) z
          P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2
        let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
        let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
        (∀ a b : Bool, ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let br := skyBranch F γ Tm r x (a, b) z
          let w := br.1
          let s_x := br.2.1
          let κ_w := p1Spinor a (w 3)
          let π_w := p1Spinor b (w 4)
          let μ := i3SolderMat (nullDir (a, b) z)
          (Ex a b z).det = 1 ∧
          ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0 ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((Ex a b z)⁻¹).transpose ''
              (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
          ℓ_x a b z ∈ j2FlagLine π_w ∧
          α_x a b z ∈ j2FlagAnnLine κ_w ∧
          j3PullbackTwoForm (Ex a b z) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (Ex a b z) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6) ∧
          (∀ v : MPt, j2FlagLinePairing (ℓ_x a b z) (α_x a b z) v =
            s_x * rayKodModel κ_w π_w v) ∧
          ∀ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            Module.finrank ℂ (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) = 2 ∧
            (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ : Set (Fin 4 → ℂ)) =
              (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (Ex a b z)
                (j4PencilMat μ c₁ c₂))) : Set (Fin 4 → ℂ)) ∧
            j2FlagLine π_w ≤ j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ∧
            j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ≤ j2FlagHyperplane κ_w) ∧
        (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
          P1P1Same a b z a' b' z' →
          let w := (skyBranch F γ Tm r x (a, b) z).1
          w ∈ O_hit (a, b) (a', b') ∧
          T_LT (a, b) (a', b') w * Ex a b z = Ex a' b' z' ∧
          ∀ (μ : Matrix (Fin 2) (Fin 2) ℂ) (c₁ c₂ : ℂ),
            Submodule.map (Matrix.toLin' (T_LT (a, b) (a', b') w))
              (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) =
              j6TransportedPencilPlane (Ex a' b' z') μ c₁ c₂) ∧
        (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (false, b) z).1
          (T_LT (false, b) (true, b) w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
          Matrix.vecMul (α_x false b z) (T_LT (false, b) (true, b) w)⁻¹ =
            z.1 • α_x true b (z.1⁻¹, z.2)) ∧
        (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (a, false) z).1
          (T_LT (a, false) (a, true) w).mulVec (ℓ_x a false z) =
            z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
          Matrix.vecMul (α_x a false z) (T_LT (a, false) (a, true) w)⁻¹ =
            α_x a true (z.1, z.2⁻¹))) ∧
      ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = O.e0 →
      let Φ := j2SelectedCovV6 B.gE ω
      ∃ d : ℝ, 0 < d ∧ d ≤ r ∧
        (∀ (i : Bool × Bool) w, w ∈ canonChart d i →
          let x := hitBase i w
          let k := canonDir F i w
          let D := Metric.ball (0 : ℂ) (2 * d)
          let Γ := fun t => j2RegularLTConnV6 B.gE F (γ x k t) (deriv (γ x k) t)
          Φ x = i3InfinityCov (Λ / 6) ∧
          J2IsRayMatrixODEOn D Γ (P_LT x k) ∧
          (∀ H, J2IsRayMatrixODEOn D Γ H → Set.EqOn H (P_LT x k) D) ∧
          ∀ t ∈ D, (P_LT x k t).det = 1 ∧
            Φ (γ x k t) = j3PullbackTwoForm (P_LT x k t) (Φ x)) ∧
        let Y := fun (i : ι) (j : M.κ_can) (y : Fin 5 → ℂ) =>
          atlasCoord M.C_can.phi (θ.f (i,y)) j
        ∃ (l : M.κ_can ≃ Bool × Bool) (V : ι → M.κ_can → Set (Fin 5 → ℂ)),
          (∀ i j, IsOpen (V i j) ∧ V i j ⊆ θ.Vsrc i ∧
            DifferentiableOn ℂ (Y i j) (V i j) ∧
            ∀ y ∈ V i j, Y i j y ∈ canonChart r (l j) ∧ Y i j y ∈ canonChart d (l j)) ∧
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
            ∃ i j y, AtlasSame C.O C.phi (C.Q x a b z) (i,y) ∧ y ∈ V i j ∧
              ∃ a' b' z', AtlasSame M.S_can.2.1 M.C_can.phi (j,Y i j y)
                (M.C_can.Q x a' b' z')) ∧
          let A := fun i j m (y : Fin 5 → ℂ) => T_LT (l j) (l m) (Y i j y)
          (∀ i j k m y w, y ∈ V i j → w ∈ V k m → AtlasSame C.O C.phi (i,y) (k,w) →
            let u := Y i j y
            let v := Y k m w
            let t := hitTime F γ Tm e φ (l j) (l m) u
            AtlasSame O_hit φ (l j,u) (l m,v) ∧
            (∀ a b : Fin 4, DifferentiableAt ℂ (fun z => A i j m z a b) y) ∧
            (A i j m y).det = 1 ∧
            A k m j w * A i j m y = 1 ∧
            t ∈ Metric.ball (0 : ℂ) (2*d) ∧
            A i j m y = P_LT (hitBase (l j) u) (canonDir F (l j) u) t ∧
            Φ (hitBase (l m) v) = j3PullbackTwoForm (A i j m y) (Φ (hitBase (l j) u)) ∧
            (Matrix.toLin' (A i j m y) '' (j2FlagLine (p1Spinor (l j).2 (u 4)) :
              Set (Fin 4 → ℂ)) = (j2FlagLine (p1Spinor (l m).2 (v 4)) : Set (Fin 4 → ℂ))) ∧
            (Matrix.toLin' (A i j m y) '' (j2FlagHyperplane (p1Spinor (l j).1 (u 3)) :
              Set (Fin 4 → ℂ)) = (j2FlagHyperplane (p1Spinor (l m).1 (v 3)) :
                Set (Fin 4 → ℂ)))) ∧
          (∀ i j y, y ∈ V i j → A i j j y = 1) ∧
          ∀ i j k m n s y w z, y ∈ V i j → w ∈ V k m → z ∈ V n s →
            AtlasSame C.O C.phi (i,y) (k,w) → AtlasSame C.O C.phi (k,w) (n,z) →
            A k m s w * A i j m y = A i j s y

end ProjectiveTwistorEinsteinGerms.Cards

end
