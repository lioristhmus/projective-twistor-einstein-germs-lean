module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_optical_frame_v6

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/-- Proposition 8.1, lines 1519–1567. Simultaneous comparison with one
common family S, in particular the traced generated representative of
Theorem 2.4. The independent targets may have different atlases. All
lifts use the same saturated source calibration in each fibre. On moving
open images of a common parent the maps between targets are jointly
holomorphic on homogeneous coordinates, satisfy the triangle identity
and have the indicated actual contact-affine representatives as germs.
On these same patches choose the original affine lifts and read the clock
jointly. Every regular graph in the indicated open incidence neighborhood
gives jointly analytic initialized optical columns, Wronskian, affine
evaluations, actual Taylor restrictions and transition along every leg.
The graph argument is a joint parametrization. The symplectic frame
and the auxiliary graph matrix are only used in the tested fibre.
Each evaluation also works for the restriction of a branch already
selected on a neighboring patch, by its value and square equation. -/
def T_8_1_shared_optical_pencils_v6 : Prop :=
  ∀ {ι A : Type} [Fintype ι] [Fintype A] {κ : A → Type} [∀ e, Fintype (κ e)]
    {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι) (T : ∀ e, GenerationParam k → RayTuple (κ e)),
    IsIndependentRayFamilyV4 Ω L S → (∀ e, IsIndependentRayFamilyV4 Ω L (T e)) →
    (∀ p ∈ Ω, ∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) →
    (∀ e, ∀ p ∈ Ω, ∀ a b z i, r4Sees (T e p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (T e w.1.1) i (r4Chart (T e) a b i w)) ((p,0),z)) →
    (∀ e, ∀ q ∈ Ω, (∃ h : RayHom ι (κ e), IsRayComparisonT (S q) (T e q) h) ∨
      ∃ g g', RayRecoversT (S q) g ∧ RayRecoversT (T e q) g' ∧
        germPlusRecord (L q) g = germPlusRecord (L q) g' ∧
        germMinusRecord (L q) g = germMinusRecord (L q) g') →
    let patch := fun (a b : Bool) (o : GenerationParam k × R4Z) (r : ℝ) =>
      let p := o.1
      let z := o.2
      ∃ (ρ : ℝ) (i : ι) (c b' : A → Bool) (j : ∀ e, κ e)
        (f : A → R4Base k → MPt) (F : A → R4Base k × R4Z → R4Z)
        (K K' : A → GenerationParam k × R4Y → R4Y)
        (d u : A → GenerationParam k × R4Y → ℂ) (τ : R4Base k × R4Z → ℂ),
      let y := fun q => r4Coord (S q) 0 a b z i
      let l := (p,y p)
      let M := fun e (x : GenerationParam k × R4Y) => (x.1,K e x)
      let N := fun e (x : GenerationParam k × R4Y) => (x.1,K' e x)
      let D := ball l ρ
      let E := fun e => M e '' D
      let G := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
        (M e v.1,((d e v.1)⁻¹ * v.2.1 + u e v.1 * v.2.2,v.2.2))
      let H := fun e (v : (GenerationParam k × R4Y) × R4Z) =>
        (N e v.1,(d e (N e v.1) * (v.2.1 - u e (N e v.1) * v.2.2),v.2.2))
      let C := fun e t => G t ∘ H e
      let B := fun e t => M t ∘ N e
      let m := fun e t x => d t (N e x) * (d e (N e x))⁻¹
      let s := fun e t x => u t (N e x) - (d t (N e x))⁻¹ * d e (N e x) * u e (N e x)
      r < ρ ∧ r4Sees (S p) 0 a b z i ∧
      AnalyticOnNhd ℂ τ (ball ((p,0),z) r) ∧
      (∀ e, IsOpen (E e) ∧ M e l ∈ E e ∧ AnalyticOnNhd ℂ (f e) (ball (p,0) r) ∧
        (∀ x ∈ D, AnalyticAt ℂ (M e) x ∧ AnalyticAt ℂ (d e) x ∧
          AnalyticAt ℂ (u e) x ∧ r < ‖d e x‖ ∧ N e (M e x) = x ∧
          ∀ v, AnalyticAt ℂ (G e) (x,v) ∧ H e (G e (x,v)) = (x,v)) ∧
        ∀ x ∈ E e, AnalyticAt ℂ (N e) x ∧ N e x ∈ D ∧ M e (N e x) = x ∧
          ∀ v, AnalyticAt ℂ (H e) (x,v) ∧ G e (H e (x,v)) = (x,v)) ∧
      (∀ e t g, ∀ x ∈ E e, B e t x ∈ E t ∧ AnalyticAt ℂ (B e t) x ∧
        AnalyticAt ℂ (m e t) x ∧ AnalyticAt ℂ (s e t) x ∧ m e t x ≠ 0 ∧
        B t g (B e t x) = B e g x ∧
        m e g x = m t g (B e t x) * m e t x ∧
        s e g x = (m t g (B e t x))⁻¹ * s e t x + s t g (B e t x) ∧
        ∀ v, AnalyticAt ℂ (C e t) (x,v) ∧
          C e t (x,v) = (B e t x,((m e t x)⁻¹ * v.1 + s e t x * v.2,v.2)) ∧
          C e e (x,v) = (x,v) ∧ C t e (C e t (x,v)) = (x,v) ∧
          C t g (C e t (x,v)) = C e g (x,v)) ∧
      (∀ v ∈ ball ((p,(0 : MPt)),z) r,
        let x := (v.1.1,r4Chart S a b i v)
        r4Sees (S v.1.1) v.1.2 a b v.2 i ∧ x ∈ D ∧
        ∀ e, r4Sees (T e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e) ∧
          AnalyticAt ℂ (F e) v ∧
          K e x = r4Coord (T e v.1.1) (f e v.1) (c e) (b' e) (F e v) (j e)) ∧
      ∀ q ∈ ball p r, q ∈ Ω ∧ (q,y q) ∈ D ∧
        ∃ V R, ∃ (W : ∀ e, κ e → Set R4Y) (U : ∀ e, κ e → R4Y → R4V)
          (h : ∀ e, RayHom ι (κ e)) (P : A → P81SourceComparison),
          IsContactDualTranslation (S q) V R ∧
          (∀ e, IsRayComparisonT (S q) (T e q) (h e) ∧
            (h e).1 =ᶠ[𝓝 (0 : MPt)] (fun x => f e (q,x)) ∧
            IsContactDualTranslation (T e q) (W e) (U e) ∧
            (P e).IsContactAffine (r4Alpha (S q) i) (r4Alpha (T e q) (j e)) ∧
            ∃ i' j' X Y Z, IsCalibratedChartTransition (S q) V R i i' X ∧
              IsProp81ChartComparison (S q) (T e q) V R (W e) (U e) (h e) i' j' Y ∧
              IsCalibratedChartTransition (T e q) (W e) (U e) (j e) j' Z ∧
              P e = (X.comp Y).comp Z.inverse) ∧
          (∀ᶠ w in 𝓝 (y q), (q,w) ∈ D ∧
            ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
              (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w) ∧
              ∀ t, let A' := (P e).inverse.comp (P t)
                   let x := M e (q,w)
                   x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                   A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x
            ) ∧
          ∃ (C : CalibratedAffineTuple ι) (g : MetricField)
            (D : ∀ e, CalibratedAffineTuple (κ e)) (g' : A → MetricField)
            (N : Set (MPt × R4Z)),
            IsCalibratedAffineObject (L q) C ∧ RayRecoversT (S q) g ∧
            CalibratedAffineRecovers C g ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
            (∀ e, IsCalibratedAffineObject (L q) (D e) ∧
              RayRecoversT (T e q) (g' e) ∧ CalibratedAffineRecovers (D e) (g' e) ∧
              IsFixedMarkIsometryVia (h e).1 g (g' e)) ∧
            IsOpen N ∧ ((0 : MPt),z) ∈ N ∧
            ∀ v ∈ N,
              let w := r4Coord (S q) v.1 a b v.2 i
              r4Sees (S q) v.1 a b v.2 i ∧
              C.tau v.1 a b v.2 i = τ ((q,v.1),v.2) ∧
              ∀ (γ : GenerationParam k × ℂ → MPt) (ζ : GenerationParam k × ℂ → R4Z)
                (t : ℂ) E E' O G,
              let o := (q,t)
              let γq := fun t => γ (q,t)
              let ζq := fun t => ζ (q,t)
              AnalyticAt ℂ γ o → AnalyticAt ℂ ζ o → (γ o,ζ o) = v → t ∈ O →
              IsTangentSkyGraph C.O C.phi C.alpha C.Q i w a b γq ζq E E' O G →
              let T₀ := fun x : GenerationParam k × ℂ => τ ((x.1,γ x),ζ x)
              let Y := fun m => (m,r4Coord (S m) (γ (m,t)) a b (ζ (m,t)) i)
              let d₀ := fun e => d e ∘ Y
              let u₀ := fun e => u e ∘ Y
              let T₁ := fun e (x : GenerationParam k × ℂ) => (d₀ e x.1)⁻¹ * T₀ x + u₀ e x.1
              AnalyticAt ℂ T₀ o ∧ opticalDtV6 T₀ o ≠ 0 ∧
              (∃ b₀ : ℂ, b₀ ^ 2 * opticalDtV6 T₀ o = 1) ∧
              (opticalDtV6 T₀ o = 1 → C.e0 ^ 2 * opticalDtV6 T₀ o = 1) ∧
              (∃ b : A → ℂ, ∀ e, b e ^ 2 = d₀ e q) ∧
              ∀ b₀ : ℂ, b₀ ^ 2 * opticalDtV6 T₀ o = 1 →
              ∃ σ : GenerationParam k × ℂ → ℂ, σ o = b₀ ∧
                (∀ᶠ m in 𝓝 o, IsJointOpticalFrameV6 T₀ σ m) ∧
                (∀ {B : Type} [TopologicalSpace B] (p : B) (f : B → GenerationParam k × ℂ) (s : B → ℂ),
                  ContinuousAt f p → f p = o → ContinuousAt s p → s p = star b₀ →
                  (∀ᶠ b in 𝓝 p, s b ^ 2 * star (opticalDtV6 T₀ (f b)) = 1) →
                  s =ᶠ[𝓝 p] fun b => star (σ (f b))) ∧
                (∀ l : ℂ → ℂ, ContinuousAt l t → l t = b₀ →
                  (∀ᶠ x in 𝓝 t, l x ^ 2 * opticalDtV6 T₀ (q,x) = 1) →
                  l =ᶠ[𝓝 t] (fun x => σ (q,x)) ∧ ∀ᶠ t' in 𝓝 t,
                  let s := l
                  let c := fun x => s x * T₀ (q,x)
                  C.tau (γq t') a b (ζq t') i = T₀ (q,t') ∧
                  iteratedDeriv 2 s t' + opticalPotential G t' * s t' = 0 ∧
                  iteratedDeriv 2 c t' + opticalPotential G t' * c t' = 0 ∧
                  ∀ e,
                    let τ' := T₁ e (q,t')
                    let W' := K e (q,w)
                    let X := fun x : R4Z => x.2 • r4Y (S q) i w + x.1 • R i w
                    let Z := fun x : R4Z => x.2 • r4Y (T e q) (j e) W' + x.1 • U e (j e) W'
                    let Xs := X (c t',s t')
                    let Ys := Z (s t' * τ',s t')
                    (∃ l n ξ, r4Sees (T e q) ((h e).1 (γq t')) l n ξ (j e) ∧
                      r4Coord (T e q) ((h e).1 (γq t')) l n ξ (j e) = W' ∧
                      AtlasInChart (D e).O ((D e).Q ((h e).1 (γq t')) l n ξ) (j e) ∧
                      (D e).tau ((h e).1 (γq t')) l n ξ (j e) = τ') ∧
                    ∃ i' j' P' B Q,
                      IsCalibratedChartTransition (S q) V R i i' P' ∧
                      IsProp81ChartComparison (S q) (T e q) V R (W e) (U e) (h e) i' j' B ∧
                      IsCalibratedChartTransition (T e q) (W e) (U e) (j e) j' Q ∧
                      P e = (P'.comp B).comp Q.inverse ∧
                      let J := (r4G (T e q) (j e) j' W')⁻¹ *
                        ((h e).2.2.2.2.2 i' j' (P'.ray w) * r4G (S q) i i' w)
                      J.mulVec Xs = Ys ∧ J⁻¹.mulVec Ys = Xs ∧
                      bundleForm (r4H (S q) i w) (r4I (S q) i w) Xs = s t' ∧
                      bundleForm (r4H (T e q) (j e) W') (r4I (T e q) (j e) W') Ys = s t' ∧
                      (s t')⁻¹ • Xs = X (T₀ (q,t'),1) ∧ (s t')⁻¹ • Ys = Z (τ',1) ∧
                      J.mulVec ((s t')⁻¹ • Xs) = (s t')⁻¹ • Ys ∧
                      bundleForm (r4H (S q) i w) (r4I (S q) i w) ((s t')⁻¹ • Xs) = 1 ∧
                      bundleForm (r4H (T e q) (j e) W') (r4I (T e q) (j e) W') ((s t')⁻¹ • Ys) = 1) ∧
                ∀ b : A → ℂ, (∀ e, b e ^ 2 = d₀ e q) →
                ∃ r₀ : A → GenerationParam k → ℂ, (∀ e, r₀ e q = b e) ∧
                ∀ᶠ m in 𝓝 o, ∀ e,
                  let σ' := fun x : GenerationParam k × ℂ => r₀ e x.1 * σ x
                  AnalyticAt ℂ (r₀ e) m.1 ∧ r₀ e m.1 ≠ 0 ∧ r₀ e m.1 ^ 2 = d₀ e m.1 ∧
                  IsJointOpticalFrameV6 (T₁ e) σ' m ∧
                  d₀ e m.1 * opticalDtV6 (T₁ e) m = opticalDtV6 T₀ m ∧
                  σ' m * T₁ e m = (r₀ e m.1)⁻¹ * (σ m * T₀ m) +
                    (r₀ e m.1 * u₀ e m.1) * σ m ∧
                  ∀ f g, (r₀ f m.1 / r₀ e m.1) * σ' m = r₀ f m.1 * σ m ∧
                    r₀ g m.1 / r₀ e m.1 = r₀ g m.1 / r₀ f m.1 * (r₀ f m.1 / r₀ e m.1)
    ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ Ω → IsCompact Z →
      let C := P ×ˢ Z
      ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
        (∀ x ∈ C, ∃ v ∈ s, ball x δ ⊆ ball v.val (r v)) ∧
        ∀ v ∈ s, δ < r v ∧ patch a b v.val (r v)

end ProjectiveTwistorEinsteinGerms.Cards
end
