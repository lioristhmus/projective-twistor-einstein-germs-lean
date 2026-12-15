module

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
and have the indicated actual contact-affine representatives as germs. -/
def T_8_1_shared_ray_pencils_v5 : Prop :=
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
        (d u : A → GenerationParam k × R4Y → ℂ),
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
          ∀ᶠ w in 𝓝 (y q), (q,w) ∈ D ∧
            ∀ e, w ∈ (P e).ray.source ∧ (P e).ray w = K e (q,w) ∧
              (P e).unit w = d e (q,w) ∧ (P e).shift w = u e (q,w) ∧
              ∀ t, let A' := (P e).inverse.comp (P t)
                   let x := M e (q,w)
                   x.2 ∈ A'.ray.source ∧ A'.ray x.2 = (B e t x).2 ∧
                   A'.unit x.2 = m e t x ∧ A'.shift x.2 = s e t x
    ∀ (P : Set (GenerationParam k)) (Z : Set R4Z), IsCompact P → P ⊆ Ω → IsCompact Z →
      let C := P ×ˢ Z
      ∃ δ : ℝ, 0 < δ ∧ ∀ a b, ∃ (s : Finset C) (r : C → ℝ),
        (∀ x ∈ C, ∃ v ∈ s, ball x δ ⊆ ball v.val (r v)) ∧
        ∀ v ∈ s, δ < r v ∧ patch a b v.val (r v)

end ProjectiveTwistorEinsteinGerms.Cards
end
