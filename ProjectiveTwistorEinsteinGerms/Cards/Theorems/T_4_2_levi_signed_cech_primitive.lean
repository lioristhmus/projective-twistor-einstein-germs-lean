module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The signed transition of either normalized Levi component on the actual spin
charts has vanishing first Čech cohomology on every open cover of the entire sky.
The primitive retains the sign coming from differentiating the inverted coordinate. -/
def T_4_2_levi_signed_cech_primitive : Prop :=
  ∀ (κ : Type) (r : Bool) (W : κ → SkyOpenPatch),
    (∀ a b z, ∃ i, z ∈ (W i).domain a b) →
    let xweight := fun (t : ℂ) => if r then -t⁻¹ else t
    let yweight := fun (t : ℂ) => if r then t else -t⁻¹
    ∀ F : Bool → Bool → κ → κ → (ℂ × ℂ) → ℂ,
    (∀ a b i j, DifferentiableOn ℂ (F a b i j) ((W i).domain a b ∩ (W j).domain a b)) →
    (∀ a b i j k z, z ∈ (W i).domain a b → z ∈ (W j).domain a b → z ∈ (W k).domain a b →
      F a b i j z + F a b j k z = F a b i k z) →
    (∀ b i j (z : ℂ × ℂ), z.1 ≠ 0 → z ∈ (W i).domain false b → z ∈ (W j).domain false b →
      F false b i j z = xweight z.1 * F true b i j (z.1⁻¹,z.2)) →
    (∀ a i j (z : ℂ × ℂ), z.2 ≠ 0 → z ∈ (W i).domain a false → z ∈ (W j).domain a false →
      F a false i j z = yweight z.2 * F a true i j (z.1,z.2⁻¹)) →
    ∃ d : Bool → Bool → κ → (ℂ × ℂ) → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) ((W i).domain a b)) ∧
      (∀ a b i j z, z ∈ (W i).domain a b → z ∈ (W j).domain a b →
        F a b i j z = d a b j z - d a b i z) ∧
      (∀ b i (z : ℂ × ℂ), z.1 ≠ 0 → z ∈ (W i).domain false b →
        d false b i z = xweight z.1 * d true b i (z.1⁻¹,z.2)) ∧
      ∀ a i (z : ℂ × ℂ), z.2 ≠ 0 → z ∈ (W i).domain a false →
        d a false i z = yweight z.2 * d a true i (z.1,z.2⁻¹)
end ProjectiveTwistorEinsteinGerms.Cards
