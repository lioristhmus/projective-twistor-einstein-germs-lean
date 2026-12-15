module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The central first-jet kernel and the calibrated density line of the original
polarized contact sky, with evaluation in its original contact frames. -/
def T_d_7_raw_central_density : Prop :=
  ∀ (ι : Type) (seed : RawCentralContactSeed ι) (pol : RawCentralPolarization seed),
    (∀ l : RawCentralContactValues ι, l ∈ pol.contactH0 ↔ seed.IsContactH0 l) ∧
    (∀ s : RawCentralDensityValues ι, s ∈ pol.densityH0 ↔ seed.IsDensityH0 s) ∧
    (∀ v w : RawCentralBilinear, rawCentralPolar v w = rawCentralPolar w v) ∧
    (∀ v : RawCentralBilinear, (∀ w : RawCentralBilinear, rawCentralPolar v w = 0) → v = 0) ∧
    (∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 →
      rawBilinearKernelGen true b (z.1⁻¹, z.2) =
        (-z.1⁻¹) • rawBilinearKernelGen false b z) ∧
    (∀ (a : Bool) (z : ℂ × ℂ), z.2 ≠ 0 →
      rawBilinearKernelGen a true (z.1, z.2⁻¹) =
        (-z.2⁻¹) • rawBilinearKernelGen a false z) ∧
    ∃ (eL : RawCentralBilinear ≃ₗ[ℂ] pol.contactH0) (eB : ℂ ≃ₗ[ℂ] pol.densityH0),
      (∀ v : RawCentralBilinear, (eL v).val = pol.contactValue v) ∧
      (∀ c : ℂ, (eB c).val = c • pol.densityFrame) ∧
      ∀ (a b : Bool) (z : ℂ × ℂ) (A : ι), AtlasInChart seed.O (seed.sky a b z) A →
        Function.Surjective (rawBilinearJet a b z) ∧
        rawBilinearKernelGen a b z ≠ 0 ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔
          v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        (∀ v : RawCentralBilinear, rawBilinearJet a b z v = 0 ↔
          (eL v).val a b z A = 0 ∧
          ∀ t : ℂ × ℂ, fderiv ℂ (fun y => (eL v).val a b y A) z t = 0) ∧
        (eB 1).val a b z A =
          pol.densityFactor a b z A • rawBilinearKernelGen a b z ∧
        ∃ eval : pol.densityH0 ≃ₗ[ℂ] (rawBilinearJet a b z).ker,
          (∀ s : pol.densityH0, (eval s).val = s.val a b z A) ∧
          ∀ (k : (rawBilinearJet a b z).ker) (v : RawCentralBilinear),
            (eval (eB (rawCentralPolar k.val v))).val = (eL v).val a b z A • k.val

end ProjectiveTwistorEinsteinGerms.Cards
