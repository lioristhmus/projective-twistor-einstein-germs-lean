module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

abbrev RawCentralBilinear := Fin 4 → ℂ

/-- The coefficient order is (1,u,v,uv) in the north chart.
Inversion in a factor exchanges its constant and degree-one coefficients. -/
def rawBilinearIndex (a b : Bool) : Fin 4 → Fin 4 :=
  if a then (if b then ![3,2,1,0] else ![1,0,3,2]) else
    (if b then ![2,3,0,1] else id)

def rawBilinearRechart (a b : Bool) : RawCentralBilinear →ₗ[ℂ] RawCentralBilinear where
  toFun v := fun j => v (rawBilinearIndex a b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawBilinearValue (a b : Bool) (v : RawCentralBilinear) (z : ℂ × ℂ) : ℂ :=
  let d := rawBilinearRechart a b v
  d 0 + d 1 * z.1 + d 2 * z.2 + d 3 * (z.1 * z.2)

/-- The polynomial jet records the value and the two actual angular derivatives. -/
def rawBilinearJet (a b : Bool) (z : ℂ × ℂ) : RawCentralBilinear →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v :=
    let d := rawBilinearRechart a b v
    ![rawBilinearValue a b v z, d 1 + d 3 * z.2, d 2 + d 3 * z.1]
  map_add' v w := by
    have value : rawBilinearValue a b (v+w) z = rawBilinearValue a b v z + rawBilinearValue a b w z := by
      simp only [rawBilinearValue,map_add,Pi.add_apply]
      ring
    have slope (i : Fin 4) (x : ℂ) :
        (rawBilinearRechart a b (v+w)) i + (rawBilinearRechart a b (v+w)) 3 * x =
          ((rawBilinearRechart a b v) i + (rawBilinearRechart a b v) 3 * x) +
          ((rawBilinearRechart a b w) i + (rawBilinearRechart a b w) 3 * x) := by
      simp only [map_add,Pi.add_apply]
      ring
    funext j
    fin_cases j
    · exact value
    · exact slope 1 z.2
    · exact slope 2 z.1
  map_smul' k v := by
    have value : rawBilinearValue a b (k • v) z = k * rawBilinearValue a b v z := by
      simp only [rawBilinearValue,map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    have slope (i : Fin 4) (x : ℂ) :
        (rawBilinearRechart a b (k • v)) i + (rawBilinearRechart a b (k • v)) 3 * x =
          k * ((rawBilinearRechart a b v) i + (rawBilinearRechart a b v) 3 * x) := by
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    funext j
    fin_cases j
    · exact value
    · exact slope 1 z.2
    · exact slope 2 z.1

/-- The global coefficient vector of ((u-z_1)(v-z_2)) in chart ((a,b)). -/
def rawBilinearKernelGen (a b : Bool) (z : ℂ × ℂ) : RawCentralBilinear :=
  rawBilinearRechart a b ![z.1 * z.2,-z.2,-z.1,1]

def rawBilinearLeading (a b : Bool) (v : RawCentralBilinear) : ℂ :=
  rawBilinearRechart a b v 3

def rawCentralOrientation (a b : Bool) : ℂ :=
  (if a then -1 else 1) * (if b then -1 else 1)

/-- Polarization of the determinant in the marked coefficient coordinates.
On the unflipped kernel generator it reads the unscaled contact value. -/
def rawCentralPolar (v w : RawCentralBilinear) : ℂ :=
  v 0 * w 3 + v 3 * w 0 - v 1 * w 2 - v 2 * w 1

abbrev RawCentralContactValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → ℂ

/-- A specified polarization, retained as a choice in all central constructions. -/
structure RawCentralPolarization {ι : Type} (seed : RawCentralContactSeed ι) where
  mu : RawCentralContactValues ι
  frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) mu
  unit : SkyNowhereZero seed.O seed.sky mu

def RawCentralContactSeed.IsContactH0 {ι : Type} (seed : RawCentralContactSeed ι)
    (l : RawCentralContactValues ι) : Prop :=
  (∀ a b z A, ¬ AtlasInChart seed.O (seed.sky a b z) A → l a b z A = 0) ∧
    IsSkyLineSection seed.O seed.phi seed.c seed.sky 0 0 l

def RawCentralPolarization.contactValue {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (v : RawCentralBilinear) (a b : Bool) (z : ℂ × ℂ) (A : ι) : ℂ := by
  classical
  exact if AtlasInChart seed.O (seed.sky a b z) A then pol.mu a b z A * rawBilinearValue a b v z else 0

theorem RawCentralPolarization.contactValue_of {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (v : RawCentralBilinear) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    pol.contactValue v a b z A = pol.mu a b z A * rawBilinearValue a b v z :=
  ite_eq_left vis

theorem RawCentralPolarization.contactValue_off {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (v : RawCentralBilinear) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (absent : ¬ AtlasInChart seed.O (seed.sky a b z) A) :
    pol.contactValue v a b z A = 0 :=
  ite_eq_right absent

def RawCentralPolarization.contactMap {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : RawCentralBilinear →ₗ[ℂ] RawCentralContactValues ι where
  toFun := pol.contactValue
  map_add' v w := by
    funext a b z A
    change pol.contactValue (v+w) a b z A = pol.contactValue v a b z A + pol.contactValue w a b z A
    by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
    · have e : rawBilinearValue a b (v+w) z = rawBilinearValue a b v z + rawBilinearValue a b w z :=
        congrFun ((rawBilinearJet a b z).map_add v w) 0
      rw [pol.contactValue_of (v+w) vis,pol.contactValue_of v vis,pol.contactValue_of w vis,e,mul_add]
    · rw [pol.contactValue_off (v+w) vis,pol.contactValue_off v vis,pol.contactValue_off w vis,add_zero]
  map_smul' k v := by
    funext a b z A
    change pol.contactValue (k • v) a b z A = k * pol.contactValue v a b z A
    by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
    · have e : rawBilinearValue a b (k • v) z = k * rawBilinearValue a b v z :=
        congrFun (map_smul (rawBilinearJet a b z) k v) 0
      rw [pol.contactValue_of (k • v) vis,pol.contactValue_of v vis,e]
      ring
    · rw [pol.contactValue_off (k • v) vis,pol.contactValue_off v vis,mul_zero]

abbrev RawCentralPolarization.contactH0 {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) :=
  LinearMap.range pol.contactMap

abbrev RawCentralDensityValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → RawCentralBilinear

/-- Sections of the kernel line tensored with the actual contact line. The
kernel is a subspace of the constant coefficient space of global sections.
Only the contact frame changes when the ambient chart changes. -/
def RawCentralContactSeed.IsDensityH0 {ι : Type} (seed : RawCentralContactSeed ι)
    (s : RawCentralDensityValues ι) : Prop :=
  (∀ a b z A, ¬ AtlasInChart seed.O (seed.sky a b z) A → s a b z A = 0) ∧
  IsSkyVecSection seed.O seed.phi
    (fun A B y => seed.c A B y • (1 : Matrix (Fin 4) (Fin 4) ℂ)) seed.sky 0 0 s ∧
  ∀ a b z A, AtlasInChart seed.O (seed.sky a b z) A → rawBilinearJet a b z (s a b z A) = 0

/-- The two signs compensate the change of the normalized kernel generator
when a projective coordinate is inverted. -/
def RawCentralPolarization.densityFactor {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι) : ℂ :=
  rawCentralOrientation a b * pol.mu a b z A

def RawCentralPolarization.densityFrame {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) (a b : Bool) (z : ℂ × ℂ) (A : ι) : RawCentralBilinear := by
  classical
  exact if AtlasInChart seed.O (seed.sky a b z) A then
    pol.densityFactor a b z A • rawBilinearKernelGen a b z else 0

def RawCentralPolarization.densityMap {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) : ℂ →ₗ[ℂ] RawCentralDensityValues ι where
  toFun := fun c => c • pol.densityFrame
  map_add' x y := add_smul x y _
  map_smul' x y := (smul_smul x y _).symm

abbrev RawCentralPolarization.densityH0 {ι : Type} {seed : RawCentralContactSeed ι}
    (pol : RawCentralPolarization seed) :=
  LinearMap.range pol.densityMap

end ProjectiveTwistorEinsteinGerms.Cards
