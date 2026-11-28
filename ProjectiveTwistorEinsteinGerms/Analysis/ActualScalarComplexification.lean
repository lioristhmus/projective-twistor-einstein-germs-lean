module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalScalarPDE

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarComplexification

open NormalizedQGroupedCoefficientBounds ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open ActualScalarBivariateCoefficients FormalGeometricInverse ActualOriginalScalarPDE
open scoped BigOperators

abbrev ComplexTimeSeries := PowerSeries ℂ
abbrev ComplexBivariate := PowerSeries ComplexTimeSeries

theorem map_formal_derivative {S T : Type*} [CommSemiring S] [CommSemiring T]
    (phi : S →+* T) (F : PowerSeries S) :
    PowerSeries.map phi (PowerSeries.derivative F) = PowerSeries.derivative (PowerSeries.map phi F) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map,coeff_derivative_nsmul,map_nsmul]

/-- Formal inverse transport uses the actual unit identity,not analytic convergence. -/
theorem map_geometricInverse {S T : Type*} [CommRing S] [CommRing T]
    (phi : S →+* T) (g : PowerSeries S) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map phi (geometricInverse g) = geometricInverse (PowerSeries.map phi g) := by
  have hm : PowerSeries.constantCoeff (PowerSeries.map phi g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hg,map_zero]
  have h := congrArg (PowerSeries.map phi) (geometricInverse_mul g hg)
  rw [map_mul,map_sub,map_one] at h
  calc
    _ = PowerSeries.map phi (geometricInverse g)*1 := (mul_one _).symm
    _ = PowerSeries.map phi (geometricInverse g)*
        ((1-PowerSeries.map phi g)*geometricInverse (PowerSeries.map phi g)) := by
      rw [mul_geometricInverse _ hm]
    _ = (PowerSeries.map phi (geometricInverse g)*(1-PowerSeries.map phi g))*
        geometricInverse (PowerSeries.map phi g) := by rw [mul_assoc]
    _ = _ := by rw [h,one_mul]

def complexify : Bivariate →+* ComplexBivariate :=
  PowerSeries.map (PowerSeries.map Complex.ofRealHom)

def complexSeries (f : ℕ → ℕ → ℝ) : ComplexBivariate := complexify (series f)

def complexCoeff (F : ComplexBivariate) (r k : ℕ) : ℂ :=
  PowerSeries.coeff k (PowerSeries.coeff r F)

theorem coeff_complexify (F : Bivariate) (r k : ℕ) :
    complexCoeff (complexify F) r k = (doubleCoeff F r k : ℂ) := by
  simp only [complexCoeff,complexify,PowerSeries.coeff_map,doubleCoeff,Complex.ofRealHom_eq_coe]

theorem coeff_complexSeries (f : ℕ → ℕ → ℝ) (r k : ℕ) :
    complexCoeff (complexSeries f) r k = (f k r : ℂ) := by
  rw [complexSeries,coeff_complexify,doubleCoeff_series]

def complexTimeDerivative (F : ComplexBivariate) : ComplexBivariate :=
  PowerSeries.mk (fun r => PowerSeries.derivative (PowerSeries.coeff r F))

def complexEuler (F : ComplexBivariate) : ComplexBivariate := PowerSeries.X*PowerSeries.derivative F

theorem complexify_spatialDerivative (F : Bivariate) :
    complexify (PowerSeries.derivative F) = PowerSeries.derivative (complexify F) :=
  map_formal_derivative _ F

theorem complexify_timeDerivative (F : Bivariate) :
    complexify (timeDerivative F) = complexTimeDerivative (complexify F) := by
  apply PowerSeries.ext
  intro r
  simp only [complexify,timeDerivative,complexTimeDerivative,PowerSeries.coeff_map,
    PowerSeries.coeff_mk,map_formal_derivative]

theorem complexify_X : complexify (PowerSeries.X : Bivariate) = PowerSeries.X := PowerSeries.map_X _

theorem complexify_constant (a : ℝ) :
    complexify (PowerSeries.C (PowerSeries.C a)) = PowerSeries.C (PowerSeries.C (a : ℂ)) := by
  simp only [complexify,PowerSeries.map_C,Complex.ofRealHom_eq_coe]

theorem complexify_euler (F : Bivariate) : complexify (euler F) = complexEuler (complexify F) := by
  unfold euler complexEuler
  rw [map_mul,complexify_X,complexify_spatialDerivative]

def complexKernel (b : ℝ) (F : ComplexBivariate) : ComplexBivariate :=
  PowerSeries.C (PowerSeries.C (b : ℂ))*PowerSeries.X^2*F

def complexNumerator (a : ℝ) (F : ComplexBivariate) : ComplexBivariate :=
  PowerSeries.C (PowerSeries.C (a : ℂ))*PowerSeries.X*F^2

def complexV (a b : ℝ) (F : ComplexBivariate) : ComplexBivariate :=
  complexNumerator a F*geometricInverse (complexKernel b F)

theorem complexify_kernel (b : ℝ) (f : ℕ → ℕ → ℝ) :
    complexify (kernel b f) = complexKernel b (complexSeries f) := by
  simp only [kernel,complexKernel,map_mul,map_pow,complexify_constant,complexify_X,complexSeries]

theorem complexify_numerator (a : ℝ) (f : ℕ → ℕ → ℝ) :
    complexify (numerator a f) = complexNumerator a (complexSeries f) := by
  simp only [numerator,complexNumerator,map_mul,map_pow,complexify_constant,complexify_X,complexSeries]

theorem complexify_V (a b : ℝ) (f : ℕ → ℕ → ℝ) :
    complexify (rationalV a b f) = complexV a b (complexSeries f) := by
  unfold rationalV complexV
  have hi := map_geometricInverse (PowerSeries.map Complex.ofRealHom) _ (kernel_constantCoeff b f)
  change complexify (geometricInverse (kernel b f)) = geometricInverse (complexify (kernel b f)) at hi
  rw [map_mul,complexify_numerator,hi,complexify_kernel]

/-- The original formal scalar PDE over Complex,for the SAME coefficients. -/
theorem actual_complex_scalar_PDE (A M R : ℝ) :
    complexTimeDerivative (complexSeries (scalarCoefficients A M R)) =
      PowerSeries.C (PowerSeries.C (A : ℂ))*
        (PowerSeries.derivative (complexSeries (scalarCoefficients A M R))+
          complexEuler (complexV groupedA groupedB (complexSeries (scalarCoefficients A M R)))) := by
  have h := congrArg complexify (actual_scalar_PDE A M R)
  rw [complexify_timeDerivative,map_mul,complexify_constant,map_add,
    complexify_spatialDerivative,complexify_euler,complexify_V] at h
  exact h

theorem complex_initial_map (f : ℕ → ℕ → ℝ) :
    PowerSeries.map (PowerSeries.constantCoeff : ComplexTimeSeries →+* ℂ) (complexSeries f) =
      PowerSeries.map Complex.ofRealHom (initialSeries f) := by
  apply PowerSeries.ext
  intro r
  simp only [complexSeries,complexify,initialSeries,PowerSeries.coeff_map,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem actual_complex_initial_series (A M R : ℝ) :
    PowerSeries.map (PowerSeries.constantCoeff : ComplexTimeSeries →+* ℂ)
      (complexSeries (scalarCoefficients A M R)) =
        PowerSeries.C (M : ℂ)*geometricInverse (PowerSeries.C ((R⁻¹ : ℝ) : ℂ)*PowerSeries.X) := by
  rw [complex_initial_map,actual_initial_series,map_mul,PowerSeries.map_C]
  rw [map_geometricInverse Complex.ofRealHom _ (by simp),map_mul,PowerSeries.map_C,PowerSeries.map_X]
  simp only [Complex.ofRealHom_eq_coe]

/-- Real coefficient nonnegativity becomes the exact norm of its complex image. -/
theorem actual_complex_coefficient_norm (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (r k : ℕ) :
    ‖complexCoeff (complexSeries (scalarCoefficients A M R)) r k‖ = scalarCoefficients A M R k r := by
  rw [coeff_complexSeries,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scalarCoefficients_nonneg A M R hA hM hR k r)]

theorem real_scalar_recurrence_unique (A M R : ℝ) (f : ℕ → ℕ → ℝ)
    (h0 : ∀ r, f 0 r = M/R^r)
    (hrec : ∀ k r, ((k+1 : ℕ) : ℝ)*f (k+1) r = scalarRhs A f k r) :
    f = scalarCoefficients A M R := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      funext r
      exact (h0 r).trans (scalarCoefficients_zero A M R r).symm
    | succ k =>
      funext r
      have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hf : f (k+1) r = scalarRhs A f k r/((k+1 : ℕ) : ℝ) :=
        (eq_div_iff hk).mpr (by simpa only [mul_comm] using hrec k r)
      have hs := scalarRhs_congr A f (scalarCoefficients A M R) k r (fun n hn => ih n (by omega))
      rw [hf,scalarCoefficients_succ,hs]

def complexScalarCoefficient {d : ℕ} (j : Fin d → ℕ) (f : ℕ → ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ ell ∈ allocations d k, ∏ i, f (ell i) (j i)

def complexScalarRhs (A : ℂ) (f : ℕ → ℕ → ℂ) (k r : ℕ) : ℂ :=
  A*((r+1 : ℕ) : ℂ)*f k (r+1)+
    ∑ v ∈ fullSupport r, (groupedA : ℂ)*(groupedB : ℂ)^(v.length-2)*(r : ℂ)*A*
      complexScalarCoefficient v.get f k

theorem complexScalarRhs_ofReal (A : ℝ) (f : ℕ → ℕ → ℝ) (k r : ℕ) :
    complexScalarRhs (A : ℂ) (fun n q => (f n q : ℂ)) k r = (scalarRhs A f k r : ℂ) := by
  classical
  simp [complexScalarRhs,scalarRhs,nonlinearScalarCoefficient,complexScalarCoefficient,scalarCoefficient]

theorem complexScalarRhs_congr (A : ℂ) (f g : ℕ → ℕ → ℂ) (k r : ℕ)
    (h : ∀ n, n ≤ k → f n = g n) : complexScalarRhs A f k r = complexScalarRhs A g k r := by
  classical
  unfold complexScalarRhs
  rw [h k le_rfl]
  apply congrArg (fun z => A*((r+1 : ℕ) : ℂ)*g k (r+1)+z)
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (fun z => (groupedA : ℂ)*(groupedB : ℂ)^(v.length-2)*(r : ℂ)*A*z)
  apply Finset.sum_congr rfl
  intro ell hell
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (h (ell i) (allocation_le ell hell i)) (v.get i)

theorem complexified_scalar_recurrence_equation (A M R : ℝ) (k r : ℕ) :
    ((k+1 : ℕ) : ℂ)*(scalarCoefficients A M R (k+1) r : ℂ) =
      complexScalarRhs (A : ℂ) (fun n q => (scalarCoefficients A M R n q : ℂ)) k r := by
  rw [complexScalarRhs_ofReal]
  exact_mod_cast scalarCoefficients_equation A M R k r

/-- Unique ALL-time/rank complex solution of the SAME ordered initialized scalar recurrence. -/
theorem complex_scalar_recurrence_unique (A M R : ℝ) (f : ℕ → ℕ → ℂ)
    (h0 : ∀ r, f 0 r = ((M/R^r : ℝ) : ℂ))
    (hrec : ∀ k r, ((k+1 : ℕ) : ℂ)*f (k+1) r = complexScalarRhs (A : ℂ) f k r) :
    f = fun k r => (scalarCoefficients A M R k r : ℂ) := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      funext r
      exact (h0 r).trans (congrArg Complex.ofReal (scalarCoefficients_zero A M R r)).symm
    | succ k =>
      funext r
      have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hs := complexScalarRhs_congr (A : ℂ) f
        (fun n q => (scalarCoefficients A M R n q : ℂ)) k r (fun n hn => ih n (by omega))
      have hf := hrec k r
      rw [hs] at hf
      exact (mul_left_cancel₀ hk) (hf.trans (complexified_scalar_recurrence_equation A M R k r).symm)

end ProjectiveTwistorEinsteinGerms.ActualScalarComplexification
end
