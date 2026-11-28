module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarBivariateCoefficients
public import ProjectiveTwistorEinsteinGerms.Analysis.FormalGeometricInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalScalarPDE

open NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open ActualAnalyticQSeries ActualQSeriesFiniteSupport ActualOriginalTimeCoefficients
open ActualOriginalFormalFlow ActualScalarBivariateCoefficients FormalGeometricInverse
open scoped BigOperators

/-- The final NAT filter prevents artificial support when the spatial shift exceeds r. -/
def degreeIndices (r n : ℕ) : Finset (Fin (n+2) → ℕ) := by
  classical
  exact (allocations (n+2) (r-(2*n+1))).filter (fun j => (∑ i, j i)+2*(n+2)=r+3)

def scalarIndexSupport (r : ℕ) : Finset TermIndex := by
  classical
  exact (Finset.range (r+1)).sigma (degreeIndices r)

theorem mem_scalarIndexSupport (r : ℕ) (p : TermIndex) :
    p ∈ scalarIndexSupport r ↔ CorrectOrders r (wordOfIndex p) := by
  classical
  rcases p with ⟨n,j⟩
  rw [scalarIndexSupport,Finset.mem_sigma,Finset.mem_range,degreeIndices,Finset.mem_filter,
    mem_allocations,index_correct_orders]
  unfold predecessor
  omega

theorem fullSupport_eq_image (r : ℕ) : fullSupport r = (scalarIndexSupport r).image wordOfIndex := by
  classical
  ext v
  constructor
  · intro hv
    have hc := (mem_fullSupport r v).mp hv
    obtain ⟨p,hp⟩ := index_exists v hc.1
    apply Finset.mem_image.mpr
    refine ⟨p,(mem_scalarIndexSupport r p).mpr ?_,hp⟩
    rwa [hp]
  · intro hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_fullSupport r _).mpr ((mem_scalarIndexSupport r p).mp hp)

theorem sum_fullSupport (r : ℕ) (G : List ℕ → ℝ) :
    (∑ v ∈ fullSupport r, G v) = ∑ p ∈ scalarIndexSupport r, G (wordOfIndex p) := by
  classical
  rw [fullSupport_eq_image]
  exact Finset.sum_image (fun _ _ _ _ h => wordOfIndex_injective h)

def listWeight (a b : ℝ) (f : ℕ → ℕ → ℝ) (k : ℕ) (v : List ℕ) : ℝ :=
  a*b^(v.length-2)*scalarCoefficient v.get f k

theorem listWeight_word (a b : ℝ) (f : ℕ → ℕ → ℝ) (k : ℕ) (p : TermIndex) :
    listWeight a b f k (wordOfIndex p) = a*b^p.1*scalarCoefficient p.2 f k := by
  have h := congrArg (fun q : Σ d : ℕ, Fin d → ℕ =>
    a*b^(q.1-2)*scalarCoefficient q.2 f k) (word_tuple p)
  simpa only [listWeight,List.equivSigmaTuple,Equiv.coe_fn_mk,Nat.add_sub_cancel] using h

theorem degreeTerm_index_sum (a b : ℝ) (f : ℕ → ℕ → ℝ) (n r k : ℕ) :
    doubleCoeff (degreeTerm a b f (n+2)) r k =
      ∑ j ∈ degreeIndices r n, a*b^n*scalarCoefficient j f k := by
  classical
  have hdeg : 2*(n+2)-3=2*n+1 := by omega
  by_cases hs : 2*n+1 ≤ r
  · have hS : degreeIndices r n = allocations (n+2) (r-(2*n+1)) := by
      ext j
      simp only [degreeIndices,Finset.mem_filter,mem_allocations]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h,by omega⟩
    calc
      _ = a*b^n*∑ j ∈ allocations (n+2) (r-(2*n+1)), scalarCoefficient j f k := by
        have h := doubleCoeff_degreeTerm a b f (n+2) (r-(2*n+1)) k
        simpa only [hdeg,Nat.add_sub_cancel,Nat.sub_add_cancel hs] using h
      _ = _ := by rw [hS,Finset.mul_sum]
  · have hS : degreeIndices r n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hw := (Finset.mem_filter.mp hj).2
      omega
    rw [doubleCoeff_degreeTerm_low a b f (n+2) r k (by omega),hS,Finset.sum_empty]

/-- Reindex the finite rational expansion onto ALL original ordered rank lists,with multiplicity one. -/
theorem degree_sum_fullSupport (a b : ℝ) (f : ℕ → ℕ → ℝ) (r k : ℕ) :
    (∑ n ∈ Finset.range (r+1), doubleCoeff (degreeTerm a b f (n+2)) r k) =
      ∑ v ∈ fullSupport r, listWeight a b f k v := by
  classical
  rw [sum_fullSupport]
  calc
    _ = ∑ n ∈ Finset.range (r+1), ∑ j ∈ degreeIndices r n, a*b^n*scalarCoefficient j f k := by
      apply Finset.sum_congr rfl
      intro n _
      exact degreeTerm_index_sum a b f n r k
    _ = ∑ p ∈ scalarIndexSupport r, a*b^p.1*scalarCoefficient p.2 f k := by
      rw [scalarIndexSupport,Finset.sum_sigma]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      exact (listWeight_word a b f k p).symm

def kernel (b : ℝ) (f : ℕ → ℕ → ℝ) : Bivariate :=
  PowerSeries.C (PowerSeries.C b)*PowerSeries.X^2*series f

def numerator (a : ℝ) (f : ℕ → ℕ → ℝ) : Bivariate :=
  PowerSeries.C (PowerSeries.C a)*PowerSeries.X*(series f)^2

/-- The ACTUAL original rational V,using its formal denominator unit one. -/
def rationalV (a b : ℝ) (f : ℕ → ℕ → ℝ) : Bivariate :=
  numerator a f*geometricInverse (kernel b f)

theorem kernel_constantCoeff (b : ℝ) (f : ℕ → ℕ → ℝ) : PowerSeries.constantCoeff (kernel b f) = 0 := by
  simp [kernel]

theorem rationalV_denominator (a b : ℝ) (f : ℕ → ℕ → ℝ) :
    rationalV a b f*(1-kernel b f) = numerator a f := by
  unfold rationalV
  rw [mul_assoc,geometricInverse_mul _ (kernel_constantCoeff b f),mul_one]

theorem numerator_kernel_power (a b : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    numerator a f*(kernel b f)^n = degreeTerm a b f (n+2) := by
  have h : 2*(n+2)-3=2*n+1 := by omega
  unfold numerator kernel degreeTerm
  rw [h,Nat.add_sub_cancel]
  simp only [mul_pow,pow_add,pow_mul,pow_one,map_mul,map_pow]
  ring

theorem doubleCoeff_rationalV (a b : ℝ) (f : ℕ → ℕ → ℝ) (r k : ℕ) :
    doubleCoeff (rationalV a b f) r k = ∑ v ∈ fullSupport r, listWeight a b f k v := by
  classical
  calc
    _ = ∑ n ∈ Finset.range (r+1), doubleCoeff (numerator a f*(kernel b f)^n) r k := by
      unfold doubleCoeff rationalV
      rw [coeff_weighted_geometricInverse _ _ (kernel_constantCoeff b f),map_sum]
    _ = ∑ n ∈ Finset.range (r+1), doubleCoeff (degreeTerm a b f (n+2)) r k := by
      apply Finset.sum_congr rfl
      intro n _
      rw [numerator_kernel_power]
    _ = _ := degree_sum_fullSupport a b f r k

theorem nonlinearScalar_factor (A : ℝ) (f : ℕ → ℕ → ℝ) (k r : ℕ) :
    nonlinearScalarCoefficient A f k r =
      A*(r : ℝ)*∑ v ∈ fullSupport r, listWeight groupedA groupedB f k v := by
  classical
  unfold nonlinearScalarCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold listWeight
  ring

theorem doubleCoeff_constant_mul (A : ℝ) (F : Bivariate) (r k : ℕ) :
    doubleCoeff (PowerSeries.C (PowerSeries.C A)*F) r k = A*doubleCoeff F r k := by
  unfold doubleCoeff
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]

theorem doubleCoeff_add (F G : Bivariate) (r k : ℕ) :
    doubleCoeff (F+G) r k = doubleCoeff F r k+doubleCoeff G r k := by
  unfold doubleCoeff
  rw [map_add,map_add]

/-- The SAME constructed scalar coefficients satisfy the original rational-V PDE,with TOTAL z derivative. -/
theorem actual_scalar_PDE (A M R : ℝ) :
    timeDerivative (series (scalarCoefficients A M R)) =
      PowerSeries.C (PowerSeries.C A)*
        (PowerSeries.derivative (series (scalarCoefficients A M R))+
          euler (rationalV groupedA groupedB (scalarCoefficients A M R))) := by
  apply PowerSeries.ext
  intro r
  apply PowerSeries.ext
  intro k
  change doubleCoeff (timeDerivative (series (scalarCoefficients A M R))) r k =
    doubleCoeff (PowerSeries.C (PowerSeries.C A)*
      (PowerSeries.derivative (series (scalarCoefficients A M R))+
        euler (rationalV groupedA groupedB (scalarCoefficients A M R)))) r k
  rw [actual_timeDerivative_coeff,doubleCoeff_constant_mul,doubleCoeff_add,
    doubleCoeff_spatialDerivative,doubleCoeff_series,doubleCoeff_euler,doubleCoeff_rationalV]
  unfold scalarRhs
  rw [nonlinearScalar_factor]
  simp only [nsmul_eq_mul]
  ring

def initialSeries (f : ℕ → ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.map (PowerSeries.constantCoeff : TimeSeries →+* ℝ) (series f)

theorem coeff_geometric_C_X (c : ℝ) (r : ℕ) :
    PowerSeries.coeff r (geometricInverse (PowerSeries.C c*PowerSeries.X)) = c^r := by
  classical
  have hc : PowerSeries.constantCoeff (PowerSeries.C c*PowerSeries.X) = 0 := by simp
  rw [coeff_geometricInverse _ hc]
  simp_rw [mul_pow,← map_pow,PowerSeries.coeff_C_mul_X_pow]
  simp

theorem actual_initial_series (A M R : ℝ) :
    initialSeries (scalarCoefficients A M R) =
      PowerSeries.C M*geometricInverse (PowerSeries.C R⁻¹*PowerSeries.X) := by
  apply PowerSeries.ext
  intro r
  have hl : PowerSeries.coeff r (initialSeries (scalarCoefficients A M R)) = M/R^r := by
    rw [initialSeries,PowerSeries.coeff_map,← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact actual_initial_coeff A M R r
  rw [hl,PowerSeries.coeff_C_mul,coeff_geometric_C_X,div_eq_mul_inv,inv_pow]

/-- The original geometric initial condition M/(1-z/R),as a genuine formal inverse. -/
theorem actual_initial_series_rational (A M R : ℝ) :
    initialSeries (scalarCoefficients A M R) =
      PowerSeries.C M*(1-PowerSeries.C R⁻¹*PowerSeries.X)⁻¹ := by
  rw [actual_initial_series]
  unfold geometricInverse
  rw [PowerSeries.invOfUnit_eq' _ (1 : ℝˣ) (by simp)]

end ProjectiveTwistorEinsteinGerms.ActualOriginalScalarPDE
end
