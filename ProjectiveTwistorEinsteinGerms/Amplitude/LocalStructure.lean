module

public import ProjectiveTwistorEinsteinGerms.Amplitude.SmallExtension
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Local structure of the actual coefficient algebra

The residue homomorphism is evaluation at zero, rather than evaluation at one.
The local and Artinian structures are proved for the concrete quotient.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Amplitude

/-- The actual residue map, induced by polynomial evaluation at zero. -/
def residue (N : ℕ) : JetAlgebra N →ₐ[ℂ] ℂ :=
  AdjoinRoot.liftAlgHom (vanishingPolynomial N) (AlgHom.id ℂ ℂ) 0 (by
    simp [vanishingPolynomial])

@[simp]
theorem residue_mk (N : ℕ) (p : Polynomial ℂ) :
    residue N (AdjoinRoot.mk (vanishingPolynomial N) p) = p.eval 0 := by
  change p.eval₂ (RingHom.id ℂ) 0 = p.eval 0
  rfl

@[simp]
theorem residue_parameter (N : ℕ) : residue N (parameter N) = 0 := by
  change residue N (AdjoinRoot.mk (vanishingPolynomial N) Polynomial.X) = 0
  rw [residue_mk, Polynomial.eval_X]

theorem residue_surjective (N : ℕ) : Function.Surjective (residue N) := by
  intro c
  exact ⟨algebraMap ℂ (JetAlgebra N) c, by simpa using (residue N).commutes c⟩

theorem residue_kernel (N : ℕ) : RingHom.ker (residue N) = parameterIdeal N := by
  ext x
  constructor
  · intro hx
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      have hp : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr (by
        simpa only [RingHom.mem_ker, residue_mk, Polynomial.coeff_zero_eq_eval_zero] using hx)
      obtain ⟨q, rfl⟩ := hp
      apply Ideal.mem_span_singleton.mpr
      refine ⟨AdjoinRoot.mk (vanishingPolynomial N) q, ?_⟩
      change AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.X * q) =
        AdjoinRoot.mk (vanishingPolynomial N) Polynomial.X *
          AdjoinRoot.mk (vanishingPolynomial N) q
      exact map_mul _ _ _
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change residue N (parameter N * y) = 0
    rw [map_mul, residue_parameter, zero_mul]

theorem parameterIdeal_isMaximal (N : ℕ) : (parameterIdeal N).IsMaximal := by
  rw [← residue_kernel]
  exact RingHom.ker_isMaximal_of_surjective (residue N) (residue_surjective N)

theorem parameterIdeal_le_prime (N : ℕ) (I : Ideal (JetAlgebra N)) (hI : I.IsPrime) :
    parameterIdeal N ≤ I := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  apply hI.mem_of_pow_mem (N + 1)
  rw [parameter_pow_succ]
  exact I.zero_mem

theorem unique_maximalIdeal (N : ℕ) :
    ∃! I : Ideal (JetAlgebra N), I.IsMaximal := by
  refine ⟨parameterIdeal N, parameterIdeal_isMaximal N, ?_⟩
  intro I hI
  exact ((parameterIdeal_isMaximal N).eq_of_le hI.ne_top
    (parameterIdeal_le_prime N I hI.isPrime)).symm

instance instIsLocalRingJetAlgebra (N : ℕ) : IsLocalRing (JetAlgebra N) :=
  IsLocalRing.of_unique_max_ideal (unique_maximalIdeal N)

instance instFiniteJetAlgebra (N : ℕ) : Module.Finite ℂ (JetAlgebra N) :=
  (vanishingPolynomial_monic N).finite_adjoinRoot

instance instFreeJetAlgebra (N : ℕ) : Module.Free ℂ (JetAlgebra N) :=
  (vanishingPolynomial_monic N).free_adjoinRoot

instance instIsArtinianRingJetAlgebra (N : ℕ) : IsArtinianRing (JetAlgebra N) :=
  IsArtinianRing.of_finite ℂ _

theorem finrank_jetAlgebra (N : ℕ) : Module.finrank ℂ (JetAlgebra N) = N + 1 := by
  change Module.finrank ℂ (Polynomial ℂ ⧸ Ideal.span {vanishingPolynomial N}) = N + 1
  rw [finrank_quotient_span_eq_natDegree]
  simp [vanishingPolynomial]

theorem mul_highestGenerator (N : ℕ) (x : JetAlgebra (N + 1)) :
    x * highestGenerator N = residue (N + 1) x • highestGenerator N := by
  have hx : x - algebraMap ℂ (JetAlgebra (N + 1)) (residue (N + 1) x) ∈
      parameterIdeal (N + 1) := by
    rw [← residue_kernel]
    change residue (N + 1) (x - algebraMap ℂ (JetAlgebra (N + 1))
      (residue (N + 1) x)) = 0
    rw [map_sub, (residue (N + 1)).commutes]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hzero : (x - algebraMap ℂ (JetAlgebra (N + 1)) (residue (N + 1) x)) *
      highestGenerator N = 0 := by
    have hmem : (x - algebraMap ℂ (JetAlgebra (N + 1)) (residue (N + 1) x)) *
        highestGenerator N ∈ parameterIdeal (N + 1) * highestIdeal N :=
      Ideal.mul_mem_mul hx (Ideal.mem_span_singleton_self (highestGenerator N))
    rw [parameterIdeal_mul_highestIdeal] at hmem
    exact hmem
  rw [sub_mul] at hzero
  simpa only [Algebra.smul_def] using sub_eq_zero.mp hzero

theorem mem_highestIdeal_iff (N : ℕ) (x : JetAlgebra (N + 1)) :
    x ∈ highestIdeal N ↔ ∃ c : ℂ, x = c • highestGenerator N := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨residue (N + 1) y, hy.symm.trans (mul_highestGenerator N y)⟩
  · rintro ⟨c, rfl⟩
    exact ((highestIdeal N).restrictScalars ℂ).smul_mem c
      (Ideal.mem_span_singleton_self (highestGenerator N))

theorem existsUnique_highest_coefficient (N : ℕ) (x : highestIdeal N) :
    ∃! c : ℂ, (x : JetAlgebra (N + 1)) = c • highestGenerator N := by
  obtain ⟨c, hc⟩ := (mem_highestIdeal_iff N x).mp x.property
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact smul_left_injective ℂ (highestGenerator_ne_zero N) (hd.symm.trans hc)

end ProjectiveTwistorEinsteinGerms.Amplitude
