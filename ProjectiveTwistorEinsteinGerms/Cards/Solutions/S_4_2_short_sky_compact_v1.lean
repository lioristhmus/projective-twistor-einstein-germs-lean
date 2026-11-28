module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_sky_compact

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp Set Metric

theorem S_4_2_short_sky_compact_v1 : T_4_2_short_sky_compact := by
  intro g r x hx
  let A : Set Point := sphere 0 1 ∩ {k | metricPair (g x) k k = 0}
  have hpair : Continuous (fun k : Point => metricPair (g x) k k) := by
    unfold metricPair dotProduct Matrix.mulVec
    fun_prop
  have hA : IsCompact A := (isCompact_sphere (0 : Point) 1).inter_right
    (isClosed_eq hpair continuous_const)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hn (a : A) : a.val ≠ 0 := by
    have h := a.property.1
    intro he
    simp [he] at h
  let lift := fun a : A => (⟨(x,a.val),hx,hn a,a.property.2⟩ : ShortNullCone g r)
  let π := Quotient.mk (shortLineSetoid g r)
  have hc : Continuous lift := continuous_induced_rng.mpr (continuous_const.prodMk continuous_subtype_val)
  have hπ : Continuous π := continuous_quotient_mk'
  have hset : Set.range (π ∘ lift) = {P : ShortDirection g r | ∃ k : Point, shortRep P x k} := by
    ext P
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,lift a,rfl,rfl,rfl⟩
    · rintro ⟨k,q,hq,hqx,hqk⟩
      have hk : k ≠ 0 := hqk ▸ q.property.2.1
      have hk0 : (‖k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
      let a : ℂˣ := (Units.mk0 (‖k‖ : ℂ) hk0)⁻¹
      have hnrm : ‖(a:ℂ) • k‖ = 1 := by
        rw [norm_smul]
        simp [a,Complex.norm_real,norm_ne_zero_iff.mpr hk]
      have hnull := q.property.2.2
      rw [hqx,hqk] at hnull
      have ha : (a:ℂ) • k ∈ A := by
        refine ⟨?_,?_⟩
        · simpa only [mem_sphere_zero_iff_norm] using hnrm
        · simp only [Set.mem_ofPred_eq,metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
          change (a:ℂ) • ((a:ℂ) • metricPair (g x) k k) = 0
          simp [hnull]
      refine ⟨⟨_,ha⟩,?_⟩
      apply Eq.trans _ hq
      apply Eq.symm
      apply Quotient.sound
      exact ⟨hqx,a,by change (a:ℂ) • k = (a:ℂ) • q.val.2; rw [hqk]⟩
  rw [← hset]
  exact isCompact_range (hπ.comp hc)
end ProjectiveTwistorEinsteinGerms.Cards
