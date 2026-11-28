module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_local_representatives

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

theorem S_4_2_short_local_representatives_v1 : T_4_2_short_local_representatives := by
  intro g r P
  obtain ⟨p,rfl⟩ := Quotient.exists_rep P
  obtain ⟨i,hi⟩ : ∃ i : Index, p.val.2 i ≠ 0 := by
    by_contra! h
    exact p.property.2.1 (funext h)
  let π := Quotient.mk (shortLineSetoid g r)
  have hπ : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let U : Set (ShortDirection g r) := {Q | Quotient.lift
    (fun q : ShortNullCone g r => q.val.2 i ≠ 0) (by
      rintro q q' ⟨_,a,ha⟩
      apply propext
      simp [ha,Pi.smul_apply,a.ne_zero]) Q}
  let L : ShortDirection g r → Point × Point := Quotient.lift
    (fun q : ShortNullCone g r => (q.val.1,fun j => q.val.2 j / q.val.2 i)) (by
      rintro q q' ⟨hx,a,ha⟩
      refine Prod.ext hx (funext fun j => ?_)
      rw [ha]
      exact (mul_div_mul_left _ _ a.ne_zero).symm)
  have hx : Continuous (fun q : ShortNullCone g r => q.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hv (j : Index) : Continuous (fun q : ShortNullCone g r => q.val.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  have hU : IsOpen U := hπ.isOpen_preimage.mp (isOpen_ne_fun (hv i) continuous_const)
  refine ⟨i,U,L,hU,hi,(hπ.continuousOn_isOpen_iff hU).2 ?_,?_⟩
  · change ContinuousOn (fun q : ShortNullCone g r => (q.val.1,fun j => q.val.2 j / q.val.2 i))
        {q | q.val.2 i ≠ 0}
    exact hx.continuousOn.prodMk (continuousOn_pi.mpr fun j =>
      (hv j).continuousOn.div (hv i).continuousOn (fun _ h => h))
  · intro Q
    induction Q using Quotient.inductionOn with
    | _ q =>
      intro h
      change q.val.2 i ≠ 0 at h
      let a : ℂˣ := (Units.mk0 (q.val.2 i) h)⁻¹
      have hvel : (a:ℂ) • q.val.2 = fun j => q.val.2 j / q.val.2 i := by
        ext j
        simp [a, div_eq_inv_mul]
      let w : ShortNullCone g r := ⟨(q.val.1,(a:ℂ) • q.val.2),by
        refine ⟨q.property.1,smul_ne_zero a.ne_zero q.property.2.1,?_⟩
        simp only [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
        change (a:ℂ) • ((a:ℂ) • metricPair (g q.val.1) q.val.2 q.val.2) = 0
        simp [q.property.2.2]⟩
      refine ⟨⟨w,(Quotient.sound (s := shortLineSetoid g r) (a := q) (b := w) ⟨rfl,a,rfl⟩).symm,rfl,hvel⟩,?_⟩
      exact div_self h

end ProjectiveTwistorEinsteinGerms.Cards
