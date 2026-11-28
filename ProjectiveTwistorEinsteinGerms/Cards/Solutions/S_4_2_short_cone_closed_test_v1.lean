module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_cone_closed_test

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology Set

theorem S_4_2_short_cone_closed_test_v1 : T_4_2_short_cone_closed_test := by
  intro g r
  let π := Quotient.mk (shortLineSetoid g r)
  have hπ : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let scale (a : ℂˣ) (q : ShortNullCone g r) : ShortNullCone g r :=
    ⟨(q.val.1,(a:ℂ) • q.val.2),by
      refine ⟨q.property.1,smul_ne_zero a.ne_zero q.property.2.1,?_⟩
      simp only [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
      change (a:ℂ) • ((a:ℂ) • metricPair (g q.val.1) q.val.2 q.val.2) = 0
      simp [q.property.2.2]⟩
  have hc (a : ℂˣ) : Continuous (scale a) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun q : ShortNullCone g r => (q.val.1,(a:ℂ) • q.val.2))
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const : Continuous (fun _ : ShortNullCone g r => (a:ℂ))).smul
        (continuous_snd.comp continuous_subtype_val))
  have hopen : IsOpenMap π := by
    intro O hO
    apply hπ.isOpen_preimage.mp
    have heq : π ⁻¹' (π '' O) = ⋃ a : ℂˣ, scale a ⁻¹' O := by
      ext q
      constructor
      · rintro ⟨w,hw,he⟩
        obtain ⟨hx,a,ha⟩ := Quotient.exact he.symm
        apply mem_iUnion.mpr
        refine ⟨a,?_⟩
        have eq : scale a q = w := Subtype.ext (Prod.ext hx ha.symm)
        simpa only [mem_preimage,eq] using hw
      · intro h
        obtain ⟨a,hw⟩ := mem_iUnion.mp h
        exact ⟨scale a q,hw,(Quotient.sound (s := shortLineSetoid g r) (a := q) (b := scale a q) ⟨rfl,a,rfl⟩).symm⟩
    rw [heq]
    exact isOpen_iUnion fun a => hO.preimage (hc a)
  have hop : IsOpenQuotientMap π := ⟨hπ.surjective,hπ.continuous,hopen⟩
  refine ⟨hop,?_⟩
  intro E
  rw [← (hop.prodMap hop).isQuotientMap.isClosed_preimage, ← isSeqClosed_iff_isClosed]
  rfl
end ProjectiveTwistorEinsteinGerms.Cards
