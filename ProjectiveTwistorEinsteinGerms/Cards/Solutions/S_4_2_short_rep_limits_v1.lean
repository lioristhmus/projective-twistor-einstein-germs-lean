module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_rep_limits
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_local_representatives

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

private theorem shortRep_scale {g : MetricField} {r : ℝ} {P : ShortDirection g r} {x v : Point}
    (h : shortRep P x v) (a : ℂˣ) : shortRep P x ((a:ℂ) • v) := by
  obtain ⟨q,hq,hx,hv⟩ := h
  let w : ShortNullCone g r := ⟨(x,(a:ℂ) • v),by
    obtain ⟨hball,hn,hnull⟩ := q.property
    rw [hx] at hball
    rw [hv] at hn
    rw [hx,hv] at hnull
    refine ⟨hball,smul_ne_zero a.ne_zero hn,?_⟩
    simp only [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
    change (a:ℂ) • ((a:ℂ) • metricPair (g x) v v) = 0
    simp [hnull]⟩
  refine ⟨w,?_,rfl,rfl⟩
  apply Eq.trans _ hq
  apply Quotient.sound
  refine ⟨hx.symm,a⁻¹,?_⟩
  change q.val.2 = ((a⁻¹:ℂˣ):ℂ) • ((a:ℂ) • v)
  simp [hv,smul_smul]

private theorem shortRep_link {g : MetricField} {r : ℝ} {P : ShortDirection g r} {x y k v : Point}
    (h : shortRep P x k) (h' : shortRep P y v) : x = y ∧ ∃ a : ℂˣ, v = (a:ℂ) • k := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  obtain ⟨q',hq',rfl,rfl⟩ := h'
  exact Quotient.exact (hq.trans hq'.symm)

theorem S_4_2_short_rep_limits_v1 (localReps : T_4_2_short_local_representatives) :
    T_4_2_short_rep_limits := by
  intro g r P x v A X V hA hX hV hv hrep
  obtain ⟨i,U,L,ho,hP,hL,hchart⟩ := localReps g r P
  have he : ∀ᶠ n in atTop, A n ∈ U := hA (ho.mem_nhds hP)
  have hl := ((hL P hP).continuousAt (ho.mem_nhds hP)).tendsto.comp hA
  have hxv : ∀ᶠ n in atTop, X n = (L (A n)).1 ∧ V n = (V n i) • (L (A n)).2 := by
    filter_upwards [he] with n hn
    obtain ⟨hr,hone⟩ := hchart _ hn
    obtain ⟨hx,a,ha⟩ := shortRep_link hr (hrep n)
    refine ⟨hx.symm,?_⟩
    have hi : V n i = (a:ℂ) := by simp [ha,Pi.smul_apply,hone]
    rw [hi,ha]
  have hx : x = (L P).1 := tendsto_nhds_unique_of_eventuallyEq hX (continuous_fst.continuousAt.tendsto.comp hl) (hxv.mono fun _ h => h.1)
  have vi := (continuous_apply i).continuousAt.tendsto.comp hV
  have hw : v = (v i) • (L P).2 := tendsto_nhds_unique_of_eventuallyEq hV (vi.smul (continuous_snd.continuousAt.tendsto.comp hl)) (hxv.mono fun _ h => h.2)
  have hvi : v i ≠ 0 := fun h => hv (by simpa [h] using hw)
  have hr := shortRep_scale (hchart P hP).1 (Units.mk0 (v i) hvi)
  rw [hx]
  exact hw.symm ▸ hr

end ProjectiveTwistorEinsteinGerms.Cards
