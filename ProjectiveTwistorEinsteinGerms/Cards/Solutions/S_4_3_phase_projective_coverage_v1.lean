module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_projective_coverage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_sky_eventual
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_sky_projective_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_phase_projective_coverage_v1 (hCompact : T_4_3_compact_sky_eventual)
    (hFrame : T_4_3_moving_sky_projective_frame) (hRead : T_4_2_ray_atlas_chart) :
    T_4_3_phase_projective_coverage := by
  intro ι U O φ α c Q g F r hObj hF hg Phase hlocal
  let good := fun (s : Bool × Bool) (u : MPt × (ℂ × ℂ)) => ∃ i d w, Phase u.1 s u.2 i d w
  obtain ⟨A,hA,hHol⟩ := hObj.2.2.1
  have hBase : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ y in 𝓝 x, y ∈ A :=
    (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ A from hA).eventually_nhds
  have hGood : ∀ᶠ x in 𝓝 (0 : MPt), ∀ s z, good s (x,z) := by
    apply hCompact good hlocal
    filter_upwards [hObj.2.2.2.eventually_nhds,hBase] with x hx hAx
    intro s d z w hsame hphase
    obtain ⟨i,e,v,hi,k,hpol,hz⟩ := hphase
    let D := fun y => Q y d.1 d.2 w
    let S := fun y => Q y s.1 s.2 z
    have same : ∀ᶠ y in 𝓝 x, AtlasSame O φ (S y) (D y) :=
      hx.mono fun y hy => hy.1 _ _ _ _ _ _ hsame
    have h₀ : x ∈ A := hAx.self_of_nhds
    obtain ⟨j,hj⟩ := hHol d.1 d.2 (x,w) ⟨h₀,Set.mem_univ _⟩
    let ιw := fun y : MPt => (y,w)
    have dιw : DifferentiableAt ℂ ιw x := differentiableAt_id.prodMk (differentiableAt_const w)
    have hDj : IsAtlasHolAt O φ D x j := by
      have dD : DifferentiableAt ℂ
          (fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 d.1 d.2 u.2) j) (x,w) := hj.2
      refine ⟨dιw.continuousAt.tendsto.eventually hj.1,?_⟩
      simpa only [D,ιw,Function.comp_def] using dD.comp x dιw
    have hDi : IsAtlasHolAt O φ D x i := (hRead _ ι 5 U O φ D x i j hObj.1 hDj hi).1
    have hSameCoord : ∀ᶠ y in 𝓝 x, AtlasSame O φ (S y) (i,atlasCoord φ (D y) i) := by
      filter_upwards [same,hDi.1] with y hs hd
      obtain ⟨h₁,e₁⟩ := hs
      obtain ⟨h₂,e₂⟩ := hObj.1.2.2.2.2.2.2.1 (S y).1 (D y).1 i (S y).2 h₁ (by rwa [e₁])
      refine ⟨h₂,?_⟩
      change φ (S y).1 i (S y).2 = φ (D y).1 i (D y).2
      rw [← e₂,e₁]
    have eq : (fun y => atlasCoord φ (S y) i) =ᶠ[𝓝 x] fun y => atlasCoord φ (D y) i :=
      hSameCoord.mono fun _ h => h.2
    have eqd : fderiv ℂ (fun y => atlasCoord φ (S y) i) x =
        fderiv ℂ (fun y => atlasCoord φ (D y) i) x := eq.fderiv_eq
    refine ⟨i,e,v,hSameCoord.self_of_nhds.1,k,?_,hz⟩
    obtain ⟨μ,hμ,hp⟩ := hpol
    refine ⟨μ,hμ,?_⟩
    intro u
    rw [hp]
    have eq₀ : atlasCoord φ (S x) i = atlasCoord φ (D x) i := eq.self_of_nhds
    have hKod : skyKod φ α Q x u s.1 s.2 z i = skyKod φ α Q x u d.1 d.2 w i := by
      unfold skyKod
      change α i (atlasCoord φ (S x) i) (fderiv ℂ (fun y => atlasCoord φ (S y) i) x u) =
        α i (atlasCoord φ (D x) i) (fderiv ℂ (fun y => atlasCoord φ (D y) i) x u)
      rw [eq₀,eqd]
    rw [hKod]
  let Works := fun (x : MPt) (B : MPt ≃ₗ[ℂ] MPt) =>
    ∀ (s : Bool × Bool) (z : ℂ × ℂ) (i : ι) (d : Bool × Bool) (w : ℂ × ℂ),
      Phase x s z i d w → ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w
  have hExist : ∀ᶠ x in 𝓝 (0 : MPt), ∃ B, Works x B := by
    filter_upwards [hObj.2.2.2,hg] with x hx hmet
    obtain ⟨B,hB⟩ := hFrame ι O φ α c Q g F r x hx hF hmet.1 hmet.2.1 hmet.2.2
    refine ⟨B,?_⟩
    intro s z i d w hphase
    obtain ⟨hi,v,hp,hv⟩ := hphase
    exact hB s.1 s.2 z i hi v d w hp hv
  classical
  let B := fun x => if h : ∃ b, Works x b then Classical.choose h else LinearEquiv.refl ℂ MPt
  have hB : ∀ᶠ x in 𝓝 (0 : MPt), Works x (B x) := hExist.mono fun x hx => by
    simpa [B,hx] using Classical.choose_spec hx
  refine ⟨B,?_,hB⟩
  filter_upwards [hGood,hB] with x hx hb
  intro s z
  obtain ⟨i,d,w,hw⟩ := hx s z
  exact ⟨d,w,hb s z i d w hw⟩

end ProjectiveTwistorEinsteinGerms.Cards
