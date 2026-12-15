module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_to_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_comparison_charts_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_cross_axis_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

theorem S_h_4_native_to_return_v6_v1 (comp : T_h_4_comparison_charts_v6)
    (cross : T_h_4_cross_axis_v6) : T_h_4_native_to_return_v6 := by
  intro D ι κ _ _ _ O Z f h i j a b p₀ v u ct cs U V P Q X Y p O' S T A B hs ht sp tp
    hf hh patch ha hb pa pb va ub at₁ at₂ nt ns mp
  have hf0 : f p = 0 := hh.self_of_nhds.2.1.self_of_nhds.symm.trans hh.self_of_nhds.1.2.1
  have hi : AtlasInChart (S p₀).O ((S p₀).Q 0 A.1 A.2 (v 0,v 1)) i :=
    (ha.axis p pa v va 1 one_ne_zero).1
  have hw : AtlasInChart (Z p₀).OY ((Z p₀).Q (f p) B.1 B.2 (u 0,u 1)) j :=
    (hb.axis p pb u ub 1 one_ne_zero).1
  rw [hf0] at hw
  obtain ⟨Φ,Ψ,c,χ,ψ,J,hΦ,hΨ,ac,nc,form,li,ri,hm,eq,an,ain,aj,w⟩ :=
    comp hs ht p₀ sp tp f h hf hh A.1 A.2 v i hi B.1 B.2 u j hw mp
  refine ⟨ha,hb,pa,pb,va,ub,at₁,at₂,nt,ns,χ,ψ,J,Φ,Ψ,c,eq,hΦ,hΨ,ac,nc,form,li,ri,?_,?_,?_⟩
  · filter_upwards [hm,patch] with q hq hpat
    change ∀ᶠ x in 𝓝 (atlasCoord (O q).phiY ((O q).Q 0 ((O q).modPatch i).1
      ((O q).modPatch i).2 (v 0,v 1)) i), _
    rw [hpat.1]
    exact hq
  · have td : Tendsto (fun r : (D × MPt) × H3ModQ => r.1.1) (𝓝 (p,v)) (𝓝 p₀) :=
      continuousAt_fst.fst
    filter_upwards [w,td.eventually patch] with r hq hpat
    change Φ r.1.1 (atlasCoord (O r.1.1).phiY ((O r.1.1).Q r.1.2 ((O r.1.1).modPatch i).1
      ((O r.1.1).modPatch i).2 (r.2 0,r.2 1)) i) =
      atlasCoord (Z r.1.1).phiY ((Z r.1.1).Q (f r.1) ((Z r.1.1).modPatch j).1
        ((Z r.1.1).modPatch j).2 (χ r.1 r.2 0,χ r.1 r.2 1)) j
    rw [hpat.1,hpat.2]
    exact hq.2.2.2
  · refine cross O O' i j a b p v χ ψ J ct cs Φ Ψ c ha hb pa pb va
      (by rw [eq]; exact ub) an (by rw [eq]; exact ain) aj at₁ at₂ nt ns ?_ hΦ hΨ ac nc form li ri ?_
    · exact w.mono fun _ e => ⟨e.1,e.2.1,e.2.2.1⟩
    · have td : Tendsto (fun r : (D × MPt) × H3ModQ => r.1.1) (𝓝 (p,v)) (𝓝 p₀) :=
        continuousAt_fst.fst
      filter_upwards [w,td.eventually patch] with r hq hpat
      change Φ r.1.1 (atlasCoord (O r.1.1).phiY ((O r.1.1).Q r.1.2 ((O r.1.1).modPatch i).1
        ((O r.1.1).modPatch i).2 (r.2 0,r.2 1)) i) =
        atlasCoord (Z r.1.1).phiY ((Z r.1.1).Q (f r.1) ((Z r.1.1).modPatch j).1
          ((Z r.1.1).modPatch j).2 (χ r.1 r.2 0,χ r.1 r.2 1)) j
      rw [hpat.1,hpat.2]
      exact hq.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards

end
