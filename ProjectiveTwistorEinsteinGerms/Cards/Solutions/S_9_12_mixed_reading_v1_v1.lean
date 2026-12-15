module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_reading_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- Fix the reverse leg's two normalized composites. Evaluate the sky
statement in the marked patch itself, then use the reverse graph's
domain as the inner cone in the universal reading of that very label. -/
theorem S_9_12_mixed_reading_v1_v1 : T_9_12_mixed_reading_v1 := by
  intro Lam ι κ α₀ β₀ _ _ O Q h g root R U hU
  have hd := hU.2
  obtain ⟨ht, hf, hlegs⟩ := hd.2.2.2.2
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, ht, hf,
    hlegs.1, hlegs.2.1, hlegs.2.2.1, hlegs.2.2.2.1, ?_⟩
  obtain ⟨p, R', S', outer, mid, W, Z, P, Q', UR, US, TR, TS, hdata⟩ := hlegs.2.2.2.2
  have hnb := hdata.2.2.2.2
  have hnorm := hnb.2.2.2
  have hlt := hnorm.2.2.2.2
  refine ⟨p, R', S', outer, mid, W, Z, P, Q', UR, US, TR, TS,
    hdata.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1,
    hnb.1, hnb.2.1, hnb.2.2.1,
    hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1,
    hlt.1, hlt.2.1, ?_⟩
  intro c q hc hq
  let σ := Q.modPatch (R.atlas.index c)
  obtain ⟨a, b, u, v, hsky⟩ := hlt.2.2 σ.1 σ.2 (q 0, q 1)
  have hmod := hsky.2.2.2.2
  have hroots := hmod.2.2.2.2.2
  have hmark := hroots.1 c q hc hq ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨a, b, u, v, hsky.1, hsky.2.1, hsky.2.2.1, hsky.2.2.2.1,
    hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2.1, hroots.2.1, hroots.2.2,
    hmark.1, hmark.2.1, hmark.2.2.1, ?_⟩
  intro E _ _ Δ L₀ Tgt V W' F J kQ kInv _ hreverse s hs x hx heq
  obtain ⟨Δ', D', hlocal⟩ := (hreverse s hs x hx).2.2
  have hcone := hlocal.2.2.2.2
  have hedge := hcone.2.2.2.2
  refine ⟨Δ', D', hlocal.1, hlocal.2.1, hlocal.2.2.1, hlocal.2.2.2.1,
    hcone.1, hcone.2.1, hcone.2.2.1, hcone.2.2.2.1, hedge, ?_⟩
  exact hmark.2.2.2 hedge s hlocal.2.1 (heq ▸ hcone.2.1)

end ProjectiveTwistorEinsteinGerms.Cards
end
