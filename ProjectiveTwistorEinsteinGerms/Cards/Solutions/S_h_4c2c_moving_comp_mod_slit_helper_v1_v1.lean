module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_mod_slit_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_op_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_mod_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_slit_helper_v1

/-!
# Proof of S2 Helper H2 (`T_h_4c2c_moving_comp_mod_slit_helper_v1`)

Thin assembly wrapper (3 theorem seeds: `h2a`, `h2b`, `h2c`; 0 warnings; standard axioms)
combining:
- `T_h_4c2c_moving_comp_op_helper_v1` (sheaf-local `k3`, normalized unitary `T3`, 2- and 3-cocycle descent),
- `T_h_4c2c_moving_comp_mod_helper_v1` (moving module analyticity/bijectivity/action and `(F3, T3)` overlap descent),
- `T_h_4c2c_moving_comp_slit_helper_v1` (sky-covering finite window cover and universal moving slit-mark comparison).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Proof of S2 Helper H2 (`T_h_4c2c_moving_comp_mod_slit_helper_v1`). -/
theorem S_h_4c2c_moving_comp_mod_slit_helper_v1_v1
    (hOp : T_h_4c2c_moving_comp_op_helper_v1)
    (hMod : T_h_4c2c_moving_comp_mod_helper_v1)
    (hSlit : T_h_4c2c_moving_comp_slit_helper_v1) :
    T_h_4c2c_moving_comp_mod_slit_helper_v1 := by
  dsimp only [T_h_4c2c_moving_comp_mod_slit_helper_v1]
  intro Lam ι₁ ι₂ ι₃ α₁ α₂ α₃ γ₁ γ₃ _ _ _ _ _ m n O1 O2 O3 O1' O3' p1 p3 mid rho2 rho3
    E2 E3 phi2 psi2 phi3 psi3 c1 h2 s2 k2 T2 F2 g s3 r1 r2x r2pb r3x k1' k3'
    C1 C2_x2 C2_pb C3_x3 C1' C3' old1 old3 hg0
    hO1 _hO2 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near
    hStd1 hStd2_pb hStd3 hr1 hr2pb hr3x hk1' hk3' hFl1 hFl2_pb hFl3 hTransp hSame1 hSame3
    hc1 h2Arr hk2 hT2 hC2 hF2src hgArr hgSrc0 hgTgt0 hgInvV hDtgt hDov hD3 hModStep hUnitComp
  let O2_pb := h4ReindexPointV1 O2 c1.affHom.base
  let h1_pb : CalibratedAffineHom ι₁ ι₂ := { c1.affHom with base := id }
  have hJacId : ActualNonlinearMetricPullback.jacobian id 0 = 1 := by
    change LinearMap.toMatrix' (fderiv ℂ id (0 : Point)).toLinearMap = 1
    rw [fderiv_id]; exact LinearMap.toMatrix'_id
  have hDId : HasFDerivAt (id : Point → Point)
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id 0 * (1 : Matrix Index Index ℂ)) *
        FullSpinGroup.vectorMatrix (1 : FullSpinGroup.Spin))).toContinuousLinearMap 0 := by
    rw [hJacId, mul_one, FullSpinGroup.vectorMatrix_one, one_mul]
    have hIdL : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap = ContinuousLinearMap.id ℂ Point := by
      ext v; simp [Matrix.toLin'_one]
    rw [hIdL]; exact hasFDerivAt_id 0
  have h1Arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2_pb)
      1 (fun _ => 1) id id h1_pb 1 :=
    ⟨analyticAt_id, Metric.mem_ball_self zero_lt_one, rfl, hDId, hc1.1.2.2.2.2⟩
  rcases hOp hO1 hO2_pb hO3 hO1' hO3' hRef1 hRef3 h1Arr h2Arr hgArr
      hc1.2.2.2.2.1 hc1.2.2.2.2.2.1 hc1.2.2.2.2.2.2.1 hk2 hT2 hC2 hgInvV hDtgt hDov hD3 with
    ⟨hk3Sh, hT3C2, hT3C3⟩
  rcases hMod C1 C2_x2 C2_pb C3_x3 hg0 hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3' hRef1 hRef3 hRef3Near
      hStd1 hStd2_pb hStd3 hr1 hr2pb hr3x hFl1 hFl2_pb hFl3 hc1 h2Arr hk2 hT2 hF2src hgArr
      hk3Sh (fun a1 a2 b1 b2 => (hT3C2 a1 a2 b1 b2).1) hDtgt hDov hModStep with
    ⟨hMod4, hMod5⟩
  rcases hSlit C1 C2_x2 C2_pb C3_x3 C1' C3' old1 old3 hg0 hO1 hO2_pb hO3 hO1' hO3' hLoc3 hLoc3'
      hRef1 hRef3 hRef3Near hStd1 hStd2_pb hStd3 hr1 hr2pb hr3x hk1' hk3' hFl1 hFl2_pb hFl3
      hTransp hSame1 hSame3 hc1 h2Arr hk2 hT2 hF2src hgArr hgSrc0 hgTgt0 hk3Sh hT3C2
      (fun a b Ws Wt hPr d v hv => ((hMod4 a b).1 Ws Wt hPr).2.2.2 d v hv) hModStep hUnitComp with
    ⟨cov3, hCov3, hSlit3⟩
  exact ⟨hk3Sh, hT3C2, hT3C3, hMod4, hMod5, cov3, hCov3, hSlit3⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
