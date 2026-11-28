module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Independent entries in upper-triangular order 00,01,02,03,11,12,13,22,23,33. -/
def nineQuadRow {K : Type} [CommRing K] (v : Fin 4 → K) : Fin 10 → K :=
  ![v 0 * v 0, 2*v 0*v 1, 2*v 0*v 2, 2*v 0*v 3, v 1*v 1,
    2*v 1*v 2, 2*v 1*v 3, v 2*v 2, 2*v 2*v 3, v 3*v 3]

def nineDirectionSystem {K : Type} [CommRing K] (ell : Fin 9 → Fin 4 → K) :
    Matrix (Fin 10) (Fin 10) K := fun i =>
  ![nineQuadRow (ell 0), nineQuadRow (ell 1), nineQuadRow (ell 2), nineQuadRow (ell 3), nineQuadRow (ell 4), nineQuadRow (ell 5), nineQuadRow (ell 6), nineQuadRow (ell 7), nineQuadRow (ell 8), ![0,0,0,2,0,-2,0,0,0,0]] i

def nineDirectionGrid {K : Type} [CommRing K] : Fin 9 → K × K :=
  ![(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]

def nineFlatCovectors : Fin 9 → Fin 4 → ℚ := fun j =>
  let u := nineDirectionGrid j
  ![1,u.1,u.2,u.1*u.2]

/-- Interpolation of a symmetric quadric from its nine null values and
its contraction with the marked metric. This small rational certificate
only requires a ten-by-ten matrix product to check. -/
def nineGridDecoder : Matrix (Fin 10) (Fin 10) ℚ :=
  let m : Fin 10 → Fin 10 → ℚ :=
    ![![16,0,0,0,0,0,0,0,0,0],
      ![0,4,-4,0,0,0,0,0,0,0],
      ![0,0,0,4,-4,0,0,0,0,0],
      ![0,0,0,0,0,1,-1,-1,1,4],
      ![-16,8,8,0,0,0,0,0,0,0],
      ![0,0,0,0,0,1,-1,-1,1,-4],
      ![0,0,0,-4,4,2,-2,2,-2,0],
      ![-16,0,0,8,8,0,0,0,0,0],
      ![0,-4,4,0,0,2,2,-2,-2,0],
      ![16,-8,-8,-8,-8,4,4,4,4,0]]
  fun i j => m i j / 16

end ProjectiveTwistorEinsteinGerms.Cards
