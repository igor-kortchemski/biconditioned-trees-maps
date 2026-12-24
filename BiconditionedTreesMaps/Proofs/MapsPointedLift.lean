module

public import BiconditionedTreesMaps.Proofs.MapsTransferMixture
public import LevyMaps.Statements.MapDefinitions

/-! Definitions for the comparison with the pointed maps of the library `LevyMaps`. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace BiconditionedTreesMaps.MapsTransfer

/-- The law on rooted pointed maps obtained by adding a uniform vertex to a random rooted map. A cell
of size `n` contains maps with `n - 1` edges. -/
noncomputable def pointedLift {n K : ℕ} (p : PMF (MapsRootedCell n K)) :
    Measure (LevyMaps.PointedMap (n - 1)) :=
  PMF.toMeasure (α := LevyMaps.PointedMap (n - 1))
    (p.bind fun M => BGW.RandomMaps.bdgjsUniformPointPMF (n - 1) M.val.toBGW)

/-- The increments of the coding path of a map with face half-degrees `d` and `K + 1` vertices:
`k - 1` for each half-degree `k`, and `K` times `-1`. -/
def profileSteps (K : ℕ) (d : Multiset ℕ) : Multiset ℤ :=
  d.map (fun k : ℕ => (k : ℤ) - 1) + Multiset.replicate K (-1)

end BiconditionedTreesMaps.MapsTransfer
