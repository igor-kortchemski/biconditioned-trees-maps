module

public import BiconditionedTreesMaps.Defs.MapsInvariance

/-! The limit of maps with a large boundary, the only imported limit that the unconditional map
theorems keep as a hypothesis. -/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace BiconditionedTreesMaps

/-- The part of the prescribed-degree invariance principle that Theorem 5.4 (iii) uses: for maps with
a boundary whose half-perimeter dominates `σ`, distances divided by the square root of the perimeter
converge to the Brownian tree. It is a hypothesis of that theorem, not proved here. -/
def MapTreeLimit : Prop :=
  ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop →
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (2 * (a j).perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (a j).perimeter_pos))))) atTop (𝓝 crtLaw)

end BiconditionedTreesMaps
