module

public import BiconditionedTreesMaps.Proofs.MapsSphereTransfer
import BiconditionedTreesMaps.Proofs.MapsPointedLiftLaw

/-! The transfer of Brownian degree data to the Brownian sphere, without hypotheses. -/

public section

set_option autoImplicit false

open MeasureTheory

namespace BiconditionedTreesMaps.MapsTransfer

/-- When `E` is the law of the standard Brownian excursion with its Brownian labels, Brownian degree
data imply convergence of the biconditioned Boltzmann maps to the Brownian sphere. -/
theorem sphereTransfer_sphereLaw
    (E : ProbabilityMeasure (C(unitInterval, ℝ) × C(unitInterval, ℝ)))
    (hE : BrownianMap.IsLabelledExcursionLaw E) : SphereTransfer (BrownianMap.sphereLaw E) :=
  sphereTransfer_sphereLaw_of_pointedLift isProbabilityMeasure_pointedLift
    dependsOnFaceDegrees_pointedLift pointedLift_codingSteps
    (fun p _ _ hr => rescaledMapLaw_pointedLift p hr) E hE

end BiconditionedTreesMaps.MapsTransfer
