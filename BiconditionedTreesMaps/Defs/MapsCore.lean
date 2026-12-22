module

public import BiconditionedTreesMaps.Defs.MapsGenerating
public import BiconditionedTreesMaps.Defs.MapsInvariance
public import BiconditionedTreesMaps.Proofs.MapsExample
public import BiconditionedTreesMaps.Proofs.MapsTransfer
public import BiconditionedTreesMaps.Proofs.MapsBulk

/-!
Hub for the maps statements: the definitions and the proof modules.
`Statements/Maps.lean` is frozen except its holes and imports only this module, so a proof
module of a maps node is added here as a `public import` and its result fills the hole.
-/
