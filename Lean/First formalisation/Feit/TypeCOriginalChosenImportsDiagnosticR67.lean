import Feit.EvenSymplecticNormalizedNormalComparisonR66
import Feit.EvenSymplecticNonidentityNormalizedR66
import Feit.ExceptionalProperLeviCyclicRelationR33
import Feit.G2OriginalSelectedAmbientR31
import Feit.CyclotomicMatchedCharacterTransport

/-! Bounded load/first-command diagnostic only.
Reuses the exact chosen-caller imports and first flushed marker.
No mathematical declaration, parent proof replay or FULL claim. -/
noncomputable section
set_option Elab.async false

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_IMPORTS"
    (← IO.getStderr).flush
