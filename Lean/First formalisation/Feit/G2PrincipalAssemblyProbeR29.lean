import Feit.G2OriginalEvenMatchedPairR28
import Feit.G2OriginalRationalTwoMatchedPairR28

/-! Diagnostic only: actual exported signatures and two explicitly typed
Brauer subgroup applications. This is not manuscript coverage. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2PrincipalAssemblyProbeR29
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient G2OriginalScalarComplementR28

#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_IMPORTS_READY"
  out.flush
#check @G2OriginalScalarMatchedPairR28.equal_realization
#check @G2OriginalScalarMatchedPairR28.mixed_realization
#check @G2OriginalEvenMatchedPairR28.exists_original_even_matched
#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_HEADERS_READY"
  out.flush

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f (Nat.mul_pos (by decide) hf)) (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
  (R : PrimitiveRecognition sigma f (Nat.mul_pos (by decide) hf) D hq)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)

#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_EQUAL_BEGIN"
  out.flush
include A in
theorem equal_explicit (a : Bool) (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization S (R.character (.inl (a, a))).realization
      (characterStabilizer (R.character (.inl (a, a))))) := by
  let hBo : BrauerRealisationInput (outer phi) := hBH (outer phi)
  exact ⟨G2OriginalScalarMatchedPairR28.equal_realization
    sigma f (Nat.mul_pos (by decide) hf) D hq R A a (hBA := hBA) (hBH := hBo)⟩
#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_EQUAL_END"
  out.flush

#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_EVEN_BEGIN"
  out.flush
include recognition A in
theorem even_explicit (heven : Even f)
    (hcard : Nat.card S = (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization S (R.character (.inr false)).realization ⊤) := by
  let H : Subgroup (Ambient phi) := CyclicNormCarrier.carrier
    (G2OriginalTrivialLowerR28.lower sigma recognition f hf)
    (G2OriginalTrivialLowerR28.element sigma recognition f hf)
  let hBc : BrauerRealisationInput H := hBH H
  exact G2OriginalEvenMatchedPairR28.exists_original_even_matched
    sigma recognition f hf D hq A heven R hcard (hBA := hBA) (hBH := hBc)
#eval show IO Unit from do
  let out ← IO.getStderr
  out.putStrLn "FEIT_PROBE_EVEN_END"
  out.flush

end Feit.G2PrincipalAssemblyProbeR29
