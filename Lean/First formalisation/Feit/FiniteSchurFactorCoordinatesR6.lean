import Feit.SupportedSingleAlphabetR6
import Feit.HallLittlewoodSchurStabilityR6

/-! The coefficient of an actual global-alphabet Schur polynomial is the
coefficient in its degree-sized factor alphabet, with the same actual label.
The only variable-count input is the already explicit universal P-polynomial
zero-adjoining proposition; no factor coefficient comparison is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteSchurFactorCoordinatesR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open PartitionJordanStringsR3 SupportedSingleAlphabetR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  {R : Type*} [CommRing R] (f : HallLittlewoodFractionR3.Coeff →+* R)
  (n d : ℕ) (hdn : d ≤ n)

include hs in
theorem same_partition_coordinates (nu : PartitionOf d) (mu : Shapes n d) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector R n d ((allEquiv n d hdn).symm nu)) mu =
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector R d d ((partitionEquiv d).symm nu))
      ((partitionEquiv d).symm (allEquiv n d hdn mu)) := by
  simpa only [partitionEquiv, Equiv.symm_apply_apply] using
    HallLittlewoodSchurStabilityR6.specialized_schur_coordinates h hb hs f d n d
      hdn le_rfl nu (allEquiv n d hdn mu)

include hs in
theorem transported_coordinates {a : ℕ} (e : a = d)
    (nu : PartitionOf d) (mu : Shapes n a) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (castSpace n e.symm
        (FiniteSchurHomogeneityR3.schurVector R n d ((allEquiv n d hdn).symm nu))) mu =
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector R d d ((partitionEquiv d).symm nu))
      ((partitionEquiv d).symm (allEquiv n d hdn (castShape n e mu))) := by
  rw [coefficients_cast]
  exact same_partition_coordinates h hb hs f n d hdn nu _

omit f in
include hs in
theorem supported_local_coordinates
    {O : Type*} [Fintype O] [DecidableEq O] (w : O → ℕ)
    (i : MultialphabetHallLittlewoodBasisR3.Index w n d) (o₀ : O) (ho₀ : w o₀ = 1)
    (hi : MultialphabetSupportProjectionR6.supportedPattern w d {o₀} i.1)
    (f : HallLittlewoodFractionR3.Coeff →+* ℚ) (nu : PartitionOf d) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (localSchurVector w n d i o₀ ho₀ hi hdn nu) (i.2 o₀) =
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector ℚ d d ((partitionEquiv d).symm nu))
      ((partitionEquiv d).symm (selectedPartition w n d i o₀ ho₀ hi)) := by
  rw [localSchurVector_coefficient]
  exact HallLittlewoodSchurStabilityR6.specialized_schur_coordinates h hb hs f d n d
    hdn le_rfl nu _

end Feit.FiniteSchurFactorCoordinatesR6
