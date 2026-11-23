import Feit.CarterGammaHeckeGenericSemisimpleR27
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The SAME original parameter-one Hecke algebra has a constructed Complex
matrix-product decomposition. Its group-algebra realization and regular trace
derive finite dimension and semisimplicity; no split model or label is supplied.
This special-fibre conclusion gives no RatFunc splitting or SAME-v assertion. -/
noncomputable section
namespace Feit.CarterGammaHeckeAtOneSplitR27
open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17
open RegularTraceSemisimplicityR27

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
  (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r)

local notation "M" => CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin
local notation "W" => generated (simple C hBN hroot hgeo longest J rho T hT)
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen

include hJ hext hgen in
theorem exists_matrix_product :
    ∃ (r : ℕ) (dim : Fin r → ℕ), (∀ i, NeZero (dim i)) ∧
      Nonempty (CoxeterHeckePresentationR2.Algebra ℂ M (fun _ => 1)
        ≃ₐ[ℂ] Π i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ) := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  let A0 := MonoidAlgebra ℂ W
  letI : FiniteDimensional ℂ A0 :=
    (MonoidAlgebra.basis W ℂ).finiteDimensional_of_finite
  letI : IsSemisimpleRing A0 := isSemisimple_of_regularTraceForm ℂ A0
    (group_regularTraceForm_nondegenerate ℂ W)
  let H1 := CoxeterHeckePresentationR2.Algebra ℂ M (fun _ => 1)
  let e0 : H1 ≃ₐ[ℂ] A0 := CoxeterHeckeAtOneR25.equiv ℂ (cs)
  letI : FiniteDimensional ℂ H1 := e0.symm.toLinearEquiv.finiteDimensional
  letI : IsSemisimpleRing H1 := e0.symm.toRingEquiv.isSemisimpleRing
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ H1

end Feit.CarterGammaHeckeAtOneSplitR27
