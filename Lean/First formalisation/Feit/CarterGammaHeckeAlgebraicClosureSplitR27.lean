import Feit.CarterGammaHeckeGenericSemisimpleR27
import Feit.RegularTraceAlgebraicClosureSplitR27
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A constructed full matrix-product equivalence for the SAME original generic
Hecke family after extension to the algebraic closure of its rational-function
field. The generic trace hypothesis is discharged by the actual at-one/PBW proof.
No descent to the rational-function field or simple-label matching is asserted. -/
noncomputable section
open scoped TensorProduct Polynomial
namespace Feit.CarterGammaHeckeAlgebraicClosureSplitR27
open CoxeterHeckePresentationR2 CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterGammaCoxeterSystemR18 CarterGammaCoxeterWordsR18
open InvolutionWordLengthR17 FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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

include hJ hext hgen in
theorem exists_matrix_product (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (CoxeterHeckePresentationR2.Algebra (AlgebraicClosure (RatFunc ℂ)) M
        (fun i => algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))
          (algebraMap (Polynomial ℂ) (RatFunc ℂ)
            ((Polynomial.X : Polynomial ℂ) ^ a i))) ≃ₐ[AlgebraicClosure (RatFunc ℂ)]
          Π i, Matrix (Fin (d i)) (Fin (d i)) (AlgebraicClosure (RatFunc ℂ))) := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  let q : T → RatFunc ℂ := fun i => algebraMap (Polynomial ℂ) (RatFunc ℂ)
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  let H := CoxeterHeckePresentationR2.Algebra (RatFunc ℂ) M q
  let bK := CarterGammaHeckeBasisR25.basis C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen (RatFunc ℂ) q hodd
  letI : Module.Finite (RatFunc ℂ) H := Module.Finite.of_basis bK
  have htrace := CarterGammaHeckeGenericSemisimpleR27.generic_regularTraceForm_nondegenerate
    C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    RegularTraceAlgebraicClosureSplitR27.exists_matrix_product_of_isAlgClosed
      (RatFunc ℂ) H (AlgebraicClosure (RatFunc ℂ)) htrace
  refine ⟨n, d, hd, ⟨?_⟩⟩
  exact (HeckeScalarExtensionR18.scalarExtension
    (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)) M q).symm.trans e

end Feit.CarterGammaHeckeAlgebraicClosureSplitR27
