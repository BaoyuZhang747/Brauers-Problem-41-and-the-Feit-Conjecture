import Feit.CarterGammaHeckeAlgebraicClosureSplitR27
import Feit.FiniteMatrixProductDescentR27

/-! A constructed finite splitting extension for the SAME original generic
Hecke family. Its coefficient inclusion agrees with the single closure
decomposition chosen in this proof, on every element and on each generator. -/
noncomputable section
open scoped TensorProduct Polynomial
namespace Feit.CarterGammaHeckeFiniteSplitR27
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
local notation "K" => RatFunc ℂ
local notation "Ω" => AlgebraicClosure (RatFunc ℂ)

include hJ hext hgen in
theorem exists_finite_matrix_product (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    let q : T → K := fun i => algebraMap (Polynomial ℂ) K
      ((Polynomial.X : Polynomial ℂ) ^ a i)
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ ΦΩ : CoxeterHeckePresentationR2.Algebra Ω M (fun i => algebraMap K Ω (q i))
        ≃ₐ[Ω] Π i, Matrix (Fin (d i)) (Fin (d i)) Ω,
      ∃ F : IntermediateField K Ω, Module.Finite K F ∧
      ∃ ΦF : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap K F (q i))
        ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) F,
        (∀ x, FiniteMatrixProductDescentR27.blockInclusion K Ω d F (ΦF x) =
          ΦΩ (HeckeScalarExtensionR18.scalarExtension K Ω M q
            (FiniteMatrixProductDescentR27.tensorInclusion K Ω F
              (CoxeterHeckePresentationR2.Algebra K M q)
                ((HeckeScalarExtensionR18.scalarExtension K F M q).symm x)))) ∧
        ∀ i, FiniteMatrixProductDescentR27.blockInclusion K Ω d F
            (ΦF (generator F M (fun j => algebraMap K F (q j)) i)) =
          ΦΩ (generator Ω M (fun j => algebraMap K Ω (q j)) i) := by
  classical
  dsimp only
  letI : Fintype W := Fintype.ofFinite _
  let q : T → K := fun i => algebraMap (Polynomial ℂ) K
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  have hodd : ∀ i j, ¬Even (M i j) → q i = q j := by
    intro i j hij
    simp only [q, ha i j hij]
  let H := CoxeterHeckePresentationR2.Algebra K M q
  let bK := CarterGammaHeckeBasisR25.basis C hBN hroot hgeo longest J hJ
    rho T hT hlin hext hgen K q hodd
  letI : Module.Finite K H := Module.Finite.of_basis bK
  obtain ⟨n, d, hd, ⟨ΦΩ⟩⟩ :=
    CarterGammaHeckeAlgebraicClosureSplitR27.exists_matrix_product
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha
  let e := (HeckeScalarExtensionR18.scalarExtension K Ω M q).trans ΦΩ
  obtain ⟨F, hfinite, Φ, hcompatible⟩ :=
    FiniteMatrixProductDescentR27.exists_finite_descent K Ω d H e
  let ΦF := (HeckeScalarExtensionR18.scalarExtension K F M q).symm.trans Φ
  have hwhole (x : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap K F (q i))) :
      FiniteMatrixProductDescentR27.blockInclusion K Ω d F (ΦF x) =
        ΦΩ (HeckeScalarExtensionR18.scalarExtension K Ω M q
          (FiniteMatrixProductDescentR27.tensorInclusion K Ω F H
            ((HeckeScalarExtensionR18.scalarExtension K F M q).symm x))) :=
    hcompatible ((HeckeScalarExtensionR18.scalarExtension K F M q).symm x)
  refine ⟨n, d, hd, ΦΩ, F, hfinite, ΦF, hwhole, ?_⟩
  intro i
  have h := hwhole (generator F M (fun j => algebraMap K F (q j)) i)
  rw [HeckeScalarExtensionR18.scalarExtension_symm_generator,
    FiniteMatrixProductDescentR27.tensorInclusion_tmul] at h
  change FiniteMatrixProductDescentR27.blockInclusion K Ω d F
      (ΦF (generator F M (fun j => algebraMap K F (q j)) i)) =
    ΦΩ (HeckeScalarExtensionR18.scalarExtension K Ω M q
      (1 ⊗ₜ[K] generator K M q i)) at h
  rw [HeckeScalarExtensionR18.scalarExtension_generator] at h
  exact h

end Feit.CarterGammaHeckeFiniteSplitR27
