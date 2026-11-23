import Feit.CarterGammaHeckeFiniteSplitR27
import Feit.SplitSimpleQuadraticDeterminantR27

/-! One constructed finite splitting field works before all prescribed simple
actions. The actual original quadratic and centrality laws yield their positive
dimension, scalar and determinant power without a supplied split map or basis.
The counts are not identified with a residue or a SAME-v character. -/
noncomputable section
open scoped TensorProduct Polynomial Matrix
universe u
namespace Feit.CarterGammaLongestFiniteScalarR27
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
local notation "cs" => system C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen
local notation "K" => RatFunc ℂ
local notation "Ω" => AlgebraicClosure (RatFunc ℂ)

include hJ hext hgen in
theorem exists_finite_scalar_determinant (a : T → ℕ)
    (ha : ∀ i j, ¬Even (M i j) → a i = a j) :
    let q : T → K := fun i => algebraMap (Polynomial ℂ) K
      ((Polynomial.X : Polynomial ℂ) ^ a i)
    ∃ (r : ℕ) (dim : Fin r → ℕ), (∀ i, NeZero (dim i)) ∧
      ∃ PhiOmega : CoxeterHeckePresentationR2.Algebra Ω M (fun i => algebraMap K Ω (q i))
        ≃ₐ[Ω] Π i, Matrix (Fin (dim i)) (Fin (dim i)) Ω,
      ∃ F : IntermediateField K Ω, Module.Finite K F ∧
      ∃ PhiF : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap K F (q i))
        ≃ₐ[F] Π i, Matrix (Fin (dim i)) (Fin (dim i)) F,
        (∀ x, FiniteMatrixProductDescentR27.blockInclusion K Ω dim F (PhiF x) =
          PhiOmega (HeckeScalarExtensionR18.scalarExtension K Ω M q
            (FiniteMatrixProductDescentR27.tensorInclusion K Ω F
              (CoxeterHeckePresentationR2.Algebra K M q)
                ((HeckeScalarExtensionR18.scalarExtension K F M q).symm x)))) ∧
        (∀ i, FiniteMatrixProductDescentR27.blockInclusion K Ω dim F
            (PhiF (generator F M (fun j => algebraMap K F (q j)) i)) =
          PhiOmega (generator Ω M (fun j => algebraMap K Ω (q j)) i)) ∧
        ∀ (V : Type u) [AddCommGroup V] [Module F V] [Nontrivial V]
          (alpha : CoxeterHeckePresentationR2.Algebra F M (fun i => algebraMap K F (q i))
            →ₐ[F] Module.End F V) (halpha : MatrixProductSimpleActionR27.IsSimpleAction alpha)
          (l : List T) (hl : (cs).IsReduced l)
          (hmax : ∀ w : W, (cs).length w ≤ (cs).length ((cs).wordProd l)),
          ∃ (i : Fin r) (e : (Fin (dim i) → F) ≃ₗ[F] V),
            (∀ y v, e (PhiF y i *ᵥ v) = alpha y (e v)) ∧
            let bF := (Pi.basisFun F (Fin (dim i))).map e
            let xF := algebraMap K F (algebraMap (Polynomial ℂ) K (Polynomial.X : Polynomial ℂ))
            ∃ (c : T → ℕ) (z : F),
              0 < dim i ∧ dim i = Module.finrank F V ∧
              (∀ j, c j ≤ dim i) ∧
              (∀ j, (LinearMap.toMatrix bF bF
                (alpha (generator F M (fun k => algebraMap K F (q k)) j))).det =
                  (-1 : F) ^ (dim i - c j) * (xF ^ a j) ^ c j) ∧
              alpha (word (generator F M (fun j => algebraMap K F (q j))) l ^ 2) = z • 1 ∧
              (∀ z', alpha (word (generator F M (fun j => algebraMap K F (q j))) l ^ 2) =
                z' • 1 → z' = z) ∧
              z ^ dim i = xF ^ (2 * (l.map (fun j => a j * c j)).sum) := by
  classical
  dsimp only
  let q : T → K := fun i => algebraMap (Polynomial ℂ) K
    ((Polynomial.X : Polynomial ℂ) ^ a i)
  obtain ⟨r, dim, hdim, PhiOmega, F, hfinite, PhiF, hcompatible, hgenerators⟩ :=
    CarterGammaHeckeFiniteSplitR27.exists_finite_matrix_product
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen a ha
  refine ⟨r, dim, hdim, PhiOmega, F, hfinite, PhiF, hcompatible, hgenerators, ?_⟩
  intro V instAdd instModule instNontrivial alpha halpha l hl hmax
  let qF : T → F := fun i => algebraMap K F (q i)
  let xF : F := algebraMap K F (algebraMap (Polynomial ℂ) K (Polynomial.X : Polynomial ℂ))
  have hq (j : T) : qF j = xF ^ a j := by simp only [qF, q, xF, map_pow]
  have hodd : ∀ i j, ¬Even (M i j) → qF i = qF j := by
    intro i j hij
    simp only [hq, ha i j hij]
  have hquad (j : T) :
      (generator F M qF j - (xF ^ a j) • 1) * (generator F M qF j + 1) = 0 := by
    simpa only [_root_.Algebra.algebraMap_eq_smul_one, hq] using quadratic F M qF j
  have hcentral : ∀ y : CoxeterHeckePresentationR2.Algebra F M qF,
      word (generator F M qF) l ^ 2 * y = y * word (generator F M qF) l ^ 2 :=
    CarterGammaLongestHeckeCentralR26.maximal_word_square_central
      C hBN hroot hgeo longest J hJ rho T hT hlin hext hgen F qF hodd l hl hmax
  exact SplitSimpleQuadraticDeterminantR27.exists_basis_scalar_determinant dim
    PhiF alpha halpha (generator F M qF) xF a hquad l hcentral

end Feit.CarterGammaLongestFiniteScalarR27
