import Feit.CarterPrincipalOriginalParameterR20
import Feit.HeckeA4PairDecompositionR19

/-! The original principal family has the SAME extension square parameter
on both labeled A4 factors, once the finite SL2 model is supplied at one
derived adapted target. No parameter anchor or replacement W is assumed. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalA4ParameterR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi ∅)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi ∅)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u))).Normal]

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

include hproduct htwo hunramified hequal hG1 hG2 hlam in
theorem exists_constant_parameter
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) ∅ (rho))
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) ∅ (rho)) q)
    (A : T → Representation.IntertwiningMap R R) (param : T → ℚ)
    (hA : ∀ a : T,
      A a ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) (X₀)
        (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
          (allBaseChoices C) ∅ (rho) a (hTall a a.property))) ∧
      A a ≠ 0 ∧ 1 < param a ∧
      (A a).toLinearMap * (A a).toLinearMap =
        ((param a : ℂ) - 1) • (A a).toLinearMap + (param a : ℂ) • 1 ∧
      LinearIndependent ℂ ![(A a).toLinearMap, 1])
    (mat : CoxeterMatrix T) (ell : (Fin 4 ⊕ Fin 4) ≃ T)
    (hleft : ∀ i j : Fin 4,
      mat (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
    (hodd : ∀ i j, ¬Even (mat i j) → param i = param j)
    (tau : Equiv.Perm T)
    (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
    (hparam : ∀ i, param (tau i) = param i) :
    0 < W.extension.z ∧ W.extension.z ≠ 0 ∧
    ∃ w : D.W, ∃ i : b.support,
      w * chosenWeyl C (hBN) (hroot hstruct) (hg) (allBaseChoices C) ∅
        (rho) (ell (Sum.inl 0)) (hTall _ (ell (Sum.inl 0)).property) * w⁻¹ =
          standardWall C (standardLongest C (allBaseChoices C)) ∅ i.val ∧
      ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →* G,
      (φ.comp upperHom).range = C.rootGroup i.val →
      (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val) →
      φ weyl ∈ D.N →
      (W.normalizations.data ⟨(ell (Sum.inl 0)).val,
        hTall _ (ell (Sum.inl 0)).property,
        hrays _ (ell (Sum.inl 0)).property⟩).2.2.1 = W.extension.z ^ 2 ∧
      ∀ a : T, param a = W.extension.z ^ 2 := by
  refine ⟨W.extension.z_positive, ne_of_gt W.extension.z_positive, ?_⟩
  have hp := CarterPrincipalOriginalParameterR20.exists_target_parameter
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F u hu lam hlam Xi hext hB r horder hweyl W T hTall hrays A param hA
    (ell (Sum.inl 0))
  obtain ⟨w, i, hwall, htarget⟩ := hp
  refine ⟨w, i, hwall, ?_⟩
  intro φ hupper hlower hweylN
  have hv := htarget φ hupper hlower hweylN
  have hanchor : param (ell (Sum.inl 0)) = W.extension.z ^ 2 :=
    hv.2.trans W.extension.z_square.symm
  refine ⟨hv.1.trans W.extension.z_square.symm, ?_⟩
  exact HeckeA4PairDecompositionR19.constant_parameter
    mat param ell hleft hodd tau htau hparam (W.extension.z ^ 2) hanchor

end Feit.CarterPrincipalA4ParameterR20
