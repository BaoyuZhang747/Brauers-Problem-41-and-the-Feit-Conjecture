import Feit.CarterFiniteModelConstituentFieldR20
import Feit.SourcePositiveHeckeSplitR2
import Feit.SplitMatrixTensorR2

/-! Construct one rational matrix decomposition from the registered Type A
background inputs and the SAME rational tensor identification. Every original
constituent then has value field contained in the source character field.
No component stability or extension-field assertion is used. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelA4ConstituentFieldR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "FM" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (ρK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "RC" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp ρ (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J ρ

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})

include hBasis hAbsolute in
theorem constituent_field_le
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl)
    {κ : Type*} (rayIndex : κ → Ray) (mat : CoxeterMatrix κ) (param : κ → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat
      (fun i => algebraMap ℚ K (param i)) ≃ₐ[K] Representation.IntertwiningMap (RK) (RK))
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator K mat
      (fun j => algebraMap ℚ K (param j)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    (s : ℚ) (hs : s ≠ 0)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
        CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2))) :
    ∀ (eta : Irr G)
      (f : Representation.IntertwiningMap eta.realization.representation (RC)),
      f ≠ 0 → eta.field ≤ characterField ρ.character := by
  obtain ⟨m, dim, hdim, ⟨eA⟩⟩ := SourcePositiveHeckeSplitR2.typeA_split
    hBasis hAbsolute 5 (by decide) (s ^ 2) (sq_pos_of_ne_zero hs)
  letI : ∀ i, NeZero (dim i) := hdim
  let n : Fin m → Type := fun i => Fin (dim i)
  let pn : Fin m × Fin m → Type := fun i => n i.1 × n i.2
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
  let j0 : ∀ i : Fin m × Fin m, pn i := fun _ => (0, 0)
  intro eta f hf
  exact CarterFiniteModelConstituentFieldR20.constituent_field_le
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    r horder hweyl W rayIndex mat param Psi hPsi pn (eH.trans ET) j0 eta f hf

end Feit.CarterFiniteModelA4ConstituentFieldR21
