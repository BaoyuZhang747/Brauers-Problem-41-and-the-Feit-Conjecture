import Feit.CarterFiniteModelGeneratorConjugacyR18
import Feit.CarterExtremeFamilyReturnR18
import Feit.CyclicRepresentationGeneratorR18
import Feit.HeckeOriginalPrimitiveExtensionR18

/-! Local primitive extensions on the SAME actual coefficient model.
The original complex generator action derives the whole K Hecke action;
the SAME FamilyReturn extension supplies covariance and period. Only the
selected corner unit's innerness and period remain explicit component data.
No global matrix decomposition or semilinear fixedness is assumed. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelLocalPrimitiveExtensionR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open Representation PrimitiveIdempotentR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => CarterOriginalCoefficientActionR16.induced C (hg) J hJ (rhoK)
local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W.extension
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho

variable {ι : Type*} (hproduct : ReducedWordProduct C) (rayIndex : ι → (CarterOriginalExtremeFamilyR18.EligibleRay C hstruct hroot hlevi J rho))
  (A : ι → Representation.IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
    (C.parabolic b J)
    (MonoidHom.comp rho
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))
    (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho
      (rayIndex i).val (rayIndex i).property.1)))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)
  (Q : (Module.End ℂ (standardInducedSpace C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho))ˣ)
  (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
    (hroot hstruct) (original_geometry C hstruct hroot hlevi)
    F J hJ u hu rho Xi hext W.extension.z)
  (tau : Equiv.Perm ι)
  (hact : ∀ i, Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap)
  (mat : CoxeterMatrix ι)
  (hmat : ∀ i j, mat (tau i) (tau j) = mat i j)
  (hparam : ∀ i, parameter (tau i) = parameter i)

local notation "qK" => fun i : ι => (parameter i : Kc)
local notation "H" => CoxeterHeckePresentationR2.Algebra Kc mat (qK)
local notation "delta" => HeckeDiagramAutomorphismR18.automorphism Kc mat (qK)
  tau hmat (fun i => congrArg (fun a : ℚ => (a : Kc)) (hparam i))

variable (Psi : (CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))] Representation.IntertwiningMap ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))) ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))))
  (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat ((fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) i)).toLinearMap =
    (W.normalizations.data (rayIndex i)).2.2.2)

include hproduct hA hp hquad hQ hact hPsi in
/-- The original Q action yields the literal whole coefficient-field action. -/
theorem hecke_conjugacy (x : H) :
    (U).val * (Psi x).toLinearMap * (U).inv = (Psi ((delta) x)).toLinearMap := by
  exact CarterFiniteModelGeneratorConjugacyR18.psi_equivariant
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W.extension
    hproduct (fun i => (rayIndex i).val) (fun i => (rayIndex i).property.1)
    (fun i => W.normalizations.data (rayIndex i))
    (fun i => W.normalizations.valid (rayIndex i)) A hA parameter hp hquad Q hQ
    tau hact mat (qK) hmat
    (fun i => congrArg (fun a : ℚ => (a : Kc)) (hparam i)) Psi hPsi x

local notation "hHecke" => hecke_conjugacy C hstruct hroot hlevi F J hJ u hu
  rho hirr Xi hext hB r horder hweyl W hproduct rayIndex A hA parameter hp hquad
  Q hQ tau hact mat hmat hparam Psi hPsi
local notation "hCov" => CyclicRepresentationGeneratorR18.covariance
  F.phi (RK) W.extension.E W.extension.restriction
local notation "hPeriod" => CyclicRepresentationGeneratorR18.period F.phi W.extension.E

variable (e : (CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))))) (he : IsIdempotentElem e) (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, ((HeckeDiagramAutomorphismR18.automorphism (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))) tau hmat (fun i => congrArg (fun a : ℚ => (a : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))) (hparam i)))) a.val = (B.val * a * B.inv).val)
  (hBr : B ^ orderOf F.phi = 1)

/-- The prescribed extension is on the literal original Psi(p) range. -/
def extension (p : he.Corner) : Representation Kc
    (CyclicAutomorphismAmbient.Ambient F.phi) (LinearMap.range (Psi p.val).toLinearMap) :=
  HeckeOriginalPrimitiveExtensionR18.extension (RK) Psi e he (U) (delta) (hHecke)
    B hinner F.phi (hCov) (hPeriod) hBr p

local notation "Ext" => extension C hstruct hroot hlevi F J hJ u hu rho hirr
  Xi hext hB r horder hweyl W hproduct rayIndex A hA parameter hp hquad Q hQ
  tau hact mat hmat hparam Psi hPsi e he B hinner hBr

theorem extension_inl (p : he.Corner) (g : G) :
    (Ext) p (SemidirectProduct.inl g) = (Psi p.val).range.toRepresentation g :=
  HeckeOriginalPrimitiveExtensionR18.extension_inl (RK) Psi e he (U) (delta) (hHecke)
    B hinner F.phi (hCov) (hPeriod) hBr p g

/-- The value uses SAME W.extension.E and the selected supported inverse B. -/
theorem extension_generator_apply (p : he.Corner)
    (x : LinearMap.range (Psi p.val).toLinearMap) :
    (((Ext) p (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x).val : CPK) =
      W.extension.E (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
        (Psi B.inv.val (x.val : CPK)) :=
  HeckeOriginalPrimitiveExtensionR18.extension_generator_apply
    (RK) Psi e he (U) (delta) (hHecke) B hinner F.phi (hCov) (hPeriod) hBr p x

theorem extension_irreducible (p : he.Corner) (hprimitive : IsPrimitive p) :
    @Representation.IsIrreducible
      (CyclicAutomorphismAmbient.Ambient F.phi) Kc
      (LinearMap.range (Psi p.val).toLinearMap) inferInstance inferInstance
      (Submodule.addCommGroup (R := Kc) (M := CPK) (LinearMap.range (Psi p.val).toLinearMap))
      (Submodule.module (R := Kc) (M := CPK) (LinearMap.range (Psi p.val).toLinearMap))
      ((Ext) p) := by
  letI : NeZero (Nat.card G : Kc) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact HeckeOriginalPrimitiveExtensionR18.extension_irreducible
    (RK) Psi e he (U) (delta) (hHecke) B hinner F.phi (hCov) (hPeriod) hBr p hprimitive

variable [IsSimpleRing he.Corner]

/-- Copies in this selected simple corner have the same prescribed extension. -/
theorem exists_copy_equivalence (p q : he.Corner)
    (hprimitive : IsPrimitive p) (hprimitiveQ : IsPrimitive q) :
    ∃ a : he.Corner, q * a * p ≠ 0 ∧
      ∃ t : Representation.Equiv ((Ext) p) ((Ext) q),
        ∀ x, ((t x).val : CPK) = Psi q.val (Psi a.val (x.val : CPK)) := by
  letI : NeZero (Nat.card G : Kc) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact HeckeOriginalPrimitiveExtensionR18.exists_copy_equivalence
    (RK) Psi e he (U) (delta) (hHecke) B hinner F.phi (hCov) (hPeriod) hBr p q hprimitive hprimitiveQ

end Feit.CarterFiniteModelLocalPrimitiveExtensionR19
