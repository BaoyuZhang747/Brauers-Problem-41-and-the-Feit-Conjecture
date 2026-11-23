import Feit.CarterReturnRationalRealizationR22

/-! Identify the SAME retained generator family in the constructed rational
realization. The stored Phi generator law is transported with its whole
parameter family. No realization, operator family or original W is reselected. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CarterReturnRationalGeneratorR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterReturnRationalRealizationR22

/-- Equality transport of the parameter family preserves generator values. -/
theorem parameter_transport_generator (K E : Type*) [Field K] [Semiring E]
    [Algebra K E] {T : Type*} (M : CoxeterMatrix T) (q q' : T → K)
    (hq : q = q') (Phi : CoxeterHeckePresentationR2.Algebra K M q ≃ₐ[K] E)
    (i : T) :
    ((by rw [← hq]; exact Phi) : CoxeterHeckePresentationR2.Algebra K M q' ≃ₐ[K] E)
        (CoxeterHeckePresentationR2.generator K M q' i) =
      Phi (CoxeterHeckePresentationR2.generator K M q i) := by
  subst q'
  rfl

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J rho (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

/-- The normalized complex presentation still sends each generator to the stored A. -/
theorem complexPresentation_generator_value (i : data.core.shape.1) :
    complexPresentation C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data (CoxeterHeckePresentationR2.generator ℂ mat
          (fun j => algebraMap ℚ ℂ (data.core.param j)) i) = data.core.A i := by
  let K := FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
  have hparam :
      (fun i : data.core.shape.1 => algebraMap K ℂ (data.core.param i : K)) =
        (fun i : data.core.shape.1 => algebraMap ℚ ℂ (data.core.param i)) :=
    funext fun i => (map_ratCast (algebraMap K ℂ) (data.core.param i)).trans
      (eq_ratCast (algebraMap ℚ ℂ) (data.core.param i)).symm
  have hvalue := parameter_transport_generator ℂ
    (Representation.IntertwiningMap (R) (R)) mat
    (fun i : data.core.shape.1 => algebraMap K ℂ (data.core.param i : K))
    (fun i : data.core.shape.1 => algebraMap ℚ ℂ (data.core.param i))
    hparam data.realizations.Phi i
  have h := data.facts
  dsimp only [CarterReturnRealizationDataR22.Facts] at h
  obtain ⟨hrays, h⟩ := h
  obtain ⟨hM, hp, htail⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  exact hvalue.trans (htail.1 i)

/-- This supplies the original generator hypothesis to coefficient transport. -/
theorem rationalAction_generator_value (i : data.core.shape.1) :
    RationalHeckeSemilinearR2.rationalAction (R)
        (rationalRealization C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W data)
        (CoxeterHeckePresentationR2.generator ℚ mat data.core.param i) =
      (data.core.A i).toLinearMap := by
  change (rationalRealization C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W data
    (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ mat data.core.param i)).toLinearMap = _
  exact congrArg (fun f : Representation.IntertwiningMap (R) (R) => f.toLinearMap)
    ((rationalRealization_generator C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W data i).trans
      (complexPresentation_generator_value C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
        r horder hweyl W data i))

end Feit.CarterReturnRationalGeneratorR23
