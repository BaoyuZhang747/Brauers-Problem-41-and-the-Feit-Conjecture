import Feit.OrdinaryUnitaryDatumPairR6
import Feit.CenteredStandardUnitaryPairR3

/-! Every actual standard GU/field semilinear action, transported through
the fixed signed Hermitian isometry, factors as a genuine signed GU
conjugation followed by an automorphism preserving the original U1/eta.
The GU factor is the ratio of two actual form isometries. No length-one
string, determinant correction, character fixation or supplement premise
is used. This is the geometric step in unequal203--219 and uniform127--139;
selection and the actual inertia correction are separate consumers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnitarySemilinearPairR6
open CenteredUnitaryCayleyR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryFiltrationR2 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 CenteredStandardSemilinearLiftR3
open CenteredUnitarySemilinearPairsR3 CenteredUnitaryCorrectedGroupsR3
open CenteredUnitaryCoefficientGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredHermitianStandardIsometryR3 HermitianIsometryGroupEquivR3
open FiniteFieldAutomorphismRestrictionR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def toRaw : MulAut (standardSU F K hquad (∑ s, lengths s)) ≃*
    MulAut (specialUnitarySubgroup F K hquad lengths) :=
  MulAut.congr (standardSpecialUnitaryEquiv F K hquad lengths).symm

theorem toRaw_apply (alpha : MulAut (standardSU F K hquad (∑ s, lengths s)))
    (u : specialUnitarySubgroup F K hquad lengths) :
    standardSpecialUnitaryEquiv F K hquad lengths (toRaw F K hquad lengths alpha u) =
      alpha (standardSpecialUnitaryEquiv F K hquad lengths u) := by
  exact (standardSpecialUnitaryEquiv F K hquad lengths).apply_symm_apply _

def semilinearRatio (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K) :
    unitarySubgroup F K hquad lengths :=
  ⟨sourceSemilinearUnit F K hquad lengths tau B * (scaleUnit F K hquad lengths tau)⁻¹,
    ratio_mem_unitary F K hquad lengths tau _
      (sourceSemilinearUnit_gram F K hquad lengths tau B)⟩

theorem semilinear_factor (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K) :
    toRaw F K hquad lengths
        (StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B tau) =
      OrdinaryUnitaryDatumPairR6.conjugation F K hquad lengths
        (semilinearRatio F K hquad lengths B tau) *
          correctedSpecialUnitary F K hquad lengths tau := by
  apply MulEquiv.ext
  intro u
  apply (standardSpecialUnitaryEquiv F K hquad lengths).injective
  rw [toRaw_apply]
  apply Subtype.ext
  rw [StandardSpecialUnitaryAutomorphismsR3.semilinear_val,
    standardSpecialUnitaryEquiv_val, standardSpecialUnitaryEquiv_val]
  rw [← sourceSemilinearUnit_coordinates F K hquad lengths tau B u.val]
  congr 1
  change _ = (sourceIsometry F K hquad lengths)⁻¹ *
    (OrdinaryUnitaryDatumPairR6.conjugation F K hquad lengths
      (semilinearRatio F K hquad lengths B tau)
      (correctedSpecialUnitary F K hquad lengths tau u)).val *
        sourceIsometry F K hquad lengths
  rw [OrdinaryUnitaryDatumPairR6.conjugation_val]
  change _ = (sourceIsometry F K hquad lengths)⁻¹ *
    ((sourceSemilinearUnit F K hquad lengths tau B * (scaleUnit F K hquad lengths tau)⁻¹) *
      (scaleUnit F K hquad lengths tau * unitsEquiv K lengths tau u.val *
        (scaleUnit F K hquad lengths tau)⁻¹) *
      (sourceSemilinearUnit F K hquad lengths tau B * (scaleUnit F K hquad lengths tau)⁻¹)⁻¹) *
        sourceIsometry F K hquad lengths
  group

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem corrected_mem_pair (tau : K ≃+* K) :
    correctedSpecialUnitary F K hquad lengths tau ∈
      EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p) := by
  apply EmbeddedPairAutomorphismsR3.mem_of_equiv _ _
    (UnipotentCharacterCoordinatesR3.specialUnitaryEquiv F K hquad lengths 1 zero_lt_one)
    (CenteredUnitaryHeisenbergR3.eta F K hquad lengths p)
    (SourceUnitaryStaircaseIsotypicR3.eta_original F K hquad lengths p)
    (correctedSpecialUnitary F K hquad lengths tau)
    (correctedFiltration F K hquad lengths tau 1 zero_lt_one)
  · intro u
    apply Subtype.ext
    rfl
  · exact CenteredUnitaryCorrectedCharactersR3.eta_invariant F K hquad lengths tau p
      (baseAlgEquiv F K tau p) (compatible F K tau p)

theorem exists_semilinear_pair_factor
    (B : standardGU F K hquad (∑ s, lengths s)) (tau : K ≃+* K) :
    ∃ g : unitarySubgroup F K hquad lengths,
      ∃ b : EmbeddedPairAutomorphismsR3.pairStabilizer
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad lengths)
        (SourceUnitaryStaircaseIsotypicR3.eta F K hquad lengths p),
      toRaw F K hquad lengths
          (StandardSpecialUnitaryAutomorphismsR3.semilinear F K hquad _ B tau) =
        OrdinaryUnitaryDatumPairR6.conjugation F K hquad lengths g * b.val :=
  ⟨semilinearRatio F K hquad lengths B tau,
    ⟨correctedSpecialUnitary F K hquad lengths tau, corrected_mem_pair F K hquad lengths p tau⟩,
    semilinear_factor F K hquad lengths B tau⟩

end Feit.OrdinaryUnitarySemilinearPairR6
