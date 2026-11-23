import Feit.SourceUnitaryLangCoordinatesR6
import Feit.FiniteClassicalLangStatementR6

/-! The separately registered positive-rank universal unitary Lang clause
supplies an actual solution for the literal ORIGINAL Frobenius permutation.
The SAME solution gives actual standard GU/SU coordinates and the SAME
original source matrix over the SAME quadratic-field embedding e.
No source-specific conjugator or fixed-group identification is assumed.
Only the universal GL Lang input is used; no Lang assertion for an arbitrary
connected Levi, SL or source stabilizer is made. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLangDescentR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 LangFixedTransporterR3
open InnerTwistFixedCoordinatesR6 StandardUnitaryFixedPointsR6
open SourceUnitaryFixedReindexR6 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)

include hn hLang in
theorem exists_solution : ∃ h : GeneralLinearGroup (Fin n) L,
    h⁻¹*standardF F L n h=permutation F L d n lam := by
  obtain ⟨h,hh⟩ := hLang n hn (permutation F L d n lam)
  refine ⟨h,?_⟩
  rw [standardF_apply]
  exact hh

def solution : GeneralLinearGroup (Fin n) L :=
  Classical.choose (exists_solution F L d n lam hn hLang)

theorem solution_equation :
    (solution F L d n lam hn hLang)⁻¹*standardF F L n (solution F L d n lam hn hLang)=
      permutation F L d n lam := Classical.choose_spec (exists_solution F L d n lam hn hLang)

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def equiv : fixedSubgroup (corrected F L d n lam) ≃* standardGU F K hquad n :=
  SourceUnitaryLangCoordinatesR6.fixedToStandard F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang)

theorem equiv_embedding (g : fixedSubgroup (corrected F L d n lam)) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (equiv F L d n lam hn hLang K hquad e g).val =
        solution F L d n lam hn hLang*reindexGL F L d n lam g.val*
          (solution F L d n lam hn hLang)⁻¹ :=
  SourceUnitaryLangCoordinatesR6.fixedToStandard_embedding F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) g

def specialEquiv : SourceUnitaryLangCoordinatesR6.sourceSpecial F L d n lam ≃*
    standardSU F K hquad n :=
  SourceUnitaryLangCoordinatesR6.specialToStandard F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang)

theorem specialEquiv_embedding (g : SourceUnitaryLangCoordinatesR6.sourceSpecial F L d n lam) :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (specialEquiv F L d n lam hn hLang K hquad e g).val =
        solution F L d n lam hn hLang*reindexGL F L d n lam g.val*
          (solution F L d n lam hn hLang)⁻¹ :=
  SourceUnitaryLangCoordinatesR6.specialToStandard_embedding F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang) g

def sourcePoint : standardGU F K hquad n :=
  SourceUnitaryLangCoordinatesR6.sourcePoint F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang)

theorem sourcePoint_embedding :
    FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom
      (sourcePoint F L d n lam hn hLang K hquad e).val =
        solution F L d n lam hn hLang*
          reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)*
            (solution F L d n lam hn hLang)⁻¹ :=
  SourceUnitaryLangCoordinatesR6.sourcePoint_embedding F L d n lam K hquad e
    (solution F L d n lam hn hLang) (solution_equation F L d n lam hn hLang)

end Feit.SourceUnitaryLangDescentR6
