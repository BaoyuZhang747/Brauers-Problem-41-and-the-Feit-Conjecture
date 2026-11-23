import Feit.SourceSingleStringFullGreenR6
import Feit.CenteredStandardSpecialUnitaryR3

/-! The same actual centered signed SU and GU groups in canonical rank
coordinates, for arbitrary strings. The determinant-one inclusion square is
proved through the fixed Hermitian isometry and rank reindexing. These maps
allow literal constituent counts to be transported without a character
comparison premise. No source rank formula is assumed here beyond the
ordinary matrix dimension equality supplied by its proved family formula. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinaryUnitaryDatumCoordinatesR6
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3
open CenteredUnitaryTransvectionsR3 CenteredUnitaryUnipotentGenerationR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

def rankEquiv {n m : ℕ} (heq : n = m) : standardSU F K hquad n ≃* standardSU F K hquad m := by
  rw [heq]

theorem reindex_toGU {n m : ℕ} (heq : n = m) (g : standardSU F K hquad n) :
    HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr heq)
      (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv (toGU F K hquad n g) =
      toGU F K hquad m (rankEquiv F K hquad heq g) := by
  subst m
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

variable {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (n : ℕ) (hsize : ∑ s, lengths s = n)

def specialEquiv : specialUnitarySubgroup F K hquad lengths ≃* standardSU F K hquad n :=
  (standardSpecialUnitaryEquiv F K hquad lengths).trans (rankEquiv F K hquad hsize)

theorem ambient_square (g : specialUnitarySubgroup F K hquad lengths) :
    SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad lengths n hsize
        (specialUnitaryInclusion F K hquad lengths g) =
      toGU F K hquad n (specialEquiv F K hquad lengths n hsize g) := by
  change HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr hsize)
    (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv
      (standardUnitaryEquiv F K hquad lengths (sourceToGU F K hquad lengths g)) = _
  rw [← standardSpecialUnitaryEquiv_toGU]
  exact reindex_toGU F K hquad hsize (standardSpecialUnitaryEquiv F K hquad lengths g)

end Feit.OrdinaryUnitaryDatumCoordinatesR6
