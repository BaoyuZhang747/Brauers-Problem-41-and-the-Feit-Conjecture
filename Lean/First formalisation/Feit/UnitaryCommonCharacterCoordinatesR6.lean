import Feit.UnitaryCommonSchurLabelsR6
import Feit.SignedCharacterCoordinatesR6
import Feit.GreenAllRankActionsR6

/-! Normalized coordinates and evaluation for actual canonical GU characters
on one stable finite alphabet. Inversion is proved from the old canonical
classification and genuine irreducible orthogonality. The zero-rank branch
uses the actual trivial matrix group. There is no HC or DL product input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.UnitaryCommonCharacterCoordinatesR6
open UnitaryCommonSchurLabelsR6 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open GreenAllRankCharactersR6 FullGreenFormulaClassificationInputR5
open BoundedPermutationOrbitsR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def zeroLabel : UnitaryLabels F L 0 := ⟨fun _ => ⊥, by simp⟩

theorem unitaryFull_surjective (hcover : UnitaryCharacterExhaustionInput h hb hJordan hGU)
    (n : ℕ) : Function.Surjective (unitaryFull h hb hJordan hGU F K L hquad e n) := by
  intro chi
  by_cases hn : 0<n
  · obtain ⟨lam,hlam⟩ := hcover F K L hquad e n hn chi
    exact ⟨lam, (unitaryFull_pos h hb hJordan hGU F K L hquad e n hn lam).trans hlam⟩
  · have hz : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    refine ⟨zeroLabel F L, ?_⟩
    exact (unitaryFull_zero h hb hJordan hGU F K L hquad e _).trans
      (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad chi).symm

variable (N n : ℕ) (hn : n≤N)

abbrev Space := MultialphabetSymmetricCoordinatesR3.space ℂ
  (orbitDegree (permutation F L N)) N n

def character (i : Index F L N n) : Irr (standardGU F K hquad n) :=
  unitaryFull h hb hJordan hGU F K L hquad e n (labelEquiv F L p psi N n hn i)

theorem character_injective (hsep : UnitaryFormulaInjectivityInput h hb hJordan) :
    Function.Injective (character F K L hquad e p psi h hb hJordan hGU N n hn) :=
  (GreenAllRankActionsR6.unitaryFull_injective h hb hJordan hGU F K L hquad e hsep n).comp
    (labelEquiv F L p psi N n hn).injective

theorem character_surjective (hcover : UnitaryCharacterExhaustionInput h hb hJordan hGU) :
    Function.Surjective (character F K L hquad e p psi h hb hJordan hGU N n hn) :=
  (unitaryFull_surjective F K L hquad e h hb hJordan hGU hcover n).comp
    (labelEquiv F L p psi N n hn).surjective

def basis : Module.Basis (Index F L N n) ℂ (Space F L N n) :=
  MultialphabetSchurBasisR6.basis h hb ht ℂ (orbitDegree (permutation F L N)) N n
    (FinitePointPartitionLabelsR6.orbitDegree_pos _)

def evaluation : Space F L N n →ₗ[ℂ] (standardGU F K hquad n → ℂ) :=
  SignedCharacterCoordinatesR6.evaluation (basis F L h hb ht N n)
    (character F K L hquad e p psi h hb hJordan hGU N n hn) (sign F L p psi N n hn)

def coordinates : (standardGU F K hquad n → ℂ) →ₗ[ℂ] Space F L N n :=
  SignedCharacterCoordinatesR6.coordinates (basis F L h hb ht N n)
    (character F K L hquad e p psi h hb hJordan hGU N n hn) (sign F L p psi N n hn)

theorem coordinates_evaluation (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (P : Space F L N n) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU N n hn
      (evaluation F K L hquad e p psi h hb ht hJordan hGU N n hn P) = P :=
  SignedCharacterCoordinatesR6.coordinates_evaluation _ _ _
    (character_injective F K L hquad e p psi h hb hJordan hGU N n hn hsep)
    (sign_square F L p psi N n hn) P

theorem coordinates_character (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (i : Index F L N n) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU N n hn
      (character F K L hquad e p psi h hb hJordan hGU N n hn i) =
      sign F L p psi N n hn i • basis F L h hb ht N n i :=
  SignedCharacterCoordinatesR6.coordinates_irreducible _ _ _
    (character_injective F K L hquad e p psi h hb hJordan hGU N n hn hsep) i

theorem evaluation_coordinates_representation
    (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (hcover : UnitaryCharacterExhaustionInput h hb hJordan hGU)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (R : Representation ℂ (standardGU F K hquad n) W) :
    evaluation F K L hquad e p psi h hb ht hJordan hGU N n hn
      (coordinates F K L hquad e p psi h hb ht hJordan hGU N n hn R.character) =
      R.character :=
  SignedCharacterCoordinatesR6.evaluation_coordinates_representation _ _ _
    (character_injective F K L hquad e p psi h hb hJordan hGU N n hn hsep)
    (character_surjective F K L hquad e p psi h hb hJordan hGU N n hn hcover)
    (sign_square F L p psi N n hn) R

end Feit.UnitaryCommonCharacterCoordinatesR6
