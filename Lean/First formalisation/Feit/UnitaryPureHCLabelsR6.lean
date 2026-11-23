import Feit.SourceSquareOrbitLabelsR6
import Feit.MarkedQuadraticOutsideLabelsR6

/-! Own-rank GL(K) labels and all upper GU labels on one actual doubled
common-period torus. The quadratic embedding, original source psi and norm
equivalences are retained. No HC or character-coefficient identity occurs. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryPureHCLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 QuadraticScalarFrobeniusR6
open QuadraticFiniteFieldTraceOneR2 ActualSourceScalarLabelsR5
open BoundedPermutationOrbitsR3

def level (l : ℕ) : ℕ := commonLevel (2*l)

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

local instance upperFinite (l : ℕ) :
    Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype

local instance lowerSquareFinite (l : ℕ) :
    Finite (fixedTorus ((inverseFrobenius F L)^2) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)

local instance lowerQuadraticFinite (l : ℕ) :
    Finite (fixedTorus (frobenius F K L hquad e) (level l)) :=
  MarkedQuadraticOutsideLabelsR6.quadraticFiniteTorus F K L hquad e (2*l)

abbrev upperPermutation (l : ℕ) : Equiv.Perm (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (torusAutomorphism (inverseFrobenius F L) (2*level l)).toEquiv

local instance upperOrbitFintype (l : ℕ) : Fintype (Orbits (upperPermutation F L l)) :=
  Fintype.ofFinite _

abbrev LowerLabel (l : ℕ) := Labels (frobenius F K L hquad e) (commonLevel l) ℂ l

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)

def lowerAt (alpha : LowerLabel F K L hquad e l) :
    Labels (frobenius F K L hquad e) (level l) ℂ l := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv K L l (level l)
    (commonLevel_pos (2*l)) (Nat.factorial_dvd_factorial (by omega)) alpha

def lowerScalar (alpha : LowerLabel F K L hquad e l) :
    ScalarLabels L ((inverseFrobenius F L)^2) (level l) l := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) (level l)) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L _ (commonLevel_pos (2*l))).to_subtype
  let lam : ScalarLabels L (frobenius F K L hquad e) (level l) l :=
    (labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) (level l) (commonLevel_pos (2*l)) l).symm
      (lowerAt F K L hquad e l alpha)
  exact transportLabels _ _ (square_eq F K L hquad e).symm (level l) l lam

def foldVector (alpha : LowerLabel F K L hquad e l) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (orbitDegree (upperPermutation F L l))
      (2*l) (2*l) :=
  SourceSquareOrbitLabelsR6.vector L (inverseFrobenius F L) (level l) l
    (lowerScalar F K L hquad e p psi l alpha) ℂ (2*l)

theorem foldVector_val (alpha : LowerLabel F K L hquad e l) :
    (foldVector F K L hquad e p psi l alpha).val =
      SquareOrbitPolynomialR6.polynomial (upperPermutation F L l)
        (SourceSquareOrbitLabelsR6.orbitPartition L (inverseFrobenius F L) (level l) l
          (lowerScalar F K L hquad e p psi l alpha)) ℂ (2*l) :=
  SourceSquareOrbitLabelsR6.vector_val _ _ _ _ _ _ _

abbrev Index := MultialphabetSchurBasisR6.Index (orbitDegree (upperPermutation F L l)) (2*l) (2*l)

def upperAt (i : Index F L l) :
    Labels (inverseFrobenius F L) (2*level l) ℂ (2*l) :=
  labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L)
    (2*level l) (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l)
    (ScalarOrbitSchurLabelsR6.ofIndex (upperPermutation F L l) (2*l) (2*l) i)

def upperLabel (i : Index F L l) : UnitaryLabels F L (2*l) :=
  (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*level l)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)).symm
    (upperAt F L p psi l i)

theorem upperLabel_at (i : Index F L l) :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*level l)
      (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)
      (upperLabel F L p psi l i)=upperAt F L p psi l i :=
  Equiv.apply_symm_apply _ _

theorem upperLabel_injective : Function.Injective (upperLabel F L p psi l) := by
  intro i j he
  have ha := congrArg (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l)
    (2*level l) (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)) he
  rw [upperLabel_at,upperLabel_at] at ha
  apply ScalarOrbitSchurLabelsR6.ofIndex_injective (upperPermutation F L l) (2*l) (2*l)
  exact (labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L)
    (2*level l) (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l)).injective ha

end Feit.UnitaryPureHCLabelsR6
