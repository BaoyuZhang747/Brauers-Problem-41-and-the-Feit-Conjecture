import Feit.FiniteDualGreenCoordinatesR3

/-! Actual full-dual Green formula functions on finite GL and standard GU.
The numerator is the already constructed minimal-degree norm-descended
Fourier/Newton/Schur product, and the denominator basis is the fixed normalized
Hall--Littlewood basis at Q=q or Q=-q. Evaluation uses canonical matrix primary
indices. Conjugacy invariance follows from the actual matrix kernel data.

The usual label uses componentwise transpose. Direct Schur-index wrappers and
the literal unitary sign are exposed separately. No irreducible-character
comparison, scalar-to-dual identification, or new published input is assumed.
The inherited Hall--Littlewood and nilpotent Jordan inputs remain explicit.
-/

noncomputable section
open scoped BigOperators
universe u v w t
namespace Feit.FiniteDualGreenMatrixValuesR4
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3
open FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3
open MultialphabetSymmetricCoordinatesR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Coordinates
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

omit [IsAlgClosed L] in
@[simp] theorem transposeLinearLabel_involutive (lam : LinearLabels F L n) :
    transposeLinearLabel F L n (transposeLinearLabel F L n lam) = lam := by
  apply Subtype.ext
  funext o
  exact YoungDiagram.transpose_transpose _

omit [IsAlgClosed L] in
@[simp] theorem transposeUnitaryLabel_involutive (lam : UnitaryLabels F L n) :
    transposeUnitaryLabel F L n (transposeUnitaryLabel F L n lam) = lam := by
  apply Subtype.ext
  funext o
  exact YoungDiagram.transpose_transpose _

/-- Direct alpha coordinates use the exact same fixed basis. -/
def directLinearCoordinate (alpha : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) : ℂ :=
  linearCoordinate h hb F L n (transposeLinearLabel F L n alpha) i

def directUnitaryCoordinate (alpha : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) : ℂ :=
  unitaryCoordinate h hb F L n (transposeUnitaryLabel F L n alpha) i

theorem linearCoordinate_eq_direct (lam : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n lam i =
      directLinearCoordinate h hb F L n (transposeLinearLabel F L n lam) i := by
  simp only [directLinearCoordinate, transposeLinearLabel_involutive]

theorem unitaryCoordinate_eq_direct (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n lam i =
      directUnitaryCoordinate h hb F L n (transposeUnitaryLabel F L n lam) i := by
  simp only [directUnitaryCoordinate, transposeUnitaryLabel_involutive]

theorem directLinearVector_val (alpha : LinearLabels F L n) :
    (linearVector F L n (transposeLinearLabel F L n alpha)).val =
      linearSchurProduct F L n alpha := by
  change linearExpression F L n (transposeLinearLabel F L n alpha) = _
  rw [linearExpression_eq_direct, transposeLinearLabel_involutive]

theorem directUnitaryVector_val (alpha : UnitaryLabels F L n) :
    (unitaryVector F L n (transposeUnitaryLabel F L n alpha)).val =
      directUnitaryExpression F L n alpha := by
  change unitaryExpression F L n (transposeUnitaryLabel F L n alpha) = _
  rw [unitaryExpression_eq_direct, transposeUnitaryLabel_involutive]

/-- The same unitary Schur product before the global positive-character sign. -/
def unitaryUnsignedVector (lam : UnitaryLabels F L n) :
    space ℂ (unitaryDegree F L (n := n)) n n :=
  ⟨unitarySchurProduct F L n lam, unitarySchurProduct_weighted F L n lam, by
    intro s
    unfold unitarySchurProduct
    rw [map_prod]
    exact Finset.prod_congr rfl (fun o _ => rename_unitarySchur F L n s o _)⟩

theorem unitaryVector_eq_signed (lam : UnitaryLabels F L n) :
    unitaryVector F L n lam =
      (-1 : ℂ) ^ unitarySignExponent F L n lam • unitaryUnsignedVector F L n lam := rfl

/-- Both the Fourier-level signs and Q=-q stay inside the constructed vectors
and basis; this factors out only the TV global positive-character sign. -/
theorem unitaryCoordinate_eq_signed (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n lam i =
      (-1 : ℂ) ^ (n / 2 + ∑ o,
        FiniteTorusDualLabelsR3.degree
          (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) (commonLevel n) ℂ n o *
          FiniteGreenAlphabetR3.partitionStatistic (lam.val o).transpose) *
      (unitaryBasis h hb F L n).repr (unitaryUnsignedVector F L n lam) i := by
  unfold unitaryCoordinate
  rw [unitaryVector_eq_signed, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

end Coordinates

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

/-- Actual full-dual complex value on an invertible matrix. -/
def linearValue (lam : LinearLabels F L (Fintype.card I)) (g : (Matrix I I F)ˣ) : ℂ :=
  linearCoordinate h hb F L (Fintype.card I) lam (linearIndex F L hJordan g)

def directLinearValue (alpha : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) : ℂ :=
  directLinearCoordinate h hb F L (Fintype.card I) alpha (linearIndex F L hJordan g)

theorem linearValue_eq_direct (lam : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan lam g =
      directLinearValue h hb F L hJordan
        (transposeLinearLabel F L (Fintype.card I) lam) g :=
  linearCoordinate_eq_direct h hb F L _ lam _

theorem linearValue_conjugate (lam : LinearLabels F L (Fintype.card I))
    (c g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan lam (c*g*c⁻¹) =
      linearValue h hb F L hJordan lam g := by
  unfold linearValue
  rw [linearIndex_conjugate]

theorem directLinearValue_conjugate (alpha : LinearLabels F L (Fintype.card I))
    (c g : (Matrix I I F)ˣ) :
    directLinearValue h hb F L hJordan alpha (c*g*c⁻¹) =
      directLinearValue h hb F L hJordan alpha g := by
  unfold directLinearValue
  rw [linearIndex_conjugate]

end Linear

section LinearN
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{0,0}) (n : ℕ)

/-- Only `card (Fin n)` is rewritten, retaining the same actual matrix. -/
def linearValueN (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) : ℂ :=
  linearValue h hb F L hJordan
    (cast (congrArg (LinearLabels F L) (Fintype.card_fin n).symm) lam) g

theorem linearValueN_conjugate (lam : LinearLabels F L n)
    (c g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearValueN h hb F L hJordan n lam (c*g*c⁻¹) =
      linearValueN h hb F L hJordan n lam g := by
  exact linearValue_conjugate h hb F L hJordan _ c g

end LinearN

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

/-- Actual standard GU value at its canonical primary index. -/
def unitaryValue (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) : ℂ :=
  unitaryCoordinate h hb F L n lam (standardIndex F K L hquad e hJordan n g)

def directUnitaryValue (alpha : UnitaryLabels F L n) (g : standardGU F K hquad n) : ℂ :=
  directUnitaryCoordinate h hb F L n alpha (standardIndex F K L hquad e hJordan n g)

theorem unitaryValue_eq_direct (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n lam g =
      directUnitaryValue h hb F K L hquad e hJordan n
        (transposeUnitaryLabel F L n lam) g :=
  unitaryCoordinate_eq_direct h hb F L n lam _

theorem unitaryValue_conjugate (lam : UnitaryLabels F L n) (c g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n lam (c*g*c⁻¹) =
      unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold unitaryValue
  rw [standardIndex_conjugate]

theorem directUnitaryValue_conjugate (alpha : UnitaryLabels F L n)
    (c g : standardGU F K hquad n) :
    directUnitaryValue h hb F K L hquad e hJordan n alpha (c*g*c⁻¹) =
      directUnitaryValue h hb F K L hquad e hJordan n alpha g := by
  unfold directUnitaryValue
  rw [standardIndex_conjugate]

end Unitary
end Feit.FiniteDualGreenMatrixValuesR4
