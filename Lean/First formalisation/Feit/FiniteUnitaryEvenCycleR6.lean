import Feit.UnitaryPairedRegularEmbeddingR6
import Feit.FiniteFrobeniusRegularCarrierR6
import Feit.QuadraticOutsidePairingR6

/-! Actual even-cycle unitary torus matrices. The SAME embedding of K in L
identifies inverse-Frobenius period 2s with K-Frobenius period s. Regular
multiplication over K, paired with its inverse conjugate transpose, gives
an injective map into standard GU_(2s). Its literal determinant is the
existing unitary torus norm. No geometric maximality or rho claim is made. -/

noncomputable section
namespace Feit.FiniteUnitaryEvenCycleR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 QuadraticFiniteFieldTraceOneR2
open QuadraticScalarFrobeniusR6 QuadraticOutsidePairingR6 SourceSquaredTorusPairingR6
open FiniteTorusNormR3 ScalarTorusNormDivisorsR3
open CenteredStandardUnitaryGroupR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def quadraticTorusEquiv (s : ℕ) : fixedTorus (inverseFrobenius F L) (2*s) ≃*
    fixedTorus (QuadraticScalarFrobeniusR6.frobenius F K L hquad e) s :=
  (squareEquiv (inverseFrobenius F L) s).symm.trans
    (torusCast _ _ (square_eq F K L hquad e) s)

@[simp] theorem quadraticTorusEquiv_val (s : ℕ)
    (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    (quadraticTorusEquiv F K L hquad e s x).val=x.val := by
  change (torusCast _ _ (square_eq F K L hquad e) s
    ((squareEquiv (inverseFrobenius F L) s).symm x)).val=x.val
  rw [torusCast_val]
  rfl

variable (s : ℕ) (hs : 0<s)

def regular : fixedTorus (inverseFrobenius F L) (2*s) →*
    Matrix.GeneralLinearGroup (Fin s) K := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact (FiniteFrobeniusRegularCarrierR6.embedding K L s hs).comp
    (quadraticTorusEquiv F K L hquad e s).toMonoidHom

theorem regular_injective : Function.Injective (regular F K L hquad e s hs) := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact (FiniteFrobeniusRegularCarrierR6.embedding_injective K L s hs).comp
    (quadraticTorusEquiv F K L hquad e s).injective

def embedding : fixedTorus (inverseFrobenius F L) (2*s) →* standardGU F K hquad (2*s) :=
  (UnitaryPairedRegularEmbeddingR6.pairedHom F K hquad s).comp
    (regular F K L hquad e s hs)

theorem embedding_injective : Function.Injective (embedding F K L hquad e s hs) :=
  (UnitaryPairedRegularEmbeddingR6.pairedHom_injective F K hquad s).comp
    (regular_injective F K L hquad e s hs)

theorem regular_determinant (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e s hs x))=
      normProduct ((inverseFrobenius F L)^2) s x.val := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  have hn := congrArg Subtype.val
    (FiniteFrobeniusRegularCarrierR6.determinant_torusNorm K L s hs
      (quadraticTorusEquiv F K L hquad e s x))
  change embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e s hs x))=
    normProduct ((scalarFrobenius K L)^1) (s/1) (quadraticTorusEquiv F K L hquad e s x).val at hn
  simp only [pow_one,Nat.div_one,quadraticTorusEquiv_val] at hn
  change embeddedUnit F K L e (Matrix.GeneralLinearGroup.det (regular F K L hquad e s hs x))=
    normProduct (QuadraticScalarFrobeniusR6.frobenius F K L hquad e) s x.val at hn
  rw [← square_eq F K L hquad e] at hn
  exact hn

theorem determinant_torusNorm (x : fixedTorus (inverseFrobenius F L) (2*s)) :
    DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*s)
        (embedding F K L hquad e s hs x))=
      normTo (inverseFrobenius F L) (2*s) 1 (one_dvd (2*s)) x := by
  apply Subtype.ext
  rw [DeterminantScalarTorusR5.unitaryUnitsEquiv_val]
  change embeddedUnit F K L e
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*s)
      (UnitaryPairedRegularEmbeddingR6.pairedHom F K hquad s
        (regular F K L hquad e s hs x))).val=_
  rw [UnitaryPairedRegularEmbeddingR6.pairedHom_det]
  rw [← squareNorm_embedded F K L hquad e]
  rw [squareNorm_val,embeddedSquare_val,regular_determinant]
  change normProduct ((inverseFrobenius F L)^2) s x.val *
    inverseFrobenius F L (normProduct ((inverseFrobenius F L)^2) s x.val)=
      normProduct ((inverseFrobenius F L)^1) ((2*s)/1) x.val
  simp only [pow_one,Nat.div_one]
  rw [← FiniteTorusNormTowerR3.normProduct_tower (inverseFrobenius F L) 2 s]
  simp [normProduct_succ,normProduct_zero]

end Feit.FiniteUnitaryEvenCycleR6
