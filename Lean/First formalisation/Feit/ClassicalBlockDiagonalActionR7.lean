import Feit.ClassicalBlockInnerGeometryR7
import Feit.ClassicalDLPairedStabilizersR7

/-! A rational element of the regular GL/GU block Levi acts by actual
conjugation on the determinant-one groups and by identity on the dual.
This constructs the diagonal paired action, with no determinant-one or
character-series preservation assumption on the regular-group element. -/

noncomputable section
open scoped Classical
namespace Feit.ClassicalBlockDiagonalActionR7
open Matrix GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockInnerGeometryR7 LangFixedTransporterR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L)

theorem word_identity (l : MatrixGL L D.n) :
    matrixWord F L D l 1 false (RingEquiv.refl L)=MulAut.conj l := by
  rw [matrixWord_inner]
  have h : permutationUnit L (1 : Equiv.Perm (Fin D.n))=1 := map_one _
  rw [h,mul_one]

variable (l : MatrixGL L D.n) (hl : l∈centralizer (Fin D.n) D.weight L)
  (hfixed : matrixFrobenius F L D.n D.permutation D.graph l=l)

theorem conjugate_det (y : MatrixGL L D.n) :
    GeneralLinearGroup.det (l*y*l⁻¹)=GeneralLinearGroup.det y := by
  simp only [map_mul,map_inv]
  calc
    _=(GeneralLinearGroup.det l*(GeneralLinearGroup.det l)⁻¹)*GeneralLinearGroup.det y := by ac_rfl
    _=_ := by rw [mul_inv_cancel,one_mul]

include hl hfixed in
theorem primal_stable (lower : Bool) (y : MatrixGL L D.n) :
    y∈rationalGroup F L D lower ↔MulAut.conj l y∈rationalGroup F L D lower := by
  have hd : y∈GeneralLinearGroup.det.ker ↔MulAut.conj l y∈GeneralLinearGroup.det.ker := by
    change GeneralLinearGroup.det y=1 ↔GeneralLinearGroup.det (l*y*l⁻¹)=1
    rw [conjugate_det]
  have hf := (inner_mem_iff (fixedSubgroup (matrixFrobenius F L D.n D.permutation D.graph))
    l hfixed y).symm
  have hp : y∈primal F L D.toFrobeniusDatum ↔MulAut.conj l y∈primal F L D.toFrobeniusDatum :=
    and_congr hd hf
  cases lower
  · exact hp
  · exact and_congr hp (inner_mem_iff (centralizer (Fin D.n) D.weight L) l hl y).symm

def pairedAction (p : ℕ) : PairedBlockAction F L p D where
  exponent := 0
  coefficient := RingEquiv.refl L
  powerEquation := by intro x; simp
  permutation := 1
  fibers := by intro i j; rfl
  graph := false
  primalInner := l
  dualInner := 1
  primalInner_mem := hl
  dualInner_mem := (centralizer (Fin D.n) D.weight L).one_mem
  primal_commutes := by
    rw [word_identity]
    exact conj_commutes_of_fixed _ l hfixed
  dual_commutes := by
    rw [show (1 : Equiv.Perm (Fin D.n)).symm=1 from rfl,word_identity,map_one]
    exact Commute.one_left _
  primalAction lower := InductionEquivariance.restrictAut (rationalGroup F L D lower)
    (MulAut.conj l) (primal_stable F L D l hl hfixed lower)
  primal_square lower y := by
    rw [word_identity]
    rfl
  dualAction lower := MulEquiv.refl _
  dual_square lower y x hx := by
    rw [show (1 : Equiv.Perm (Fin D.n)).symm=1 from rfl,word_identity,map_one]
    exact hx.symm

theorem primal_square (p : ℕ) (lower : Bool) (y : rationalGroup F L D lower) :
    ((pairedAction F L D l hl hfixed p).primalAction lower y).val=l*y.val*l⁻¹ := rfl

theorem dual_identity (p : ℕ) (lower : Bool) :
    (pairedAction F L D l hl hfixed p).dualAction lower=1 := rfl

variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hp hchar hEquivariance in
theorem series_preserved (lower : Bool) (s : rationalDual F L D lower)
    (hs : semisimple F L D s.val) (chi : Irr (rationalGroup F L D lower)) :
    chi∈series p psi U D lower s ↔
      Irr.automorphism ((pairedAction F L D l hl hfixed p).primalAction lower) chi∈series p psi U D lower s := by
  have h := hEquivariance D (pairedAction F L D l hl hfixed p) lower s hs chi
  have hi : ((pairedAction F L D l hl hfixed p).dualAction lower).symm s=s := rfl
  simpa only [hi] using h

end Feit.ClassicalBlockDiagonalActionR7
