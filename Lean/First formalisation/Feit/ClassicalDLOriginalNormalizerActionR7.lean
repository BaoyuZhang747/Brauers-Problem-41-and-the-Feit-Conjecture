import Feit.ClassicalDLOriginalCoordinatesR7
import Feit.ClassicalSpecialNormalizerR7
import Feit.FiniteHeisenbergIsomorphismR3

/-! Actual algebraic normalization constructs the literal conjugation
automorphism of the original finite subgroup. The character criterion
therefore needs no supplied restriction automorphism or conjugation square. -/

noncomputable section
namespace Feit.ClassicalDLOriginalNormalizerActionR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 GeneralLinearWeightCentralizerR6
open VirtualFiberProduct

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (N : Type) [Group N] (M : Subgroup N)
  (eN : rationalGroup F L D false ≃* N) (eM : rationalGroup F L D true ≃* M)
  (hincl : ∀x,(eM x).val=eN (ClassicalDLOriginalCoordinatesR7.upper F L D x))

include hincl in
theorem mem_lower_iff_block (x : N) :
    x∈M ↔(eN.symm x).val∈centralizer (Fin D.n) D.weight L := by
  rw [ClassicalDLOriginalCoordinatesR7.mem_lower_iff F L D N M eN eM hincl]
  change ((eN.symm x).val∈rationalGroup F L D false ∧
    (eN.symm x).val∈centralizer (Fin D.n) D.weight L) ↔_
  exact ⟨fun h=>h.2,fun h=>⟨(eN.symm x).property,h⟩⟩

include hincl in
theorem conjugate_mem_iff (g : N)
    (hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D (eN.symm g)) (x : N) :
    g*x*g⁻¹∈M ↔x∈M := by
  rw [mem_lower_iff_block F L D N M eN eM hincl,
    mem_lower_iff_block F L D N M eN eM hincl]
  have h := ((ClassicalSpecialNormalizerR7.specialNormalizes_iff F L D (eN.symm g)).mp hg)
    L (eN.symm x).val
  change (eN.symm x).val∈centralizer (Fin D.n) D.weight L ↔
    (eN.symm g).val*(eN.symm x).val*(eN.symm g).val⁻¹∈centralizer (Fin D.n) D.weight L at h
  simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using h.symm

def action (g : N)
    (hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D (eN.symm g)) : MulAut M :=
  FiniteHeisenbergIsomorphismR3.restriction M M (MulAut.conj g)
    (conjugate_mem_iff F L D N M eN eM hincl g hg)

theorem action_val (g : N)
    (hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D (eN.symm g)) (m : M) :
    (action F L D N M eN eM hincl g hg m).val=g*m.val*g⁻¹ := rfl

variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))

include hincl hp hchar hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem fixed_iff_mem (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s) (hCA : fullAlgebraicCentralizerContained F L D s)
    (beta : Irr M) (hbeta : pullbackIrr eM beta∈series p psi U D true s)
    (g : N) (hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D (eN.symm g)) :
    Irr.automorphism (action F L D N M eN eM hincl g hg) beta=beta ↔g∈M :=
  ClassicalDLOriginalCoordinatesR7.fixed_iff_mem F L D N M eN eM hincl
    p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s hs hC hCA beta hbeta g
    ((ClassicalSpecialNormalizerR7.specialNormalizes_iff F L D (eN.symm g)).mp hg)
    (action F L D N M eN eM hincl g hg) (action_val F L D N M eN eM hincl g hg)

end Feit.ClassicalDLOriginalNormalizerActionR7
