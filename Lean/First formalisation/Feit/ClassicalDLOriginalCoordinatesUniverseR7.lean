import Feit.ClassicalDLActualNormalizerR7
import Feit.OrdinaryIntersectionPacketCovarianceR6

/-! Transport the actual normalizer character criterion to an original
finite group and its literal subgroup through a commuting inclusion square.
Original source wrappers supply their already proved SAME-h equivalences.
Algebraic normalization remains explicit over every L-algebra in the actual
concrete block model; no finite-normalizer replacement is made. -/

noncomputable section
namespace Feit.ClassicalDLOriginalCoordinatesUniverseR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 VirtualFiberProduct

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (N : Type*) [Group N] (M : Subgroup N)
  (eN : rationalGroup F L D false ≃* N) (eM : rationalGroup F L D true ≃* M)

def upper (x : rationalGroup F L D true) : rationalGroup F L D false :=
  ⟨x.val,x.property.1⟩

variable (hincl : ∀x,(eM x).val=eN (upper F L D x))

include hincl in
theorem mem_lower_iff (g : N) :
    g∈M ↔(eN.symm g).val∈rationalGroup F L D true := by
  constructor
  · intro hg
    obtain ⟨x,hx⟩ := eM.surjective ⟨g,hg⟩
    have he : eN.symm g=upper F L D x := by
      apply eN.injective
      rw [MulEquiv.apply_symm_apply]
      exact (congrArg Subtype.val hx).symm.trans (hincl x)
    rw [he]
    exact x.property
  · intro hg
    let x : rationalGroup F L D true := ⟨(eN.symm g).val,hg⟩
    have he := hincl x
    change (eM x).val=eN (eN.symm g) at he
    rw [MulEquiv.apply_symm_apply] at he
    rw [←he]
    exact (eM x).property

def pulledAction (a : MulAut M) : MulAut (rationalGroup F L D true) :=
  (eM.trans a).trans eM.symm

theorem pulledAction_square (a : MulAut M) (x : rationalGroup F L D true) :
    eM (pulledAction F L D N M eM a x)=a (eM x) :=
  eM.apply_symm_apply _

include hincl in
theorem pulledAction_conjugation (g : N) (a : MulAut M)
    (ha : ∀m,(a m).val=g*m.val*g⁻¹) (x : rationalGroup F L D true) :
    (pulledAction F L D N M eM a x).val=(eN.symm g).val*x.val*(eN.symm g).val⁻¹ := by
  have he : upper F L D (pulledAction F L D N M eM a x)=
      eN.symm g * upper F L D x * (eN.symm g)⁻¹ := by
    apply eN.injective
    rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,←hincl,←hincl,
      pulledAction_square]
    exact ha (eM x)
  exact congrArg Subtype.val he

theorem pulled_fixed_iff (a : MulAut M) (beta : Irr M) :
    Irr.automorphism (pulledAction F L D N M eM a) (pullbackIrr eM beta)=pullbackIrr eM beta ↔
      Irr.automorphism a beta=beta := by
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eM
    (pulledAction F L D N M eM a) a (pulledAction_square F L D N M eM a) beta]
  constructor
  · intro h
    apply Irr.ext
    intro m
    have he := congrArg (fun chi : Irr (rationalGroup F L D true) => chi (eM.symm m)) h
    simpa only [pullbackIrr_apply,MulEquiv.apply_symm_apply] using he
  · intro h
    rw [h]

variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))

include hincl hp hchar hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem fixed_iff_mem (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (hCA : fullAlgebraicCentralizerContained F L D s)
    (beta : Irr M) (hbeta : pullbackIrr eM beta∈series p psi U D true s)
    (g : N) (hnorm : algebraicallyNormalizes (F:=F) (L:=L) D (eN.symm g))
    (a : MulAut M) (ha : ∀m,(a m).val=g*m.val*g⁻¹) :
    Irr.automorphism a beta=beta ↔g∈M := by
  have h := ClassicalDLActualNormalizerR7.fixed_iff_lower F L p psi U
    hPartition hConjugacy hEquivariance hNormalizer hLift D s hs hC hCA
    (pullbackIrr eM beta) hbeta (eN.symm g) hnorm
    (pulledAction F L D N M eM a)
    (pulledAction_conjugation F L D N M eN eM hincl g a ha)
  rw [pulled_fixed_iff F L D N M eM a beta] at h
  exact h.trans (mem_lower_iff F L D N M eN eM hincl g).symm

end Feit.ClassicalDLOriginalCoordinatesUniverseR7
