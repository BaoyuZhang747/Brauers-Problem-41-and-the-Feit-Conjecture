import Feit.ClassicalDLSignedEquivarianceR7
import Feit.ClassicalRationalSeriesConjugacyInterfaceR7
import Feit.ClassicalBlockInnerGeometryR7

/-! Actual dual-parameter conjugacy derives preservation of the particular
rational series. SAME-R covariance and old signed-bijection uniqueness then
identify the stabilizers of the SAME chi and beta. No series-preservation
oracle or transformed-semiplicity premise is supplied. -/

noncomputable section
namespace Feit.ClassicalDLPairedStabilizersR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockDLCovarianceInterfaceR7 ClassicalRationalSeriesConjugacyInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)

include hclosed hp hchar hConjugacy hEquivariance in
theorem series_preserved_of_conjugate (D : BlockDatum F L)
    (A : PairedBlockAction F L p D) (lower : Bool)
    (s : rationalDual F L D lower) (hs : semisimple F L D s.val)
    (hconj : ∃x : rationalDual F L D lower,x*s*x⁻¹=(A.dualAction lower).symm s) :
    ∀beta : Irr (rationalGroup F L D lower),
      beta∈series p psi U D lower s ↔
        Irr.automorphism (A.primalAction lower) beta∈series p psi U D lower s := by
  obtain ⟨x,hx⟩ := hconj
  have ht : semisimple F L D ((A.dualAction lower).symm s).val := by
    rw [←hx]
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,inv_inv] using ClassicalBlockInnerGeometryR7.semisimple_conjugate
      F L D s.val x.val⁻¹ hs
  have he := hConjugacy D lower s ((A.dualAction lower).symm s) hs ht ⟨x,hx⟩
  intro beta
  have h := hEquivariance D A lower s hs beta
  rwa [←he] at h

variable (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hSigned : SignedSeriesBijectionInput p psi U)

include hclosed hp hchar hConjugacy hEquivariance hCovariance hSigned in
theorem fixed_iff_of_conjugate (D : BlockDatum F L) (A : PairedBlockAction F L p D)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (beta : Irr (rationalGroup F L D true)) (hbeta : beta∈series p psi U D true s)
    (heq : ∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ))
    (hconj : ∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) :
    Irr.automorphism (A.primalAction false) chi=chi ↔
      Irr.automorphism (A.primalAction true) beta=beta :=
  ClassicalDLSignedEquivarianceR7.fixed_iff F L p psi U hCovariance hSigned D A s hs hC
    chi hchi beta hbeta heq
    (series_preserved_of_conjugate F L p psi U hConjugacy hEquivariance D A true s hs hconj)

include hclosed hp hchar hConjugacy hEquivariance hCovariance hSigned in
theorem fixed_iff_of_parameter_fixed (D : BlockDatum F L) (A : PairedBlockAction F L p D)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (beta : Irr (rationalGroup F L D true)) (hbeta : beta∈series p psi U D true s)
    (heq : ∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ))
    (hfix : A.dualAction true s=s) :
    Irr.automorphism (A.primalAction false) chi=chi ↔
      Irr.automorphism (A.primalAction true) beta=beta := by
  apply fixed_iff_of_conjugate F L p psi U hConjugacy hEquivariance hCovariance hSigned
    D A s hs hC chi hchi beta hbeta heq
  refine ⟨1,?_⟩
  have h : (A.dualAction true).symm s=s := by
    apply (A.dualAction true).injective
    rw [MulEquiv.apply_symm_apply,hfix]
  simp only [one_mul,inv_one,mul_one,h]

end Feit.ClassicalDLPairedStabilizersR7
