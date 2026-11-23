import Feit.ClassicalDLOriginalSelectionR7
import Feit.CharacterCovarianceSubgroupR8

/-! Registered SAME-R covariance on every lower character, transported to
original finite groups. Actual paired actions and dual conjugacy yield
membership in a subgroup, so subsequent products and inverses retain the
same induction operator and the same series. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalDLOriginalCovarianceR8
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockDLCovarianceInterfaceR7 ClassicalRationalSeriesConjugacyInterfaceR7
open VirtualFiberProduct
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi) (D : BlockDatum F L)
  (N M : Type) [Group N] [Group M]
  (eN : rationalGroup F L D false ≃* N) (eM : rationalGroup F L D true ≃* M)

def induction (beta : Irr M) (g : N) : ℂ :=
  sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue (eN.symm g)

def lowerSeries (s : rationalDual F L D true) : Set (Irr M) :=
  {beta | pullbackIrr eM beta∈series p psi U D true s}

include hclosed hp hchar in
theorem paired_covariance (hCovariance : DLAutomorphismCommutationInput F L p psi U)
    (A : PairedBlockAction F L p D) (aN : MulAut N) (aM : MulAut M)
    (hN : ∀x,eN (A.primalAction false x)=aN (eN x))
    (hM : ∀x,eM (A.primalAction true x)=aM (eM x)) :
    (aN,aM)∈CharacterCovarianceSubgroupR8.covariance N M (induction F L p psi U D N M eN eM) := by
  intro beta g
  have hc : (pullbackIrr eM (Irr.automorphism aM beta)).closureValue=
      fun m => (pullbackIrr eM beta).closureValue ((A.primalAction true).symm m) := by
    rw [←OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eM _ _ hM]
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe,Irr.automorphism_apply]
  have hn : (A.primalAction false).symm (eN.symm g)=eN.symm (aN.symm g) := by
    apply eN.injective
    apply aN.injective
    rw [←hN,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact (aN.apply_symm_apply g).symm
  change (sign p psi U D:ℂ)*U.induction D (pullbackIrr eM (Irr.automorphism aM beta)).closureValue (eN.symm g)=_
  rw [hc,hCovariance D A (pullbackIrr eM beta),hn]
  rfl

include hclosed hp hchar in
theorem paired_series (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
    (hEquivariance : SeriesEquivarianceInput p psi U)
    (A : PairedBlockAction F L p D) (aN : MulAut N) (aM : MulAut M)
    (hM : ∀x,eM (A.primalAction true x)=aM (eM x))
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hconj : ∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) :
    (aN,aM)∈CharacterCovarianceSubgroupR8.seriesPreserving N M (lowerSeries F L p psi U D M eM s) := by
  intro beta
  have h := ClassicalDLPairedStabilizersR7.series_preserved_of_conjugate
    F L p psi U hConjugacy hEquivariance D A true s hs hconj (pullbackIrr eM beta)
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism eM _ _ hM] at h
  exact h

include hclosed hp hchar in
theorem paired_compatible (hCovariance : DLAutomorphismCommutationInput F L p psi U)
    (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
    (hEquivariance : SeriesEquivarianceInput p psi U)
    (A : PairedBlockAction F L p D) (aN : MulAut N) (aM : MulAut M)
    (hN : ∀x,eN (A.primalAction false x)=aN (eN x))
    (hM : ∀x,eM (A.primalAction true x)=aM (eM x))
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hconj : ∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) :
    (aN,aM)∈CharacterCovarianceSubgroupR8.compatible N M
      (induction F L p psi U D N M eN eM) (lowerSeries F L p psi U D M eM s) :=
  ⟨paired_covariance F L p psi U D N M eN eM hCovariance A aN aM hN hM,
    paired_series F L p psi U D N M eM hConjugacy hEquivariance A aN aM hM s hs hconj⟩

end Feit.ClassicalDLOriginalCovarianceR8
