import Feit.ClassicalDLOriginalCoordinatesR7
import Feit.ClassicalSpecialNormalizerR7
import Feit.ClassicalDLSelectedStabilizersR7
import Feit.VirtualCentralizerTheorem

/-! One character on the original literal subgroup simultaneously has bare
signed-series uniqueness, value-field containment, determinant-one algebraic
normalizer and paired-action stabilizer conclusions. All original actions
are tied to the concrete model by actual commuting equivalence squares. -/

noncomputable section
namespace Feit.ClassicalDLOriginalSelectionR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct

theorem pullback_fixed_iff {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (a : MulAut G) (b : MulAut H)
    (hsquare : ∀x,e (a x)=b (e x)) (chi : Irr H) :
    Irr.automorphism a (pullbackIrr e chi)=pullbackIrr e chi ↔Irr.automorphism b chi=chi := by
  rw [OrdinaryIntersectionPacketCovarianceR6.pullback_automorphism e a b hsquare]
  constructor
  · intro h
    apply Irr.ext
    intro x
    have hv := congrArg (fun theta : Irr G => theta (e.symm x)) h
    simpa only [pullbackIrr_apply,MulEquiv.apply_symm_apply] using hv
  · intro h
    rw [h]

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
  (D : BlockDatum F L) (N : Type) [Group N] (M : Subgroup N)
  (eN : rationalGroup F L D false ≃* N) (eM : rationalGroup F L D true ≃* M)
  (hincl : ∀x,(eM x).val=eN (ClassicalDLOriginalCoordinatesR7.upper F L D x))

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hincl in
theorem exists_beta (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s) (hCA : fullAlgebraicCentralizerContained F L D s)
    (chi : Irr N)
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀g : N,ClassicalSpecialNormalizerR7.specialNormalizes F L D (eN.symm g) →
        ∀a : MulAut M,(∀m,(a m).val=g*m.val*g⁻¹) →(Irr.automorphism a beta=beta ↔g∈M)) ∧
      (∀A : PairedBlockAction F L p D,
        (∃x : rationalDual F L D true,x*s*x⁻¹=(A.dualAction true).symm s) →
        ∀(aN : MulAut N)(aM : MulAut M),
          (∀x,eN (A.primalAction false x)=aN (eN x)) →
          (∀x,eM (A.primalAction true x)=aM (eM x)) →
          (Irr.automorphism aN chi=chi ↔Irr.automorphism aM beta=beta)) := by
  obtain ⟨beta0,hbeta0,_⟩ := ClassicalDLSelectedStabilizersR7.exists_unique_beta
    F L p psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift
    D s hs hC hCA (pullbackIrr eN chi) hchi
  let beta := pullbackIrr eM.symm beta0
  have hback : pullbackIrr eM beta=beta0 := by
    ext g
    simp only [beta,pullbackIrr_apply,MulEquiv.symm_apply_apply]
  have hbeta : pullbackIrr eM beta∈series p psi U D true s := by
    rw [hback]
    exact hbeta0.1
  have heq : ∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ) := by
    rw [hback]
    simpa only [pullbackIrr_apply] using hbeta0.2.1
  have hfield : chi.field≤beta.field := by
    change chi.field≤(pullbackIrr eM.symm beta0).field
    rw [VirtualCentralizer.pullbackIrr_field]
    simpa only [VirtualCentralizer.pullbackIrr_field] using hbeta0.2.2.1
  refine ⟨beta,hbeta,heq,hfield,?_,?_,?_⟩
  · intro gamma hgamma hgammaeq
    obtain ⟨base,_,hunique⟩ := (hSigned D s hs hC).2 (pullbackIrr eN chi) hchi
    have hc : pullbackIrr eM gamma=base := hunique _ ⟨hgamma,by
      simpa only [pullbackIrr_apply] using hgammaeq⟩
    have hb : pullbackIrr eM beta=base := hunique _ ⟨hbeta,by
      simpa only [pullbackIrr_apply] using heq⟩
    apply Irr.ext
    intro m
    have hv := congrArg (fun theta : Irr (rationalGroup F L D true) => theta (eM.symm m)) (hc.trans hb.symm)
    simpa only [pullbackIrr_apply,MulEquiv.apply_symm_apply] using hv
  · intro g hg a ha
    exact ClassicalDLOriginalCoordinatesR7.fixed_iff_mem F L D N M eN eM hincl
      p psi U hPartition hConjugacy hEquivariance hNormalizer hLift s hs hC hCA beta hbeta g
      ((ClassicalSpecialNormalizerR7.specialNormalizes_iff F L D (eN.symm g)).mp hg) a ha
  · intro A hconj aN aM hN hM
    have h := hbeta0.2.2.2.2 A hconj
    rw [←hback] at h
    rwa [pullback_fixed_iff eN (A.primalAction false) aN hN,
      pullback_fixed_iff eM (A.primalAction true) aM hM] at h

end Feit.ClassicalDLOriginalSelectionR7
