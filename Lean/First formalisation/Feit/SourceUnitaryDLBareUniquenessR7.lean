import Feit.SourceUnitaryDLSelectionR7

/-! SAME selected original beta, with uniqueness against ALL competitors
satisfying only the actual series and signed induction conditions.
The competitor does not supply field inclusion. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryDLBareUniquenessR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 SourceUnitaryConcreteDualR7
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (frobeniusIndex F L d n lam i)=w (frobeniusIndex F L d n lam j) ↔w i=w j)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (hcentral : FullProjectiveCentralizerR6.fullCentralizer L
      (Index L (inverseFrobenius F L) d n lam) (matrix L (inverseFrobenius F L) d n lam) ≤
    GeneralLinearWeightCentralizerR6.centralizer _ w L)
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
local notation "D" => datum F L d n lam hn w hw
local notation "s" => lowerParameter F L d n lam hn w hw hcentral
local notation "eN" => standardEquiv F L d n lam hn w hw hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn w hw hLang K hquad iK

include hclosed hp hchar hSigned hGalois in
theorem exists_beta_with_bare_uniqueness (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi ∈ series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃ beta : Irr (rationalM F L d n lam hn hLang K hquad iK w),
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr (rationalM F L d n lam hn hLang K hquad iK w),
        pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →
        gamma=beta) := by
  obtain ⟨beta,hbeta,_⟩ := SourceUnitaryDLSelectionR7.exists_unique_beta
    F L d n lam hn w hw hLang K hquad iK hcentral p psi U hSigned hGalois chi hchi
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2,?_⟩
  intro gamma hgamma heq
  obtain ⟨beta0,_,hunique⟩ := (hSigned D s
    (lower_semisimple F L d n lam hn w hw hcentral)
    (lower_full_rational F L d n lam hn w hw hcentral)).2 (pullbackIrr eN chi) hchi
  have hb : pullbackIrr eM beta=beta0 :=
    hunique _ ⟨hbeta.1,by simpa only [pullbackIrr_apply] using hbeta.2.1⟩
  have hg : pullbackIrr eM gamma=beta0 :=
    hunique _ ⟨hgamma,by simpa only [pullbackIrr_apply] using heq⟩
  apply Irr.ext
  intro m
  have h := congrArg (fun delta : Irr (rationalGroup F L D true) => delta ((eM).symm m)) (hg.trans hb.symm)
  simpa only [pullbackIrr_apply,MulEquiv.apply_symm_apply] using h

end Feit.SourceUnitaryDLBareUniquenessR7
