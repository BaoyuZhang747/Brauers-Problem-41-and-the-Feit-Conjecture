import Feit.SourceUnitaryConcretePrimalR7
import Feit.ClassicalDLSignedSelectionR7
import Feit.VirtualCentralizerTheorem

/-! The selected lower character is on the ORIGINAL rationalM inside SU(K/F).
Its signed induction formula uses the SAME original Lang coordinates and
its literal complex value field contains the original chi's field. The
actual inverse-dual parameter/semisimplicity/full containment are derived
from original labels. Only the exact old DL inputs remain explicit. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryDLSelectionR7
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
theorem exists_unique_beta (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi ∈ series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃! beta : Irr (rationalM F L d n lam hn hLang K hquad iK w),
      pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field := by
  obtain ⟨beta0,hbeta0,hunique⟩ := ClassicalDLSignedSelectionR7.exists_unique_beta_with_field
    F L p psi U hSigned hGalois D s
    (lower_semisimple F L d n lam hn w hw hcentral)
    (lower_full_rational F L d n lam hn w hw hcentral) (pullbackIrr eN chi) hchi
  let beta := pullbackIrr (eM).symm beta0
  have hback : pullbackIrr eM beta=beta0 := by
    ext g
    simp only [beta,pullbackIrr_apply,MulEquiv.symm_apply_apply]
  have hfield : chi.field≤beta.field := by
    change chi.field≤(pullbackIrr (eM).symm beta0).field
    rw [VirtualCentralizer.pullbackIrr_field]
    simpa only [VirtualCentralizer.pullbackIrr_field] using hbeta0.2.2
  refine ⟨beta,⟨?_,?_,hfield⟩,?_⟩
  · rw [hback]
    exact hbeta0.1
  · rw [hback]
    simpa only [pullbackIrr_apply] using hbeta0.2.1
  · intro beta' hb
    have he : pullbackIrr eM beta'=beta0 := by
      apply hunique _ ⟨hb.1,by simpa only [pullbackIrr_apply] using hb.2.1,?_⟩
      simpa only [VirtualCentralizer.pullbackIrr_field] using hb.2.2
    apply Irr.ext
    intro m
    have hv := congrArg (fun delta : Irr (rationalGroup F L D true) => delta ((eM).symm m)) he
    simpa only [beta,pullbackIrr_apply,MulEquiv.apply_symm_apply] using hv

end Feit.SourceUnitaryDLSelectionR7
