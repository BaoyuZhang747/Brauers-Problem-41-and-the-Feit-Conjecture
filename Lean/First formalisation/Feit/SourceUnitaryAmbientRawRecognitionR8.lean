import Feit.ClassicalAmbientRawActionR8
import Feit.SourceUnitaryConcretePrimalR7
import Feit.SourceUnitaryLangWordR7
import Feit.StandardUnitaryOuterFactorsR7
import Feit.SourceOptionalWordMatrixR8

/-! Literal original optional graph/field recognition with identity index correction.
No scalar-label multiplicity invariance or lower-subgroup preservation is required.
The rational correction uses the SAME original Lang solution and quadratic embedding. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryAmbientRawRecognitionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang

def inner : standardGU F K hquad n :=
  SourceUnitaryLangWordR7.innerElement F L d n lam hn hLang K hquad e 1
    (Commute.one_right _) (iterateFrobeniusEquiv L p k) b

theorem inner_embedding :
    unitEmbedding e.toRingHom (inner F L p d n lam hn b k hLang K hquad e).val=H*(matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  have hp := SourceUnitaryLangWordR7.innerElement_embedding F L d n lam hn hLang K hquad e
    1 (Commute.one_right _) (iterateFrobeniusEquiv L p k) b
  simpa only [inner,permutationUnit,map_one,mul_one] using hp

variable (tau : K≃+*K)
  (hs : ∀x,iterateFrobeniusEquiv L p k (e x)=
    e (tau x))

include hs in
theorem inner_action_matrix (x : GeneralLinearGroup (Fin n) L) (y : standardSU F K hquad n)
    (hy : unitEmbedding e.toRingHom (y).val=H*x*H⁻¹) :
    unitEmbedding e.toRingHom ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (inner F L p d n lam hn b k hLang K hquad e)*SourceOptionalWordActionR8.unitary F K hquad n b tau) y).val=
      H*matrixAction L (iterateFrobeniusEquiv L p k) b x*H⁻¹ := by
  change unitEmbedding e.toRingHom
    ((inner F L p d n lam hn b k hLang K hquad e).val*
      (SourceOptionalWordActionR8.unitary F K hquad n b tau y).val*(inner F L p d n lam hn b k hLang K hquad e).val⁻¹)=_
  rw [map_mul,map_mul,map_inv]
  have he := StandardUnitaryMatrixActionsR7.embedding_action L F n K hquad e
    (iterateFrobeniusEquiv L p k) tau hs b (toGU F K hquad n y)
  rw [SourceOptionalWordActionR8.unitary_toGU] at he
  change unitEmbedding e.toRingHom (SourceOptionalWordActionR8.unitary F K hquad n b tau y).val=
    matrixAction L (iterateFrobeniusEquiv L p k) b (unitEmbedding e.toRingHom y.val) at he
  rw [he,inner_embedding,hy]
  simpa only [mul_one,one_mul,inv_one] using
    conjugator_action H 1 (matrixAction L (iterateFrobeniusEquiv L p k) b) x

variable (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw
local notation "eG" => standardEquiv F L d n lam hn w hw hLang K hquad e
local notation "A" => ClassicalAmbientRawActionR8.primalAction F L p D b
  (iterateFrobeniusEquiv L p k) k (iterateFrobeniusEquiv_def L p k)

def standardAction : MulAut (standardSU F K hquad n) := MulAut.congr eG A

theorem standard_action (x : rationalGroup F L D false) :
    eG (A x)=standardAction F L p d n lam hn b k hLang K hquad e w hw (eG x) := by
  simp only [standardAction,MulAut.congr_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem standard_matrix (x : rationalGroup F L D false) :
    unitEmbedding e.toRingHom (standardAction F L p d n lam hn b k hLang K hquad e w hw (eG x)).val=
      H*matrixAction L (iterateFrobeniusEquiv L p k) b (show GeneralLinearGroup (Fin n) L from x.val)*H⁻¹ := by
  rw [←standard_action,standard_embedding,ClassicalAmbientRawActionR8.primal_square,ambient_eq]
  simp only [permutationUnit,map_one,one_mul,mul_one,inv_one]
  rfl

include hs in
theorem recognition :
    standardAction F L p d n lam hn b k hLang K hquad e w hw=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (inner F L p d n lam hn b k hLang K hquad e)*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (eG).surjective y
  apply Subtype.ext
  apply unitEmbedding_injective e.toRingHom
  exact (standard_matrix F L p d n lam hn b k hLang K hquad e w hw x).trans
    (inner_action_matrix F L p d n lam hn b k hLang K hquad e tau hs x.val _
      (standard_embedding F L d n lam hn w hw hLang K hquad e x)).symm

include hs in
theorem compensated (g : standardGU F K hquad n) :
    StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*(inner F L p d n lam hn b k hLang K hquad e)⁻¹)*standardAction F L p d n lam hn b k hLang K hquad e w hw=
      StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*SourceOptionalWordActionR8.unitary F K hquad n b tau := by
  rw [recognition F L p d n lam hn b k hLang K hquad e tau hs w hw]
  exact compensate (StandardUnitaryOuterFactorsR7.conjugationHom F K hquad n)
    g (inner F L p d n lam hn b k hLang K hquad e) (SourceOptionalWordActionR8.unitary F K hquad n b tau)

end Feit.SourceUnitaryAmbientRawRecognitionR8
