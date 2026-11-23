import Feit.SpecialLinearLeviPolynomialR8
import Feit.SourceLinearB00LeviSchemeR8
import Feit.SourceUnitaryB00LeviSchemeR8
import Feit.SourceB00SchemeFrobeniusR8
import Feit.SkewFaithfulRestrictionR8

/-! Original Frobenius on the SAME conjugated source Levi, with its literal
point formula and the original B00 commutation law. The source Lang equation
and actual weight fibers derive the restriction. Monic cancellation reflects
the upper commutation, so no lower commutation or preservation is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceLeviFrobeniusSchemeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open SpecialLinearCentralizerSchemeR6 SpecialLinearConjugateAmbientSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam

theorem source_matrix_equation : permutationUnit L (1:Equiv.Perm (Fin n))*
    StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) false H=
      H*permutationUnit L v := by
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,one_mul]
  exact SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang

variable (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
section Weight
variable (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "WF" => w ∘ (idx).symm

def lowerF : End (specialGroup L (Fin n) WF) :=
  SpecialLinearLeviPolynomialR8.lowerWord F L (Fin n) p f hq 1 v false H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)

theorem lowerF_square : lowerF F L d n lam hn hLang p f hq w hw ≫
    inclusion L (Fin n) WF H=inclusion L (Fin n) WF H ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 :=
  SpecialLinearLeviPolynomialR8.lowerWord_square F L (Fin n) p f hq 1 v false H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)

theorem lowerF_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Fin n) WF).X) :
    (pointEquiv L (Fin n) WF A (x ≫ (lowerF F L d n lam hn hLang p f hq w hw).hom.hom)).val=
      SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p f false A v
        (pointEquiv L (Fin n) WF A x).val :=
  SpecialLinearLeviPolynomialR8.lowerWord_point F L (Fin n) p f hq 1 v false H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw) A x
end Weight

variable [Algebra (ZMod p) F]
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=
      weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "WF" => W ∘ (idx).symm
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c hc
local notation "sigmaM" => SourceLinearB00LeviSchemeR8.leviAction F L p d n lam hn hLang z hgraph c hc
local notation "sigmaG" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c hc

theorem b00_commutes_F (b : B00) :
    (sigmaM b).hom ≫ lowerF F L d n lam hn hLang p f hq W hW=
      lowerF F L d n lam hn hLang p f hq W hW ≫ (sigmaM b).hom := by
  let i:=inclusion L (Fin n) WF H
  letI : Mono i:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF H
  exact SkewFaithfulRestrictionR8.lower_commute i (sigmaM b) (sigmaG b)
    (lowerF F L d n lam hn hLang p f hq W hW)
    (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)
    (SourceLinearB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang z hgraph c hc b)
    (lowerF_square F L d n lam hn hLang p f hq W hW).symm
    (SourceB00SchemeFrobeniusR8.Linear.commutes_F F L p d n lam hn hLang W c hc f hq b)

end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
local notation "idx" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam

theorem source_matrix_equation : permutationUnit L (1:Equiv.Perm (Fin n))*
    StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) true H=
      H*permutationUnit L v := by
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  rw [hp,one_mul]
  change MatrixGraphFrobeniusR3.inverseTranspose
    (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) H)=H*permutationUnit L v
  simpa only [StandardUnitaryFixedPointsR6.standardF_apply] using
    SourceStandardFrobeniusIndexR7.Unitary.solution_standardF F L d n lam hn hLang

variable (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
section Weight
variable (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
local notation "WF" => w ∘ (idx).symm

def lowerF : End (specialGroup L (Fin n) WF) :=
  SpecialLinearLeviPolynomialR8.lowerWord F L (Fin n) p f hq 1 v true H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Unitary.standardWeights_fibers F L d n lam w hw)

theorem lowerF_square : lowerF F L d n lam hn hLang p f hq w hw ≫
    inclusion L (Fin n) WF H=inclusion L (Fin n) WF H ≫
      SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 :=
  SpecialLinearLeviPolynomialR8.lowerWord_square F L (Fin n) p f hq 1 v true H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Unitary.standardWeights_fibers F L d n lam w hw)

theorem lowerF_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Fin n) WF).X) :
    (pointEquiv L (Fin n) WF A (x ≫ (lowerF F L d n lam hn hLang p f hq w hw).hom.hom)).val=
      SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p f true A v
        (pointEquiv L (Fin n) WF A x).val :=
  SpecialLinearLeviPolynomialR8.lowerWord_point F L (Fin n) p f hq 1 v true H
    (source_matrix_equation F L d n lam hn hLang) WF
    (SourceStandardFrobeniusIndexR7.Unitary.standardWeights_fibers F L d n lam w hw) A x
end Weight

variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable [Algebra (ZMod p) K]
variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "WF" => W ∘ (idx).symm
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c hc
local notation "sigmaM" => SourceUnitaryB00LeviSchemeR8.leviAction F L p d n lam hn hLang K hquad e f hq z hgraph c hc
local notation "sigmaG" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c hc hq

theorem b00_commutes_F (b : B00) :
    (sigmaM b).hom ≫ lowerF F L d n lam hn hLang p f hq W hW=
      lowerF F L d n lam hn hLang p f hq W hW ≫ (sigmaM b).hom := by
  let i:=inclusion L (Fin n) WF H
  letI : Mono i:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF H
  exact SkewFaithfulRestrictionR8.lower_commute i (sigmaM b) (sigmaG b)
    (lowerF F L d n lam hn hLang p f hq W hW)
    (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)
    (SourceUnitaryB00LeviSchemeR8.leviAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c hc b)
    (lowerF_square F L d n lam hn hLang p f hq W hW).symm
    (SourceB00SchemeFrobeniusR8.Unitary.commutes_F F L p d n lam hn hLang K hquad e f W c hc hq b)

end Unitary

end Feit.SourceLeviFrobeniusSchemeR8
