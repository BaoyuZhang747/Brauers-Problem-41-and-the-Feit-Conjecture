import Feit.SourceSelectedLeviFramesR9
import Feit.TypeAMonomialTorusBaseChangeR9

/-! One family of original SAME-Levi frames works over every commutative
coefficient algebra. These are actual forward torus-chart equations for the
selected original generator at its derived smaller field step. No inverse
Frobenius, wrap closure or published toral input is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceSelectedTorusChartsR9
open TypeAMonomialTorusChartsR9 ClassicalConcreteTorusBaseChangeR8

namespace Linear

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "E0" => StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi
local notation "r0" => Nat.card E0
variable (k : ℕ)
variable (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : Ext)
local notation "t" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : Ext)

local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "Q" => (SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))

local notation "r" => Nat.card Q



local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "J" => unitEmbedding (algebraMap F L)


include hq in
theorem exists_selected_torus_charts (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)),
      H 0=1 ∧ C 0=C0 ∧ (∀ j, C j=C0*(H j).val) ∧
      (∀ i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      ∀ (A : Type) [CommRing A] [Algebra L A] (j : ℕ) (u : Fin n → Aˣ),
      GeneralLinearGroup.map (algebraMap L A) (J x.val.left) *
        TypeATorusForwardConjugationR8.matrixWord L (Fin n) p (f/r) b 1 A
          (GeneralLinearGroup.map (algebraMap L A) (C j)*diagonalUnit A (Fin n) u*
            (GeneralLinearGroup.map (algebraMap L A) (C j))⁻¹)*
        (GeneralLinearGroup.map (algebraMap L A) (J x.val.left))⁻¹ =
      GeneralLinearGroup.map (algebraMap L A) (C (j+1))*
        diagonalUnit A (Fin n) (diagonalAction (Fin n) A
          (SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A) b v u)*
        (GeneralLinearGroup.map (algebraMap L A) (C (j+1)))⁻¹ := by
  obtain ⟨H,C,v,hH,hC,hHC,hv,hstep⟩ := SourceSelectedLeviFramesR9.Linear.exists_selected_frames
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk x l b hx
  refine ⟨H,C,v,hH,hC,hHC,hv,?_⟩
  intro A _ _ j u
  have hd : diagonalUnit L (Fin n) (fun _=>(1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  have hr : (C (j+1))⁻¹ * J x.val.left *
      MatrixSemilinearBaseChangeR8.frobenius (Fin n) L
        (iterateFrobeniusEquiv L p (f/r)).toRingHom b 1 (C j) =
        diagonalUnit L (Fin n) (fun _=>(1:Lˣ))*permutationUnit L v := by
    change (C (j+1))⁻¹ * J x.val.left * (permutationUnit L 1 *
      MatrixSemilinearBaseChangeR8.word (Fin n) L
        (iterateFrobeniusEquiv L p (f/r)).toRingHom b (C j)*(permutationUnit L 1)⁻¹)=_
    simp only [hp,inv_one,one_mul,mul_one,hd,MatrixSemilinearBaseChangeR8.word_field]
    rw [mul_assoc,hstep j]
    group
  have hf (z0 : L) : SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A
      (algebraMap L A z0)=algebraMap L A (iterateFrobeniusEquiv L p (f/r) z0) :=
    (map_pow (algebraMap L A) z0 (p^(f/r))).symm
  have h := TypeAMonomialTorusBaseChangeR9.base_chart (Fin n) L
    (iterateFrobeniusEquiv L p (f/r)).toRingHom b 1 v (J x.val.left) (C j) (C (j+1))
    (fun _=>(1:Lˣ)) hr A (SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A) hf u
  simpa only [mul_one, TypeATorusForwardConjugationR8.matrixWord] using h

end Linear

namespace Unitary

open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : Ext)

local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))

local notation "r" => Nat.card Q


local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "J" => (unitEmbedding e.toRingHom).comp (standardGU F K hquad n).subtype


include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_selected_torus_charts (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE))
    (x : BB) (l : LL) (b : Bool) (hx : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r)) :
    ∃ (H : ℕ → GeneralLinearWeightCentralizerR6.centralizer (Fin n) WF L)
      (C : ℕ → GeneralLinearGroup (Fin n) L) (v : Equiv.Perm (Fin n)),
      H 0=1 ∧ C 0=C0 ∧ (∀ j, C j=C0*(H j).val) ∧
      (∀ i j, WF (v i)=WF (v j) ↔ WF i=WF j) ∧
      ∀ (A : Type) [CommRing A] [Algebra L A] (j : ℕ) (u : Fin n → Aˣ),
      GeneralLinearGroup.map (algebraMap L A) (J x.val.left) *
        TypeATorusForwardConjugationR8.matrixWord L (Fin n) p (f/r) b 1 A
          (GeneralLinearGroup.map (algebraMap L A) (C j)*diagonalUnit A (Fin n) u*
            (GeneralLinearGroup.map (algebraMap L A) (C j))⁻¹)*
        (GeneralLinearGroup.map (algebraMap L A) (J x.val.left))⁻¹ =
      GeneralLinearGroup.map (algebraMap L A) (C (j+1))*
        diagonalUnit A (Fin n) (diagonalAction (Fin n) A
          (SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A) b v u)*
        (GeneralLinearGroup.map (algebraMap L A) (C (j+1)))⁻¹ := by
  obtain ⟨H,C,v,hH,hC,hHC,hv,hstep⟩ := SourceSelectedLeviFramesR9.Unitary.exists_selected_frames
    (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk x l b hx
  refine ⟨H,C,v,hH,hC,hHC,hv,?_⟩
  intro A _ _ j u
  have hd : diagonalUnit L (Fin n) (fun _=>(1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm (Fin n))=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=Fin n)).toHomUnits)
  have hr : (C (j+1))⁻¹ * J x.val.left *
      MatrixSemilinearBaseChangeR8.frobenius (Fin n) L
        (iterateFrobeniusEquiv L p (f/r)).toRingHom b 1 (C j) =
        diagonalUnit L (Fin n) (fun _=>(1:Lˣ))*permutationUnit L v := by
    change (C (j+1))⁻¹ * J x.val.left * (permutationUnit L 1 *
      MatrixSemilinearBaseChangeR8.word (Fin n) L
        (iterateFrobeniusEquiv L p (f/r)).toRingHom b (C j)*(permutationUnit L 1)⁻¹)=_
    simp only [hp,inv_one,one_mul,mul_one,hd,MatrixSemilinearBaseChangeR8.word_field]
    rw [mul_assoc,hstep j]
    group
  have hf (z0 : L) : SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A
      (algebraMap L A z0)=algebraMap L A (iterateFrobeniusEquiv L p (f/r) z0) :=
    (map_pow (algebraMap L A) z0 (p^(f/r))).symm
  have h := TypeAMonomialTorusBaseChangeR9.base_chart (Fin n) L
    (iterateFrobeniusEquiv L p (f/r)).toRingHom b 1 v (J x.val.left) (C j) (C (j+1))
    (fun _=>(1:Lˣ)) hr A (SpecialLinearPolynomialActionsR8.scalarPower L p (f/r) A) hf u
  simpa only [mul_one, TypeATorusForwardConjugationR8.matrixWord] using h

end Unitary

end Feit.SourceSelectedTorusChartsR9
