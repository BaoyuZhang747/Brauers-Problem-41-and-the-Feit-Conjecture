import Feit.StandardUnitaryGraphPresentArithmeticR7

/-! The actual unitary field component is the actual outer quotient modulo
its literal graph subgroup. Its order is f, and the image of E is identified
with E modulo precisely that graph subgroup. No field-image order or quotient
identification is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryOuterFieldProjectionR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 SourceUnitaryActionOuterR7
open StandardUnitaryStabilizerImageR7 StandardUnitaryCyclicOuterR7
open StandardUnitaryNoGraphArithmeticR7 StandardUnitaryGraphPresentArithmeticR7

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def graphDenominator : Subgroup (Outer F K hquad n) :=
  Subgroup.normalClosure (Subgroup.zpowers (projection F K hquad n (graph F K hquad n)) : Set (Outer F K hquad n))

instance graphDenominator_normal : (graphDenominator F K hquad n).Normal :=
  inferInstanceAs (Subgroup.normalClosure _).Normal

abbrev FieldGroup := Outer F K hquad n ⧸ graphDenominator F K hquad n

def fieldProjection : Outer F K hquad n →* FieldGroup F K hquad n := QuotientGroup.mk' _

theorem fieldProjection_graph : fieldProjection F K hquad n (projection F K hquad n (graph F K hquad n))=1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Subgroup.mem_zpowers _))

def fieldImage (chi : Irr (standardSU F K hquad n)) : Subgroup (FieldGroup F K hquad n) :=
  (image F K hquad n chi).map (fieldProjection F K hquad n)

def restrictedField (chi : Irr (standardSU F K hquad n)) :
    image F K hquad n chi →* FieldGroup F K hquad n :=
  (fieldProjection F K hquad n).comp (image F K hquad n chi).subtype

theorem restrictedField_range (chi : Irr (standardSU F K hquad n)) :
    (restrictedField F K hquad n chi).range=fieldImage F K hquad n chi := by
  rw [restrictedField,MonoidHom.range_comp,Subgroup.range_subtype]
  rfl

def quotientEquivFieldImage (chi : Irr (standardSU F K hquad n)) :
    (image F K hquad n chi ⧸ (restrictedField F K hquad n chi).ker) ≃* fieldImage F K hquad n chi :=
  (QuotientGroup.quotientKerEquivRange (restrictedField F K hquad n chi)).trans
    (MulEquiv.subgroupCongr (restrictedField_range F K hquad n chi))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include p hKL in
theorem graphDenominator_eq (hn : 3≤n) : graphDenominator F K hquad n=
    Subgroup.zpowers (projection F K hquad n (graph F K hquad n)) := by
  letI := outer_cyclic F K hquad n p hKL hn
  letI : CommGroup (Outer F K hquad n) := IsCyclic.commGroup
  exact Subgroup.normalClosure_eq_self _

include p hKL in
theorem fieldProjection_kernel (hn : 3≤n) : (fieldProjection F K hquad n).ker=
    Subgroup.zpowers (projection F K hquad n (graph F K hquad n)) := by
  rw [fieldProjection,QuotientGroup.ker_mk',graphDenominator_eq F K hquad n p hKL hn]

include hKL in
theorem fieldGroup_card (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f) :
    Nat.card (FieldGroup F K hquad n)=f := by
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (graphDenominator F K hquad n)
  have hd : Nat.card (graphDenominator F K hquad n)=2 := by
    rw [graphDenominator_eq F K hquad n p hKL hn,Nat.card_zpowers]
    exact graph_order F K hquad n p hKL hn f hq
  rw [outer_card_two_mul F K hquad n p hKL hn f hq,hd] at he
  change 2*f=Nat.card (FieldGroup F K hquad n)*2 at he
  omega

include p hKL in
theorem restrictedField_kernel (hn : 3≤n) (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :
    (restrictedField F K hquad n chi).ker=graphSubgroup F K hquad n chi hgraph := by
  apply le_antisymm
  · intro x hx
    have hm : x.val∈(fieldProjection F K hquad n).ker := hx
    rw [fieldProjection_kernel F K hquad n p hKL hn] at hm
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨z,Subtype.ext hz⟩
  · apply Subgroup.zpowers_le.mpr
    exact fieldProjection_graph F K hquad n

include p hKL in
theorem fieldImage_card (hn : 3≤n) (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi) :
    Nat.card (fieldImage F K hquad n chi)=Nat.card (fieldQuotient F K hquad n chi hgraph) := by
  calc
    Nat.card (fieldImage F K hquad n chi)=
        Nat.card (image F K hquad n chi ⧸ (restrictedField F K hquad n chi).ker) :=
      (Nat.card_congr (quotientEquivFieldImage F K hquad n chi).toEquiv).symm
    _=Nat.card (fieldQuotient F K hquad n chi hgraph) :=
      Nat.card_congr (Subgroup.quotientEquivOfEq (restrictedField_kernel F K hquad n p hKL hn chi hgraph))

end Feit.StandardUnitaryOuterFieldProjectionR7
