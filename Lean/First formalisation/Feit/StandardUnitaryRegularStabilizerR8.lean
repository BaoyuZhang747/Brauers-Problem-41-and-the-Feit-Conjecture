import Feit.StandardUnitaryRegularWordR8
import Feit.RegularSemilinearOuterCoverR8

/-! Original unitary E arithmetic gives full original SU character-stabilizer
image in the actual finite regular extension, for the prescribed preferred
coordinates and arbitrary retained GU left corrections. -/
noncomputable section
namespace Feit.StandardUnitaryRegularStabilizerR8
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryRegularExtensionR8 StandardUnitaryRegularWordR8
open SourceUnitaryActionOuterR7 StandardUnitaryStabilizerImageR7 StandardUnitaryNoGraphArithmeticR7
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def characterSubgroup (chi : Irr (standardSU F K hquad n)) (a t : Extension F K hquad n p) :=
  stabilizer F K hquad n p chi ⊓ RegularSemilinearCoverR8.upper
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p) (Subgroup.closure {a,t})

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]

include hKL in
theorem image_of_outer_generators (hn : 3≤n) (chi : Irr (standardSU F K hquad n))
    (a t : Extension F K hquad n p)
    (hE : image F K hquad n chi≤Subgroup.zpowers (projection F K hquad n (action F K hquad n p a))⊔
      Subgroup.zpowers (projection F K hquad n (action F K hquad n p t))) :
    (characterSubgroup F K hquad n p chi a t).map (action F K hquad n p)=SelectorStabilizerGeometryR2.automorphisms chi :=
  RegularSemilinearOuterCoverR8.stabilizer_image_two (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n) (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n) (StandardUnitaryRegularActionR8.square F K hquad n p)
    (projection F K hquad n) (projection_kernel F K hquad n hKL hn) chi a t hE

include hKL in
theorem noGraph_image (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hno : projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∉image F K hquad n chi)
    (g : standardGU F K hquad n) :
    (characterSubgroup F K hquad n p chi
      (word F K hquad n p g f 1 (f/Nat.card (image F K hquad n chi))) 1).map
      (action F K hquad n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  have hgen := (noGraph_arithmetic F K hquad n p hKL hn f hq chi hno).2.2.2.2.1
  apply image_of_outer_generators F K hquad n p hKL hn chi
  simpa only [projection_word F K hquad n p g f hq,pow_one,map_one,
    Subgroup.zpowers_one_eq_bot,sup_bot_eq,projection_primeWord] using hgen.le

include hKL in
theorem pureGraph_image (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (standardSU F K hquad n))
    (hgraph : projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈image F K hquad n chi)
    (g z : standardGU F K hquad n) :
    (characterSubgroup F K hquad n p chi
      (word F K hquad n p g f 0 (f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraph)))
      (word F K hquad n p z f 1 0)).map (action F K hquad n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  have hgen := (StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL
    hn f hq chi hgraph).2.2.2.2.1
  apply image_of_outer_generators F K hquad n p hKL hn chi
  apply le_trans hgen.le
  apply le_trans ?_ le_sup_left
  exact le_of_eq (by rw [projection_word F K hquad n p g f hq,pow_zero,one_mul,projection_primeWord])

end Feit.StandardUnitaryRegularStabilizerR8
