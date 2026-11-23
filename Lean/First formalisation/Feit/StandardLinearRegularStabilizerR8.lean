import Feit.StandardLinearRegularWordR8
import Feit.RegularSemilinearOuterCoverR8
import Feit.StandardLinearGraphPresentArithmeticR7

/-! Original E arithmetic supplies full character-stabilizer image inside
actual regular A0. Every finite left correction over the prescribed preferred
coordinates is allowed; no cover or full-image premise is imposed. -/
noncomputable section
namespace Feit.StandardLinearRegularStabilizerR8
open Matrix StandardLinearRegularExtensionR8 StandardLinearRegularWordR8
open StandardLinearStabilizerImageR7 StandardLinearNoGraphArithmeticR7
variable (F : Type) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def characterSubgroup (chi : Irr (SpecialLinearGroup (Fin n) F)) (a t : Extension F n p) :=
  stabilizer F n p chi ⊓ RegularSemilinearCoverR8.upper
    (StandardLinearRegularActionR8.productAction F (Fin n) p) (Subgroup.closure {a,t})

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]

include hKL in
theorem image_of_outer_generators (hn : 3≤n) (chi : Irr (SpecialLinearGroup (Fin n) F))
    (a t : Extension F n p)
    (hE : image F (Fin n) chi≤Subgroup.zpowers (projection F (Fin n) (action F n p a))⊔
      Subgroup.zpowers (projection F (Fin n) (action F n p t))) :
    (characterSubgroup F n p chi a t).map (action F n p)=SelectorStabilizerGeometryR2.automorphisms chi :=
  RegularSemilinearOuterCoverR8.stabilizer_image_two SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.action F n) (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n) (StandardLinearRegularActionR8.square F (Fin n) p)
    (projection F (Fin n)) (projection_kernel F (Fin n) p hKL (by simpa using hn)) chi a t hE

include hKL in
theorem noGraph_image (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hno : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∉image F (Fin n) chi) :
    ∃d : ℕ,d≤1 ∧ Even (d*Nat.card (image F (Fin n) chi)) ∧
      ∀g : GeneralLinearGroup (Fin n) F,
      (characterSubgroup F n p chi (word F n p g d (f/Nat.card (image F (Fin n) chi))) 1).map
        (action F n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  obtain ⟨_,_,_,_,d,hd,heven,hgen,_⟩ :=
    noGraph_arithmetic F (Fin n) p hKL (by simpa using hn) f hq chi hno
  refine ⟨d,hd,heven,?_⟩
  intro g
  apply image_of_outer_generators F n p hKL hn chi
  simpa only [projection_word,map_one,Subgroup.zpowers_one_eq_bot,sup_bot_eq] using hgen.le

include hKL in
theorem pureGraph_image (hn : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
    (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hgraph : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈image F (Fin n) chi)
    (g z : GeneralLinearGroup (Fin n) F) :
    (characterSubgroup F n p chi
      (word F n p g 0 (f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn) chi)))
      (word F n p z 1 0)).map (action F n p)=SelectorStabilizerGeometryR2.automorphisms chi := by
  have hgen := (StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic F (Fin n) p hKL
    (by simpa using hn) f hq chi hgraph).2.2.2.2.1
  apply image_of_outer_generators F n p hKL hn chi
  simpa only [projection_word,pow_zero,pow_one,one_mul,mul_one,sup_comm,map_pow] using hgen.le

end Feit.StandardLinearRegularStabilizerR8
