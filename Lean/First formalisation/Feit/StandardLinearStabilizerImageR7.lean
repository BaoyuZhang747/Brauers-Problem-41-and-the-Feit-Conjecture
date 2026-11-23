import Feit.StandardLinearOuterFactorsR7
import Feit.SelectorStabilizerGeometryR2

/-! The literal image E of the actual character stabilizer modulo GL
conjugations. A normal closure makes the quotient available without hidden
classification arguments in its definition; the registered generation input
then proves that this denominator is exactly the GL-conjugation range.
Membership is equivalent to fixedness after an actual GL compensation.
No abstract cyclic-word model is identified with this quotient here. -/

noncomputable section
open scoped Classical
namespace Feit.StandardLinearStabilizerImageR7
open Matrix StandardLinearOuterFactorsR7

variable (F I : Type) [Field F] [Fintype I] [DecidableEq I]

def innerDiagonal : Subgroup (MulAut (SpecialLinearGroup I F)) := (conjugationHom F I).range

abbrev Outer := MulAut (SpecialLinearGroup I F) ⧸
  Subgroup.normalClosure (innerDiagonal F I : Set (MulAut (SpecialLinearGroup I F)))

def projection : MulAut (SpecialLinearGroup I F) →* Outer F I := QuotientGroup.mk' _

def image (chi : Irr (SpecialLinearGroup I F)) : Subgroup (Outer F I) :=
  (SelectorStabilizerGeometryR2.automorphisms chi).map (projection F I)

theorem conjugation_projection (g : GeneralLinearGroup I F) :
    projection F I (LinearMatrixConjugationR3.specialLinear g)=1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.subset_normalClosure
  exact ⟨g,rfl⟩

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup I F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F I)]

include p hKL in
theorem denominator_eq_innerDiagonal (hn : 3≤Fintype.card I) :
    Subgroup.normalClosure (innerDiagonal F I : Set (MulAut (SpecialLinearGroup I F)))=
      innerDiagonal F I := by
  letI : (innerDiagonal F I).Normal := conjugation_range_normal F I p hKL hn
  exact Subgroup.normalClosure_eq_self _

include p hKL in
theorem projection_kernel (hn : 3≤Fintype.card I) :
    (projection F I).ker=innerDiagonal F I := by
  rw [projection,QuotientGroup.ker_mk',denominator_eq_innerDiagonal F I p hKL hn]

include p hKL in
theorem image_mem_iff_compensated (hn : 3≤Fintype.card I)
    (chi : Irr (SpecialLinearGroup I F)) (b : MulAut (SpecialLinearGroup I F)) :
    projection F I b∈image F I chi ↔
      ∃ g : GeneralLinearGroup I F,
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*b) chi=chi := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hd : a/b∈Subgroup.normalClosure
        (innerDiagonal F I : Set (MulAut (SpecialLinearGroup I F))) :=
      QuotientGroup.eq_iff_div_mem.mp he
    rw [denominator_eq_innerDiagonal F I p hKL hn] at hd
    obtain ⟨g,hg⟩ := hd
    have hab : a=LinearMatrixConjugationR3.specialLinear g*b := by
      change LinearMatrixConjugationR3.specialLinear g=a/b at hg
      rw [hg,div_mul_cancel]
    refine ⟨g,?_⟩
    rw [←hab]
    exact ha
  · rintro ⟨g,hg⟩
    refine ⟨LinearMatrixConjugationR3.specialLinear g*b,hg,?_⟩
    rw [map_mul,conjugation_projection,one_mul]

include p hKL in
theorem pure_graph_mem_iff (hn : 3≤Fintype.card I)
    (chi : Irr (SpecialLinearGroup I F)) :
    projection F I (StandardLinearAutomorphismsR3.graph F I)∈image F I chi ↔
      ∃ g : GeneralLinearGroup I F,
        Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
          StandardLinearAutomorphismsR3.graph F I) chi=chi :=
  image_mem_iff_compensated F I p hKL hn chi _

include p hKL in
theorem image_representative (hn : 3≤Fintype.card I)
    (chi : Irr (SpecialLinearGroup I F)) (x : image F I chi) :
    ∃ g : GeneralLinearGroup I F, ∃ tau : F ≃+* F,
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
        LinearCoefficientAutomorphismsR3.specialLinear tau) chi=chi ∧
        projection F I (LinearCoefficientAutomorphismsR3.specialLinear tau)=x.val) ∨
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
        (StandardLinearAutomorphismsR3.graph F I*LinearCoefficientAutomorphismsR3.specialLinear tau)) chi=chi ∧
        projection F I (StandardLinearAutomorphismsR3.graph F I*
          LinearCoefficientAutomorphismsR3.specialLinear tau)=x.val) := by
  obtain ⟨a,ha,he⟩ := x.property
  obtain ⟨g,tau,hb|hb⟩ := full_normal_form F I p hKL hn a
  · refine ⟨g,tau,Or.inl ⟨?_,?_⟩⟩
    · rw [←hb]
      exact ha
    · simpa only [hb,map_mul,conjugation_projection,one_mul] using he
  · refine ⟨g,tau,Or.inr ⟨?_,?_⟩⟩
    · rw [←hb]
      exact ha
    · simpa only [hb,map_mul,conjugation_projection,one_mul] using he

end Feit.StandardLinearStabilizerImageR7
