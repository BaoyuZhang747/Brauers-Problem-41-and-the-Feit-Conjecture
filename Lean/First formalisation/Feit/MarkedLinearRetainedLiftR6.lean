import Feit.MarkedLinearParabolicSupplementR6
import Feit.MarkedLinearParabolicNormalizerR6
import Feit.RetainedParabolicLiftR6
import Feit.PCoreQuotientAutomorphismsR6

/-! Retain the actual ambient lift and its parabolic/Levi projection square
for the chosen factor in the marked SL supplement. Preservation follows
from the computed normalizer and p-core, not from supplied lift data. -/

noncomputable section
namespace Feit.MarkedLinearRetainedLiftR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearParabolicSupplementR6

variable (K : Type) [Field K] [Finite K] (l v p : ℕ)
  [Fact p.Prime] [CharP K p]

theorem image_eq : (specialParabolic K l v).map Matrix.SpecialLinearGroup.toGL =
    MarkedLinearParabolicNormalizerR6.specialParabolicImage K l v := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

variable (hl : 0 < l) (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : MulAut (ambient K l v))
  (hE : ∀ x, E (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))

include p hl hE in
theorem parabolic_mem_iff (g : ambient K l v) :
    E g ∈ parabolic K l v ↔ g ∈ parabolic K l v := by
  have h := RetainedParabolicLiftR6.normalizer_mem_iff
    Matrix.SpecialLinearGroup.toGL (specialParabolic K l v) b E hE g
  rw [image_eq,MarkedLinearParabolicNormalizerR6.specialParabolic_ambient_normalizer K l v p hl] at h
  exact h

def parabolicAutomorphism : MulAut (parabolic K l v) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ E (parabolic_mem_iff K l v p hl b E hE)

theorem parabolicAutomorphism_val (g : parabolic K l v) :
    (parabolicAutomorphism K l v p hl b E hE g).val=E g.val := rfl

def leviAutomorphism : MulAut (levi K l v) :=
  PCoreQuotientAutomorphismsR6.descendedAut p (leviProjection K l v)
    (leviProjection_surjective K l v) (MarkedLinearPCoreR6.parabolic_pCore K l v p)
    (parabolicAutomorphism K l v p hl b E hE)

theorem projection_square (g : parabolic K l v) :
    leviProjection K l v (parabolicAutomorphism K l v p hl b E hE g)=
      leviAutomorphism K l v p hl b E hE (leviProjection K l v g) :=
  (PCoreQuotientAutomorphismsR6.descendedAut_projection p (leviProjection K l v)
    (leviProjection_surjective K l v) (MarkedLinearPCoreR6.parabolic_pCore K l v p)
    (parabolicAutomorphism K l v p hl b E hE) g).symm

variable [Algebra (ZMod p) K]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) K)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K (Index l v))]

include p hl hKL in
theorem full_lift_factor (hn : 3 ≤ Fintype.card (Index l v))
    (a : MulAut (Matrix.SpecialLinearGroup (Index l v) K)) :
    ∃ n : Matrix.SpecialLinearGroup (Index l v) K,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic K l v), a=MulAut.conj n*b.val ∧
      ∃ E : MulAut (ambient K l v),
        (∀ x, E (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x)) ∧
      ∃ EP : MulAut (parabolic K l v), (∀ t, (EP t).val=E t.val) ∧
      ∃ EL : MulAut (levi K l v), ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t) := by
  have ha : a ∈ StandardLinearAutomorphismsR3.generated K (Index l v) p := by
    rw [StandardLinearGenerationR3.generated_eq_top hKL p K (Index l v) hn]
    trivial
  obtain ⟨n,b,hab,E,hE⟩ := RetainedParabolicLiftR6.generated_inner_subgroup_lift_factor
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective
    (conjugation K l v) (conjugation_square K l v) (specialParabolic K l v) (parabolic K l v)
    (exists_specialLinear_parabolic_factor K l v hl) (parabolic_conjugation K l v)
    (StandardLinearAutomorphismsR3.generators K (Index l v) p)
    (generators_lift_factor K l v p) a ha
  exact ⟨n,b,hab,E,hE,parabolicAutomorphism K l v p hl b E hE,
    parabolicAutomorphism_val K l v p hl b E hE,leviAutomorphism K l v p hl b E hE,
    projection_square K l v p hl b E hE⟩

end Feit.MarkedLinearRetainedLiftR6
