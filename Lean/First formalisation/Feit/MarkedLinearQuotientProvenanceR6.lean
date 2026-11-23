import Feit.MarkedLinearTrackedLiftR6
import Feit.MarkedLinearStandardActionProjectionR6
import Feit.ConjugationStandardFactorR6
import Feit.ProjectedInnerStandardActionR6

/-! A chosen tracked ambient lift reduces to a parabolic inner factor and
an actual field/graph action. Its Levi quotient has the corresponding exact
normal form; only the inner factor disappears on irreducible characters. -/

noncomputable section
namespace Feit.MarkedLinearQuotientProvenanceR6
open MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearStandardActionsR6
open MarkedLinearStandardActionProjectionR6 MarkedLinearTrackedLiftR6

variable (K : Type) [Field K] [Finite K] (l v p : ℕ) [Fact p.Prime] [CharP K p]
  (hl : 0<l) (b : BKNT.subgroupAutomorphisms (specialParabolic K l v))
  (E : ambientActions K l v)
  (hE : ∀ x, E.val (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
  (EP : MulAut (parabolic K l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
  (EL : MulAut (levi K l v))
  (hsquare : ∀ t, leviProjection K l v (EP t)=EL (leviProjection K l v t))

include p hl hE hEP hsquare in
theorem quotient_normal_form :
    ∃ g : parabolic K l v, ∃ s : standardActions K l v,
      E.val=MulAut.conj g.val*s.val ∧
      EL=MulAut.conj (leviProjection K l v g)*leviAction K l v s := by
  let Q := (specialParabolic K l v).map Matrix.SpecialLinearGroup.toGL
  have hn : Subgroup.normalizer (Q : Set (ambient K l v))=parabolic K l v := by
    change Subgroup.normalizer (((specialParabolic K l v).map Matrix.SpecialLinearGroup.toGL) :
      Set (ambient K l v))=_
    rw [MarkedLinearRetainedLiftR6.image_eq]
    exact MarkedLinearParabolicNormalizerR6.specialParabolic_ambient_normalizer K l v p hl
  have hS : ∀ s : standardActions K l v, ∀ x, s.val x∈Q ↔ x∈Q := by
    intro s x
    change s.val x∈(specialParabolic K l v).map Matrix.SpecialLinearGroup.toGL ↔
      x∈(specialParabolic K l v).map Matrix.SpecialLinearGroup.toGL
    rw [MarkedLinearRetainedLiftR6.image_eq,
      MarkedLinearParabolicNormalizerR6.specialParabolicImage_eq_inter]
    exact and_congr (MarkedLinearStandardActionsR6.parabolic_mem_iff K l v s x)
      (specialImage_mem_iff K l v s x)
  obtain ⟨g,s,he⟩ := ConjugationStandardFactorR6.parabolic_factor (standardActions K l v)
    Q (parabolic K l v) hn hS E.val E.property
    (RetainedParabolicLiftR6.image_mem_iff Matrix.SpecialLinearGroup.toGL
      (specialParabolic K l v) b E.val hE)
  have hp : EP=MulAut.conj g*parabolicAction K l v s := by
    apply MulEquiv.ext
    intro t
    apply Subtype.ext
    rw [hEP]
    change E.val t.val=g.val*s.val t.val*g.val⁻¹
    rw [he]
    rfl
  refine ⟨g,s,he,?_⟩
  exact ProjectedInnerStandardActionR6.quotient_factor (leviProjection K l v)
    (leviProjection_surjective K l v) EP (parabolicAction K l v s) EL (leviAction K l v s)
    hsquare (projection_square K l v s) g hp

include p hl hE hEP hsquare in
theorem character_normal_form (psi : Irr (levi K l v)) :
    ∃ s : standardActions K l v, Irr.automorphism EL psi=Irr.automorphism (leviAction K l v s) psi := by
  obtain ⟨g,s,_,he⟩ := quotient_normal_form K l v p hl b E hE EP hEP EL hsquare
  refine ⟨s,?_⟩
  rw [he,Irr.automorphism_mul]
  apply (Irr.automorphism_eq_self_iff _ _).mpr
  intro x
  exact (Irr.automorphism (leviAction K l v s) psi).apply_conj x (leviProjection K l v g)

include p hl hE hEP hsquare in
theorem simultaneous_character_normal_form (rho : Irr (ambient K l v))
    (psi : Irr (levi K l v)) :
    ∃ s : standardActions K l v,
      Irr.automorphism E.val rho=Irr.automorphism s.val rho ∧
      Irr.automorphism EL psi=Irr.automorphism (leviAction K l v s) psi := by
  obtain ⟨g,s,he,hL⟩ := quotient_normal_form K l v p hl b E hE EP hEP EL hsquare
  refine ⟨s,?_,?_⟩
  · rw [he,Irr.automorphism_mul]
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro x
    exact (Irr.automorphism s.val rho).apply_conj x g.val
  · rw [hL,Irr.automorphism_mul]
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro x
    exact (Irr.automorphism (leviAction K l v s) psi).apply_conj x (leviProjection K l v g)

end Feit.MarkedLinearQuotientProvenanceR6
