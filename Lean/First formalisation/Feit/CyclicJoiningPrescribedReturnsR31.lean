import Feit.CyclicJoiningFixedFieldR29

/-! The two factor extensions are fixed before the coefficient automorphism.
Their prescribed full quotient line is preserved by the existing cyclic
joining construction. These are internal composition arguments for the
original F4 application, not additional published source assumptions. -/
noncomputable section
namespace Feit.CyclicJoiningPrescribedReturnsR31
open CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)

/-- One extension simultaneously retains both prescribed restrictions and
every prescribed coefficient return, including a nontrivial quotient line. -/
theorem exists_extension
    (hA : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    {I : Type*} (sigma : I → cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ i, FixesFieldInCyclotomicClosure theta.field (sigma i))
    (ell : I → A ⧸ N →* ℂˣ)
    (E1 E2 : Subgroup (A ⧸ N)) (hcomp : E1.IsComplement' E2)
    (X1 : OnPreimage N theta E1) (X2 : OnPreimage N theta E2)
    (hreturn1 : ∀ i, ∀ b : quotientPreimage N E1,
      (sigma i (X1.val.closureValue b) : ℂ) =
        (((ell i).comp E1.subtype) (preimageMap N E1 b) : ℂ) * X1 b)
    (hreturn2 : ∀ i, ∀ b : quotientPreimage N E2,
      (sigma i (X2.val.closureValue b) : ℂ) =
        (((ell i).comp E2.subtype) (preimageMap N E2 b) : ℂ) * X2 b) :
    ∃ X : CharacterExtensions N theta,
      restrictionToPreimage N theta E1 X = X1 ∧
      restrictionToPreimage N theta E2 X = X2 ∧
      ∀ i, galois N theta hA (sigma i) (hfix i) X = ell i • X := by
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  obtain ⟨X, hX1, hX2⟩ :=
    simultaneous_restriction_surjective N theta E1 E2 hcomp hinv X1 X2
  refine ⟨X, hX1, hX2, ?_⟩
  intro i
  have h1 := difference_on_preimage_of_return N theta E1 hA (sigma i)
    (hfix i) X X1 hX1 ((ell i).comp E1.subtype) (hreturn1 i)
  have h2 := difference_on_preimage_of_return N theta E2 hA (sigma i)
    (hfix i) X X2 hX2 ((ell i).comp E2.subtype) (hreturn2 i)
  have hd : difference N theta (galois N theta hA (sigma i) (hfix i) X) X =
      ell i := CyclicCharacterJoining.hom_ext E1 E2 hcomp h1 h2
  have he := difference_smul N theta (galois N theta hA (sigma i) (hfix i) X) X
  rw [hd] at he
  exact he.symm

end Feit.CyclicJoiningPrescribedReturnsR31
