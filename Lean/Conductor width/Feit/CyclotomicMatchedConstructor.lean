import Feit.CyclotomicMatchedPairs
import Feit.MatchedFieldRedundancy
import Feit.OuterActions

/-!
# Constructing the matched-pair bundle from actual representations

Given the geometric and representation clauses, the ambient action is its
actual conjugation image. Its kernel, inner automorphisms, invariance of the
normal character, and field containment are derived. This constructor does
not assume existence of any of the required ordinary representations or
matrix returns; later construction modules supply them explicitly.
-/

noncomputable section
namespace Feit

variable {Ω : Type*} [Group Ω] [Finite Ω]
  (N H : Subgroup Ω) [N.Normal]
  (θ : OrdinaryIrreducibleCharacter N)
  (α : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup Ω))
  (geometry : MatchedPairGeometry N H) {r s : ℕ}
  (R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure))
  (S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure))

/-- The literal representation clauses suffice; the action and the field
inclusion are constructed and proved instead of being extra hypotheses. -/
def cyclotomicMatchedPairOfRepresentations
    (hR : ∀ n : N, (R.character (n : Ω) : ℂ) = θ.character n)
    (hS : ∀ m : (N ⊓ H : Subgroup Ω),
      (S.character ⟨(m : Ω), m.property.2⟩ : ℂ) = α.character m)
    (μ : Subgroup.centralizer (N : Set Ω) →* cyclotomicClosureˣ)
    (hRscalar : ∀ (d : Subgroup.centralizer (N : Set Ω))
      (v : Fin r → cyclotomicClosure), R (d : Ω) v = (μ d : cyclotomicClosure) • v)
    (hSscalar : ∀ (d : Subgroup.centralizer (N : Set Ω))
      (v : Fin s → cyclotomicClosure),
      S ⟨(d : Ω), geometry.centralizer_le d.property⟩ v = (μ d : cyclotomicClosure) • v)
    (returns : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure α.field σ →
        Nonempty (CyclotomicCommonReturn N H R S σ)) :
    CyclotomicMatchedPairData N H θ (conjugationImage N) where
  alpha := α
  geometry := geometry
  action := (conjugationAction N).rangeRestrict
  action_surjective := (conjugationAction N).rangeRestrict_surjective
  action_conjugation _ _ := rfl
  action_kernel := by rw [MonoidHom.ker_rangeRestrict, conjugationAction_ker]
  inner_mem n := ⟨(n : Ω), by ext m; rfl⟩
  theta_invariant a n := by
    obtain ⟨g, hg⟩ := a.property
    rw [← hg, ← hR, ← hR]
    change (R.character (g * (n : Ω) * g⁻¹) : ℂ) = (R.character (n : Ω) : ℂ)
    rw [Representation.char_conj]
  upperDimension := r
  lowerDimension := s
  upper := R
  lower := S
  upper_affords := hR
  lower_affords := hS
  field_inclusion := matched_field_inclusion_of_common_returns N H θ α R S hR returns
  scalarCharacter := μ
  upper_scalar := hRscalar
  lower_scalar := hSscalar
  coefficient_returns := returns

end Feit
