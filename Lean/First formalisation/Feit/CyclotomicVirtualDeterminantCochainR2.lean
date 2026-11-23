import Feit.VirtualProjectiveDeterminantR2
import Feit.MatrixCoverNormalRealizationR2
import Feit.CocycleCoverOrdinaryReturnR2

/-!
# The actual cyclotomic virtual determinant cochain

One cochain is constructed from a fixed associated projective matrix model
and the original integral virtual character. Its exponent is the actual
signed normal multiplicity. Every coefficient return is derived from the
actual matrix return, and every scalar identity is proved on the full
kernel of the quotient from which the virtual character is inflated.
-/

noncomputable section
set_option maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicVirtualDeterminantCochainR2
open CentralCocycleExtension ProjectiveMatrixDuality ProjectiveCochains
open MatrixCocycleCoverR2 MatrixCoverNormalRealizationR2 CocycleCoverReturnsR2


variable {A Z B : Type*} [Group A] [CommGroup Z] [Group B]
  [Finite A] [Finite Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* cyclotomicClosureˣ)
  {r : ℕ} [Nonempty (Fin r)]
  (ρ : Representation cyclotomicClosure N (Fin r → cyclotomicClosure))
  [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype ρ)]
  (P : A → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (hPN : ∀ n : N, P n.val = representationMatrixOver ρ n)
  (π : A →* B) (hπ : Function.Surjective π) (β : VirtualCharacter B)
  (hβ : ∀ a : A, ∃ t : ℚ, VirtualCharacter.character β (π a) = t)
  (m : ℤ)
  (hm : characterInnerProduct
    (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
    (fun n : N => VirtualCharacter.character β (π n.val)) = m)
  (hG : BrauerRealisationInput (Extension N α))
  (hQ : BrauerRealisationInput (Extension N α ⧸ normal N α))

include hP1 hPmul hPN hπ hβ hm hG hQ in
/-- Actual matrix and virtual character data construct h before every σ.
No equation involving h is an input; m is any signed integer. -/
theorem exists_virtual_determinant_cochain :
    ∃ h : A ⧸ N → cyclotomicClosureˣ,
      h 1 = 1 ∧
      (∀ q t, coboundary h q t = ι (α q t) ^ (-m)) ∧
      (∀ q, IsOfFinOrder (h q)) ∧
      (∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (v : A ⧸ N → cyclotomicClosureˣ)
        (U : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ),
        (∀ a, U * coefficient σ.toRingEquiv (P a) =
          scalar (v (QuotientGroup.mk' N a)) * P a * U) →
        ∀ q, unitAction σ.toRingEquiv (h q) / h q = v q ^ (-m)) ∧
      (∀ (g : A) (e : cyclotomicClosureˣ), π g = 1 → P g = scalar e →
        h (QuotientGroup.mk' N g) = e ^ (-m)) := by
  obtain ⟨R, hRdef⟩ : ∃ R : Representation ℂ (Extension N α) (Fin r → ℂ),
      R = complexRepresentation N α ι P hP1 hPmul cyclotomicClosure.subtype := ⟨_, rfl⟩
  letI : Representation.IsIrreducible (R.comp (normal N α).subtype) := by
    rw [hRdef]
    exact complexRepresentation_normal_irreducible N α ι P hP1 hPmul
      cyclotomicClosure.subtype ρ hPN
  have hnorm : ∀ n, R (normalInclusion N α n) =
      coordinateScalarExtension cyclotomicClosure.subtype ρ n := by
    intro n
    rw [hRdef]
    exact complexRepresentation_normal (K := cyclotomicClosure) N α ι P hP1 hPmul
      cyclotomicClosure.subtype ρ hPN n
  have hdegree : VirtualCharacter.degree
      (VirtualProjectiveDeterminantR2.multiplicity N α R π hπ β) = m := by
    have he : (VirtualCharacter.degree
        (VirtualProjectiveDeterminantR2.multiplicity N α R π hπ β) : ℂ) =
        characterInnerProduct (coordinateScalarExtension cyclotomicClosure.subtype ρ).character
          (fun n : N => VirtualCharacter.character β (π n.val)) := by
      apply VirtualProjectiveDeterminantR2.degree_eq_source_pairing
      intro n
      exact hnorm n
    rw [hm] at he
    exact_mod_cast he
  refine ⟨VirtualProjectiveDeterminantR2.cochain N α R hQ π hπ β,
    VirtualProjectiveDeterminantR2.cochain_one N α R hQ π hπ β, ?_,
    VirtualProjectiveDeterminantR2.cochain_isOfFinOrder N α R hQ π hπ β, ?_, ?_⟩
  · intro q t
    have hcentral (z : Z) : R (centralInclusion N α z) =
        ((ι z : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ (Fin r → ℂ)) := by
      rw [hRdef]
      exact complexRepresentation_central N α ι P hP1 hPmul cyclotomicClosure.subtype z
    rw [VirtualProjectiveDeterminantR2.cochain_coboundary N α R hQ π hπ β ι
      hcentral, hdegree]
  · intro σ v U hU q
    letI : Representation.IsIrreducible R := by
      rw [hRdef]
      exact complexRepresentation_irreducible N α ι P hP1 hPmul
        cyclotomicClosure.subtype ρ hPN
    let L := returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU
    let ℓ : (Extension N α ⧸ normal N α) →* ℂˣ :=
      (Units.map cyclotomicClosure.subtype.toMonoidHom).comp L
    have hR : Irr.galoisConjugate hG σ (Irr.ofOrdinary (ordinaryRealization R)) =
        (Irr.ofOrdinary (ordinaryRealization R)).twist
          (ℓ.comp (QuotientGroup.mk' (normal N α))) := by
      subst R
      letI : Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype
          (upperRepresentation N α ι P hP1 hPmul)) :=
        complexRepresentation_irreducible N α ι P hP1 hPmul
          cyclotomicClosure.subtype ρ hPN
      exact ordinaryRealization_return N α ι P hP1 hPmul σ v U hU hG
    have hL : LinearCharacterGalois.closure ℓ = L := by
      apply MonoidHom.ext
      intro x
      apply Units.ext
      apply Subtype.ext
      rw [LinearCharacterGalois.closure_coe]
      rfl
    have hLs : L (quotientSection N α q) = v q := by
      simp only [L, quotientSection, returnCharacter_mk, returnValue, baseSection,
        map_one, one_div_one, one_mul, InvariantCharacterIntertwiners.representative_quotient]
    rw [VirtualProjectiveDeterminantR2.cochain_return N α R hQ π hπ β hG hβ σ ℓ hR,
      hL, hLs, hdegree]
  · intro g e hg he
    have hscalar : R (baseSection N α g) =
        ((e : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ (Fin r → ℂ)) := by
      rw [hRdef]
      exact complexRepresentation_section_scalar N α ι P hP1 hPmul
        cyclotomicClosure.subtype g e he
    rw [VirtualProjectiveDeterminantR2.cochain_scalar N α R hQ π hπ β g hg e
      hscalar, hdegree]

end Feit.CyclotomicVirtualDeterminantCochainR2
