import Feit.CorrectedProjectiveMatchedPairR2

/-! Exact original normal/intersection coordinates for the auxiliary corrected
projective construction. The actual cocycle cover and both matrices are the
ones already constructed, and the transported action is the original image
of A acting on N. This is still conditional on the explicit projective
equations, not a completion of the source odd-multiplicity theorem. -/

noncomputable section
namespace Feit.CorrectedProjectiveMatchedPairR2
open CentralCocycleExtension ProjectiveMatrixDuality CocycleCoverGeometryR2

universe u
variable {A Z : Type u} [Group A] [CommGroup Z] [Finite A] [Finite Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* cyclotomicClosureˣ)
  (H : Subgroup A) {r s : ℕ}
  (P : A → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (Q : H → (Matrix (Fin s) (Fin s) cyclotomicClosure)ˣ)
  (hP1 : P 1 = 1) (hQ1 : Q 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (hQmul : ∀ a b : H, Q a * Q b = scalar
    (ι (α (QuotientGroup.mk' N a.val) (QuotientGroup.mk' N b.val))) * Q (a * b))
  (hNH : N ⊔ H = ⊤)
  (hC : Subgroup.centralizer (N : Set A) ≤ H) (hM : N ⊓ H < N)
  (χ : OrdinaryIrreducibleCharacter N)
  (β : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A))
  (hχ : ∀ n : N, ((Matrix.trace (P n.val : Matrix (Fin r) (Fin r) cyclotomicClosure) :
    cyclotomicClosure) : ℂ) = χ.character n)
  (hβ : ∀ m : (N ⊓ H : Subgroup A),
    ((Matrix.trace (Q ⟨m.val, m.property.2⟩ : Matrix (Fin s) (Fin s) cyclotomicClosure) :
      cyclotomicClosure) : ℂ) = β.character m)
  (e : Subgroup.centralizer (N : Set A) → cyclotomicClosureˣ)
  (hPe : ∀ c : Subgroup.centralizer (N : Set A), P c.val = scalar (e c))
  (hQe : ∀ c : Subgroup.centralizer (N : Set A), Q ⟨c.val, hC c.property⟩ = scalar (e c))
  (hret : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    FixesFieldInCyclotomicClosure β.field σ →
    ∃ (v : A ⧸ N → cyclotomicClosureˣ)
      (U : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
      (V : (Matrix (Fin s) (Fin s) cyclotomicClosure)ˣ),
      (∀ a, U * coefficient σ.toRingEquiv (P a) =
        scalar (v (QuotientGroup.mk' N a)) * P a * U) ∧
      (∀ a : H, V * coefficient σ.toRingEquiv (Q a) =
        scalar (v (QuotientGroup.mk' N a.val)) * Q a * V))

def realization : CyclotomicMatchedPairRealization N χ (conjugationImage N) where
  ambient := Extension N α
  normal := normal N α
  lower := lower N α H
  normalEquiv := (normalEquiv N α).symm
  actionGroup := conjugationImage (normal N α)
  pair := matchedPair N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret
  action_image := transported_action_image N α

/-- The lower ordinary character is the original β in the exact original M coordinates. -/
theorem original_lower_character (m : (N ⊓ H : Subgroup A)) :
    (realization N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret).pair.alpha.character
      ((originalIntersectionEquiv N α H).symm m) = β.character m := by
  change β.character (originalIntersectionEquiv N α H ((originalIntersectionEquiv N α H).symm m)) = _
  rw [MulEquiv.apply_symm_apply]

/-- The same isomorphism identifies the lower intersection inside the original N. -/
theorem original_normal_coordinates (m : (N ⊓ H : Subgroup A)) :
    (realization N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret).normalEquiv
      ⟨((originalIntersectionEquiv N α H).symm m).val,
        ((originalIntersectionEquiv N α H).symm m).property.1⟩ = ⟨m.val, m.property.1⟩ := by
  apply Subtype.ext
  exact normalEquiv_symm_base N α _

include hP1 hQ1 hPmul hQmul hNH hC hM hχ hβ hPe hQe hret in
/-- The source's original M and β are preserved in an actual matched-pair realization. -/
theorem exists_realization_with_original_intersection :
    ∃ D : CyclotomicMatchedPairRealization N χ (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ m, D.normalEquiv ⟨(f m).val, (f m).property.1⟩ = ⟨m.val, m.property.1⟩) ∧
        (∀ m, D.pair.alpha.character (f m) = β.character m) := by
  refine ⟨realization N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret,
    (originalIntersectionEquiv N α H).symm, ?_, ?_⟩
  · exact original_normal_coordinates N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret
  · exact original_lower_character N α ι H P Q hP1 hQ1 hPmul hQmul hNH hC hM χ β hχ hβ e hPe hQe hret

end Feit.CorrectedProjectiveMatchedPairR2
