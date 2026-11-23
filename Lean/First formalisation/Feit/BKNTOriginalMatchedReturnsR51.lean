import Feit.BKNTOriginalComplexReturnR51
import Feit.BKNTLowerInertiaCoordinatesR51
import Feit.BKNTOriginalReturnOverR51

/-! Both original associated systems have return intertwiners over Qab,
with the SAME quotient cochain from the original BKNT comparison. The lower
ordinary-inertia coordinates are constructed, and both normal restrictions
of the cochain are proved trivial. No matched-return data are assumed. -/
noncomputable section
namespace Feit.BKNTOriginalMatchedReturnsR51
open BKNT BKNTOrdinaryInertiaR51 BKNTOriginalReturnCochainR51
open BKNTLowerInertiaCoordinatesR51 ProjectiveMatrixDuality

variable {G : Type*} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}
  (D : GaloisDominance N H θ φ)

theorem original_same_matched_returns (σ : Galois)
    (hσ : FixesFieldInCyclotomicClosure
      (BKNTRestrictedGeometryR51.lowerCharacter (θ := θ) φ).field σ) :
    ∃ (v : Quotient (N := N) (θ := θ) → cyclotomicClosureˣ)
      (U : (Matrix (Fin D.upper.degree) (Fin D.upper.degree) cyclotomicClosure)ˣ)
      (V : (Matrix (Fin D.lower.degree) (Fin D.lower.degree) cyclotomicClosure)ˣ),
      (∀ g : inertia N θ,
        U * coefficient σ.toRingEquiv (D.upper.matrix g.val) =
          scalar (v (QuotientGroup.mk' BKNTQuotientFactorR51.normal g)) *
            D.upper.matrix g.val * U) ∧
      (∀ k : BKNTRestrictedGeometryR51.lower N H θ,
        V * coefficient σ.toRingEquiv (D.lower.matrix ⟨k.val.val, k.property⟩) =
          scalar (v (QuotientGroup.mk' BKNTQuotientFactorR51.normal k.val)) *
            D.lower.matrix ⟨k.val.val, k.property⟩ * V) := by
  have hfield : (BKNTRestrictedGeometryR51.lowerCharacter (θ := θ) φ).field = φ.field :=
    φ.pullback_field (BKNTRestrictedGeometryR51.intersectionEquiv N H θ).toMonoidHom
      (BKNTRestrictedGeometryR51.intersectionEquiv N H θ).surjective
  rw [hfield] at hσ
  have hσcoe : (σ.toRingEquiv : cyclotomicClosure → cyclotomicClosure) = σ := rfl
  obtain ⟨v, T, W, hv1, hT, hW⟩ :=
    BKNTOriginalComplexReturnR51.original_common_complex_return D σ hσ
  obtain ⟨U, hU⟩ := BKNTOriginalReturnOverR51.original_return_over D.upper σ
    (fun g => v (QuotientGroup.mk' BKNTQuotientFactorR51.normal g)) (by
      intro n
      have hq : QuotientGroup.mk' (BKNTQuotientFactorR51.normal (N := N) (θ := θ))
          (⟨n.val, normal_le_inertia N θ n.property⟩ : inertia N θ) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr n.property
      rw [hq, hv1]) T hT
  obtain ⟨V, hV⟩ := BKNTOriginalReturnOverR51.original_return_over D.lower σ
    (fun k => v (QuotientGroup.mk' BKNTQuotientFactorR51.normal (lowerToUpper D k))) (by
      intro n
      have hq : QuotientGroup.mk' (BKNTQuotientFactorR51.normal (N := N) (θ := θ))
          (lowerToUpper D
            ⟨n.val, normal_le_inertia (N.subgroupOf H) φ n.property⟩) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr n.property
      rw [hq, hv1]) W (fun k => hW (lowerEquiv D k))
  refine ⟨v, U, V, ?_, ?_⟩
  · intro g
    apply Units.ext
    simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul, hσcoe]
      using hU g
  · intro k
    have he := hV ((lowerEquiv D).symm k)
    have hcoord : lowerToUpper D ((lowerEquiv D).symm k) = k.val := by
      apply Subtype.ext
      rfl
    rw [hcoord, lowerEquiv_symm_val] at he
    apply Units.ext
    simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul,
      hσcoe] using he

end Feit.BKNTOriginalMatchedReturnsR51

run_cmd do
  match ← Lean.getConstInfo ``Feit.BKNTOriginalMatchedReturnsR51.original_same_matched_returns with
  | .thmInfo _ => Lean.logInfo "FEIT_EXPORT Feit.BKNTOriginalMatchedReturnsR51.original_same_matched_returns"
  | _ => throwError "Not a theorem"
