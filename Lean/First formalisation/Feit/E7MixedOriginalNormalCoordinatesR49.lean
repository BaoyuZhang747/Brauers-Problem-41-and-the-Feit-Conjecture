import Feit.CharacterTransport
import Feit.CocycleCoverGeometryR2
import Feit.E7MixedQuotientCocycleR48
import Feit.E7MixedUpperLinearizationR49
import Mathlib.GroupTheory.SemidirectProduct

/-! Exact original S coordinates inside the mixed semidirect ambient.
The ordinary character, its normal matrix trace and the actual conjugation
image are transported along the canonical inl equivalence. No automorphism
image enlargement or new cited character/action conclusion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalNormalCoordinatesR49
open E7MixedQuotientCocycleR48 ProjectiveMatrixDuality

variable {D : Type} [Group D] (S : Subgroup D) (f : ℕ)
  (act : Cf f →* MulAut D) (N : Subgroup (D ⋊[act] Cf f))
  (hN : N=S.map (SemidirectProduct.inl : D →* D ⋊[act] Cf f))

def originalNormalEquiv : S ≃* N :=
  (S.equivMapOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr hN.symm)

@[simp] theorem originalNormalEquiv_val (s : S) :
    (originalNormalEquiv S f act N hN s : D ⋊[act] Cf f)=
      SemidirectProduct.inl (s : D) := rfl

def originalNormalCharacter (rho : OrdinaryIrreducibleCharacter S) :
    OrdinaryIrreducibleCharacter N :=
  rho.pullbackOfEquiv (originalNormalEquiv S f act N hN).symm

@[simp] theorem originalNormalCharacter_apply
    (rho : OrdinaryIrreducibleCharacter S) (s : S) :
    (originalNormalCharacter S f act N hN rho).character
      (originalNormalEquiv S f act N hN s)=rho.character s := by
  change rho.character ((originalNormalEquiv S f act N hN).symm
    (originalNormalEquiv S f act N hN s))=rho.character s
  rw [MulEquiv.symm_apply_apply]

@[simp] theorem originalNormalCharacter_field
    (rho : OrdinaryIrreducibleCharacter S) :
    (originalNormalCharacter S f act N hN rho).field=rho.field :=
  rho.pullback_field _ (originalNormalEquiv S f act N hN).symm.surjective

@[simp] theorem originalNormalCharacter_degree
    (rho : OrdinaryIrreducibleCharacter S) :
    (originalNormalCharacter S f act N hN rho).degree=rho.degree := rfl

theorem original_normal_matrix_trace {r : ℕ}
    (P : D ⋊[act] Cf f → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
    (rho : OrdinaryIrreducibleCharacter S)
    (htrace : ∀ s : S,
      ((Matrix.trace (P (SemidirectProduct.inl (s : D)) :
        Matrix (Fin r) (Fin r) cyclotomicClosure) : cyclotomicClosure) : ℂ)=rho.character s) :
    ∀ n : N, ((Matrix.trace (P n.val : Matrix (Fin r) (Fin r) cyclotomicClosure) :
      cyclotomicClosure) : ℂ)=(originalNormalCharacter S f act N hN rho).character n := by
  intro n
  obtain ⟨s,rfl⟩ := (originalNormalEquiv S f act N hN).surjective n
  rw [originalNormalEquiv_val,originalNormalCharacter_apply]
  exact htrace s

variable [N.Normal]

/-- The original ambient action on S, in its literal inl coordinates. -/
def originalAction : D ⋊[act] Cf f →* MulAut S :=
  (MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom.comp
    (conjugationAction N)

abbrev originalImage : Subgroup (MulAut S) :=
  (originalAction S f act N hN).range

theorem originalAction_inl_coordinate (g : D ⋊[act] Cf f) (s : S) :
    SemidirectProduct.inl ((originalAction S f act N hN g s : S) : D)=
      g * SemidirectProduct.inl (s : D) * g⁻¹ := by
  have he := congrArg (fun n : N => (n : D ⋊[act] Cf f))
    ((originalNormalEquiv S f act N hN).apply_symm_apply
      (conjugationAction N g (originalNormalEquiv S f act N hN s)))
  change (originalNormalEquiv S f act N hN
    (originalAction S f act N hN g s) : D ⋊[act] Cf f)=
      (conjugationAction N g (originalNormalEquiv S f act N hN s) : D ⋊[act] Cf f) at he
  simpa only [originalNormalEquiv_val,conjugationAction_apply_coe] using he

/-- The left factor acts by its actual conjugation on the original S. -/
theorem originalAction_diagonal (d : D) (s : S) :
    ((originalAction S f act N hN (SemidirectProduct.inl d) s : S) : D)=
      d*(s : D)*d⁻¹ := by
  apply SemidirectProduct.inl_injective (φ := act)
  rw [originalAction_inl_coordinate]
  simp only [map_mul,map_inv]

/-- The field factor acts by the SAME literal positive automorphism. -/
theorem originalAction_field (c : Cf f) (s : S) :
    ((originalAction S f act N hN (SemidirectProduct.inr c) s : S) : D)=
      act c (s : D) := by
  apply SemidirectProduct.inl_injective (φ := act)
  rw [originalAction_inl_coordinate]
  simpa only [map_inv] using (SemidirectProduct.inl_aut c (s : D)).symm

theorem transported_original_action_image :
    (conjugationImage N).map
      (MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom=
        originalImage S f act N hN := by
  change (conjugationAction N).range.map _ =
    ((MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom.comp
      (conjugationAction N)).range
  exact (MonoidHom.range_comp _ _).symm

/-- The finite cover has exactly the same original image on S. -/
theorem transported_cover_action_image
    {Z : Type} [CommGroup Z] (alpha : NormalizedCentralCocycle ((D ⋊[act] Cf f)⧸N) Z) :
    ((conjugationImage (CentralCocycleExtension.normal N alpha)).map
      (MulAut.congr (CentralCocycleExtension.normalEquiv N alpha).symm).toMonoidHom).map
        (MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom=
          originalImage S f act N hN := by
  rw [CocycleCoverGeometryR2.transported_action_image]
  exact transported_original_action_image S f act N hN

#check originalNormalEquiv
#check originalNormalEquiv_val
#check originalNormalCharacter
#check originalNormalCharacter_apply
#check originalNormalCharacter_field
#check originalNormalCharacter_degree
#check original_normal_matrix_trace
#check originalAction
#check originalImage
#check originalAction_inl_coordinate
#check originalAction_diagonal
#check originalAction_field
#check transported_original_action_image
#check transported_cover_action_image
end Feit.E7MixedOriginalNormalCoordinatesR49
