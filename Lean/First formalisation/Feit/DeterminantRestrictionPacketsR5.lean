import Feit.CyclicRestrictionPacketsR5
import Feit.DeterminantRestrictionCountsR4

/-! Actual restriction packets in literal determinant-kernel coordinates.
The original subgroup is identified with the actual kernel and the quotient
with the actual cyclic determinant group. The proved cyclic packet theorem
then supplies the determinant line. No packet equality criterion is assumed,
and no manuscript source character or coset identification is asserted. -/

noncomputable section
namespace Feit.DeterminantRestrictionPacketsR5
open DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range)

omit [Finite G] [Finite H] in
theorem kernelCharacter_surjective : Function.Surjective (kernelCharacter δ j hj hker) := by
  intro θ
  refine ⟨VirtualFiberProduct.pullbackIrr (kernelEquiv δ j hj hker) θ, ?_⟩
  apply Irr.ext
  intro x
  simp [kernelCharacter]

include hj hker in
theorem kernel_packets_eq_iff (χ ψ : Irr G) :
    {θ : Irr δ.ker | Irr.LiesAbove δ.ker.subtype θ χ} =
      {θ : Irr δ.ker | Irr.LiesAbove δ.ker.subtype θ ψ} ↔
      {θ : Irr H | Irr.LiesAbove j θ χ} = {θ : Irr H | Irr.LiesAbove j θ ψ} := by
  constructor
  · intro hk
    apply Set.ext
    intro θ
    change characterInnerProduct (θ : H → ℂ) ((χ : G → ℂ) ∘ j) ≠ 0 ↔
      characterInnerProduct (θ : H → ℂ) ((ψ : G → ℂ) ∘ j) ≠ 0
    rw [← kernel_pairing δ j hj hker χ θ, ← kernel_pairing δ j hj hker ψ θ]
    exact Set.ext_iff.mp hk (kernelCharacter δ j hj hker θ)
  · intro hp
    apply Set.ext
    intro θ
    obtain ⟨θ, rfl⟩ := kernelCharacter_surjective δ j hj hker θ
    change characterInnerProduct (kernelCharacter δ j hj hker θ : δ.ker → ℂ)
      ((χ : G → ℂ) ∘ δ.ker.subtype) ≠ 0 ↔
      characterInnerProduct (kernelCharacter δ j hj hker θ : δ.ker → ℂ)
        ((ψ : G → ℂ) ∘ δ.ker.subtype) ≠ 0
    rw [kernel_pairing, kernel_pairing]
    exact Set.ext_iff.mp hp θ

variable (hsurj : Function.Surjective δ) [IsCyclic A]

include hj hker hsurj in
theorem packets_eq_iff_determinant_twist (χ ψ : Irr G) :
    {θ : Irr H | Irr.LiesAbove j θ χ} = {θ : Irr H | Irr.LiesAbove j θ ψ} ↔
      ∃ ell : A →* ℂˣ, ψ = χ.twist (ell.comp δ) := by
  let : IsCyclic (G ⧸ δ.ker) := quotient_isCyclic δ hsurj
  rw [← kernel_packets_eq_iff δ j hj hker,
    CyclicRestrictionPacketsR5.packets_eq_iff_quotient_twist]
  constructor
  · rintro ⟨ell, he⟩
    refine ⟨ell.comp (quotientEquiv δ hsurj).symm.toMonoidHom, ?_⟩
    have hl : (ell.comp (quotientEquiv δ hsurj).symm.toMonoidHom).comp δ =
        ell.comp (QuotientGroup.mk' δ.ker) := by
      apply MonoidHom.ext
      intro g
      change ell ((quotientEquiv δ hsurj).symm (δ g)) =
        ell (QuotientGroup.mk' δ.ker g)
      rw [quotientEquiv_symm_apply]
    rw [hl]
    exact he
  · rintro ⟨ell, he⟩
    exact ⟨ell.comp (quotientEquiv δ hsurj).toMonoidHom, he⟩

end Feit.DeterminantRestrictionPacketsR5
