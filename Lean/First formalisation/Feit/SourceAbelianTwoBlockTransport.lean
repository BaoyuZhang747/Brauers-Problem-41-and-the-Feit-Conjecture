import Feit.GlobalAbelianTwoSourceFieldsR2
import Feit.ModularBlockGroupCoordinatesR2
import Feit.SourceAbelianTwoCharacterCoordinates

/-! The original-N global block-union basic-set hypothesis transported to
the literal normal subgroup in N semidirect (O times P). Both sides use the
same fixed global Brauer convention. Actual block idempotents, ordinary
characters and Brauer functions are transported by the explicit group
isomorphism; no new basis, stability or compatibility premise is introduced. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.AbelianTwoSemidirectGeometry

open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter ModularBlocks

variable {ℓ : ℕ} [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ)
  {N O P : Type} [Group N] [Group O] [Group P]
  [Finite N] [Finite O] [Finite P]
  (φ : O × P →* MulAut N) (ρ : Irr N)

theorem hasStableBlockBasicSet_normal
    (h : C.HasStableBlockBasicSet (twoAction φ) ρ) :
    C.HasStableBlockBasicSet
      ((MulAut.conjNormal : Ambient φ →* MulAut (normalN φ)).comp
        (twoComplement φ).subtype) (bottomCharacter φ ρ) := by
  obtain ⟨ℬ, U, hℬ, hρ, hU, hbase⟩ := h
  refine ⟨normalBasicSet φ ℬ, blockGroupEquiv (normalEquiv φ) '' U,
    normalBasicSet_stable φ ℬ hℬ, bottomCharacter_mem_normalBasicSet φ ℬ ρ hρ, ?_, ?_⟩
  · have hcompat (p : P) (n : N) :
        normalEquiv φ (twoAction φ p n) =
          (MulAut.conjNormal (twoInclusion φ p) : MulAut (normalN φ)) (normalEquiv φ n) := by
      apply (normalEquiv φ).symm.injective
      rw [MulEquiv.symm_apply_apply, normalEquiv_conjugation]
      simp [twoAction, twoInclusion]
    have hs := blockUnion_group_image_stable (normalEquiv φ) (twoAction φ)
      ((MulAut.conjNormal : Ambient φ →* MulAut (normalN φ)).comp (twoInclusion φ))
      hcompat U hU
    intro g b hb
    obtain ⟨p, hp⟩ := g.property
    change mapBlock (MulAut.conjNormal (g : Ambient φ)) b ∈ _
    rw [← hp]
    exact hs p b hb
  · apply IntegralFunctionBasis.of_coordinates (selectedNormalEquiv φ ℬ)
      (primeRegularGroupEquiv ℓ (normalEquiv φ))
    have hreg (n : PrimeRegularElement (G := N) ℓ) :
        (normalEquiv φ).symm (primeRegularGroupEquiv ℓ (normalEquiv φ) n).val = n.val :=
      (normalEquiv φ).symm_apply_apply n.val
    have hrange := brauerFunctions_group_range (K := ℂ) (Fact.out : ℓ.Prime)
      (normalEquiv φ) (C.primeRegularRootLift N) (C.primeRegularRootLift (normalN φ)) U
    have hbase' : IsBasisOfLattice
        (fun i : Selected ℬ => fun n : PrimeRegularElement (G := N) ℓ =>
          selectedCharacter i n.val)
        (fun ψ : brauerFunctions (K := ℂ) (Fact.out : ℓ.Prime)
          (C.primeRegularRootLift (normalN φ)) (blockGroupEquiv (normalEquiv φ) '' U) =>
          fun n => ψ.val.val (primeRegularGroupEquiv ℓ (normalEquiv φ) n)) := by
      refine ⟨hbase.1, ?_⟩
      rw [hrange]
      exact hbase.2
    simpa only [selectedNormalEquiv_character, bottomCharacter_apply, hreg] using hbase'

end Feit.AbelianTwoSemidirectGeometry
