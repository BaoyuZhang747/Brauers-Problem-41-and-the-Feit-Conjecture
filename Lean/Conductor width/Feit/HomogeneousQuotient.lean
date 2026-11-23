import Feit.PrimitiveHomogeneous
import Feit.CharacterQuotient
import Feit.ComponentQuotientDescent

/-!
# Homogeneous normal restrictions descend to the faithful quotient

A constituent of a homogeneous restriction has an actual nonzero intertwiner
into the restriction. Its injectivity proves the required kernel containment.
For a normal subgroup downstairs, use its actual preimage and descend that
constituent along the restricted surjection. This preserves the positive
multiplicity without any induction formula or primitivity-transport premise.
-/

noncomputable section
namespace Feit

section ConstituentKernel

variable {K G E W : Type*} [Field K] [Group G]
  [AddCommGroup E] [Module K E] [AddCommGroup W] [Module K W]
  (ρ : Representation K G E) (σ : Representation K G W)
  [Representation.IsIrreducible ρ]

/-- The kernel of a representation acts trivially in every actual irreducible
constituent, because a nonzero intertwiner out of it is injective. -/
theorem kernel_le_of_nonzero_intertwiner
    (f : Representation.IntertwiningMap ρ σ) (hf : f ≠ 0) : σ.ker ≤ ρ.ker := by
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  intro g hg
  change ρ g = 1
  ext v
  apply hinj
  rw [f.isIntertwining, show σ g = 1 from hg]
  rfl

end ConstituentKernel

namespace OrdinaryIrreducibleCharacter

variable {G : Type*} [Group G]

/-- Every actual normal restriction is a positive natural multiple of an
actual ordinary irreducible character. -/
def HasHomogeneousNormalRestrictions (χ : OrdinaryIrreducibleCharacter G) : Prop :=
  ∀ (N : Subgroup G) [N.Normal], ∃ θ : OrdinaryIrreducibleCharacter N,
    ∃ m : ℕ, 0 < m ∧ ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n

variable [Finite G]

/-- Positive homogeneous multiplicity supplies an actual nonzero constituent
intertwiner, rather than only a formal character relation. -/
theorem homogeneous_nonzero_intertwiner (χ : OrdinaryIrreducibleCharacter G)
    (N : Subgroup G) (θ : OrdinaryIrreducibleCharacter N) (m : ℕ) (hm : 0 < m)
    (hchar : ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n) :
    ∃ f : Representation.IntertwiningMap θ.representation
      (χ.representation.comp N.subtype), f ≠ 0 := by
  let : Representation.IsIrreducible θ.representation := θ.irreducible
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  rw [finrank_intertwining_of_character_multiple θ.representation
    (χ.representation.comp N.subtype) m (funext hchar)]
  exact hm

/-- Kernel containment for the actual homogeneous constituent. -/
theorem homogeneous_constituent_kernel (χ : OrdinaryIrreducibleCharacter G)
    (N : Subgroup G) (θ : OrdinaryIrreducibleCharacter N) (m : ℕ) (hm : 0 < m)
    (hchar : ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n) :
    (χ.representation.comp N.subtype).ker ≤ θ.representation.ker := by
  let : Representation.IsIrreducible θ.representation := θ.irreducible
  obtain ⟨f, hf⟩ := χ.homogeneous_nonzero_intertwiner N θ m hm hchar
  exact kernel_le_of_nonzero_intertwiner θ.representation
    (χ.representation.comp N.subtype) f hf

/-- The classical primitive-homogeneity corollary supplies the concrete
predicate used by quotient and nilpotent reductions. -/
theorem hasHomogeneousNormalRestrictions_of_primitive
    (χ : OrdinaryIrreducibleCharacter G)
    (hClifford : PrimitiveHomogeneous.CliffordInertiaInductionInput (G := G))
    (hp : χ.IsPrimitive) : χ.HasHomogeneousNormalRestrictions := by
  intro N _
  obtain ⟨θ, m, hm, hchar, _⟩ :=
    PrimitiveHomogeneous.restriction_homogeneous_of_primitive N hClifford χ hp
  exact ⟨θ, m, hm, hchar⟩

variable {Q : Type*} [Group Q]

/-- Homogeneous normal restrictions descend along an actual surjection
through the representation kernel. Each downstairs constituent is constructed
by descending the corresponding constituent of the preimage subgroup. -/
theorem hasHomogeneousNormalRestrictions_of_surjective
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter Q)
    (f : G →* Q) (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker)
    (hcomp : ∀ g : G, ψ.character (f g) = χ.character g)
    (hhom : χ.HasHomogeneousNormalRestrictions) : ψ.HasHomogeneousNormalRestrictions := by
  intro M _
  let N := M.comap f
  let : N.Normal := inferInstance
  obtain ⟨θ, m, hm, hchar⟩ := hhom N
  have hs : Function.Surjective (f.subgroupComap M) :=
    f.subgroupComap_surjective_of_surjective M hf
  have hθ : (f.subgroupComap M).ker ≤ θ.representation.ker := by
    intro n hn
    apply χ.homogeneous_constituent_kernel N θ m hm hchar
    apply hker
    exact congrArg Subtype.val hn
  let θbar := θ.descend (f.subgroupComap M) hs hθ
  refine ⟨θbar, m, hm, ?_⟩
  intro n
  obtain ⟨x, rfl⟩ := hs n
  change ψ.character (f (x : G)) =
    (m : ℂ) * (θ.descend (f.subgroupComap M) hs hθ).character (f.subgroupComap M x)
  rw [hcomp, descend_character_apply]
  exact hchar x

theorem hasHomogeneousNormalRestrictions_descend
    (χ : OrdinaryIrreducibleCharacter G) (f : G →* Q) (hf : Function.Surjective f)
    (hker : f.ker ≤ χ.representation.ker) (hhom : χ.HasHomogeneousNormalRestrictions) :
    (χ.descend f hf hker).HasHomogeneousNormalRestrictions :=
  χ.hasHomogeneousNormalRestrictions_of_surjective (χ.descend f hf hker) f hf hker
    (χ.descend_character_apply f hf hker) hhom

/-- The original faithful quotient constructed in CharacterQuotient retains
homogeneity. Faithfulness and degree preservation were already proved there. -/
theorem hasHomogeneousNormalRestrictions_faithfulQuotient
    (χ : OrdinaryIrreducibleCharacter G) (hhom : χ.HasHomogeneousNormalRestrictions) :
    χ.faithfulQuotient.HasHomogeneousNormalRestrictions :=
  χ.hasHomogeneousNormalRestrictions_of_surjective χ.faithfulQuotient
    (QuotientGroup.mk' χ.representationKernel)
    (QuotientGroup.mk'_surjective χ.representationKernel)
    (by rw [QuotientGroup.ker_mk'])
    χ.faithfulQuotient_character_mk hhom

end OrdinaryIrreducibleCharacter
end Feit
