import Feit.CharacterTransport
import Feit.PerfectCommutators

/-!
# Actual representation and common-scalar descent

The first section adapts the genuine quotient construction in
`packages/ModularRep/ModularRep/RepresentationSurjectiveDescent.lean` from
BaoyuZhang747/ModularRep-Lean at commit
`1623a626227f65670d035dbfa1170f07554ea2a8` (source SHA256
`ebbdede5ecf45534fc6784d9afda417aa078068710429e948584833bd81131d2`).
The original is Apache-2.0; retained license and notices are in
`licenses/ModularRep-APACHE-2.0.txt` and `licenses/ModularRep-THIRD-PARTY-NOTICES.md`.
Changes use the checked Feit transport API,
allow independent universes, and add ordinary-character and scalar-descent
theorems. No B/C manuscript assumptions are imported.

The final theorem supplies the quotient and common scalar-action step in
`red:components`, using the previously proved no-new-centralizer theorem.
Normality of the quotient kernel and the actual scalar actions are explicit
hypotheses; this file does not construct the wreath product or its actions.
-/

noncomputable section

namespace Feit

namespace RepresentationSurjectiveDescent

variable {K A B V : Type*} [Field K] [Group A] [Group B]
    [AddCommGroup V] [Module K V]

private def factorThroughKernel (f : A →* B) (ρ : Representation K A V)
    (hker : f.ker ≤ ρ.ker) : Representation K (A ⧸ f.ker) V :=
  QuotientGroup.lift f.ker ρ hker

private theorem quotientKerEquivOfSurjective_symm_apply
    (f : A →* B) (hf : Function.Surjective f) (a : A) :
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f a) =
      QuotientGroup.mk' f.ker a := by
  let e : A ⧸ f.ker ≃* B := QuotientGroup.quotientKerEquivOfSurjective f hf
  change e.symm (f a) = QuotientGroup.mk' f.ker a
  apply e.injective
  rw [e.apply_symm_apply]
  change f a = QuotientGroup.kerLift f (QuotientGroup.mk' f.ker a)
  exact (QuotientGroup.kerLift_mk f a).symm

/-- Actual descent along a surjection on the same vector space. -/
def descend (f : A →* B) (hf : Function.Surjective f)
    (ρ : Representation K A V) (hker : f.ker ≤ ρ.ker) : Representation K B V :=
  (factorThroughKernel f ρ hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom

@[simp] theorem descend_apply (f : A →* B) (hf : Function.Surjective f)
    (ρ : Representation K A V) (hker : f.ker ≤ ρ.ker) (a : A) :
    descend f hf ρ hker (f a) = ρ a := by
  change factorThroughKernel f ρ hker
    ((QuotientGroup.quotientKerEquivOfSurjective f hf).symm (f a)) = ρ a
  rw [quotientKerEquivOfSurjective_symm_apply]
  exact QuotientGroup.lift_mk' f.ker hker a

@[simp] theorem descend_comp (f : A →* B) (hf : Function.Surjective f)
    (ρ : Representation K A V) (hker : f.ker ≤ ρ.ker) :
    (descend f hf ρ hker).comp f = ρ := by
  ext a v
  exact congrArg (fun L => L v) (descend_apply f hf ρ hker a)

theorem descend_irreducible (f : A →* B) (hf : Function.Surjective f)
    (ρ : Representation K A V) (hker : f.ker ≤ ρ.ker)
    (hirred : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (descend f hf ρ hker) := by
  apply (isIrreducible_comp_iff_of_surjective (descend f hf ρ hker) f hf).mp
  rw [descend_comp]
  exact hirred

end RepresentationSurjectiveDescent

namespace OrdinaryIrreducibleCharacter

variable {A B : Type*} [Group A] [Group B]

/-- An ordinary irreducible descends along any actual surjection whose kernel
acts trivially, retaining its coordinate dimension. -/
def descend (χ : OrdinaryIrreducibleCharacter A) (f : A →* B)
    (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker) :
    OrdinaryIrreducibleCharacter B where
  dimension := χ.dimension
  representation := RepresentationSurjectiveDescent.descend f hf χ.representation hker
  irreducible := RepresentationSurjectiveDescent.descend_irreducible f hf
    χ.representation hker χ.irreducible

@[simp] theorem descend_degree (χ : OrdinaryIrreducibleCharacter A) (f : A →* B)
    (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker) :
    (χ.descend f hf hker).degree = χ.degree := rfl

@[simp] theorem descend_representation_apply (χ : OrdinaryIrreducibleCharacter A)
    (f : A →* B) (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker)
    (a : A) : (χ.descend f hf hker).representation (f a) = χ.representation a :=
  RepresentationSurjectiveDescent.descend_apply f hf χ.representation hker a

@[simp] theorem descend_character_apply (χ : OrdinaryIrreducibleCharacter A)
    (f : A →* B) (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker)
    (a : A) : (χ.descend f hf hker).character (f a) = χ.character a := by
  change LinearMap.trace ℂ _ ((χ.descend f hf hker).representation (f a)) = _
  rw [descend_representation_apply]
  rfl

@[simp] theorem descend_field (χ : OrdinaryIrreducibleCharacter A) (f : A →* B)
    (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker) :
    (χ.descend f hf hker).field = χ.field := by
  have h := characterField_comp_eq_of_surjective (χ.descend f hf hker).character f hf
  have heq : (χ.descend f hf hker).character ∘ f = χ.character := by
    funext a
    exact χ.descend_character_apply f hf hker a
  rw [heq] at h
  exact h.symm

@[simp] theorem descend_conductor (χ : OrdinaryIrreducibleCharacter A) (f : A →* B)
    (hf : Function.Surjective f) (hker : f.ker ≤ χ.representation.ker) :
    characterConductor (χ.descend f hf hker).character = characterConductor χ.character :=
  congrArg conductor (χ.descend_field f hf hker)

end OrdinaryIrreducibleCharacter

section ScalarDescent

variable {G H V U : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The kernel of a subgroup's actual scalar action acts trivially in the
ambient representation, even when that subgroup is not central in the group. -/
theorem scalar_kernel_map_le_representation_kernel
    (ρ : Representation ℂ G V) (D : Subgroup G) (ω : D →* ℂˣ)
    (hscalar : ∀ d : D, ρ d = (ω d : ℂ) • (1 : Module.End ℂ V)) :
    ω.ker.map D.subtype ≤ ρ.ker := by
  rintro g ⟨d, hd, rfl⟩
  change ρ d = 1
  rw [hscalar, show ω d = 1 from hd]
  simp

/-- The scalar homomorphism transported to the actual subgroup image. -/
def descendScalarOnImage (f : G →* H) (D : Subgroup G) (ω : D →* ℂˣ)
    (hker : (f.subgroupMap D).ker ≤ ω.ker) : D.map f →* ℂˣ :=
  (f.subgroupMap D).liftOfSurjective (f.subgroupMap_surjective D) ⟨ω, hker⟩

@[simp] theorem descendScalarOnImage_apply (f : G →* H) (D : Subgroup G)
    (ω : D →* ℂˣ) (hker : (f.subgroupMap D).ker ≤ ω.ker) (d : D) :
    descendScalarOnImage f D ω hker (f.subgroupMap D d) = ω d :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- Scalar action survives actual surjective descent, with a homomorphism on
the image subgroup rather than a choice of lifts for individual elements. -/
theorem descend_scalar_on_image (f : G →* H) (hf : Function.Surjective f)
    (ρ : Representation ℂ G V) (hρ : f.ker ≤ ρ.ker)
    (D : Subgroup G) (ω : D →* ℂˣ) (hω : (f.subgroupMap D).ker ≤ ω.ker)
    (hscalar : ∀ d : D, ρ d = (ω d : ℂ) • (1 : Module.End ℂ V))
    (d : D.map f) :
    RepresentationSurjectiveDescent.descend f hf ρ hρ d =
      (descendScalarOnImage f D ω hω d : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨x, rfl⟩ := f.subgroupMap_surjective D d
  change RepresentationSurjectiveDescent.descend f hf ρ hρ (f x) = _
  rw [RepresentationSurjectiveDescent.descend_apply, descendScalarOnImage_apply, hscalar]

/-- For a quotient whose kernel lies in the scalar kernel, the scalar
character itself descends to the subgroup image. -/
theorem quotient_subgroupMap_kernel_le_scalar_kernel
    (W D : Subgroup G) [W.Normal] (ω : D →* ℂˣ)
    (hW : W ≤ ω.ker.map D.subtype) :
    ((QuotientGroup.mk' W).subgroupMap D).ker ≤ ω.ker := by
  intro d hd
  have hdW : (d : G) ∈ W := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val hd
  obtain ⟨x, hx, hxd⟩ := hW hdW
  have hxd' : x = d := Subtype.ext hxd
  exact hxd' ▸ hx

/-- The common scalar action on the actual centralizer survives quotienting
by a normal subgroup of its scalar kernel. Perfection proves that this image
is the entire centralizer downstairs. The quotient representations and scalar
homomorphism are constructed, rather than assumed as output data. -/
theorem common_scalar_quotient_centralizer
    (N W : Subgroup G) [Group.IsPerfect N] [W.Normal]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G U)
    (ω : Subgroup.centralizer (G := G) (N : Set G) →* ℂˣ)
    (hρ : ∀ d : Subgroup.centralizer (G := G) (N : Set G),
      ρ d = (ω d : ℂ) • (1 : Module.End ℂ V))
    (hσ : ∀ d : Subgroup.centralizer (G := G) (N : Set G),
      σ d = (ω d : ℂ) • (1 : Module.End ℂ U))
    (hW : W ≤ ω.ker.map (Subgroup.centralizer (G := G) (N : Set G)).subtype) :
    ∃ ρ' : Representation ℂ (G ⧸ W) V,
    ∃ σ' : Representation ℂ (G ⧸ W) U,
    ∃ ω' : Subgroup.centralizer (G := G ⧸ W) (N.map (QuotientGroup.mk' W)) →* ℂˣ,
      ρ'.comp (QuotientGroup.mk' W) = ρ ∧
      σ'.comp (QuotientGroup.mk' W) = σ ∧
      (∀ d : Subgroup.centralizer (G := G ⧸ W) (N.map (QuotientGroup.mk' W)),
        ρ' (d : G ⧸ W) = (ω' d : ℂ) • (1 : Module.End ℂ V)) ∧
      (∀ d : Subgroup.centralizer (G := G ⧸ W) (N.map (QuotientGroup.mk' W)),
        σ' (d : G ⧸ W) = (ω' d : ℂ) • (1 : Module.End ℂ U)) := by
  let q := QuotientGroup.mk' W
  have hWρ : q.ker ≤ ρ.ker := by
    rw [QuotientGroup.ker_mk']
    exact hW.trans (scalar_kernel_map_le_representation_kernel ρ _ ω hρ)
  have hWσ : q.ker ≤ σ.ker := by
    rw [QuotientGroup.ker_mk']
    exact hW.trans (scalar_kernel_map_le_representation_kernel σ _ ω hσ)
  have hWω := quotient_subgroupMap_kernel_le_scalar_kernel W _ ω hW
  let ωbar := descendScalarOnImage q (Subgroup.centralizer N) ω hWω
  have hcentralizer : Subgroup.centralizer (N.map q) = (Subgroup.centralizer N).map q :=
    centralizer_quotient_eq_map_of_perfect N W
      (hW.trans (Subgroup.map_subtype_le ω.ker))
  let e : Subgroup.centralizer (N.map q) ≃* (Subgroup.centralizer N).map q :=
    MulEquiv.subgroupCongr hcentralizer
  refine ⟨RepresentationSurjectiveDescent.descend q (QuotientGroup.mk'_surjective W) ρ hWρ,
    RepresentationSurjectiveDescent.descend q (QuotientGroup.mk'_surjective W) σ hWσ,
    ωbar.comp e.toMonoidHom, ?_, ?_, ?_, ?_⟩
  · exact RepresentationSurjectiveDescent.descend_comp q _ ρ hWρ
  · exact RepresentationSurjectiveDescent.descend_comp q _ σ hWσ
  · intro d
    exact descend_scalar_on_image q _ ρ hWρ _ ω hWω hρ (e d)
  · intro d
    exact descend_scalar_on_image q _ σ hWσ _ ω hWω hσ (e d)

end ScalarDescent

end Feit
