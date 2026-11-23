import Feit.NormalBaseInduction

/-!
# Actual intermediate ambient groups for the normal-base reduction

For C = V intersection Z contained in J contained in V, the ambient group is
the actual subgroup JZ. Its normal upper subgroup, central supplement,
common intersection, central character and inertia are transported from
the original data. No new inertia or normality premise is introduced.
-/

noncomputable section
namespace Feit.NormalBaseIntermediate

open Feit.NormalBase Feit.NormalInductionCriterion

variable {G : Type*} [Group G] (V Z J : Subgroup G) [V.Normal] [Z.Normal]
  (hJV : J ≤ V) (hCJ : V ⊓ Z ≤ J)

abbrev ambient : Subgroup G := J ⊔ Z
abbrev upper : Subgroup (ambient Z J) := J.subgroupOf (ambient Z J)
abbrev supplement : Subgroup (ambient Z J) := Z.subgroupOf (ambient Z J)

include hJV hCJ in
theorem upper_normal : (upper Z J).Normal := by
  change (J.subgroupOf (J ⊔ Z)).Normal
  rw [sup_comm J Z]
  exact Subgroup.normal_subgroupOf_sup_of_le_normalizer
    (intermediate_le_normalizer J V Z hJV hCJ)

instance supplement_normal : (supplement Z J).Normal := inferInstance

theorem cover : ∀ a : ambient Z J, ∃ j : upper Z J, ∃ z : supplement Z J,
    a = (j : ambient Z J) * (z : ambient Z J) := by
  intro a
  obtain ⟨j, hj, z, hz, heq⟩ := Subgroup.mem_sup_of_normal_right.mp a.property
  exact ⟨⟨⟨j, Subgroup.mem_sup_left hj⟩, hj⟩,
    ⟨⟨z, Subgroup.mem_sup_right hz⟩, hz⟩, Subtype.ext heq.symm⟩

theorem upper_sup_supplement : upper Z J ⊔ supplement Z J = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨j, z, rfl⟩ := cover Z J a
  exact Subgroup.mul_mem_sup j.property z.property

/-- The common intersection in JZ is exactly the original C, with its
ambient type changed by an explicit isomorphism. -/
def intersectionEquiv : (upper Z J ⊓ supplement Z J : Subgroup (ambient Z J)) ≃*
    (V ⊓ Z : Subgroup G) where
  toFun x := ⟨((x : ambient Z J) : G), hJV x.property.1, x.property.2⟩
  invFun x := ⟨⟨(x : G), Subgroup.mem_sup_left (hCJ x.property)⟩,
    hCJ x.property, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [V.Normal] [Z.Normal] in
@[simp] theorem intersectionEquiv_coe
    (x : (upper Z J ⊓ supplement Z J : Subgroup (ambient Z J))) :
    (intersectionEquiv V Z J hJV hCJ x : G) = ((x : ambient Z J) : G) := rfl

omit [V.Normal] [Z.Normal] in
@[simp] theorem intersectionEquiv_symm_coe (x : (V ⊓ Z : Subgroup G)) :
    (((intersectionEquiv V Z J hJV hCJ).symm x : ambient Z J) : G) = (x : G) := rfl

def constituent (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G)) :
    OrdinaryIrreducibleCharacter (upper Z J ⊓ supplement Z J : Subgroup (ambient Z J)) :=
  ν.pullbackOfEquiv (intersectionEquiv V Z J hJV hCJ)

def upperCharacter (ξ : OrdinaryIrreducibleCharacter J) :
    OrdinaryIrreducibleCharacter (upper Z J) :=
  characterInSubgroup J (ambient Z J) le_sup_left ξ

include hJV in
omit [V.Normal] [Z.Normal] in
theorem centrality
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V) :
    ∀ x : (upper Z J ⊓ supplement Z J : Subgroup (ambient Z J)),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center (upper Z J) := by
  intro x
  apply Subgroup.mem_center_iff.mpr
  intro j
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : V => (v : G))
    (Subgroup.mem_center_iff.mp
      (hcentral ⟨((x : ambient Z J) : G), hJV x.property.1, x.property.2⟩)
      ⟨((j : ambient Z J) : G), hJV j.property⟩)

omit [V.Normal] [Z.Normal] in
/-- An actual upper central constituent transports through these exact
subgroup identifications, with the original nonzero linear map retained. -/
theorem above (ξ : OrdinaryIrreducibleCharacter J)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCJ)), f ≠ 0) :
    ∃ f : Representation.IntertwiningMap (constituent V Z J hJV hCJ ν).representation
      ((upperCharacter Z J ξ).representation.comp (Subgroup.inclusion
        (show upper Z J ⊓ supplement Z J ≤ upper Z J from inf_le_left))), f ≠ 0 := by
  obtain ⟨f, hf⟩ := hAbove
  let F : Representation.IntertwiningMap (constituent V Z J hJV hCJ ν).representation
      ((upperCharacter Z J ξ).representation.comp (Subgroup.inclusion
        (show upper Z J ⊓ supplement Z J ≤ upper Z J from inf_le_left))) :=
    ⟨f.toLinearMap, fun x => f.isIntertwining' (intersectionEquiv V Z J hJV hCJ x)⟩
  refine ⟨F, ?_⟩
  intro hF
  apply hf
  apply Representation.IntertwiningMap.ext
  exact congrArg (fun q => q.toLinearMap) hF

/-- The original inertia condition restricts to JZ and gives J, using the
derived identity JZ intersection V = J. -/
theorem inertia (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hinertia : ∀ x : G,
      (∀ c : (V ⊓ Z : Subgroup G),
        ν.character (normalConjugation (V ⊓ Z) x c) = ν.character c) → x ∈ V) :
    letI : (upper Z J).Normal := upper_normal V Z J hJV hCJ
    ∀ x : ambient Z J,
      (∀ c : (upper Z J ⊓ supplement Z J : Subgroup (ambient Z J)),
        (constituent V Z J hJV hCJ ν).character
          (normalConjugation (upper Z J ⊓ supplement Z J) x c) =
        (constituent V Z J hJV hCJ ν).character c) → x ∈ upper Z J := by
  let : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  intro x hx
  have hxV : (x : G) ∈ V := by
    apply hinertia (x : G)
    intro c
    exact hx ((intersectionEquiv V Z J hJV hCJ).symm c)
  have hinter := product_inf_eq J V Z hJV hCJ
  change (x : G) ∈ J
  exact (le_of_eq hinter) ⟨x.property, hxV⟩

end Feit.NormalBaseIntermediate
