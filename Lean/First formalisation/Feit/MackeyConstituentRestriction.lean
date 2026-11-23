import Feit.CliffordSubgroupCorrespondence
import Feit.CliffordConstituentHomogeneity
import Feit.CentralInertiaUniqueness
import Feit.InductionConstituents
import Feit.MackeyRestriction

/-!
# Recovering the same multiplicity across the central inertia square

The actual restriction of ξ is decomposed into constituents. Their scalar ν
action is inherited through injective intertwiners. Actual induction and the
single-product Mackey formula identify each induced constituent with τ.
Central inertia injectivity then identifies all constituents, and the literal
induction formula recovers the original arbitrary multiplicity v.
-/

noncomputable section
open scoped Classical
namespace Feit.MackeyConstituentRestriction

open Feit.NormalInductionCriterion Feit.CliffordSubgroupCorrespondence

variable {G : Type*} [Group G] [Fintype G]
  (H L C : Subgroup G) [H.Normal] [C.Normal]
  (hCH : C ≤ H) (hCL : C ≤ L)

/-- The actual inclusion of the intersection, presented as a subgroup of L,
into H. -/
def intersectionToLeft : H.subgroupOf L →* H where
  toFun k := ⟨((k : L) : G), k.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

include hCH in
theorem central_le_intersection : C.subgroupOf L ≤ H.subgroupOf L :=
  fun _ hc => hCH hc

/-- The same prescribed normal character in the subgroup presentation in L. -/
def centralCharacter (ν : OrdinaryIrreducibleCharacter C) :
    OrdinaryIrreducibleCharacter (C.subgroupOf L) :=
  ν.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe hCL)

variable (hcentral : ∀ c : C, Subgroup.inclusion hCH c ∈ Subgroup.center H)

include hCL hcentral in
theorem central_in_intersection (c : C.subgroupOf L) :
    Subgroup.inclusion (central_le_intersection H L C hCH) c ∈
      Subgroup.center (H.subgroupOf L) := by
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun h : H => (h : G))
    (Subgroup.mem_center_iff.mp
      (hcentral (Subgroup.subgroupOfEquivOfLe hCL c)) (intersectionToLeft H L k))

variable (ν : OrdinaryIrreducibleCharacter C)
  (hinertia : ∀ x : G,
    (∀ c : C, ν.character (normalConjugation C x c) = ν.character c) → x ∈ H)

include hinertia in
theorem intersection_inertia (l : L)
    (hl : ∀ c : C.subgroupOf L,
      (centralCharacter L C hCL ν).character
        (normalConjugation (C.subgroupOf L) l c) =
      (centralCharacter L C hCL ν).character c) : l ∈ H.subgroupOf L := by
  apply hinertia (l : G)
  intro c
  exact hl ((Subgroup.subgroupOfEquivOfLe hCL).symm c)

include hcentral in
/-- Every actual constituent of ξ on the intersection lies above the same ν. -/
theorem constituent_above
    (ξ : OrdinaryIrreducibleCharacter H) (hν : ν.degree = 1)
    (hξ : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (β : OrdinaryIrreducibleCharacter (H.subgroupOf L))
    (f : Representation.IntertwiningMap β.representation
      (ξ.representation.comp (intersectionToLeft H L))) (hf : f ≠ 0) :
    ∃ b : Representation.IntertwiningMap (centralCharacter L C hCL ν).representation
      (β.representation.comp (Subgroup.inclusion (central_le_intersection H L C hCH))),
      b ≠ 0 := by
  apply above_of_scalar
  intro c
  apply scalar_on_constituent (intersectionToLeft H L)
    (Subgroup.inclusion (central_le_intersection H L C hCH)) ξ β
    (centralCharacter L C hCL ν).character _ f hf c
  intro d
  exact scalar_of_central_above (Subgroup.inclusion hCH) hcentral ξ ν hν hξ
    (Subgroup.subgroupOfEquivOfLe hCL d)

/-- The ordinary irreducible induced from an actual ν-constituent is
constructed using the proved central inertia criterion. -/
def inducedConstituent
    (β : OrdinaryIrreducibleCharacter (H.subgroupOf L))
    (hβ : ∃ b : Representation.IntertwiningMap (centralCharacter L C hCL ν).representation
      (β.representation.comp (Subgroup.inclusion (central_le_intersection H L C hCH))),
      b ≠ 0) : OrdinaryIrreducibleCharacter L :=
  ordinaryInducedOfCentralAbove (H.subgroupOf L) (C.subgroupOf L)
    (central_le_intersection H L C hCH) (central_in_intersection H L C hCH hCL hcentral)
    β (centralCharacter L C hCL ν) hβ (intersection_inertia H L C hCL ν hinertia)

theorem inducedConstituent_character
    (β : OrdinaryIrreducibleCharacter (H.subgroupOf L))
    (hβ : ∃ b : Representation.IntertwiningMap (centralCharacter L C hCL ν).representation
      (β.representation.comp (Subgroup.inclusion (central_le_intersection H L C hCH))),
      b ≠ 0) :
    (inducedConstituent H L C hCH hCL hcentral ν hinertia β hβ).character =
      inducedCharacterFunction (H.subgroupOf L) β.character :=
  ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _

section Mackey

variable (cover : ∀ g : G, ∃ h : H, ∃ l : L, g = (h : G) * (l : G))
  (Ξ : OrdinaryIrreducibleCharacter G) (ξ : OrdinaryIrreducibleCharacter H)
  (τ : OrdinaryIrreducibleCharacter L) (v : ℕ)
  (hΞ : Ξ.character = inducedCharacterFunction H ξ.character)
  (hres : ∀ l : L, Ξ.character (l : G) = (v : ℂ) * τ.character l)

include cover hΞ hres in
theorem restricted_induction :
    inducedCharacterFunction (H.subgroupOf L)
      (Representation.character (ξ.representation.comp (intersectionToLeft H L))) =
        fun l => (v : ℂ) * τ.character l := by
  funext l
  change inducedCharacterFunction (H.subgroupOf L)
    (fun k => ξ.character ⟨((k : L) : G), k.property⟩) l = _
  rw [← MackeyRestriction.restrict_induced_character H L cover ξ l, ← hΞ]
  exact hres l

include hCL hcentral hinertia cover hΞ hres in
theorem induced_constituent_eq
    (hν : ν.degree = 1)
    (hξ : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (β : OrdinaryIrreducibleCharacter (H.subgroupOf L))
    (f : Representation.IntertwiningMap β.representation
      (ξ.representation.comp (intersectionToLeft H L))) (hf : f ≠ 0) :
    inducedCharacterFunction (H.subgroupOf L) β.character = τ.character := by
  let hβ := constituent_above H L C hCH hCL hcentral ν ξ hν hξ β f hf
  let χ := inducedConstituent H L C hCH hCL hcentral ν hinertia β hβ
  have hχ : χ.character = inducedCharacterFunction (H.subgroupOf L) β.character :=
    inducedConstituent_character H L C hCH hCL hcentral ν hinertia β hβ
  let : Representation.IsIrreducible β.representation := β.irreducible
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have he := induced_character_eq_of_injective_constituent (H.subgroupOf L)
    β.representation (ξ.representation.comp (intersectionToLeft H L)) χ τ v hχ
    (restricted_induction H L cover Ξ ξ τ v hΞ hres) f hinj
  exact hχ.symm.trans he

include hcentral hinertia cover hΞ hres in
/-- The source restriction formula with its original arbitrary multiplicity.
The lower constituent and both its ν-Hom and induced trace are constructed. -/
theorem exists_homogeneous_correspondent
    (hν : ν.degree = 1)
    (hξ : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0) :
    ∃ τ₁ : OrdinaryIrreducibleCharacter (H.subgroupOf L),
      (∃ b : Representation.IntertwiningMap (centralCharacter L C hCL ν).representation
        (τ₁.representation.comp (Subgroup.inclusion (central_le_intersection H L C hCH))),
        b ≠ 0) ∧
      τ.character = inducedCharacterFunction (H.subgroupOf L) τ₁.character ∧
      ∀ k : H.subgroupOf L,
        ξ.character (intersectionToLeft H L k) = (v : ℂ) * τ₁.character k := by
  let σ : Representation ℂ (H.subgroupOf L) (Fin ξ.dimension → ℂ) :=
    ξ.representation.comp (intersectionToLeft H L)
  let : Nonempty (Fin ξ.dimension) := ⟨⟨0, ξ.degree_pos⟩⟩
  obtain ⟨τ₁, f₁, hf₁⟩ := exists_ordinary_irreducible_intertwiner σ
  have hτ₁ := constituent_above H L C hCH hCL hcentral ν ξ hν hξ τ₁ f₁ hf₁
  have hind₁ := induced_constituent_eq H L C hCH hCL hcentral ν hinertia
    cover Ξ ξ τ v hΞ hres hν hξ τ₁ f₁ hf₁
  have hall : ∀ β : OrdinaryIrreducibleCharacter (H.subgroupOf L),
      (∃ f : Representation.IntertwiningMap β.representation σ, f ≠ 0) →
        β.character = τ₁.character := by
    rintro β ⟨f, hf⟩
    have hβ := constituent_above H L C hCH hCL hcentral ν ξ hν hξ β f hf
    have hindβ := induced_constituent_eq H L C hCH hCL hcentral ν hinertia
      cover Ξ ξ τ v hΞ hres hν hξ β f hf
    exact CentralInertiaUniqueness.character_eq_of_induced_eq
      (H.subgroupOf L) (C.subgroupOf L) (central_le_intersection H L C hCH)
      (central_in_intersection H L C hCH hCL hcentral)
      (centralCharacter L C hCL ν) (intersection_inertia H L C hCL ν hinertia)
      β τ₁ hβ hτ₁ (hindβ.trans hind₁.symm)
  obtain ⟨m, hm⟩ := CliffordConstituentHomogeneity.exists_multiple_of_constituents σ τ₁ hall
  have hmul : (m : ℂ) * τ.character 1 = (v : ℂ) * τ.character 1 := by
    have he := congrFun (restricted_induction H L cover Ξ ξ τ v hΞ hres) 1
    change inducedCharacterFunction (H.subgroupOf L) σ.character 1 = _ at he
    rw [hm] at he
    change inducedCharacterFunctionOver (H.subgroupOf L)
      (fun k => (m : ℂ) * τ₁.character k) 1 = _ at he
    rw [inducedCharacterFunctionOver_mul] at he
    change (m : ℂ) * inducedCharacterFunction (H.subgroupOf L) τ₁.character 1 = _ at he
    rw [hind₁] at he
    exact he
  have hmv : m = v := by
    apply Nat.cast_injective (R := ℂ)
    apply mul_right_cancel₀ (b := τ.character 1) _ hmul
    rw [τ.character_one]
    exact Nat.cast_ne_zero.mpr τ.degree_pos.ne'
  subst m
  exact ⟨τ₁, hτ₁, hind₁.symm, fun k => congrFun hm k⟩

end Mackey
end Feit.MackeyConstituentRestriction
