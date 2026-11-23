import Feit.MackeyRestriction
import Feit.CentralInertiaInduction

/-!
# Actual induced characters above the central normal character

The source hypotheses of `red:normal-base` supply a central constituent on
`C = H ∩ Z` and its inertia subgroup `H`. These data now construct actual
irreducible induced characters on both `G = H Z` and `Z`. Their homogeneous
restriction and lying-above relation follow from the proved finite-sum Mackey
formula. Neither induced irreducibility nor the restriction formula is an
input to the final endpoints.
-/

noncomputable section

namespace Feit.MackeyConsequences

open scoped BigOperators Classical
open NormalInductionCriterion MackeyRestriction

variable {G : Type*} [Group G] (H Z : Subgroup G)

/-- The two literal subgroup presentations of the same intersection. -/
def intersectionEquiv : H.subgroupOf Z ≃* (H ⊓ Z : Subgroup G) where
  toFun c := ⟨((c : Z) : G), c.property, (c : Z).property⟩
  invFun c := ⟨⟨(c : G), c.property.2⟩, c.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [Fintype G]

omit H in
/-- A positive homogeneous restriction has nonzero actual character pairing. -/
theorem liesAbove_of_homogeneous_restriction
    (Ξ : OrdinaryIrreducibleCharacter G) (η : OrdinaryIrreducibleCharacter Z)
    (e : ℕ) (he : 0 < e)
    (restriction : ∀ z : Z, Ξ.character (z : G) = (e : ℂ) * η.character z) :
    Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ) := by
  change characterInnerProduct η.character (Ξ.character ∘ Z.subtype) ≠ 0
  have hfun : Ξ.character ∘ Z.subtype = fun z => (e : ℂ) * η.character z :=
    funext restriction
  rw [hfun]
  have hself : characterInnerProduct η.character η.character = 1 := by
    simpa using inner_irreducible Z η η
  have hscale : characterInnerProduct η.character (fun z => (e : ℂ) * η.character z) =
      (e : ℂ) * characterInnerProduct η.character η.character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hscale, hself, mul_one]
  exact Nat.cast_ne_zero.mpr he.ne'

variable [H.Normal] [Z.Normal]

omit [Fintype G] in
/-- Restricting the actual inertia condition to `Z` gives exactly the
intersection as inertia subgroup for the transported constituent. -/
theorem intersection_conjugate_separation
    (ν : OrdinaryIrreducibleCharacter (H ⊓ Z : Subgroup G))
    (hinertia : ∀ x : G,
      (∀ c : (H ⊓ Z : Subgroup G),
        ν.character (normalConjugation (H ⊓ Z) x c) = ν.character c) → x ∈ H) :
    ∀ z : Z, z ∉ H.subgroupOf Z →
      (conjugate (H.subgroupOf Z) (ν.pullbackOfEquiv (intersectionEquiv H Z)) z).character ≠
        (ν.pullbackOfEquiv (intersectionEquiv H Z)).character := by
  intro z hz he
  apply hz
  apply hinertia (z : G)
  intro c
  have hc := congrFun he ((intersectionEquiv H Z).symm c)
  change ν.character (intersectionEquiv H Z
      (normalConjugation (H.subgroupOf Z) z ((intersectionEquiv H Z).symm c))) =
    ν.character (intersectionEquiv H Z ((intersectionEquiv H Z).symm c)) at hc
  exact hc

/-- The induced constituent on `Z` is an actual ordinary irreducible,
constructed from the inertia condition rather than supplied as a premise. -/
def intersectionInduced
    (ν : OrdinaryIrreducibleCharacter (H ⊓ Z : Subgroup G))
    (hinertia : ∀ x : G,
      (∀ c : (H ⊓ Z : Subgroup G),
        ν.character (normalConjugation (H ⊓ Z) x c) = ν.character c) → x ∈ H) :
    OrdinaryIrreducibleCharacter Z :=
  ordinaryInduced (H.subgroupOf Z) (ν.pullbackOfEquiv (intersectionEquiv H Z))
    (intersection_conjugate_separation H Z ν hinertia)

theorem intersectionInduced_character
    (ν : OrdinaryIrreducibleCharacter (H ⊓ Z : Subgroup G))
    (hinertia : ∀ x : G,
      (∀ c : (H ⊓ Z : Subgroup G),
        ν.character (normalConjugation (H ⊓ Z) x c) = ν.character c) → x ∈ H) :
    (intersectionInduced H Z ν hinertia).character =
      inducedCharacterFunction (H.subgroupOf Z)
        (fun c => ν.character (intersectionEquiv H Z c)) :=
  ordinaryInduced_character _ _ _

/-- The source-shaped homogeneous restriction, with both induced
irreducibles constructed and the scalar restriction itself derived from a
genuine nonzero central-constituent intertwiner. -/
theorem central_induced_restriction
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (hcentral : ∀ c : (H ⊓ Z : Subgroup G),
      Subgroup.inclusion (show H ⊓ Z ≤ H from inf_le_left) c ∈ Subgroup.center H)
    (χ : OrdinaryIrreducibleCharacter H)
    (ν : OrdinaryIrreducibleCharacter (H ⊓ Z : Subgroup G))
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion (show H ⊓ Z ≤ H from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ c : (H ⊓ Z : Subgroup G),
        ν.character (normalConjugation (H ⊓ Z) x c) = ν.character c) → x ∈ H)
    (z : Z) :
    (ordinaryInducedOfCentralAbove H (H ⊓ Z) inf_le_left hcentral χ ν hAbove hinertia).character
        (z : G) =
      (χ.degree : ℂ) * (intersectionInduced H Z ν hinertia).character z := by
  rw [ordinaryInducedOfCentralAbove_character, intersectionInduced_character]
  apply restrict_induced_of_scalar_restriction H Z cover χ
  intro c
  exact character_restriction_eq_degree_mul_of_central_above H (H ⊓ Z) inf_le_left
    hcentral χ ν hAbove (intersectionEquiv H Z c)

/-- The two actual induced irreducibles have the asserted lying-above
relation. No existence, irreducibility, scalar-restriction, or Mackey premise
is hidden in this endpoint. -/
theorem central_induced_liesAbove
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (hcentral : ∀ c : (H ⊓ Z : Subgroup G),
      Subgroup.inclusion (show H ⊓ Z ≤ H from inf_le_left) c ∈ Subgroup.center H)
    (χ : OrdinaryIrreducibleCharacter H)
    (ν : OrdinaryIrreducibleCharacter (H ⊓ Z : Subgroup G))
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion (show H ⊓ Z ≤ H from inf_le_left))), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ c : (H ⊓ Z : Subgroup G),
        ν.character (normalConjugation (H ⊓ Z) x c) = ν.character c) → x ∈ H) :
    Irr.LiesAbove Z.subtype (Irr.ofOrdinary (intersectionInduced H Z ν hinertia))
      (Irr.ofOrdinary
        (ordinaryInducedOfCentralAbove H (H ⊓ Z) inf_le_left hcentral χ ν hAbove hinertia)) :=
  liesAbove_of_homogeneous_restriction Z _ _ χ.degree χ.degree_pos
    (central_induced_restriction H Z cover hcentral χ ν hAbove hinertia)

end Feit.MackeyConsequences
