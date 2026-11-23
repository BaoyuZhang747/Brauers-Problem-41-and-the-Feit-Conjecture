import Feit.CentralProductRestriction

/-!
# Central constituents and the primitive restriction

A genuine nonzero intertwiner above a central constituent determines the
actual scalar operators. A faithful constituent on the whole center therefore
gives a faithful central character on the central-product restriction. The
literal homogeneous restriction retains its original arbitrary multiplicity.
These are the scalar and restriction steps in `red:primitive`; they do not
assume or supply the upstream Clifford correspondence or Mackey calculation.
-/

noncomputable section
namespace Feit.PrimitiveCentralCharacter

variable {G : Type*} [Group G] (C : Subgroup G)
  (hcentral : C ≤ Subgroup.center G)

include hcentral

private theorem central_commutative : IsMulCommutative C where
  is_comm := ⟨fun a b => Subtype.ext
    ((Subgroup.mem_center_iff.mp (hcentral a.property) (b : G)).symm)⟩

/-- An irreducible constituent on a central subgroup is automatically linear. -/
theorem constituent_degree_one (ν : OrdinaryIrreducibleCharacter C) : ν.degree = 1 := by
  let := central_commutative C hcentral
  let : Representation.IsIrreducible ν.representation := ν.irreducible
  simpa [OrdinaryIrreducibleCharacter.degree] using
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ν.representation

/-- The constituent itself acts by its trace scalar; linearity is derived. -/
theorem constituent_scalar (ν : OrdinaryIrreducibleCharacter C) (c : C) :
    ν.representation c = ν.character c • (1 : Module.End ℂ (Fin ν.dimension → ℂ)) := by
  have hc : c ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro d
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hcentral c.property) (d : G))
  have ht := ν.character_center ⟨c, hc⟩
  rw [constituent_degree_one C hcentral ν, Nat.cast_one, one_mul] at ht
  rw [ht]
  exact ν.representation_center ⟨c, hc⟩

/-- The upper central scalar is forced by the actual nonzero constituent map. -/
theorem central_scalar_eq
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0) (c : C) :
    (τ.centralCharacter ⟨c, hcentral c.property⟩ : ℂ) = ν.character c := by
  let : Representation.IsIrreducible ν.representation := ν.irreducible
  obtain ⟨f, hf⟩ := hAbove
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hs : ν.representation c =
      (τ.centralCharacter ⟨c, hcentral c.property⟩ : ℂ) •
        (1 : Module.End ℂ (Fin ν.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hinj
    rw [f.isIntertwining]
    change τ.representation (c : G) (f v) =
      f ((τ.centralCharacter ⟨c, hcentral c.property⟩ : ℂ) • v)
    rw [τ.representation_center ⟨c, hcentral c.property⟩]
    simp
  have ht := congrArg (LinearMap.trace ℂ (Fin ν.dimension → ℂ)) hs
  change ν.character c = _ at ht
  have hd : ν.dimension = 1 := constituent_degree_one C hcentral ν
  simpa [hd] using ht.symm

/-- This is an equality of the actual operators, not only their traces. -/
theorem representation_scalar
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0) (c : C) :
    τ.representation (c : G) =
      ν.character c • (1 : Module.End ℂ (Fin τ.dimension → ℂ)) := by
  rw [τ.representation_center ⟨c, hcentral c.property⟩,
    central_scalar_eq C hcentral τ ν hAbove c]

/-- The inclusion of the center into a subgroup containing that center. -/
def centerToSubgroup (hcenter : Subgroup.center G ≤ C) : Subgroup.center G →* C :=
  Subgroup.inclusion hcenter

/-- On the whole center, the actual upper central character is the unit-valued
linear character of the supplied constituent. -/
theorem centralCharacter_eq
    (hcenter : Subgroup.center G ≤ C)
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0) :
    τ.centralCharacter = ν.determinantCharacter.comp (centerToSubgroup C hcenter) := by
  ext z
  exact (central_scalar_eq C hcentral τ ν hAbove (centerToSubgroup C hcenter z)).trans
    (ν.character_eq_determinant_of_degree_one (constituent_degree_one C hcentral ν) _)

/-- Faithfulness of the given constituent representation forces faithfulness
of the actual upper central scalar character. -/
theorem centralCharacter_injective
    (hcenter : Subgroup.center G ≤ C)
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0)
    (hfaithful : Function.Injective ν.representation) :
    Function.Injective τ.centralCharacter := by
  intro z w heq
  rw [centralCharacter_eq C hcentral hcenter τ ν hAbove] at heq
  have hscalar : ν.character (centerToSubgroup C hcenter z) =
      ν.character (centerToSubgroup C hcenter w) := by
    rw [ν.character_eq_determinant_of_degree_one (constituent_degree_one C hcentral ν),
      ν.character_eq_determinant_of_degree_one (constituent_degree_one C hcentral ν)]
    exact congrArg (fun a : ℂˣ => (a : ℂ)) heq
  have hrep : ν.representation (centerToSubgroup C hcenter z) =
      ν.representation (centerToSubgroup C hcenter w) := by
    rw [constituent_scalar C hcentral, constituent_scalar C hcentral, hscalar]
  exact Subtype.ext (congrArg (fun c : C => (c : G)) (hfaithful hrep))

section Restriction

variable (N : Subgroup G)
  (factor : ∀ g : G, ∃ n : N, ∃ c : C, g = (n : G) * (c : G))

/-- The center of the restricted group carries precisely the given ν scalar. -/
theorem restriction_centralCharacter_eq
    (hcenter : Subgroup.center G ≤ C)
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0) :
    (CentralProductRestriction.character N C factor hcentral τ).centralCharacter =
      ν.determinantCharacter.comp ((centerToSubgroup C hcenter).comp
        (CentralProductRestriction.centerInclusion N C factor hcentral)) := by
  rw [CentralProductRestriction.centralCharacter_eq,
    centralCharacter_eq C hcentral hcenter τ ν hAbove]
  rfl

/-- Faithfulness is derived from ν, without a separate faithfulness premise
on τ or its restriction. -/
theorem restriction_centralCharacter_injective
    (hcenter : Subgroup.center G ≤ C)
    (τ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (τ.representation.comp C.subtype), f ≠ 0)
    (hfaithful : Function.Injective ν.representation) :
    Function.Injective
      (CentralProductRestriction.character N C factor hcentral τ).centralCharacter :=
  CentralProductRestriction.centralCharacter_injective N C factor hcentral τ
    (centralCharacter_injective C hcentral hcenter τ ν hAbove hfaithful)

/-- Restriction preserves the same arbitrary multiplicity, including v > 1. -/
theorem homogeneous_restriction
    {V : Type*} [Group V] (j : G →* V)
    (ξ : OrdinaryIrreducibleCharacter V) (τ : OrdinaryIrreducibleCharacter G)
    (v : ℕ) (h : ∀ g : G, ξ.character (j g) = (v : ℂ) * τ.character g) :
    ∀ n : N, ξ.character (j (n : G)) = (v : ℂ) *
      (CentralProductRestriction.character N C factor hcentral τ).character n :=
  fun n => h n

/-- The common multiplicity determines the actual degree, without any
multiplicity-one hypothesis. -/
theorem homogeneous_degree
    {V : Type*} [Group V] (j : G →* V)
    (ξ : OrdinaryIrreducibleCharacter V) (τ : OrdinaryIrreducibleCharacter G)
    (v : ℕ) (h : ∀ g : G, ξ.character (j g) = (v : ℂ) * τ.character g) :
    ξ.degree = v * (CentralProductRestriction.character N C factor hcentral τ).degree := by
  have hone := h 1
  simp only [map_one, OrdinaryIrreducibleCharacter.character_one] at hone
  exact_mod_cast hone

/-- A homogeneous restriction of an actual irreducible has positive
multiplicity; no separate positivity premise is needed. -/
theorem homogeneous_multiplicity_pos
    {V : Type*} [Group V] (j : G →* V)
    (ξ : OrdinaryIrreducibleCharacter V) (τ : OrdinaryIrreducibleCharacter G)
    (v : ℕ) (h : ∀ g : G, ξ.character (j g) = (v : ℂ) * τ.character g) :
    0 < v := by
  have hd : ξ.degree = v * τ.degree := by
    have hone := h 1
    simp only [map_one, OrdinaryIrreducibleCharacter.character_one] at hone
    exact_mod_cast hone
  apply Nat.pos_of_ne_zero
  intro hv
  rw [hv, zero_mul] at hd
  exact ξ.degree_pos.ne' hd

/-- Invariance of τ transports to the actual restricted trace. -/
theorem restriction_invariant
    (τ : OrdinaryIrreducibleCharacter G) (a : MulAut G)
    (ha : ∀ n : N, a (n : G) ∈ N)
    (hτ : ∀ g, τ.character (a g) = τ.character g) (n : N) :
    (CentralProductRestriction.character N C factor hcentral τ).character ⟨a n, ha n⟩ =
      (CentralProductRestriction.character N C factor hcentral τ).character n := hτ n

end Restriction
end Feit.PrimitiveCentralCharacter
