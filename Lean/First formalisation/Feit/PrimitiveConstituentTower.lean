import Feit.HomogeneousQuotient

/-!
# Compatible constituents on two nested normal subgroups

The primitive restriction theorem supplies the two actual characters. Their
positive homogeneous restrictions force the lower character to occur in the
upper one by the literal character pairing. This is the missing cross-level
membership needed to apply the same published replacement correspondence to
both characters; no compatibility of arbitrarily chosen constituents is assumed.
-/

noncomputable section
namespace Feit.PrimitiveConstituentTower

open NormalInductionCriterion PrimitiveHomogeneous

variable {G : Type*} [Group G] [Finite G]

private theorem pairing_mul {H : Type*} [Group H] [Finite H]
    (f g : H → ℂ) (c : ℂ) :
    characterInnerProduct f (fun x => c * g x) = c * characterInnerProduct f g := by
  classical
  unfold characterInnerProduct
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Homogeneous restrictions at two levels have compatible actual constituents. -/
theorem liesAbove_of_two_restrictions
    (Z L : Subgroup G) (hZL : Z ≤ L)
    (χ : OrdinaryIrreducibleCharacter G)
    (η : OrdinaryIrreducibleCharacter Z) (τ : OrdinaryIrreducibleCharacter L)
    (u v : ℕ) (hu : 0 < u)
    (hZ : ∀ z : Z, χ.character (z : G) = (u : ℂ) * η.character z)
    (hL : ∀ l : L, χ.character (l : G) = (v : ℂ) * τ.character l) :
    Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η) (Irr.ofOrdinary τ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hself : characterInnerProduct η.character η.character = 1 := by
    simpa using inner_irreducible Z η η
  have he : (fun z : Z => (u : ℂ) * η.character z) =
      (fun z : Z => (v : ℂ) * τ.character (Subgroup.inclusion hZL z)) := by
    funext z
    exact (hZ z).symm.trans (hL (Subgroup.inclusion hZL z))
  have hp := congrArg (characterInnerProduct η.character) he
  rw [pairing_mul, pairing_mul, hself, mul_one] at hp
  change characterInnerProduct η.character
    (τ.character ∘ Subgroup.inclusion hZL) ≠ 0
  intro hz
  change characterInnerProduct η.character
    (fun z => τ.character (Subgroup.inclusion hZL z)) = 0 at hz
  rw [hz, mul_zero] at hp
  exact (Nat.cast_ne_zero.mpr hu.ne' : (u : ℂ) ≠ 0) hp

/-- Both positive restrictions, both original ambient invariances, and all
three constituent memberships are derived from the same primitive character. -/
theorem exists_compatible_constituents
    (hClifford : CliffordInertiaInductionInput (G := G))
    (Z L : Subgroup G) [Z.Normal] [L.Normal] (hZL : Z ≤ L)
    (χ : OrdinaryIrreducibleCharacter G) (hp : χ.IsPrimitive) :
    ∃ η : OrdinaryIrreducibleCharacter Z, ∃ τ : OrdinaryIrreducibleCharacter L,
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      (∀ z : Z, χ.character (z : G) = (u : ℂ) * η.character z) ∧
      (∀ l : L, χ.character (l : G) = (v : ℂ) * τ.character l) ∧
      (∀ g z, η.character (normalConjugation Z g z) = η.character z) ∧
      (∀ g l, τ.character (normalConjugation L g l) = τ.character l) ∧
      Irr.LiesAbove Z.subtype (Irr.ofOrdinary η) (Irr.ofOrdinary χ) ∧
      Irr.LiesAbove L.subtype (Irr.ofOrdinary τ) (Irr.ofOrdinary χ) ∧
      Irr.LiesAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η) (Irr.ofOrdinary τ) := by
  obtain ⟨η, u, hu, hZ, hiZ⟩ := restriction_homogeneous_of_primitive Z hClifford χ hp
  obtain ⟨τ, v, hv, hL, hiL⟩ := restriction_homogeneous_of_primitive L hClifford χ hp
  refine ⟨η, τ, u, v, hu, hv, hZ, hL, hiZ, hiL, ?_, ?_,
    liesAbove_of_two_restrictions Z L hZL χ η τ u v hu hZ hL⟩
  · exact (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations Z.subtype
      (Irr.ofOrdinary η) (Irr.ofOrdinary χ) η.representation χ.representation rfl rfl).mpr
      (χ.homogeneous_nonzero_intertwiner Z η u hu hZ)
  · exact (Irr.liesAbove_iff_nonzero_intertwiner_of_realizations L.subtype
      (Irr.ofOrdinary τ) (Irr.ofOrdinary χ) τ.representation χ.representation rfl rfl).mpr
      (χ.homogeneous_nonzero_intertwiner L τ v hv hL)

end Feit.PrimitiveConstituentTower
