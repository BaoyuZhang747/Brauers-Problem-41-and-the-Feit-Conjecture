import Feit.TypeA4PairPositiveGeneratedHeightR23
import Feit.TypeA4PairQuarterTurnTorusInversionR22
import Feit.HeightTriangularCellR23

/-! The original opposite simple parameters generate the negative subgroup.
Actual index negation reverses the original height, so its strict support
and positive-torus-negative uniqueness follow without a support premise or
a global factorization assertion. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairNegativeGeneratedHeightR23
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairPositiveRootHeightR23 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairTorusMatricesR21 TypeA4PairQuarterTurnTorusInversionR22

attribute [local instance] rootFintype

theorem height_indexNegation_symm (a : Index) :
    height (indexNegation.symm a) = -height a := by
  cases a with
  | inl i => rfl
  | inr r =>
    change latticeHeight (negative r).val = -latticeHeight r.val
    rw [negative_val, map_neg]

variable (k : Type*) [CommRing k]

def HasNegativeHeight (u : (Matrix Index Index k)ˣ) : Prop :=
  ∀ a b, height b ≤ height a → u.val a b = (1 : Matrix Index Index k) a b

theorem unitNegation_val (u : (Matrix Index Index k)ˣ) (a b : Index) :
    (unitNegation k u).val a b =
      u.val (indexNegation.symm a) (indexNegation.symm b) := rfl

theorem hasNegativeHeight_unitNegation (u : (Matrix Index Index k)ˣ)
    (hu : HasPositiveHeight k u) : HasNegativeHeight k (unitNegation k u) := by
  intro a b hab
  have hh : height (indexNegation.symm a) ≤ height (indexNegation.symm b) := by
    rw [height_indexNegation_symm, height_indexNegation_symm]
    omega
  rw [unitNegation_val, hu _ _ hh]
  exact congrArg (fun M : Matrix Index Index k => M a b) (map_one (matrixNegation k))

def negativeGenerated : Subgroup (Matrix Index Index k)ˣ :=
  Subgroup.closure (Set.range (fun it : Fin 8 × k =>
    oppositeRootHom k it.1 (Multiplicative.ofAdd it.2)))

theorem oppositeRoot_mem_negativeGenerated (i : Fin 8) (t : k) :
    oppositeRootHom k i (Multiplicative.ofAdd t) ∈ negativeGenerated k :=
  Subgroup.subset_closure ⟨(i, t), rfl⟩

theorem negativeGenerated_eq_map : negativeGenerated k =
    (positiveGenerated k).map (unitNegation k).toMonoidHom := by
  unfold negativeGenerated positiveGenerated
  rw [MonoidHom.map_closure]
  apply congrArg (fun S : Set (Matrix Index Index k)ˣ => Subgroup.closure S)
  ext u
  constructor
  · rintro ⟨⟨i, t⟩, rfl⟩
    exact ⟨rootHom k i (Multiplicative.ofAdd t), ⟨(i, t), rfl⟩, rfl⟩
  · rintro ⟨v, ⟨⟨i, t⟩, rfl⟩, rfl⟩
    exact ⟨(i, t), rfl⟩

theorem negativeGenerated_le_rootGenerated : negativeGenerated k ≤ rootGenerated k := by
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨⟨i, t⟩, rfl⟩
  exact oppositeRootHom_mem k i t

theorem hasNegativeHeight_of_mem (u : (Matrix Index Index k)ˣ)
    (hu : u ∈ negativeGenerated k) : HasNegativeHeight k u := by
  rw [negativeGenerated_eq_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  exact hasNegativeHeight_unitNegation k v (hasPositiveHeight_of_mem k v hv)

theorem positive_negative_disjoint :
    Disjoint (positiveGenerated k) (negativeGenerated k) :=
  HeightTriangularCellR23.opposite_disjoint height
    (positiveGenerated k) (negativeGenerated k)
    (hasPositiveHeight_of_mem k) (hasNegativeHeight_of_mem k)

theorem matrixTorus_entry_of_ne (d : (Matrix Index Index k)ˣ)
    (hd : d ∈ matrixTorus k) (a b : Index) (hab : a ≠ b) : d.val a b = 0 := by
  obtain ⟨t, rfl⟩ := hd
  change (torusUnit k t.toAdd).val a b = 0
  rw [torusUnit_val]
  exact Matrix.diagonal_apply_ne _ hab

theorem positive_torus_negative_unique
    (u₁ u₂ d₁ d₂ v₁ v₂ : (Matrix Index Index k)ˣ)
    (hu₁ : u₁ ∈ positiveGenerated k) (hu₂ : u₂ ∈ positiveGenerated k)
    (hd₁ : d₁ ∈ matrixTorus k) (hd₂ : d₂ ∈ matrixTorus k)
    (hv₁ : v₁ ∈ negativeGenerated k) (hv₂ : v₂ ∈ negativeGenerated k)
    (he : u₁ * d₁ * v₁ = u₂ * d₂ * v₂) :
    u₁ = u₂ ∧ d₁ = d₂ ∧ v₁ = v₂ :=
  HeightTriangularCellR23.mul_diagonal_mul_unique height
    (positiveGenerated k) (negativeGenerated k) (matrixTorus k)
    (hasPositiveHeight_of_mem k) (hasNegativeHeight_of_mem k)
    (matrixTorus_entry_of_ne k) u₁ u₂ d₁ d₂ v₁ v₂ hu₁ hu₂ hd₁ hd₂ hv₁ hv₂ he

end Feit.TypeA4PairNegativeGeneratedHeightR23
