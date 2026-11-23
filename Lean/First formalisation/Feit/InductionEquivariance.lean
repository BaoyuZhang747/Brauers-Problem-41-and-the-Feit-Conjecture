import Feit.GaloisInduction

/-!
# Induction equivariance adapted from the B/C library

Adapted 2026-10-15 from Baoyu Zhang's ModularRep-Lean, commit
1623a626227f65670d035dbfa1170f07554ea2a8, under Apache-2.0:
* packages/ModularRep/ModularRep/PaperProofs/CharacterInductionEquivariance.lean
  SHA256 abe1b60f15367b51ed610354d2a1016cd6b4ed18697b5582db6be985cce92b39
* packages/ModularRep/ModularRep/PaperProofs/TypeBCharacteristicTwoInduction.lean
  SHA256 537f65a2a24573b5e2cb0f20d97e03eb9899e880913bd186369a06a9244d3aff

Changes: use Feit's existing literal induction formula and arbitrary universes;
replace the Brauer-class-function endpoint by the ordinary scalar-function
endpoint. No Clifford correspondence or source-assumption packet is imported.
The original license is retained in licenses/ModularRep-APACHE-2.0.txt.

Original attribution: this is part of the Lean companion to Baoyu Zhang
(2026), "On the inductive blockwise Alperin weight condition for type B and
type C". That project checks selected arguments under explicit external
assumptions; the copied finite-sum lemmas below have no such premises.
-/

namespace Feit.InductionEquivariance

open scoped BigOperators

variable {K G : Type*} [Field K] [Group G]

/-- Restrict an actual group automorphism to a stable subgroup. -/
def restrictAut (H : Subgroup G) (a : MulAut G)
    (stable : ∀ x : G, x ∈ H ↔ a x ∈ H) : MulAut H where
  toFun x := ⟨a x, (stable x).mp x.property⟩
  invFun x := ⟨a.symm x, by
    apply (stable (a.symm x)).mpr
    simp⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; exact map_mul a (x : G) (y : G)

@[simp] theorem restrictAut_apply_coe (H : Subgroup G) (a : MulAut G)
    (stable : ∀ x : G, x ∈ H ↔ a x ∈ H) (h : H) :
    (restrictAut H a stable h : G) = a (h : G) := rfl

/-- An actual commuting inclusion square proves subgroup stability. -/
theorem stable_of_square (H : Subgroup G) (a : MulAut G) (aH : MulAut H)
    (square : ∀ h : H, (aH h : G) = a (h : G)) :
    ∀ x : G, x ∈ H ↔ a x ∈ H := by
  intro x
  constructor
  · intro hx
    have h := (aH ⟨x, hx⟩).property
    rw [square] at h
    exact h
  · intro hx
    let y : H := aH.symm ⟨a x, hx⟩
    have hay : a (y : G) = a x := by
      rw [← square y]
      exact congrArg (fun z : H => (z : G)) (aH.apply_symm_apply ⟨a x, hx⟩)
    have hy : (y : G) = x := a.injective hay
    exact hy ▸ y.property

theorem restrictAut_eq_of_square (H : Subgroup G) (a : MulAut G) (aH : MulAut H)
    (square : ∀ h : H, (aH h : G) = a (h : G)) :
    restrictAut H a (stable_of_square H a aH square) = aH := by
  apply MulEquiv.ext
  intro h
  apply Subtype.ext
  exact (square h).symm

/-- The literal summands are carried by the actual automorphism. -/
theorem inductionSummand_natural (H : Subgroup G) (a : MulAut G)
    (stable : ∀ x : G, x ∈ H ↔ a x ∈ H) (χ : H → K) (g x : G) :
    inductionSummandOver H (fun h => χ (restrictAut H a stable h)) g x =
      inductionSummandOver H χ (a g) (a x) := by
  classical
  unfold inductionSummandOver
  have hconj : a (x⁻¹ * g * x) = (a x)⁻¹ * a g * a x := by simp
  by_cases hx : x⁻¹ * g * x ∈ H
  · have hax : (a x)⁻¹ * a g * a x ∈ H := by
      rw [← hconj]
      exact (stable (x⁻¹ * g * x)).mp hx
    simp only [dif_pos hx, dif_pos hax]
    congr 1
    apply Subtype.ext
    exact hconj
  · have hax : (a x)⁻¹ * a g * a x ∉ H := by
      intro h
      apply hx
      apply (stable (x⁻¹ * g * x)).mpr
      rwa [hconj]
    simp only [dif_neg hx, dif_neg hax]

/-- Induction commutes with any group automorphism preserving its subgroup. -/
theorem inducedCharacter_natural [Finite G] (H : Subgroup G) (a : MulAut G)
    (stable : ∀ x : G, x ∈ H ↔ a x ∈ H) (χ : H → K) (g : G) :
    inducedCharacterFunctionOver H (fun h => χ (restrictAut H a stable h)) g =
      inducedCharacterFunctionOver H χ (a g) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  unfold inducedCharacterFunctionOver
  apply congrArg ((Nat.card H : K)⁻¹ * ·)
  exact Fintype.sum_equiv a.toEquiv _ _ (fun x => inductionSummand_natural H a stable χ g x)

/-- Naturality along the literal subgroup/ambient automorphism square. -/
theorem inducedCharacter_natural_of_square [Finite G]
    (H : Subgroup G) (a : MulAut G) (aH : MulAut H)
    (square : ∀ h : H, (aH h : G) = a (h : G)) (χ : H → K) (g : G) :
    inducedCharacterFunctionOver H (fun h => χ (aH h)) g =
      inducedCharacterFunctionOver H χ (a g) := by
  have he := inducedCharacter_natural H a (stable_of_square H a aH square) χ g
  rw [restrictAut_eq_of_square H a aH square] at he
  exact he

/-- An invariant inducing function gives an invariant induced function. -/
theorem inducedCharacter_fixed [Finite G]
    (H : Subgroup G) (a : MulAut G) (aH : MulAut H)
    (square : ∀ h : H, (aH h : G) = a (h : G)) (χ : H → K)
    (fixed : ∀ h, χ (aH h) = χ h) (g : G) :
    inducedCharacterFunctionOver H χ (a g) = inducedCharacterFunctionOver H χ g := by
  rw [← inducedCharacter_natural_of_square H a aH square χ g]
  exact congrArg (fun ψ => inducedCharacterFunctionOver H ψ g) (funext fixed)

end Feit.InductionEquivariance
