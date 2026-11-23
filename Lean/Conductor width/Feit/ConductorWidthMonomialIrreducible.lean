import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2
import Mathlib.LinearAlgebra.StdBasis

/-!
# Irreducibility from separated diagonal weights and transitive basis operators

Commutation with the diagonal operators kills every off-diagonal matrix entry.
Operators carrying each basis vector to any other make the remaining diagonal
entries equal. Maschke's projection argument then proves irreducibility.
-/

noncomputable section

namespace Feit.ConductorWidth.Monomial

variable {K G I D : Type*} [Field K] [Group G] [Finite G]
  [NeZero (Nat.card G : K)] [Fintype I] [DecidableEq I] [Nonempty I]

/-- A finite representation is irreducible when its diagonal weights separate
coordinates and its operators act transitively on the coordinate basis. -/
theorem irreducible_of_diagonal_separation
    (ρ : Representation K G (I → K)) (diagonal : D → G) (weight : D → I → K)
    (hdiag : ∀ (d : D) (v : I → K) (i : I),
      ρ (diagonal d) v i = weight d i * v i)
    (hsep : ∀ i j : I, i ≠ j → ∃ d : D, weight d i ≠ weight d j)
    (hmove : ∀ i j : I, ∃ g : G, ρ g (Pi.single i 1) = Pi.single j 1) :
    Representation.IsIrreducible ρ := by
  classical
  apply ScalarEndomorphismAbsoluteIrreducibilityR2.irreducible_of_scalar_endomorphisms ρ
  intro A
  have diag_basis (d : D) (j : I) :
      ρ (diagonal d) (Pi.single j 1) = weight d j • Pi.single j 1 := by
    funext i
    rw [hdiag]
    by_cases hij : i = j
    · subst i
      simp
    · simp [Pi.single_apply, hij, Ne.symm hij]
  have off_diagonal (i j : I) (hij : i ≠ j) : A (Pi.single j 1) i = 0 := by
    obtain ⟨d, hd⟩ := hsep i j hij
    have h := congrFun (Representation.IntertwiningMap.isIntertwining ρ ρ A
      (diagonal d) (Pi.single j 1)) i
    rw [diag_basis, map_smul, hdiag] at h
    change weight d j * A (Pi.single j 1) i =
      weight d i * A (Pi.single j 1) i at h
    by_contra hne
    exact hd (mul_right_cancel₀ hne h.symm)
  have column (j : I) :
      A (Pi.single j 1) = A (Pi.single j 1) j • Pi.single j 1 := by
    funext i
    by_cases hij : i = j
    · subst i
      simp
    · simp [off_diagonal i j hij, Pi.single_apply, hij, Ne.symm hij]
  let i₀ : I := Classical.choice inferInstance
  let c : K := A (Pi.single i₀ 1) i₀
  have constant (i : I) : A (Pi.single i 1) i = c := by
    obtain ⟨g, hg⟩ := hmove i₀ i
    have h := Representation.IntertwiningMap.isIntertwining ρ ρ A g (Pi.single i₀ 1)
    rw [hg, column i₀, map_smul, hg, column i] at h
    simpa only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using congrFun h i
  refine ⟨c, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply (Pi.basisFun K I).ext
  intro i
  simp only [Pi.basisFun_apply]
  change A (Pi.single i 1) = c • Pi.single i 1
  rw [column, constant]

end Feit.ConductorWidth.Monomial
