import Feit.FiniteSourceTwoColourTorusR6

/-! The constructed two-colour scalar labels retain their literal local
partitions under transpose: both staircase colours and the empty diagram
are self-transpose. This is the partition-convention premise only. -/

noncomputable section
namespace Feit.FiniteSourceTwoColourTransposeR6
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6 StaircaseYoungDiagramsR2
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3

theorem scalarColour_selfTranspose {L : Type*} [Field L]
    (k : ℕ) (lam : Lˣ) (a b : ℕ) (x : Lˣ) :
    (scalarColour k lam a b x).transpose = scalarColour k lam a b x := by
  classical
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by
    apply SetLike.ext
    intro x
    simp
  unfold scalarColour
  split_ifs
  · exact staircase_transpose a
  · exact staircase_transpose b
  · exact hbot

theorem orbitLabel_selfTranspose {L : Type*} [Field L] (φ : MulAut Lˣ)
    (k : ℕ) [NeZero k] (lam : Lˣ) (hstable : Stable φ k lam)
    (a b d : ℕ) (ha : 0 < a) (o : Orbits (torusAutomorphism φ d).toEquiv) :
    (orbitLabel φ k lam hstable a b d o).transpose = orbitLabel φ k lam hstable a b d o := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep o
  rw [orbitLabel_mk φ k lam hstable a b d ha]
  exact scalarColour_selfTranspose k lam a b x.val

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

theorem labels_selfTranspose
    (o : BoundedOrbits (torusAutomorphism φ (rank k a b).factorial).toEquiv (rank k a b)) :
    ((labels φ k lam hstable F p ψ h2kp a b ha hb).val o).transpose =
      (labels φ k lam hstable F p ψ h2kp a b ha hb).val o :=
  orbitLabel_selfTranspose φ k lam hstable a b (rank k a b).factorial ha o.val

end Feit.FiniteSourceTwoColourTransposeR6
