import Feit.CenteredSubfamilyCoordinatesR5

/-!
Concrete scalar fibers are centered string subfamilies. Label one is the
chosen string; label zero is the complementary family. Constructed coordinate
equivalences retain weights, lowering matrices, positive filtered groups and
the original trace character. The full restricted theta is their product.
This is uniform_staircases.tex 154--160 geometry, not eta_H or a value proof.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredScalarFiberCoordinatesR5
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 WeightedScalarBlockFiltrationR5
open WeightedUnipotentSubgroupsR2

variable {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (s₀ : S)

def fiberPredicate (a : Weight (color lengths s₀)) (s : S) : Prop :=
  (if s = s₀ then (1 : ℤ) else 0) = a.val

instance (a : Weight (color lengths s₀)) : DecidablePred (fiberPredicate lengths s₀ a) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

abbrev Strings (a : Weight (color lengths s₀)) := {s : S // fiberPredicate lengths s₀ a s}
abbrev fiberLengths (a : Weight (color lengths s₀)) :=
  CenteredSubfamilyCoordinatesR5.sublengths lengths (fiberPredicate lengths s₀ a)

def fiberIndexEquiv (a : Weight (color lengths s₀)) :
    Index (fiberLengths lengths s₀ a) ≃ Fiber (color lengths s₀) a :=
  CenteredSubfamilyCoordinatesR5.indexEquiv lengths (fiberPredicate lengths s₀ a)

omit [Fintype S] in
@[simp] theorem fiber_weight (a : Weight (color lengths s₀))
    (i : Index (fiberLengths lengths s₀ a)) :
    fiberWeights (color lengths s₀) (weights lengths) a (fiberIndexEquiv lengths s₀ a i) =
      weights (fiberLengths lengths s₀ a) i := rfl

variable (K : Type) [Field K]

def fiberMatrixEquiv (a : Weight (color lengths s₀)) :
    Matrix (Index (fiberLengths lengths s₀ a)) (Index (fiberLengths lengths s₀ a)) K ≃ₐ[K]
      Matrix (Fiber (color lengths s₀) a) (Fiber (color lengths s₀) a) K :=
  CenteredSubfamilyCoordinatesR5.matrixEquiv lengths (fiberPredicate lengths s₀ a) K

theorem fiber_shift (a : Weight (color lengths s₀)) :
    fiberMatrixEquiv lengths s₀ K a (shiftOperator (fiberLengths lengths s₀ a) K) =
      extract (color lengths s₀) K (shiftOperator lengths K) a :=
  CenteredSubfamilyCoordinatesR5.matrixEquiv_shift lengths (fiberPredicate lengths s₀ a) K

def fiberFiltrationEquiv (a : Weight (color lengths s₀)) (t : ℤ) (ht : 0 < t) :
    unitSubgroup K (weights (fiberLengths lengths s₀ a)) t ht ≃*
      unitSubgroup K (fiberWeights (color lengths s₀) (weights lengths) a) t ht :=
  CenteredSubfamilyCoordinatesR5.filtrationEquiv lengths (fiberPredicate lengths s₀ a) K t ht

def chosenStringsEquiv (a : Weight (color lengths s₀)) (ha : a.val = 1) :
    PUnit ≃ Strings lengths s₀ a where
  toFun _ := ⟨s₀, by simp [fiberPredicate, ha]⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    have hs : s.val = s₀ := by
      by_contra h
      have hp := s.property
      simp [fiberPredicate, h, ha] at hp
    exact hs.symm

def chosenLengths (_ : PUnit) : ℕ := lengths s₀

omit [Fintype S] in
@[simp] theorem chosen_lengths (a : Weight (color lengths s₀)) (ha : a.val = 1) (s : PUnit) :
    chosenLengths lengths s₀ s = fiberLengths lengths s₀ a (chosenStringsEquiv lengths s₀ a ha s) := rfl

abbrev Remaining := {s : S // s ≠ s₀}
def remainingLengths (s : Remaining s₀) : ℕ := lengths s.val

def remainingStringsEquiv (a : Weight (color lengths s₀)) (ha : a.val = 0) :
    Remaining s₀ ≃ Strings lengths s₀ a where
  toFun s := ⟨s.val, by simp [fiberPredicate, s.property, ha]⟩
  invFun s := ⟨s.val, by
    intro hs
    have hp := s.property
    simp [fiberPredicate, hs, ha] at hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] in
@[simp] theorem remaining_lengths (a : Weight (color lengths s₀)) (ha : a.val = 0)
    (s : Remaining s₀) :
    remainingLengths lengths s₀ s =
      fiberLengths lengths s₀ a (remainingStringsEquiv lengths s₀ a ha s) := rfl

section ReindexedFamily
variable {T : Type} [Fintype T] [DecidableEq T]
  (a : Weight (color lengths s₀)) (ls : T → ℕ)
  (e : T ≃ Strings lengths s₀ a) (he : ∀ s, ls s = fiberLengths lengths s₀ a (e s))

def familyIndexEquiv : Index ls ≃ Fiber (color lengths s₀) a :=
  (JordanStringReindexR3.indexEquiv (fiberLengths lengths s₀ a) ls e he).trans
    (fiberIndexEquiv lengths s₀ a)

theorem family_weight (i : Index ls) :
    fiberWeights (color lengths s₀) (weights lengths) a
      (familyIndexEquiv lengths s₀ a ls e he i) = weights ls i := by
  exact JordanStringMatrixReindexR3.weight_eq (fiberLengths lengths s₀ a) ls e he i

def familyMatrixEquiv : Matrix (Index ls) (Index ls) K ≃ₐ[K]
    Matrix (Fiber (color lengths s₀) a) (Fiber (color lengths s₀) a) K :=
  (JordanStringMatrixReindexR3.matrixEquiv K (fiberLengths lengths s₀ a) ls e he).trans
    (fiberMatrixEquiv lengths s₀ K a)

theorem family_shift :
    familyMatrixEquiv lengths s₀ K a ls e he (shiftOperator ls K) =
      extract (color lengths s₀) K (shiftOperator lengths K) a := by
  change fiberMatrixEquiv lengths s₀ K a
    (JordanStringMatrixReindexR3.matrixEquiv K (fiberLengths lengths s₀ a) ls e he
      (shiftOperator ls K)) = _
  rw [JordanStringMatrixReindexR3.matrixEquiv_shift, fiber_shift]

def familyFiltrationEquiv (t : ℤ) (ht : 0 < t) :
    unitSubgroup K (weights ls) t ht ≃*
      unitSubgroup K (fiberWeights (color lengths s₀) (weights lengths) a) t ht :=
  (JordanStringMatrixReindexR3.filtrationEquiv K (fiberLengths lengths s₀ a) ls e he t ht).trans
    (fiberFiltrationEquiv lengths s₀ K a t ht)

end ReindexedFamily

def chosenFiltrationEquiv (a : Weight (color lengths s₀)) (ha : a.val = 1)
    (t : ℤ) (ht : 0 < t) :
    unitSubgroup K (weights (chosenLengths lengths s₀)) t ht ≃*
      unitSubgroup K (fiberWeights (color lengths s₀) (weights lengths) a) t ht :=
  familyFiltrationEquiv lengths s₀ K a (chosenLengths lengths s₀)
    (chosenStringsEquiv lengths s₀ a ha) (chosen_lengths lengths s₀ a ha) t ht

def remainingFiltrationEquiv (a : Weight (color lengths s₀)) (ha : a.val = 0)
    (t : ℤ) (ht : 0 < t) :
    unitSubgroup K (weights (remainingLengths lengths s₀)) t ht ≃*
      unitSubgroup K (fiberWeights (color lengths s₀) (weights lengths) a) t ht :=
  familyFiltrationEquiv lengths s₀ K a (remainingLengths lengths s₀)
    (remainingStringsEquiv lengths s₀ a ha) (remaining_lengths lengths s₀ a ha) t ht

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def fiberTheta (a : Weight (color lengths s₀)) :
    unitSubgroup K (fiberWeights (color lengths s₀) (weights lengths) a) 2 (by decide) →* ℂˣ :=
  CenteredSubfamilyCoordinatesR5.restrictedTheta lengths (fiberPredicate lengths s₀ a) K p

theorem fiber_theta (a : Weight (color lengths s₀))
    (u : unitSubgroup K (weights (fiberLengths lengths s₀ a)) 2 (by decide)) :
    fiberTheta lengths s₀ K p a (fiberFiltrationEquiv lengths s₀ K a 2 (by decide) u) =
      WeightedUnipotentTraceCharacterR2.theta p (weights (fiberLengths lengths s₀ a))
        (shiftOperator (fiberLengths lengths s₀ a) K) (shiftOperator_mem_grade _ K) u :=
  CenteredSubfamilyCoordinatesR5.theta_transport lengths (fiberPredicate lengths s₀ a) K p u

theorem family_theta {T : Type} [Fintype T] [DecidableEq T]
    (a : Weight (color lengths s₀)) (ls : T → ℕ) (e : T ≃ Strings lengths s₀ a)
    (he : ∀ s, ls s = fiberLengths lengths s₀ a (e s))
    (u : unitSubgroup K (weights ls) 2 (by decide)) :
    fiberTheta lengths s₀ K p a (familyFiltrationEquiv lengths s₀ K a ls e he 2 (by decide) u) =
      WeightedUnipotentTraceCharacterR2.theta p (weights ls)
        (shiftOperator ls K) (shiftOperator_mem_grade ls K) u := by
  change fiberTheta lengths s₀ K p a (fiberFiltrationEquiv lengths s₀ K a 2 (by decide)
    (JordanStringMatrixReindexR3.filtrationEquiv K (fiberLengths lengths s₀ a) ls e he
      2 (by decide) u)) = _
  rw [fiber_theta]
  apply Units.ext
  rw [WeightedUnipotentTraceCharacterR2.theta_apply, WeightedUnipotentTraceCharacterR2.theta_apply]
  congr 2
  exact JordanStringMatrixReindexR3.trace_shift_sub_one K (fiberLengths lengths s₀ a) ls e he u.val

theorem chosen_theta (a : Weight (color lengths s₀)) (ha : a.val = 1)
    (u : unitSubgroup K (weights (chosenLengths lengths s₀)) 2 (by decide)) :
    fiberTheta lengths s₀ K p a (chosenFiltrationEquiv lengths s₀ K a ha 2 (by decide) u) =
      WeightedUnipotentTraceCharacterR2.theta p (weights (chosenLengths lengths s₀))
        (shiftOperator (chosenLengths lengths s₀) K) (shiftOperator_mem_grade _ K) u :=
  family_theta lengths s₀ K p a _ (chosenStringsEquiv lengths s₀ a ha)
    (chosen_lengths lengths s₀ a ha) u

theorem remaining_theta (a : Weight (color lengths s₀)) (ha : a.val = 0)
    (u : unitSubgroup K (weights (remainingLengths lengths s₀)) 2 (by decide)) :
    fiberTheta lengths s₀ K p a (remainingFiltrationEquiv lengths s₀ K a ha 2 (by decide) u) =
      WeightedUnipotentTraceCharacterR2.theta p (weights (remainingLengths lengths s₀))
        (shiftOperator (remainingLengths lengths s₀) K) (shiftOperator_mem_grade _ K) u :=
  family_theta lengths s₀ K p a _ (remainingStringsEquiv lengths s₀ a ha)
    (remaining_lengths lengths s₀ a ha) u

theorem original_theta_product
    (u : FilteredProduct (color lengths s₀) (weights lengths) K 2 (by decide)) :
    WeightedUnipotentTraceCharacterR2.theta p (weights lengths)
      (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)
      (filteredHom (color lengths s₀) (weights lengths) K 2 (by decide) u) =
        ∏ a, fiberTheta lengths s₀ K p a (u a) := by
  apply Units.ext
  rw [CenteredLinearScalarCentralizerR5.theta_filteredHom]
  simp only [Units.coe_prod, fiberTheta, CenteredSubfamilyCoordinatesR5.restrictedTheta,
    WeightedUnipotentTraceCharacterR2.theta_apply]
  rw [map_sum]
  have hsum (s : Finset (Weight (color lengths s₀))) (f : Weight (color lengths s₀) → ZMod p) :
      FiniteAdditiveCharacterFieldR2.primeCharacter p (∑ a ∈ s, f a) =
        ∏ a ∈ s, FiniteAdditiveCharacterFieldR2.primeCharacter p (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]
  exact hsum Finset.univ _

end Feit.CenteredScalarFiberCoordinatesR5
