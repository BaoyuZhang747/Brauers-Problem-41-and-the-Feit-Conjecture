import Feit.E8OriginalPrincipalSelectedMatrixActionR58

/-! The five actual A4-label laws on the SAME selected family.
The positive exponent is the literal original residue rule: cube for p=2
modulo5, first power otherwise. Reversing only the left labels in the cube
case changes the orientation to the retained tensor continuation's convention.
No family, operator, parameter or return witness is selected again. Actual
original residue/root/Frobenius dictionaries and ReturnBase remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E8OriginalPrincipalSelectedCoxeterActionR58
open TypeA4PairGlueLatticeR20 TypeA4LatticeRationalFormR20
open TypeA4PairGlueFormR20 TypeA4PairPositiveLiftR20
open E8A4RestrictedPositiveSupportR58 E8A4AdjacentCoordinatesR58
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCoxeterPresentationR17

private def leftReverse : Equiv.Perm Label where
  toFun | .inl i => .inl i.rev | .inr i => .inr i
  invFun | .inl i => .inl i.rev | .inr i => .inr i
  left_inv i := by cases i <;> simp only [Fin.rev_rev]
  right_inv i := by cases i <;> simp only [Fin.rev_rev]

private def orientation (p : ℕ) : Equiv.Perm Label :=
  if p % 5 = 2 then leftReverse else Equiv.refl _

private def entry (i j : Label) : ℕ :=
  if i = j then 1 else if cartanEntry i j = 0 then 2 else 3

private theorem finite_laws (p : ℕ) :
    (∀ i j : Fin 4, entry (orientation p (.inl i)) (orientation p (.inl j)) =
      CoxeterMatrix.A 4 i j) ∧
    (∀ i j : Fin 4, entry (orientation p (.inr i)) (orientation p (.inr j)) =
      CoxeterMatrix.A 4 i j) ∧
    (∀ i j : Fin 4, entry (orientation p (.inl i)) (orientation p (.inr j)) = 2) ∧
    (∀ i : Fin 4, (labelTurn ^ (if p % 5 = 2 then 3 else 1))
      (orientation p (.inr i)) = orientation p (.inl i)) ∧
    (∀ i : Fin 4, (labelTurn ^ (if p % 5 = 2 then 3 else 1))
      (orientation p (.inl i)) = orientation p (.inr i.rev)) := by
  by_cases h : p % 5 = 2
  · simp only [orientation, if_pos h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  · simp only [orientation, if_neg h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide

variable {G I X Y A Z : Type*} [Group G] [Fintype G] [Fintype I] [Fintype A]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Z] [Module ℚ Z]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {d : ℕ} (rho : Representation ℂ (C.levi ∅) (Fin d → ℂ))
  (Q : RootPairing A ℚ X Z) [Q.IsCrystallographic] [Q.IsReduced]
  (beta : Q.Base) (coordinate : X →ₗ[ℚ] V)
  (hinj : Function.Injective coordinate)
  (hpositive : ∀ a, beta.IsPos a ↔ Positive (coordinate (Q.root a)))
  (hcoverage : ∀ x, Positive x → ∃ a, coordinate (Q.root a) = x)
  (rootIndex : A ↪ I) (hrootIndex : ∀ a, Q.root a = P.root (rootIndex a))
  (rootStar : I → WeightPair)
  (hnatural : ∀ a, coordinate (P.root a) = (center (rootStar a).1, center (rootStar a).2))
  (hpairing : ∀ a a', P.pairing a a' = pairForm (rootStar a) (rootStar a'))

include hinj hpositive hcoverage hrootIndex hnatural hpairing in
/-- Discharge the exact five continuation inputs on the GIVEN T and tau. -/
theorem exists_selected_coxeter_action
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hbase : T = beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest ∅ rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
    (u : D.W) (hu : C.imageSimple u ∅ = ∅)
    (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
      (center (((positiveLift.toEquiv ^ (if p % 5 = 2 then 3 else 1)) (rootStar a)).1),
        center (((positiveLift.toEquiv ^ (if p % 5 = 2 then 3 else 1)) (rootStar a)).2)))
    (tau : Equiv.Perm T)
    (haction : ∀ q : T, ∃ c : ℚ, 0 < c ∧
      relativeEquiv C ∅ u hu q.val = c • (tau q : X ⧸ C.rootSpan ∅)) :
    ∃ ell : Label ≃ T,
      (∀ i j : Fin 4, matrix C hBN hroot hgeo longest ∅ rho T hT hlin
        (ell (.inl i)) (ell (.inl j)) = CoxeterMatrix.A 4 i j) ∧
      (∀ i j : Fin 4, matrix C hBN hroot hgeo longest ∅ rho T hT hlin
        (ell (.inr i)) (ell (.inr j)) = CoxeterMatrix.A 4 i j) ∧
      (∀ i j : Fin 4, matrix C hBN hroot hgeo longest ∅ rho T hT hlin
        (ell (.inl i)) (ell (.inr j)) = 2) ∧
      (∀ i : Fin 4, tau (ell (.inr i)) = ell (.inl i)) ∧
      (∀ i : Fin 4, tau (ell (.inl i)) = ell (.inr i.rev)) := by
  obtain ⟨e, ell, he, hell, hM, htau⟩ :=
    E8OriginalPrincipalSelectedMatrixActionR58.exists_selected_matrix_action
      C hBN hroot hgeo longest rho Q beta coordinate hinj hpositive hcoverage
      rootIndex hrootIndex rootStar hnatural hpairing T hbase hT hlin
      u hu (if p % 5 = 2 then 3 else 1) hrootAction tau haction
  have hf := finite_laws p
  refine ⟨(orientation p).trans ell, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change matrix C hBN hroot hgeo longest ∅ rho T hT hlin
      (ell (orientation p (.inl i))) (ell (orientation p (.inl j))) = _
    rw [hM]
    exact hf.1 i j
  · intro i j
    change matrix C hBN hroot hgeo longest ∅ rho T hT hlin
      (ell (orientation p (.inr i))) (ell (orientation p (.inr j))) = _
    rw [hM]
    exact hf.2.1 i j
  · intro i j
    change matrix C hBN hroot hgeo longest ∅ rho T hT hlin
      (ell (orientation p (.inl i))) (ell (orientation p (.inr j))) = _
    rw [hM]
    exact hf.2.2.1 i j
  · intro i
    change tau (ell (orientation p (.inr i))) = ell (orientation p (.inl i))
    rw [htau]
    exact congrArg ell (hf.2.2.2.1 i)
  · intro i
    change tau (ell (orientation p (.inl i))) = ell (orientation p (.inr i.rev))
    rw [htau]
    exact congrArg ell (hf.2.2.2.2 i)

end Feit.E8OriginalPrincipalSelectedCoxeterActionR58
