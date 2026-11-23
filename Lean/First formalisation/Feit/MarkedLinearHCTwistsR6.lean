import Feit.MarkedLinearHCExpansionR6
import Feit.ScalarOrbitSchurActionsR6

/-! Every actual determinant twist of the original marked GL character
has multiplicity one or zero in the same literal induced Levi character,
according as it is the original character or a different character.
The vanishing is derived from the marked full-product coefficient and the
actual source scalar action. No twist coefficient or HC comparison premise
is supplied. The separate unitary sign/HC question is not used here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearHCTwistsR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusDualOrbitsR3
open ActualSourceScalarLabelsR5 SourceScalarLabelActionR5
open MarkedLinearFourierExpansionR6 MarkedLinearHCExpansionR6

private theorem descend_points {X : Type*} [Finite X] (f : Equiv.Perm X)
    (N : ℕ) (lam : FinitePointPartitionLabelsR6.Labels f N) :
    descend f (points f lam) (points_invariant f lam)=extend f lam := by
  funext o
  induction o using Quotient.inductionOn with
  | h x => rfl

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

local notation "phi" => scalarFrobenius F L
local notation "f" => MulEquiv.toEquiv (torusAutomorphism (scalarFrobenius F L) (commonLevel n))
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

def scalarIndex (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) : Index F L n :=
  MultialphabetPermutationR6.indexMap (orbitDegree f) n n
    (scalarOrbitPermutation F L p psi phi (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) c)
    (scalarOrbitAction_degree F L p psi phi (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) c)
    (target F L n lam)

theorem scalarIndex_label (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) :
    label F L n (scalarIndex F L p psi n c lam)=linearScalarAction F L p psi n c lam := by
  have he := ScalarOrbitSchurActionsR6.ofIndex_scalar F L p psi phi (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n)
    n n c (target F L n lam)
  change label F L n (scalarIndex F L p psi n c lam)=
    linearScalarAction F L p psi n c (label F L n (target F L n lam)) at he
  simpa only [target_label] using he

theorem scalar_nonfix_full (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n)
    (hne : linearScalarAction F L p psi n c lam≠lam) :
    (descend f (points f lam) (points_invariant f lam)) ∘
      (scalarOrbitPermutation F L p psi phi (Nat.card F : ℤ)
        (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) c).symm ≠
        descend f (points f lam) (points_invariant f lam) := by
  intro he
  apply hne
  apply Subtype.ext
  funext o
  rw [descend_points] at he
  have hv := congrFun he o.val
  change extend f lam ((boundedScalarPermutation F L p psi phi (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c).symm o).val =
      extend f lam o.val at hv
  change lam.val ((boundedScalarPermutation F L p psi phi (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c).symm o) = lam.val o
  simpa only [extend_apply] using hv

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

theorem scalar_coefficient_zero (c : fixedTorus (scalarFrobenius F L) 1)
    (hne : linearScalarAction F L p psi n c lam≠lam) :
    coefficient F L n Lambda mu lam hdom h hb ht (scalarIndex F L p psi n c lam)=0 :=
  MarkedLinearOriginalRankR6.coefficient_eq_zero f (points f lam) (points_invariant f lam)
    Lambda mu hdom n n (MarkedLinearOriginalRankR6.rank_points f n lam) le_rfl h hb ht
    (scalarOrbitPermutation F L p psi phi (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) c)
    (scalarOrbitAction_degree F L p psi phi (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) c)
    (scalar_nonfix_full F L p psi n c lam hne)

variable (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)

include hs homega hdual hHC hsep hpieri in
theorem scalar_pairing (c : fixedTorus (scalarFrobenius F L) 1) :
    characterInnerProduct
      (GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n (linearScalarAction F L p psi n c lam)) : _ → ℂ)
      (induced F L p psi n h hb hJordan hGL Lambda mu lam hdom) =
      if linearScalarAction F L p psi n c lam=lam then 1 else 0 := by
  by_cases he : linearScalarAction F L p psi n c lam=lam
  · rw [if_pos he,he]
    exact original_pairing_one F L p psi n h hb ht hs homega hdual hJordan hGL hHC hsep
      Lambda mu lam hdom hpieri
  · rw [if_neg he]
    have hv := pairing_index F L p psi n h hb ht hs homega hdual hJordan hGL hHC hsep
      Lambda mu lam hdom (scalarIndex F L p psi n c lam)
    rw [scalar_coefficient_zero F L p psi n h hb ht Lambda mu lam hdom c he] at hv
    simpa only [rho,scalarIndex_label,Rat.cast_zero] using hv

include hs homega hdual hHC hsep hpieri in
theorem determinant_twist_pairing (ell : Characters (scalarFrobenius F L) 1 ℂ) :
    characterInnerProduct
      ((GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam)).twist
          (DeterminantTorusCharactersR5.linearLine F L (Fin n) ell) : _ → ℂ)
      (induced F L p psi n h hb hJordan hGL Lambda mu lam hdom) =
      if (GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam)).twist
          (DeterminantTorusCharactersR5.linearLine F L (Fin n) ell) =
          GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
            (linearLabelsEquiv F L p psi n lam) then 1 else 0 := by
  obtain ⟨c,rfl⟩ := (linearPairing F L p psi 1 Nat.one_pos).surjective ell
  have he := scalar_pairing F L p psi n h hb ht Lambda mu lam hdom
    hs homega hdual hJordan hGL hHC hsep hpieri c
  have hf : linearLabelsEquiv F L p psi n (linearScalarAction F L p psi n c lam)=
      linearLabelsEquiv F L p psi n lam ↔ linearScalarAction F L p psi n c lam=lam :=
    (linearLabelsEquiv F L p psi n).injective.eq_iff
  rw [linearLabelsEquiv_scalar] at hf
  rw [linearLabelsEquiv_scalar,GreenAllRankActionsR6.linearFull_twist] at he
  rw [GreenAllRankActionsR6.linearFull_twist_eq_self_iff h hb hJordan hGL F L hsep n]
  simpa only [hf] using he

include hs homega hdual hHC hsep hpieri in
theorem all_determinant_twists (ell : Fˣ →* ℂˣ) :
    characterInnerProduct
      ((GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam)).twist
          (ell.comp Matrix.GeneralLinearGroup.det) : _ → ℂ)
      (induced F L p psi n h hb hJordan hGL Lambda mu lam hdom) =
      if (GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam)).twist
          (ell.comp Matrix.GeneralLinearGroup.det) =
          GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
            (linearLabelsEquiv F L p psi n lam) then 1 else 0 := by
  have hline : DeterminantTorusCharactersR5.linearLine F L (Fin n)
      ((DeterminantTorusCharactersR5.linearCharactersEquiv F L).symm ell) =
        ell.comp (Matrix.GeneralLinearGroup.det : (Matrix (Fin n) (Fin n) F)ˣ →* Fˣ) := by
    change ((DeterminantTorusCharactersR5.linearCharactersEquiv F L)
      ((DeterminantTorusCharactersR5.linearCharactersEquiv F L).symm ell)).comp _ = _
    rw [MulEquiv.apply_symm_apply]
  simpa only [hline] using determinant_twist_pairing F L p psi n h hb ht Lambda mu lam hdom
    hs homega hdual hJordan hGL hHC hsep hpieri
    ((DeterminantTorusCharactersR5.linearCharactersEquiv F L).symm ell)

end Feit.MarkedLinearHCTwistsR6
