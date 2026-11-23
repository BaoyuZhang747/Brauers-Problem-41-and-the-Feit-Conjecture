import Feit.MarkedLinearFourierExpansionR6
import Feit.GreenAllRankActionsR6
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! Actual marked GL ordinary induction is the evaluated finite canonical
character expansion. Its pairing with each original canonical summand is
the proved Schur coefficient, by actual irreducible orthogonality. In
particular the literal original upper character occurs once. The universal
Macdonald product input and original character formula/injectivity inputs
remain explicit; no marked multiplicity or comparison premise is added. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearHCExpansionR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open ActualSourceScalarLabelsR5 MarkedLinearFourierExpansionR6

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)

local instance orbitFintype : Fintype (BoundedPermutationOrbitsR3.Orbits
    (MulEquiv.toEquiv (FiniteTorusCharacterFourierR3.torusAutomorphism
      (scalarFrobenius F L) (commonLevel n)))) := Fintype.ofFinite _

def rho (i : Index F L n) : Irr ((Matrix (Fin n) (Fin n) F)ˣ) :=
  GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
    (linearLabelsEquiv F L p psi n (label F L n i))

include hsep in
theorem rho_injective : Function.Injective (rho F L p psi n h hb hJordan hGL) := by
  intro i j he
  apply label_injective F L n
  apply (linearLabelsEquiv F L p psi n).injective
  exact GreenAllRankActionsR6.linearFull_injective h hb hJordan hGL F L hsep n he

variable (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam
local notation "balance" => Eq.symm (MarkedScalarLabelsR6.rank_balance L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam hdom)

def induced : (Matrix (Fin n) (Fin n) F)ˣ → ℂ :=
  inducedCharacterFunction
    (MarkedLinearStandardProjectionR6.standardParabolic F ell mid n balance)
    (fun q => MarkedLinearLeviCharactersR6.factorsCharacter
      h hb hJordan hGL F L p psi n Lambda mu lam hdom
      (MarkedLinearStandardProjectionR6.standardProjection F ell mid n balance q))

include hs homega hdual hHC in
theorem character_expansion :
    induced F L p psi n h hb hJordan hGL Lambda mu lam hdom =
      fun g => ∑i : Index F L n,
        (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ) *
          rho F L p psi n h hb hJordan hGL i g := by
  funext g
  rw [show induced F L p psi n h hb hJordan hGL Lambda mu lam hdom g =
      CommonBoundedLinearPrimaryR6.evaluate F L hJordan n n le_rfl h hb
        (MarkedLinearHCCanonicalValueR6.markedVector F L p psi n Lambda mu lam hdom) g from
    (MarkedLinearHCCanonicalValueR6.actual_induced_value
      F L h hb hs hJordan hGL hHC p psi n Lambda mu lam hdom g).symm]
  rw [vector_expansion F L p psi n Lambda mu lam hdom h hb ht homega hdual]
  have he : CommonBoundedLinearPrimaryR6.evaluate F L hJordan n n le_rfl h hb
      (∑i : Index F L n, (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ) •
        CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i)) g =
      ∑i : Index F L n, (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ) *
        CommonBoundedLinearPrimaryR6.evaluate F L hJordan n n le_rfl h hb
          (CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i)) g := by
    simp only [CommonBoundedLinearPrimaryR6.evaluate,map_sum,map_smul,
      Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [CommonBoundedSourceCanonicalR6.evaluate_canonical F L p psi n h hb hs hJordan hGL]
  rfl

include hs homega hdual hHC hsep in
theorem pairing_index (i : Index F L n) :
    characterInnerProduct (rho F L p psi n h hb hJordan hGL i : _ → ℂ)
      (induced F L p psi n h hb hJordan hGL Lambda mu lam hdom) =
        (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ) :=
  OrdinaryFiniteCharacterExpansionR6.pairing_of_expansion
    (rho F L p psi n h hb hJordan hGL)
    (rho_injective F L p psi n h hb hJordan hGL hsep)
    (fun i => (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ)) _
    (character_expansion F L p psi n h hb ht hs homega hdual hJordan hGL hHC
      Lambda mu lam hdom) i

include hs homega hdual hHC hsep in
theorem original_pairing_one (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput) :
    characterInnerProduct
      (GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam) : _ → ℂ)
      (induced F L p psi n h hb hJordan hGL Lambda mu lam hdom) = 1 := by
  have he := pairing_index F L p psi n h hb ht hs homega hdual hJordan hGL hHC hsep
    Lambda mu lam hdom (target F L n lam)
  simpa only [rho,target_label,target_coefficient F L n Lambda mu lam hdom h hb ht hpieri,
    Rat.cast_one] using he

end Feit.MarkedLinearHCExpansionR6
