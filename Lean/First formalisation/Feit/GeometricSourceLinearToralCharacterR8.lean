import Feit.GeometricSourceLinearTorusPointsR8
import Feit.GeometricSourceProfileLatticePairingR8
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! The registered intrinsic toral-duality map evaluates as the original
embedded GL profile character on every determinant-one torus element.
The profile scalar factors, root coordinates, both torus points and their
matrix squares are constructed. This identifies characters only; the
published toral DL-column/full Green comparison remains separate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceLinearToralCharacterR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7
open GeometricSourceLinearTorusPairR7 GeometricSourceLinearTorusPointsR8
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open SourceTorusExponentCoordinatesR7 GeometricSourceProfileRootCoordinatesR8

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)
  (n : ℕ) (hn : 0 < n) (mu : LinearLabels F L n)

include hEval in
theorem original_character (x : Torus (scalarFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceLinearTorusR6.embedding F L n mu x) = 1) :
    U.dualCharacter (datum F L n hn) false (torusPair F L n hn mu)
      (dualPoint F L p ψ n hn mu) (primalPoint F L n hn mu x hx) =
    GeometricSourceLinearTorusR6.character F L n mu (GeometricSourceLinearTorusR6.imageEquiv F L n mu x) := by
  let Q : ℤ := Nat.card F
  let h := (Q ^ commonLevel n - 1).natAbs
  have hh : 0 < h := SourceScalarTorusConventionR4.order_pos L Q
    (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n)
  have hp : h.Coprime p := SourceScalarTorusConventionR4.order_coprime L p Q
    (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n)
  let s : Fin n → rootsOfUnity h L := rootsTuple F L p ψ (scalarFrobenius F L) Q
    (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu
  let v := permutation (scalarFrobenius F L) (commonLevel n) n mu
  have hs : ∀ i, (s (v i)).val ^ Q = (s i).val :=
    rootsTuple_fixed F L p ψ (scalarFrobenius F L) Q
      (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu
  let ξ := positiveRoot F L p ψ h hh hp
  let a : Fin n → ℤ := fun i => exponent F L p ψ h hh hp (s i)
  let b := latticeCoefficient F L p ψ h hh hp (Fin n) v Q s
  let u := primalTuple (scalarFrobenius F L) (commonLevel n) n mu x
  have ha : (fun i => GeometricSourceLinearTorusPointsR8.dualTuple F L p ψ n mu i) =
      (fun i => ξ.val ^ a i) := by
    funext i
    exact (rootsTuple_value F L p ψ (scalarFrobenius F L) Q
      (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu i).symm.trans
      (exponent_value F L p ψ h hh hp (s i)).symm
  have hσ : (dualPoint F L p ψ n hn mu).val.val = ProjGenLinGroup.mk
      ((torusPair F L n hn mu).dualConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (datum F L n hn).n)
        (fun i => ξ.val ^ a i) * (torusPair F L n hn mu).dualConjugator⁻¹) := by
    exact congrArg (fun z : Fin n → Lˣ => ProjGenLinGroup.mk
      (GeometricSourceLinearTorusPairR7.dualConjugator F L n mu *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) z *
        (GeometricSourceLinearTorusPairR7.dualConjugator F L n mu)⁻¹)) ha
  have ht : (primalPoint F L n hn mu x hx).val.val =
      (torusPair F L n hn mu).primalConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (datum F L n hn).n) u *
        (torusPair F L n hn mu).primalConjugator⁻¹ :=
    GeometricSourceLinearDiagonalizationR7.embedding_diagonal F L n mu x
  have hlattice : ∀ i, signedCard F (datum F L n hn).graph * a ((torusPair F L n hn mu).permutation i) - a i =
      (h : ℤ) * b i + 0 := by
    intro i
    change Q * a (v i) - a i = (h : ℤ) * b i + 0
    simpa only [add_zero] using lattice_relation F L p ψ h hh hp (Fin n) v Q s hs i
  have hc := hEval (datum F L n hn) false (torusPair F L n hn mu) h ξ.val a b 0 u
    (dualPoint F L p ψ n hn mu) (primalPoint F L n hn mu x hx) hh hp
    (positiveRoot_psi F L p ψ h hh hp) hlattice hσ ht (primalTuple_det_one F L n hn mu x hx)
  rw [GeometricSourceLinearTorusR6.character_original]
  refine hc.trans ?_
  exact (GeometricSourceProfileLatticePairingR8.torusCharacter_lattice F L p ψ
    (scalarFrobenius F L) Q (linear_power F L) (linear_cast_zero F L)
    (commonLevel n) n mu (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (commonLevel_pos n) h hh hp x s
    (rootsTuple_value F L p ψ (scalarFrobenius F L) Q
      (linear_power F L) (linear_cast_zero F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu)).symm

end Feit.GeometricSourceLinearToralCharacterR8
