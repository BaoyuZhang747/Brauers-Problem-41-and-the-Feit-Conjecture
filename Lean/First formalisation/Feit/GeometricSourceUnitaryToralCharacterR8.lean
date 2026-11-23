import Feit.GeometricSourceUnitaryTorusPointsR8
import Feit.GeometricSourceProfileLatticePairingR8
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! The registered intrinsic toral-duality map evaluates as the original
embedded GU profile character on every determinant-one torus element.
The profile scalar factors, root coordinates, both torus points and their
matrix squares are constructed. This identifies characters only; the
published toral DL-column/full Green comparison remains separate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.GeometricSourceUnitaryToralCharacterR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7
open GeometricSourceUnitaryTorusPairR8 GeometricSourceUnitaryTorusPointsR8
open GeometricSourceTorusTermsR6 GeometricSourceProfileCycleCoordinatesR7
open FiniteUnitaryEigenKernelProfilesR3 FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open SourceTorusExponentCoordinatesR7 GeometricSourceProfileRootCoordinatesR8

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)
  (n : ℕ) (hn : 0 < n) (mu : UnitaryLabels F L n)

include hEval in
theorem original_character (x : Torus (inverseFrobenius F L) (commonLevel n) n mu)
    (hx : GeneralLinearGroup.det (GeometricSourceUnitaryTorusR6.embedding F K L hquad e hGrove n mu x).val = 1) :
    U.dualCharacter (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu)
      (dualPoint F K L hquad e hGrove p ψ n hn mu) (primalPoint F K L hquad e hGrove n hn mu x hx) =
    GeometricSourceUnitaryTorusR6.character F K L hquad e hGrove n mu (GeometricSourceUnitaryTorusR6.imageEquiv F K L hquad e hGrove n mu x) := by
  let Q : ℤ := -(Nat.card F : ℤ)
  let h := (Q ^ commonLevel n - 1).natAbs
  have hh : 0 < h := SourceScalarTorusConventionR4.order_pos L Q
    (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n)
  have hp : h.Coprime p := SourceScalarTorusConventionR4.order_coprime L p Q
    (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n)
  let s : Fin n → rootsOfUnity h L := rootsTuple F L p ψ (inverseFrobenius F L) Q
    (unitary_power F L) (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (commonLevel_pos n) n mu
  let v := permutation (inverseFrobenius F L) (commonLevel n) n mu
  have hs : ∀ i, (s (v i)).val ^ Q = (s i).val :=
    rootsTuple_fixed F L p ψ (inverseFrobenius F L) Q
      (unitary_power F L) (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu
  let ξ := positiveRoot F L p ψ h hh hp
  let a : Fin n → ℤ := fun i => exponent F L p ψ h hh hp (s i)
  let b := latticeCoefficient F L p ψ h hh hp (Fin n) v Q s
  let u := primalTuple (inverseFrobenius F L) (commonLevel n) n mu x
  have ha : (fun i => GeometricSourceUnitaryTorusPointsR8.dualTuple F L p ψ n mu i) =
      (fun i => ξ.val ^ a i) := by
    funext i
    exact (rootsTuple_value F L p ψ (inverseFrobenius F L) Q
      (unitary_power F L) (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu i).symm.trans
      (exponent_value F L p ψ h hh hp (s i)).symm
  have hσ : (dualPoint F K L hquad e hGrove p ψ n hn mu).val.val = ProjGenLinGroup.mk
      ((torusPair F L K hquad e hGrove n hn mu).dualConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (datum F L n hn).n)
        (fun i => ξ.val ^ a i) * (torusPair F L K hquad e hGrove n hn mu).dualConjugator⁻¹) := by
    exact congrArg (fun z : Fin n → Lˣ => ProjGenLinGroup.mk
      (GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) z *
        (GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu)⁻¹)) ha
  have ht : (primalPoint F K L hquad e hGrove n hn mu x hx).val.val =
      (torusPair F L K hquad e hGrove n hn mu).primalConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin (datum F L n hn).n) u *
        (torusPair F L K hquad e hGrove n hn mu).primalConjugator⁻¹ :=
    GeometricSourceUnitaryDiagonalizationR8.embedding_diagonal F K L hquad e hGrove n mu x
  have hlattice : ∀ i, signedCard F (datum F L n hn).graph * a ((torusPair F L K hquad e hGrove n hn mu).permutation i) - a i =
      (h : ℤ) * b i + 0 := by
    intro i
    change Q * a (v i) - a i = (h : ℤ) * b i + 0
    simpa only [add_zero] using lattice_relation F L p ψ h hh hp (Fin n) v Q s hs i
  have hc := hEval (datum F L n hn) false (torusPair F L K hquad e hGrove n hn mu) h ξ.val a b 0 u
    (dualPoint F K L hquad e hGrove p ψ n hn mu) (primalPoint F K L hquad e hGrove n hn mu x hx) hh hp
    (positiveRoot_psi F L p ψ h hh hp) hlattice hσ ht (primalTuple_det_one F K L hquad e hGrove n hn mu x hx)
  rw [GeometricSourceUnitaryTorusR6.character_original]
  refine hc.trans ?_
  exact (GeometricSourceProfileLatticePairingR8.torusCharacter_lattice F L p ψ
    (inverseFrobenius F L) Q (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel n) n mu (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel_pos n) h hh hp x s
    (rootsTuple_value F L p ψ (inverseFrobenius F L) Q
      (unitary_power F L) (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
      (commonLevel n) (commonLevel_pos n) n mu)).symm

end Feit.GeometricSourceUnitaryToralCharacterR8
