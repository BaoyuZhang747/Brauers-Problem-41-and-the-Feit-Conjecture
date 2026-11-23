import Feit.DivisorTorusPairingR4

/-! Constructed faithful perfect pairings on all divisor tori of one
actual common scalar torus. The common character is constructed from
the checked generator and the complex exponential. This finite choice
is not silently identified with the manuscript's fixed global psi. -/

noncomputable section
namespace Feit.ScalarTorusPairingR4
open FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3
open ScalarTorusCardinalityR3 ScalarTorusGeneratorsR3 CyclicComplexPairingR3
open DivisorTorusPairingR4

variable (L : Type*) [Field L] [IsAlgClosed L] (φ : MulAut Lˣ) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q) (M : ℕ) (hM : 0 < M) (hQzero : (Q : L) = 0)

def commonCharacter : fixedTorus φ M →* ℂˣ := by
  letI := torus_finite L φ Q hφ M hM hQzero
  exact primitiveCharacter (generator L φ Q hφ M hM hQzero)
    (generator_generates L φ Q hφ M hM hQzero)

theorem commonCharacter_injective :
    Function.Injective (commonCharacter L φ Q hφ M hM hQzero) := by
  let := torus_finite L φ Q hφ M hM hQzero
  exact primitiveCharacter_injective _ _

theorem commonCharacter_generator :
    commonCharacter L φ Q hφ M hM hQzero (generator L φ Q hφ M hM hQzero) =
      complexRoot (Q ^ M - 1).natAbs := by
  let := torus_finite L φ Q hφ M hM hQzero
  change primitiveCharacter _ _ _ = _
  rw [primitiveCharacter_generator, torus_card L φ Q hφ M hM hQzero]

def divisorCharacter (d : ℕ) (hdiv : d ∣ M) : fixedTorus φ d →* ℂˣ :=
  levelCharacter φ M d hdiv (commonCharacter L φ Q hφ M hM hQzero)

theorem divisorCharacter_injective (d : ℕ) (hdiv : d ∣ M) :
    Function.Injective (divisorCharacter L φ Q hφ M hM hQzero d hdiv) :=
  levelCharacter_injective _ _ _ _ _ (commonCharacter_injective L φ Q hφ M hM hQzero)

def pairing (d : ℕ) (hd : 0 < d) (hdiv : d ∣ M) (hQneg : Q ^ d ≠ -1) :
    fixedTorus φ d ≃* (fixedTorus φ d →* ℂˣ) := by
  letI := torus_finite L φ Q hφ M hM hQzero
  exact levelPairingEquiv φ M d hdiv (generator L φ Q hφ M hM hQzero)
    (generator_generates L φ Q hφ M hM hQzero) (commonCharacter L φ Q hφ M hM hQzero)
    (normTo_surjective_of_power L φ Q hφ M d hM hd hdiv hQneg)
    (commonCharacter_injective L φ Q hφ M hM hQzero)

theorem pairing_generator (d : ℕ) (hd : 0 < d) (hdiv : d ∣ M) (hQneg : Q ^ d ≠ -1)
    (a : fixedTorus φ d) :
    pairing L φ Q hφ M hM hQzero d hd hdiv hQneg a
      (normTo φ M d hdiv (generator L φ Q hφ M hM hQzero)) =
      divisorCharacter L φ Q hφ M hM hQzero d hdiv a :=
  levelPairingHom_generator φ M d hdiv (generator L φ Q hφ M hM hQzero)
    (generator_generates L φ Q hφ M hM hQzero) (commonCharacter L φ Q hφ M hM hQzero)
    (normTo_surjective_of_power L φ Q hφ M d hM hd hdiv hQneg) a

theorem pairing_norm_compat (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdm : d ∣ m) (hmM : m ∣ M) (hQm : Q ^ m ≠ -1) (hQd : Q ^ d ≠ -1)
    (a : fixedTorus φ d) :
    pairing L φ Q hφ M hM hQzero m hm hmM hQm (inclusion φ d m hdm a) =
      (pairing L φ Q hφ M hM hQzero d hd (dvd_trans hdm hmM) hQd a).comp
        (normTo φ m d hdm) :=
  level_pairing_norm_inclusion φ M d (generator L φ Q hφ M hM hQzero)
    (generator_generates L φ Q hφ M hM hQzero) (commonCharacter L φ Q hφ M hM hQzero)
    m hd hm hdm hmM (normTo_surjective_of_power L φ Q hφ M m hM hm hmM hQm)
    (normTo_surjective_of_power L φ Q hφ M d hM hd (dvd_trans hdm hmM) hQd) a

def coupledRoot (d : ℕ) (hdiv : d ∣ M) : ℂˣ :=
  divisorCharacter L φ Q hφ M hM hQzero d hdiv
    (normTo φ M d hdiv (generator L φ Q hφ M hM hQzero))

theorem coupledRoot_order (d : ℕ) (hd : 0 < d) (hdiv : d ∣ M) (hQneg : Q ^ d ≠ -1) :
    orderOf (coupledRoot L φ Q hφ M hM hQzero d hdiv) = (Q ^ d - 1).natAbs := by
  unfold coupledRoot
  rw [orderOf_injective _ (divisorCharacter_injective L φ Q hφ M hM hQzero d hdiv)]
  exact norm_generator_order L φ Q hφ M d hM hd hdiv hQzero hQneg

theorem coupledRoot_primitive (d : ℕ) (hd : 0 < d) (hdiv : d ∣ M) (hQneg : Q ^ d ≠ -1) :
    IsPrimitiveRoot (coupledRoot L φ Q hφ M hM hQzero d hdiv) (Q ^ d - 1).natAbs :=
  IsPrimitiveRoot.iff_orderOf.mpr (coupledRoot_order L φ Q hφ M hM hQzero d hd hdiv hQneg)

theorem coupledRoot_eq_signed_power (d : ℕ) (hd : 0 < d) (hdiv : d ∣ M)
    (hQone : Q ^ d ≠ 1) :
    coupledRoot L φ Q hφ M hM hQzero d hdiv =
      complexRoot (Q ^ M - 1).natAbs ^ ((Q ^ M - 1) / (Q ^ d - 1)) := by
  have hv : inclusion φ d M hdiv (normTo φ M d hdiv (generator L φ Q hφ M hM hQzero)) =
      generator L φ Q hφ M hM hQzero ^ ((Q ^ M - 1) / (Q ^ d - 1)) := by
    apply Subtype.ext
    exact normTo_zpow_quotient L φ Q hφ M d hd hdiv hQone _
  change commonCharacter L φ Q hφ M hM hQzero
    (inclusion φ d M hdiv (normTo φ M d hdiv (generator L φ Q hφ M hM hQzero))) = _
  rw [hv, map_zpow, commonCharacter_generator]

end Feit.ScalarTorusPairingR4
