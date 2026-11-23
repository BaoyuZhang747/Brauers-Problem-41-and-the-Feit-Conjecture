import Feit.EvenDTrialityTensorR43
import Feit.F4EqualCohomologyR35
import Feit.TensorCharacterNormalization

/-! The geometric one-graph character on the ACTUAL subgroup of the common
triality fibre product. Fixed published compact-support representations
construct the integral virtual character. The precise signed DL contraction
on the same normal product yields coefficient one by ordinary orthogonality.
The whole Euler trace is integral; no degreewise integral trace, coefficient-
one virtual character, or replacement full stabilizer is an input. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDTrialityGeometricSubgroupR43
open VirtualFiberProduct ClassicalCompactSupportInterfaceR8

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {U L E : Type} [Group U] [Group L] [Group E] [Finite U] [Finite L]
  (pU : U →* E) (pL : L →* E)
  (D : Subgroup (Ambient pU pL)) (hD : normal pU pL ≤ D)
  (action : D →* CategoryTheory.Aut X.obj)

/-- Literal same-normal-product inclusion in the constructed subgroup. -/
def normalInto : (pU.ker × pL.ker) →* D :=
  (normalInclusion pU pL).codRestrict D (fun x => hD (normalEquiv pU pL x).property)

def signedEuler (s : ℕ) : VirtualCharacter D :=
  ((-1 : ℤ)^s) • F4EqualCohomologyR35.omega C X ell action

theorem signedEuler_values (s : ℕ) (d : D) :
    VirtualCharacter.character (signedEuler C X ell pU pL D action s) d =
      (-1 : ℂ)^s * eulerTrace C X ell action d := by
  simp only [signedEuler, VirtualCharacter.character_zsmul, Pi.smul_apply,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    F4EqualCohomologyR35.omega_values]

theorem signedEuler_field [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (s : ℕ) (K : IntermediateField ℚ ℂ) (d : D) :
    VirtualCharacter.character (signedEuler C X ell pU pL D action s) d ∈ K := by
  rw [signedEuler_values]
  obtain ⟨z, hz⟩ := hInt inferInstance hp inferInstance X ell D action d
  rw [hz]
  exact K.mul_mem (K.pow_mem (K.neg_mem (K.one_mem)) s) (K.intCast_mem z)

/-- The exact normal DL contraction gives coefficient one on the SAME chi
and beta used by the other triality construction. The sign is applied once. -/
theorem signedEuler_pairing_one
    (chi : Irr pU.ker) (beta : Irr pL.ker) (s : ℕ)
    (theta : normal pU pL → ℂ)
    (htheta : ∀ x, theta (normalEquiv pU pL x) = chi x.1 * star (beta x.2))
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalInto pU pL D hD x)) (beta : _ → ℂ) =
        fun n => (-1 : ℂ)^s * chi n) :
    characterInnerProduct theta
      (fun n : normal pU pL => VirtualCharacter.character
        (signedEuler C X ell pU pL D action s) ⟨n.val, hD n.property⟩) = 1 := by
  letI : Fintype (pU.ker × pL.ker) := Fintype.ofFinite _
  rw [← pairing_comp_equiv (normalEquiv pU pL)]
  simp only [htheta, signedEuler_values]
  change characterInnerProduct
    (fun x : pU.ker × pL.ker => chi x.1 * star (beta x.2))
    (fun x => (-1 : ℂ)^s * eulerTrace C X ell action (normalInto pU pL D hD x)) = 1
  rw [characterInnerProduct_const_mul_right,
    ← FiniteBimoduleContractionR8.pairing_conjugate, hcontract]
  have hs : (fun n : pU.ker => (-1 : ℂ)^s * chi n) =
      VirtualCharacter.character (Finsupp.single chi ((-1 : ℤ)^s)) := by
    rw [VirtualCharacter.character_single]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hs, VirtualCharacter.coefficient_eq_pairing]
  simp only [Finsupp.single_eq_same, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_pow]
  norm_num

end Feit.EvenDTrialityGeometricSubgroupR43
