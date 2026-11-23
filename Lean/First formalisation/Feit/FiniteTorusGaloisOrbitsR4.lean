import Feit.FiniteTorusCommonLevelPowersR4
import Feit.TorusFourierCoefficientFieldR3

/-! Actual rational coefficient automorphisms act on genuine torus
characters and their Frobenius orbits. Commutation, exact period preservation,
and norm compatibility are proved from composition of the actual maps. -/

noncomputable section
namespace Feit.FiniteTorusGaloisOrbitsR4
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 TorusFourierCoefficientFieldR3

section Group
variable {T : Type*} [Group T] (φ : MulAut T) (r : ℕ)

@[simp] theorem galoisCharacter_inverse (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ r ℂ) :
    galoisCharacter φ r σ.symm (galoisCharacter φ r σ ξ) = ξ := by
  ext x
  exact σ.symm_apply_apply (ξ x : ℂ)

def characterEquiv (σ : ℂ ≃ₐ[ℚ] ℂ) : Equiv.Perm (Characters φ r ℂ) where
  toFun := galoisCharacter φ r σ
  invFun := galoisCharacter φ r σ.symm
  left_inv := galoisCharacter_inverse φ r σ
  right_inv ξ := galoisCharacter_inverse φ r σ.symm ξ

@[simp] theorem characterEquiv_apply (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ r ℂ) :
    characterEquiv φ r σ ξ = galoisCharacter φ r σ ξ := rfl

theorem galoisCharacter_frobenius (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ r ℂ) :
    galoisCharacter φ r σ (characterFrobenius φ r ℂ ξ) =
      characterFrobenius φ r ℂ (galoisCharacter φ r σ ξ) := rfl

theorem characterEquiv_conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) :
    characterEquiv φ r σ * (characterFrobenius φ r ℂ).toEquiv *
      (characterEquiv φ r σ)⁻¹ = (characterFrobenius φ r ℂ).toEquiv := by
  apply Equiv.ext
  intro ξ
  change galoisCharacter φ r σ
    (characterFrobenius φ r ℂ (galoisCharacter φ r σ.symm ξ)) = _
  rw [galoisCharacter_frobenius]
  exact congrArg (characterFrobenius φ r ℂ) (galoisCharacter_inverse φ r σ.symm ξ)

theorem galoisCharacter_sameCycle (σ : ℂ ≃ₐ[ℚ] ℂ) {ξ η : Characters φ r ℂ}
    (h : Equiv.Perm.SameCycle (characterFrobenius φ r ℂ).toEquiv ξ η) :
    Equiv.Perm.SameCycle (characterFrobenius φ r ℂ).toEquiv
      (galoisCharacter φ r σ ξ) (galoisCharacter φ r σ η) := by
  have he := h.conj (g := characterEquiv φ r σ)
  rw [characterEquiv_conjugate] at he
  exact he

theorem galoisCharacter_minimalPeriod (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ r ℂ) :
    minimalPeriod (characterFrobenius φ r ℂ) (galoisCharacter φ r σ ξ) =
      minimalPeriod (characterFrobenius φ r ℂ) ξ := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  have hf : Semiconj (galoisCharacter φ r σ) (characterFrobenius φ r ℂ)
      (characterFrobenius φ r ℂ) := galoisCharacter_frobenius φ r σ
  have hk := hf.iterate_right k ξ
  change ((characterFrobenius φ r ℂ)^[k] (galoisCharacter φ r σ ξ) =
      galoisCharacter φ r σ ξ) ↔ (characterFrobenius φ r ℂ)^[k] ξ = ξ
  constructor
  · intro he
    exact (characterEquiv φ r σ).injective (hk.trans he)
  · intro he
    exact hk.symm.trans (congrArg (galoisCharacter φ r σ) he)

def orbitMap (σ : ℂ ≃ₐ[ℚ] ℂ) : DualOrbits φ r ℂ → DualOrbits φ r ℂ :=
  Quotient.map (galoisCharacter φ r σ) (fun _ _ h => galoisCharacter_sameCycle φ r σ h)

@[simp] theorem orbitMap_mk (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ r ℂ) :
    orbitMap φ r σ (Quotient.mk _ ξ) = Quotient.mk _ (galoisCharacter φ r σ ξ) := rfl

@[simp] theorem orbitMap_inverse (σ : ℂ ≃ₐ[ℚ] ℂ) (o : DualOrbits φ r ℂ) :
    orbitMap φ r σ.symm (orbitMap φ r σ o) = o := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, galoisCharacter_inverse]

def orbitEquiv (σ : ℂ ≃ₐ[ℚ] ℂ) : DualOrbits φ r ℂ ≃ DualOrbits φ r ℂ where
  toFun := orbitMap φ r σ
  invFun := orbitMap φ r σ.symm
  left_inv := orbitMap_inverse φ r σ
  right_inv o := orbitMap_inverse φ r σ.symm o

theorem orbitMap_degree (σ : ℂ ≃ₐ[ℚ] ℂ) (o : DualOrbits φ r ℂ) :
    dualDegree φ r ℂ (orbitMap φ r σ o) = dualDegree φ r ℂ o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact galoisCharacter_minimalPeriod φ r σ ξ

def boundedEquiv (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    BoundedDualOrbits φ r ℂ n ≃ BoundedDualOrbits φ r ℂ n :=
  (orbitEquiv φ r σ).subtypeEquiv (by
    intro o
    change (0 < dualDegree φ r ℂ o ∧ dualDegree φ r ℂ o ≤ n) ↔
      (0 < dualDegree φ r ℂ (orbitMap φ r σ o) ∧ dualDegree φ r ℂ (orbitMap φ r σ o) ≤ n)
    rw [orbitMap_degree])

@[simp] theorem boundedEquiv_val (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (o : BoundedDualOrbits φ r ℂ n) :
    (boundedEquiv φ r n σ o).val = orbitMap φ r σ o.val := rfl

theorem boundedEquiv_degree (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (o : BoundedDualOrbits φ r ℂ n) :
    degree φ r ℂ n (boundedEquiv φ r n σ o) = degree φ r ℂ n o :=
  orbitMap_degree φ r σ o.val

end Group

section CommGroup
variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem galoisCharacter_inflateTo (m d : ℕ) (hdiv : d ∣ m)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ d ℂ) :
    galoisCharacter φ m σ (ScalarTorusNormDivisorsR3.inflateTo φ m d hdiv ξ) =
      ScalarTorusNormDivisorsR3.inflateTo φ m d hdiv (galoisCharacter φ d σ ξ) := rfl

theorem galoisCharacter_inflate (d j : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) (ξ : Characters φ d ℂ) :
    galoisCharacter φ (d*j) σ (FiniteTorusNormR3.inflate φ d j ξ) =
      FiniteTorusNormR3.inflate φ d j (galoisCharacter φ d σ ξ) := rfl

end CommGroup
end Feit.FiniteTorusGaloisOrbitsR4
