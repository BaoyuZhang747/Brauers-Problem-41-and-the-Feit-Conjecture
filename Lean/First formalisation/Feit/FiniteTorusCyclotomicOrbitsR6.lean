import Feit.FiniteTorusCommonLevelPowersR4
import Feit.LinearCharacterGalois

/-! Actual cyclotomic-closure coefficient automorphisms act on genuine torus
characters and their Frobenius orbits. Commutation, exact period preservation,
and norm compatibility are proved from composition of the actual maps. -/

noncomputable section
namespace Feit.FiniteTorusCyclotomicOrbitsR6
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3

section Group
variable {T : Type*} [Group T] (φ : MulAut T) (r : ℕ)
  [Finite (fixedTorus φ r)]

abbrev galoisCharacter (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ξ : Characters φ r ℂ) : Characters φ r ℂ :=
  LinearCharacterGalois.coefficient σ ξ

theorem closure_comp {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (ξ : G →* ℂˣ) (f : H →* G) :
    LinearCharacterGalois.closure (ξ.comp f) = (LinearCharacterGalois.closure ξ).comp f := by
  ext x
  simp

theorem coefficient_comp {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : G →* ℂˣ) (f : H →* G) :
    LinearCharacterGalois.coefficient σ (ξ.comp f) =
      (LinearCharacterGalois.coefficient σ ξ).comp f := by
  unfold LinearCharacterGalois.coefficient
  rw [closure_comp]
  rfl

@[simp] theorem galoisCharacter_inverse (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
    galoisCharacter φ r σ.symm (galoisCharacter φ r σ ξ) = ξ := by
  ext x
  simp only [galoisCharacter, LinearCharacterGalois.coefficient_coe,
    LinearCharacterGalois.closure_coefficient, AlgEquiv.symm_apply_apply,
    LinearCharacterGalois.closure_coe]

def characterEquiv (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : Equiv.Perm (Characters φ r ℂ) where
  toFun := galoisCharacter φ r σ
  invFun := galoisCharacter φ r σ.symm
  left_inv := galoisCharacter_inverse φ r σ
  right_inv ξ := galoisCharacter_inverse φ r σ.symm ξ

@[simp] theorem characterEquiv_apply (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
    characterEquiv φ r σ ξ = galoisCharacter φ r σ ξ := rfl

theorem galoisCharacter_frobenius (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
    galoisCharacter φ r σ (characterFrobenius φ r ℂ ξ) =
      characterFrobenius φ r ℂ (galoisCharacter φ r σ ξ) := coefficient_comp σ ξ (torusAutomorphism φ r).toMonoidHom

theorem characterEquiv_conjugate (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    characterEquiv φ r σ * (characterFrobenius φ r ℂ).toEquiv *
      (characterEquiv φ r σ)⁻¹ = (characterFrobenius φ r ℂ).toEquiv := by
  apply Equiv.ext
  intro ξ
  change galoisCharacter φ r σ
    (characterFrobenius φ r ℂ (galoisCharacter φ r σ.symm ξ)) = _
  rw [galoisCharacter_frobenius]
  exact congrArg (characterFrobenius φ r ℂ) (galoisCharacter_inverse φ r σ.symm ξ)

theorem galoisCharacter_sameCycle (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) {ξ η : Characters φ r ℂ}
    (h : Equiv.Perm.SameCycle (characterFrobenius φ r ℂ).toEquiv ξ η) :
    Equiv.Perm.SameCycle (characterFrobenius φ r ℂ).toEquiv
      (galoisCharacter φ r σ ξ) (galoisCharacter φ r σ η) := by
  have he := h.conj (g := characterEquiv φ r σ)
  rw [characterEquiv_conjugate] at he
  exact he

theorem galoisCharacter_minimalPeriod (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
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

def orbitMap (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : DualOrbits φ r ℂ → DualOrbits φ r ℂ :=
  Quotient.map (galoisCharacter φ r σ) (fun _ _ h => galoisCharacter_sameCycle φ r σ h)

@[simp] theorem orbitMap_mk (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
    orbitMap φ r σ (Quotient.mk _ ξ) = Quotient.mk _ (galoisCharacter φ r σ ξ) := rfl

@[simp] theorem orbitMap_inverse (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (o : DualOrbits φ r ℂ) :
    orbitMap φ r σ.symm (orbitMap φ r σ o) = o := by
  induction o using Quotient.inductionOn with
  | h ξ => simp only [orbitMap_mk, galoisCharacter_inverse]

def orbitEquiv (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : DualOrbits φ r ℂ ≃ DualOrbits φ r ℂ where
  toFun := orbitMap φ r σ
  invFun := orbitMap φ r σ.symm
  left_inv := orbitMap_inverse φ r σ
  right_inv o := orbitMap_inverse φ r σ.symm o

theorem orbitMap_degree (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (o : DualOrbits φ r ℂ) :
    dualDegree φ r ℂ (orbitMap φ r σ o) = dualDegree φ r ℂ o := by
  induction o using Quotient.inductionOn with
  | h ξ => exact galoisCharacter_minimalPeriod φ r σ ξ

def boundedEquiv (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    BoundedDualOrbits φ r ℂ n ≃ BoundedDualOrbits φ r ℂ n :=
  (orbitEquiv φ r σ).subtypeEquiv (by
    intro o
    change (0 < dualDegree φ r ℂ o ∧ dualDegree φ r ℂ o ≤ n) ↔
      (0 < dualDegree φ r ℂ (orbitMap φ r σ o) ∧ dualDegree φ r ℂ (orbitMap φ r σ o) ≤ n)
    rw [orbitMap_degree])

@[simp] theorem boundedEquiv_val (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits φ r ℂ n) :
    (boundedEquiv φ r n σ o).val = orbitMap φ r σ o.val := rfl

theorem boundedEquiv_degree (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits φ r ℂ n) :
    degree φ r ℂ n (boundedEquiv φ r n σ o) = degree φ r ℂ n o :=
  orbitMap_degree φ r σ o.val

end Group

section CommGroup
variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem galoisCharacter_inflateTo (m d : ℕ) [Finite (fixedTorus φ m)] [Finite (fixedTorus φ d)] (hdiv : d ∣ m)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ d ℂ) :
    galoisCharacter φ m σ (ScalarTorusNormDivisorsR3.inflateTo φ m d hdiv ξ) =
      ScalarTorusNormDivisorsR3.inflateTo φ m d hdiv (galoisCharacter φ d σ ξ) := coefficient_comp σ ξ _

theorem galoisCharacter_inflate (d j : ℕ) [Finite (fixedTorus φ d)] [Finite (fixedTorus φ (d*j))] (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ d ℂ) :
    galoisCharacter φ (d*j) σ (FiniteTorusNormR3.inflate φ d j ξ) =
      FiniteTorusNormR3.inflate φ d j (galoisCharacter φ d σ ξ) := coefficient_comp σ ξ _

end CommGroup
end Feit.FiniteTorusCyclotomicOrbitsR6
