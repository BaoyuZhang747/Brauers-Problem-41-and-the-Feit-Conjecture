import Feit.GaloisInduction
import Feit.CharacterTypes
import Feit.CharacterTransport
import Feit.CyclotomicGaloisIrreducibility
import Feit.GaloisCompositum

/-!
# Equality of characters induced from a normal subgroup

For two genuine irreducible characters of a normal subgroup, equality of the
literal induction sums is equivalent to conjugacy by the ambient group.
The proof uses the orbit sum on the subgroup and character orthogonality.
It does not assume an induction or Mackey correspondence.
-/

noncomputable section

namespace Feit.NormalInductionCriterion

open scoped BigOperators Classical

variable {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal]

/-- The source convention: `h` is conjugated to `x⁻¹ h x`. -/
def normalConjugation (x : G) : MulAut H where
  toFun h := ⟨x⁻¹ * (h : G) * x, hH.conj_mem' h h.property x⟩
  invFun h := ⟨x * (h : G) * x⁻¹, hH.conj_mem h h.property x⟩
  left_inv h := by ext; simp [mul_assoc]
  right_inv h := by ext; simp [mul_assoc]
  map_mul' h k := by ext; simp [mul_assoc]

@[simp] theorem normalConjugation_coe (x : G) (h : H) :
    (normalConjugation H x h : G) = x⁻¹ * (h : G) * x := rfl

@[simp] theorem normalConjugation_one (h : H) : normalConjugation H 1 h = h := by
  ext
  simp

theorem normalConjugation_comp (x y : G) (h : H) :
    normalConjugation H y (normalConjugation H x h) = normalConjugation H (x * y) h := by
  ext
  simp [mul_inv_rev, mul_assoc]

/-- Conjugating a normal-subgroup character retains an actual irreducible
representation, by transport through a group automorphism. -/
def conjugate (χ : OrdinaryIrreducibleCharacter H) (x : G) : OrdinaryIrreducibleCharacter H :=
  χ.pullbackOfEquiv (normalConjugation H x)

@[simp] theorem conjugate_character (χ : OrdinaryIrreducibleCharacter H) (x : G) (h : H) :
    (conjugate H χ x).character h = χ.character (normalConjugation H x h) := rfl

@[simp] theorem conjugate_one_character (χ : OrdinaryIrreducibleCharacter H) :
    (conjugate H χ 1).character = χ.character := by
  funext h
  simp

/-- Right multiplication of the ambient conjugator by an element of H does
not change the character, by its actual inner-conjugation invariance. -/
theorem conjugate_character_mul_right (χ : OrdinaryIrreducibleCharacter H) (x : G) (h : H) :
    (conjugate H χ (x * (h : G))).character = (conjugate H χ x).character := by
  funext n
  rw [conjugate_character, conjugate_character, ← normalConjugation_comp]
  change χ.character (h⁻¹ * normalConjugation H x n * h) = _
  simpa only [inv_inv] using χ.character_conj (normalConjugation H x n) h⁻¹

/-- Normality reverses the factor order, so G = HZ also gives G = ZH. -/
theorem factor_reverse (Z : Subgroup G)
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G)) :
    ∀ g : G, ∃ z : Z, ∃ h : H, g = (z : G) * (h : G) := by
  intro g
  obtain ⟨h, z, rfl⟩ := cover g
  refine ⟨z, normalConjugation H (z : G) h, ?_⟩
  simp [mul_assoc]

/-- Ambient conjugacy representatives can be chosen in any subgroup Z with
the literal product factorization G = HZ. -/
theorem exists_conjugate_iff_representative (Z : Subgroup G)
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (χ ψ : OrdinaryIrreducibleCharacter H) :
    (∃ x : G, (conjugate H χ x).character = ψ.character) ↔
      ∃ z : Z, (conjugate H χ (z : G)).character = ψ.character := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, h, rfl⟩ := factor_reverse H Z cover x
    exact ⟨z, (conjugate_character_mul_right H χ (z : G) h).symm.trans hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z : G), hz⟩

section Formula

variable [Fintype G] {F : Type*} [Field F]

/-- On the normal subgroup, the induction sum is its literal conjugacy-orbit
sum, with the usual subgroup-order denominator. -/
theorem induced_restriction (χ : H → F) (h : H) :
    inducedCharacterFunctionOver H χ (h : G) =
      (Nat.card H : F)⁻¹ * ∑ x : G, χ (normalConjugation H x h) := by
  classical
  unfold inducedCharacterFunctionOver
  rw [Subsingleton.elim (Fintype.ofFinite G) (inferInstance : Fintype G)]
  congr 1
  refine Fintype.sum_equiv (Equiv.refl G)
    (fun x => inductionSummandOver H χ (h : G) x)
    (fun x => χ (normalConjugation H x h)) ?_
  intro x
  simp only [inductionSummandOver, dif_pos (hH.conj_mem' h h.property x)]
  rfl

theorem induced_off_normal (χ : H → F) (g : G) (hg : g ∉ H) :
    inducedCharacterFunctionOver H χ g = 0 := by
  classical
  have hx (x : G) : x⁻¹ * g * x ∉ H := by
    intro hh
    have hm := hH.conj_mem _ hh x
    apply hg
    simpa [mul_assoc] using hm
  simp [inducedCharacterFunctionOver, inductionSummandOver, hx]

/-- Induction is unchanged by ambient conjugation of the inducing function.
This finite-sum fact does not require it to be a character. -/
theorem induced_conjugate (χ : H → F) (t : G) :
    inducedCharacterFunctionOver H (fun h => χ (normalConjugation H t h)) =
      inducedCharacterFunctionOver H χ := by
  classical
  funext g
  by_cases hg : g ∈ H
  · change inducedCharacterFunctionOver H (fun h => χ (normalConjugation H t h))
        ((⟨g, hg⟩ : H) : G) = inducedCharacterFunctionOver H χ ((⟨g, hg⟩ : H) : G)
    rw [induced_restriction, induced_restriction]
    simp only [normalConjugation_comp]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight t) (fun x => χ (normalConjugation H x ⟨g, hg⟩))
  · rw [induced_off_normal H _ g hg, induced_off_normal H _ g hg]

end Formula

section Orthogonality

variable [Fintype G]

omit [H.Normal] in
/-- Orthogonality expressed directly as equality of the irreducible character
functions, independent of matrix realizations. -/
theorem inner_irreducible (χ ψ : OrdinaryIrreducibleCharacter H) :
    characterInnerProduct ψ.character χ.character =
      if χ.character = ψ.character then (1 : ℂ) else 0 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  let : Representation.IsIrreducible ψ.representation := ψ.irreducible
  have hi := Representation.char_orthonormal χ.representation ψ.representation
  change characterInnerProduct ψ.character χ.character = _ at hi
  rw [← Feit.character_eq_iff_nonempty_representationEquiv ψ.representation χ.representation] at hi
  by_cases heq : χ.character = ψ.character
  · rw [if_pos heq]
    have hr : ψ.representation.character = χ.representation.character := heq.symm
    rw [if_pos hr] at hi
    exact hi
  · rw [if_neg heq]
    have hr : ψ.representation.character ≠ χ.representation.character := fun h => heq h.symm
    rw [if_neg hr] at hi
    exact hi

omit [H.Normal] in
theorem inner_sum {I : Type*} [Fintype I] (ψ : H → ℂ) (χ : I → H → ℂ) :
    characterInnerProduct ψ (fun h => ∑ i, χ i h) =
      ∑ i, characterInnerProduct ψ (χ i) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  unfold characterInnerProduct
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Equality of two orbit sums forces one conjugate of the first irreducible
character to equal the second. Positivity comes from the identity conjugate
on the second orbit; no linear independence theorem is assumed. -/
theorem conjugate_eq_of_orbit_sum_eq (χ ψ : OrdinaryIrreducibleCharacter H)
    (heq : ∀ h, (∑ x : G, (conjugate H χ x).character h) =
      ∑ x : G, (conjugate H ψ x).character h) :
    ∃ x : G, (conjugate H χ x).character = ψ.character := by
  classical
  have hi := congrArg (characterInnerProduct ψ.character) (funext heq)
  rw [inner_sum, inner_sum] at hi
  simp_rw [inner_irreducible] at hi
  by_contra hn
  push Not at hn
  have hz : (∑ x : G, if (conjugate H χ x).character = ψ.character then (1 : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [hn x]
  rw [hz] at hi
  have hnat : (∑ x : G, if (conjugate H ψ x).character = ψ.character then (1 : ℕ) else 0) = 0 := by
    have hc : ((∑ x : G, if (conjugate H ψ x).character = ψ.character then (1 : ℕ) else 0) : ℂ) = 0 := by
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hi.symm
    exact_mod_cast hc
  have hpos : 0 < ∑ x : G, if (conjugate H ψ x).character = ψ.character then (1 : ℕ) else 0 := by
    apply Finset.sum_pos'
    · intro x _; exact Nat.zero_le _
    · exact ⟨1, Finset.mem_univ _, by simp⟩
  omega

/-- For arbitrary irreducible characters of a normal subgroup, their induced
functions agree exactly when they are conjugate under the ambient group.
Irreducibility of the induced characters is not required. -/
theorem induced_eq_iff_conjugate_fintype (χ ψ : OrdinaryIrreducibleCharacter H) :
    inducedCharacterFunction H χ.character = inducedCharacterFunction H ψ.character ↔
      ∃ x : G, (conjugate H χ x).character = ψ.character := by
  classical
  constructor
  · intro heq
    apply conjugate_eq_of_orbit_sum_eq H χ ψ
    intro h
    have hh := congrFun heq (h : G)
    change inducedCharacterFunctionOver H χ.character (h : G) =
      inducedCharacterFunctionOver H ψ.character (h : G) at hh
    rw [induced_restriction, induced_restriction] at hh
    exact mul_left_cancel₀ (inv_ne_zero (induction_denominator_ne_zero H)) hh
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact (induced_conjugate H χ.character x).symm

end Orthogonality

section Finite

variable [Finite G]

/-- The normal-subgroup induction criterion needs only finiteness, not a
chosen enumeration or irreducibility of the induced character. -/
theorem induced_eq_iff_conjugate (χ ψ : OrdinaryIrreducibleCharacter H) :
    inducedCharacterFunction H χ.character = inducedCharacterFunction H ψ.character ↔
      ∃ x : G, (conjugate H χ x).character = ψ.character := by
  let : Fintype G := Fintype.ofFinite G
  exact induced_eq_iff_conjugate_fintype H χ ψ

/-- A coefficient automorphism fixes an induced function precisely when the
inducing function is carried to an ambient conjugate. The two actual ordinary
irreducible affordances are explicit; they are not assumed induction criteria. -/
theorem coefficient_fixed_iff_conjugate_of_affords
    {K : Type*} [Field K] (c : K →+* ℂ) (σ : K ≃+* K) (η : H → K)
    (χ ψ : OrdinaryIrreducibleCharacter H)
    (hχ : ∀ h, c (η h) = χ.character h)
    (hψ : ∀ h, c (σ (η h)) = ψ.character h) :
    (∀ g, σ (inducedCharacterFunctionOver H η g) = inducedCharacterFunctionOver H η g) ↔
      ∃ x : G, ∀ h, σ (η h) = η (normalConjugation H x h) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hmχ (g : G) : c (inducedCharacterFunctionOver H η g) =
      inducedCharacterFunction H χ.character g := by
    simpa only [hχ, inducedCharacterFunctionOver_complex_eq] using map_inducedCharacterFunctionOver c H η g
  have hmψ (g : G) : c (inducedCharacterFunctionOver H (fun h => σ (η h)) g) =
      inducedCharacterFunction H ψ.character g := by
    simpa only [hψ, inducedCharacterFunctionOver_complex_eq] using map_inducedCharacterFunctionOver c H (fun h => σ (η h)) g
  constructor
  · intro hfix
    have hi : inducedCharacterFunction H χ.character = inducedCharacterFunction H ψ.character := by
      funext g
      calc
        inducedCharacterFunction H χ.character g = c (inducedCharacterFunctionOver H η g) := (hmχ g).symm
        _ = c (σ (inducedCharacterFunctionOver H η g)) := congrArg c (hfix g).symm
        _ = c (inducedCharacterFunctionOver H (fun h => σ (η h)) g) :=
          congrArg c (map_inducedCharacterFunctionOver σ.toRingHom H η g)
        _ = _ := hmψ g
    obtain ⟨x, hx⟩ := (induced_eq_iff_conjugate H χ ψ).mp hi
    refine ⟨x, ?_⟩
    intro h
    apply c.injective
    rw [hψ, hχ]
    exact (congrFun hx h).symm
  · rintro ⟨x, hx⟩ g
    have hfun : (fun h => σ (η h)) = fun h => η (normalConjugation H x h) := funext hx
    calc
      σ (inducedCharacterFunctionOver H η g) =
          inducedCharacterFunctionOver H (fun h => σ (η h)) g :=
        map_inducedCharacterFunctionOver σ.toRingHom H η g
      _ = inducedCharacterFunctionOver H (fun h => η (normalConjugation H x h)) g := by rw [hfun]
      _ = _ := congrFun (induced_conjugate H η x) g

/-- For a supplied actual cyclotomic realization, coefficient conjugation
automatically supplies an irreducible ordinary character. No realization or
irreducibility of the coefficient conjugate is an additional assumption. -/
theorem cyclotomic_induced_fixed_iff_conjugate
    (χ : OrdinaryIrreducibleCharacter H) (R : CyclotomicCharacterRealisation χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, σ (inducedCharacterFunctionOver H χ.closureCharacter g) =
      inducedCharacterFunctionOver H χ.closureCharacter g) ↔
      ∃ x : G, ∀ h, σ (χ.closureCharacter h) = χ.closureCharacter (normalConjugation H x h) := by
  have hvalues (h : H) : R.representation.character h = χ.closureCharacter h := by
    apply Subtype.ext
    exact R.affords h
  apply coefficient_fixed_iff_conjugate_of_affords H cyclotomicClosure.subtype σ.toRingEquiv
    χ.closureCharacter χ (R.coefficientConjugate σ)
  · exact fun _ => rfl
  · intro h
    rw [R.coefficientConjugate_character, hvalues]
    rfl

/-- Arbitrary ordinary characters have the same criterion conditional on the
explicit published splitting-field input. No inhabitant of that input is asserted. -/
theorem cyclotomic_induced_fixed_iff_conjugate_of_brauer
    (h : BrauerRealisationInput H) (χ : OrdinaryIrreducibleCharacter H)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, σ (inducedCharacterFunctionOver H χ.closureCharacter g) =
      inducedCharacterFunctionOver H χ.closureCharacter g) ↔
      ∃ x : G, ∀ h, σ (χ.closureCharacter h) = χ.closureCharacter (normalConjugation H x h) :=
  cyclotomic_induced_fixed_iff_conjugate H χ (h.realise χ) σ

/-- In the normal-base product geometry, a coefficient automorphism fixes the
induced character exactly when one conjugator from Z gives the required
coefficient equality on H. The representation over the closure is actual data. -/
theorem cyclotomic_induced_fixed_iff_representative
    (Z : Subgroup G)
    (cover : ∀ g : G, ∃ h : H, ∃ z : Z, g = (h : G) * (z : G))
    (χ : OrdinaryIrreducibleCharacter H) (R : CyclotomicCharacterRealisation χ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, σ (inducedCharacterFunctionOver H χ.closureCharacter g) =
      inducedCharacterFunctionOver H χ.closureCharacter g) ↔
      ∃ z : Z, ∀ h, σ (χ.closureCharacter h) = χ.closureCharacter (normalConjugation H (z : G) h) := by
  rw [cyclotomic_induced_fixed_iff_conjugate H χ R σ]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, n, rfl⟩ := factor_reverse H Z cover x
    refine ⟨z, fun h => (hx h).trans ?_⟩
    apply Subtype.ext
    exact congrFun (conjugate_character_mul_right H χ (z : G) n) h
  · rintro ⟨z, hz⟩
    exact ⟨(z : G), hz⟩

end Finite

end Feit.NormalInductionCriterion
