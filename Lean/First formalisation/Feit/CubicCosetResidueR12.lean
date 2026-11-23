import Feit.CyclotomicCharacterResidueR12
import Feit.CyclotomicIntegralResidueR12
import Feit.CubicCosetNormR12
import Feit.ResidueNormDenominatorsR12
import Feit.PrimeRegularPart

/-! A nontrivial prime-to-p coefficient twist on the original coset forces
p to divide an actual N-centralizer order. Both the character residue
congruence and the class norm are proved predecessors, not hypotheses. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CubicCosetResidueR12
open CyclotomicCharacterResidueR12 CosetConjugacyAverageR12

theorem not_primary_of_regular_ne_one {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (x : H) (hregular : primeRegularPart hp x ≠ 1)
    (a : ℕ) : x ^ (p ^ a) ≠ 1 := by
  intro hx
  have hpow : primeRegularPart hp x ^ (p ^ a) = 1 := by
    unfold primeRegularPart
    rw [pow_right_comm, hx, one_pow]
  have hd : orderOf (primeRegularPart hp x) ∣ p ^ a :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hc : (orderOf (primeRegularPart hp x)).Coprime (p ^ a) :=
    (primeRegular_primeRegularPart hp x).pow_right a
  exact hregular (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc dvd_rfl hd))

variable {A : Type*} [Group A] [Finite A]

theorem valueFieldBound (X : Irr A) : X.field ≤ cyclotomicClosure := by
  simpa only [Irr.realization_field] using field_le_closure X.realization

theorem exists_centralizer_dvd
    (N : Subgroup A) [N.Normal] (X : Irr A)
    (hX : ∃ θ : Irr N, ∀ n : N, X n.val = θ n) (g : A)
    (p : ℕ) (hp : p.Prime)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ (n : ℕ), p.Coprime n → ∀ z : cyclotomicClosure, z ^ n = 1 → σ z = z)
    (m : ℕ) [NeZero m] (ω : rootsOfUnity m cyclotomicClosure)
    (hregular : primeRegularPart hp ω ≠ 1)
    (htwist : ∀ h : Coset N g,
      σ (characterInField (X : A → ℂ) (valueFieldBound X) h.val) =
        ((ω : cyclotomicClosureˣ) : cyclotomicClosure) *
          characterInField (X : A → ℂ) (valueFieldBound X) h.val) :
    ∃ h : A, h * g⁻¹ ∈ N ∧ p ∣ Nat.card (centralizer N h) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hPo, hchar⟩ := CyclotomicIntegralResidueR12.exists_prime_residue p hp
  letI : P.IsMaximal := hP
  letI : Field (Integers ⧸ P) := Ideal.Quotient.field P
  letI : CharP (Integers ⧸ P) p := hchar
  let f : Integers →+* Integers ⧸ P := Ideal.Quotient.mk P
  letI : Fintype (MulAction.orbitRel.Quotient N (Coset N g)) := Fintype.ofFinite _
  have hω : ((ω : cyclotomicClosureˣ) : cyclotomicClosure) ^ m = 1 :=
    (mem_rootsOfUnity' m ω.val).mp ω.property
  have hnp : ((ω : cyclotomicClosureˣ) : cyclotomicClosure) ^
      (p ^ m.factorization p) ≠ 1 := by
    intro h
    apply not_primary_of_regular_ne_one hp ω hregular (m.factorization p)
    apply Subtype.ext
    apply Units.ext
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one,
      Units.val_one] using h
  have hzero (h : Coset N g) : f (value X.realization h.val) = 0 := by
    apply value_residue_zero p f σ hfix X.realization h.val (NeZero.pos m)
      ((ω : cyclotomicClosureˣ) : cyclotomicClosure) hω hnp
    have hv : characterInField X.realization.character
        (field_le_closure X.realization) h.val =
        characterInField (X : A → ℂ) (valueFieldBound X) h.val :=
      Subtype.ext (congrFun X.realization_character h.val)
    rw [hv]
    exact htwist h
  have hinv (h : A) : X h⁻¹ = star (X h) := by
    have hi := ComplexCharacterConjugation.character_inv X.realization.representation h
    change X.realization.character h⁻¹ = star (X.realization.character h) at hi
    simpa only [Irr.realization_character] using hi
  obtain ⟨q, hq⟩ := ResidueNormDenominatorsR12.exists_denominator_dvd
    complexMap (by intro a b h; apply Subtype.ext; apply Subtype.ext; exact h) f p
    (fun q : MulAction.orbitRel.Quotient N (Coset N g) => value X.realization q.out.val)
    (fun q => value X.realization q.out.val⁻¹)
    (fun q => Nat.card (centralizer N q.out.val))
    (fun q => centralizer_card_pos N q.out.val)
    (by simpa only [value_complex, Irr.realization_character, hinv]
        using CubicCosetNormR12.sum_on_classes N X hX g)
    (fun q => hzero q.out)
  exact ⟨q.out.val, q.out.property, hq⟩

end Feit.CubicCosetResidueR12
