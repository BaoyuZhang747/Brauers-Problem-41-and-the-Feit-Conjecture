import Feit.CyclicCoprimeVirtualExtensionR11

/-! A fixed signed family of actual virtual traces retains the same coefficient
response. The comparison characters and integer weights precede every response
index. Only mapped trace identities are supplied; the total virtual character's
restriction and Galois return are deductions. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CuspidalSignedVirtualBridgeR29

variable {A ι Ω : Type*} [Group A] [Finite A] [Fintype ι]
  [Field Ω] [CharZero Ω]

def closureAddHom (a : A) : VirtualCharacter A →+ cyclotomicClosure where
  toFun beta := VirtualCharacter.closureCharacter beta a
  map_zero' := VirtualCharacter.closureCharacter_zero a
  map_add' beta gamma := VirtualCharacter.closureCharacter_add beta gamma a

def signedSum (eps : ι → ℤ) (beta : ι → VirtualCharacter A) : VirtualCharacter A :=
  ∑ i, eps i • beta i

theorem closure_signedSum (eps : ι → ℤ) (beta : ι → VirtualCharacter A) (a : A) :
    VirtualCharacter.closureCharacter (signedSum eps beta) a =
      ∑ i, (eps i : cyclotomicClosure) * VirtualCharacter.closureCharacter (beta i) a := by
  change closureAddHom a (∑ i, eps i • beta i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  exact zsmul_eq_mul (VirtualCharacter.closureCharacter (beta i) a) (eps i)

def complexLine (ell : A →* cyclotomicClosureˣ) : A →* ℂˣ :=
  (Units.map cyclotomicClosure.subtype.toMonoidHom).comp ell

variable (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (eps : ι → ℤ) (beta : ι → VirtualCharacter A) (traces : ι → A → Ω)
  (htrace : ∀ i a, j (VirtualCharacter.closureCharacter (beta i) a) = traces i a)

include htrace

theorem restriction (N : Subgroup A) (theta : Irr N) (m : ι → ℕ)
    (hres : ∀ i (n : N), traces i n =
      j ((m i : cyclotomicClosure) * theta.closureValue n)) (n : N) :
    VirtualCharacter.character (signedSum eps beta) n =
      ((∑ i, eps i * (m i : ℤ) : ℤ) : ℂ) * theta n := by
  have he (i : ι) : VirtualCharacter.closureCharacter (beta i) n =
      (m i : cyclotomicClosure) * theta.closureValue n :=
    j.injective ((htrace i n).trans (hres i n))
  have hs : VirtualCharacter.closureCharacter (signedSum eps beta) n =
      ((∑ i, eps i * (m i : ℤ) : ℤ) : cyclotomicClosure) * theta.closureValue n := by
    rw [closure_signedSum, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he, Int.cast_mul, Int.cast_natCast]
    ring
  have hc := congrArg (fun x : cyclotomicClosure => (x : ℂ)) hs
  simpa only [VirtualCharacter.closureCharacter_coe, IntermediateField.coe_mul, SubringClass.coe_intCast,
    Irr.closureValue_coe] using hc

theorem galois_return (hA : BrauerRealisationInput A)
    (sigma : Ω ≃+* Ω) (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hcompatible : ∀ x, sigma (j x) = j (tau x))
    (ell : A →* cyclotomicClosureˣ)
    (hreturn : ∀ i a, sigma (traces i a) = j (ell a : cyclotomicClosure) * traces i a) :
    VirtualCharacter.galois hA tau (signedSum eps beta) =
      VirtualCharacter.twist (signedSum eps beta) (complexLine ell) := by
  have he (i : ι) (a : A) : tau (VirtualCharacter.closureCharacter (beta i) a) =
      (ell a : cyclotomicClosure) * VirtualCharacter.closureCharacter (beta i) a := by
    apply j.injective
    calc
      j (tau (VirtualCharacter.closureCharacter (beta i) a)) =
          sigma (j (VirtualCharacter.closureCharacter (beta i) a)) :=
        (hcompatible _).symm
      _ = sigma (traces i a) := congrArg sigma (htrace i a)
      _ = j (ell a : cyclotomicClosure) * traces i a := hreturn i a
      _ = j ((ell a : cyclotomicClosure) *
          VirtualCharacter.closureCharacter (beta i) a) := by rw [map_mul, htrace]
  have hs (a : A) : tau (VirtualCharacter.closureCharacter (signedSum eps beta) a) =
      (ell a : cyclotomicClosure) * VirtualCharacter.closureCharacter (signedSum eps beta) a := by
    rw [closure_signedSum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, map_intCast, he]
    ring
  apply VirtualCharacter.character_injective
  funext a
  rw [VirtualCharacter.character_galois, VirtualCharacter.character_twist]
  change (tau (VirtualCharacter.closureCharacter (signedSum eps beta) a) : ℂ) =
    ((ell a : cyclotomicClosure) : ℂ) * VirtualCharacter.character (signedSum eps beta) a
  have hc := congrArg (fun x : cyclotomicClosure => (x : ℂ)) (hs a)
  simpa only [IntermediateField.coe_mul, VirtualCharacter.closureCharacter_coe] using hc

theorem uniform_return {R : Type*} (hA : BrauerRealisationInput A)
    (sigma : R → Ω ≃+* Ω)
    (tau : R → cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hcompatible : ∀ r x, sigma r (j x) = j (tau r x))
    (ell : R → A →* cyclotomicClosureˣ)
    (hreturn : ∀ r i a, sigma r (traces i a) =
      j (ell r a : cyclotomicClosure) * traces i a) :
    ∀ r, VirtualCharacter.galois hA (tau r) (signedSum eps beta) =
      VirtualCharacter.twist (signedSum eps beta) (complexLine (ell r)) := by
  intro r
  exact galois_return j eps beta traces htrace hA (sigma r) (tau r)
    (hcompatible r) (ell r) (hreturn r)

end Feit.CuspidalSignedVirtualBridgeR29
