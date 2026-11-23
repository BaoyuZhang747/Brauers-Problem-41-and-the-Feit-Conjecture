import Feit.CyclicLineAffineOrbits
import Feit.ExtensionGaloisOrbitDegree

/-!
# The actual relative degree of a cyclic extension character

For a cyclic quotient of order 2^a 3^b and a cyclotomic base field containing
the third roots, [K Q(X):K] divides 2^a 3^b. The orbit is the genuine
coefficient orbit of the prescribed ordinary extension. Its affine
cocycle, primary linear images, and orbit cardinality are all derived.
No fixedness of all quotient-order roots or orbit-size hypothesis is used.

This proves the degree step in two_prime_extensions.tex, lines 128--140;
the subsequent conductor bound is a separate result.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwoPrimeExtensionDegree

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hθ : θ.field ≤ K) (hA : BrauerRealisationInput A)

/-- The coefficient orbit is identified with the actual range of its
return cocycle, even when that cocycle is not a homomorphism. -/
theorem orbit_card_eq_return_range :
    Nat.card (ExtensionGaloisOrbitDegree.orbit N θ K hK hθ hA X) =
      Nat.card (Set.range (CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA)) := by
  let e := ExtensionGaloisOrbitDegree.lineEquiv N θ X
  have hc := Nat.card_congr
    (Equiv.Set.image e (ExtensionGaloisOrbitDegree.orbit N θ K hK hθ hA X) e.injective)
  rw [ExtensionGaloisOrbitDegree.orbit, ← Set.range_comp] at hc
  exact hc

include hK hθ hA

/-- Actual source degree divisibility. The selected primitive root used
internally by the CRT proof is obtained from the cyclotomic closure. -/
theorem relative_degree_dvd [IsCyclic (A ⧸ N)]
    (h3 : cyclotomicField 3 ≤ K) {a b : ℕ}
    (hcard : Nat.card (A ⧸ N) = 2 ^ a * 3 ^ b) :
    K.relfinrank (K ⊔ X.val.field) ∣ 2 ^ a * 3 ^ b := by
  let : CommGroup (A ⧸ N) := IsCyclic.commGroup
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ cyclotomicClosure
    (Set.mem_univ (Nat.card (A ⧸ N))) (Nat.card_pos.ne')
  rw [ExtensionGaloisOrbitDegree.relative_degree_eq_orbit_card N θ K hK hθ hA X,
    orbit_card_eq_return_range N θ X K hK hθ hA]
  apply CyclicLineAffineOrbits.card_range_dvd (IntermediateField.restrict hK) _ hcard hζ
    (CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA)
    (CyclicNormExtensionReturns.returnLine_mul N θ X K hK hθ hA)
  intro z hz
  apply (IntermediateField.mem_restrict hK z).mpr
  apply h3
  apply mem_cyclotomicField_of_pow_eq_one
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hz

theorem relative_degree_dvd_quotient_card [IsCyclic (A ⧸ N)]
    (h3 : cyclotomicField 3 ≤ K) {a b : ℕ}
    (hcard : Nat.card (A ⧸ N) = 2 ^ a * 3 ^ b) :
    K.relfinrank (K ⊔ X.val.field) ∣ Nat.card (A ⧸ N) := by
  rw [hcard]
  exact relative_degree_dvd N θ X K hK hθ hA h3 hcard

end Feit.TwoPrimeExtensionDegree
