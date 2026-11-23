import Feit.FiniteTorusCyclotomicOrbitsR6

/-! Literal finite Fourier powers over the cyclotomic closure. Their fixed
complex inclusion recovers the preserved powers, and actual closure
automorphisms give the new genuine character-orbit action. -/

noncomputable section
namespace Feit.FiniteTorusCyclotomicPowersR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open FiniteTorusCommonLevelPowersR4 ScalarTorusNormDivisorsR3
open FiniteTorusCyclotomicOrbitsR6 BoundedPermutationOrbitsR3

def inclusion : cyclotomicClosure →ₐ[ℚ] ℂ := cyclotomicClosure.val

def embedding (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    cyclotomicClosure →ₐ[ℚ] ℂ := inclusion.comp σ.toAlgHom

theorem map_closure_fourier {T : Type*} [Group T] (φ : MulAut T)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) [Fintype (fixedTorus φ r)]
    (ξ : Characters φ r ℂ) :
    MvPolynomial.map inclusion.toRingHom
      (fourierPower φ n r hr hrn (LinearCharacterGalois.closure ξ)) =
      fourierPower φ n r hr hrn ξ := by
  rw [map_fourierPower]
  congr 1
  ext x
  exact LinearCharacterGalois.closure_coe ξ x

theorem embedding_closure_fourier {T : Type*} [Group T] (φ : MulAut T)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) [Fintype (fixedTorus φ r)]
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ξ : Characters φ r ℂ) :
    MvPolynomial.map (embedding σ).toRingHom
      (fourierPower φ n r hr hrn (LinearCharacterGalois.closure ξ)) =
      fourierPower φ n r hr hrn (galoisCharacter φ r σ ξ) := by
  rw [map_fourierPower]
  rfl

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r)) (n : ℕ)

def power (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) cyclotomicClosure := by
  classical
  exact if h : 0 < j ∧ degree φ m ℂ n o * j ≤ n then
    letI : Finite (fixedTorus φ (degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n o * j)) := Fintype.ofFinite _
    fourierPower φ n _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1) h.2
      (LinearCharacterGalois.closure
        (FiniteTorusNormR3.inflate φ _ j (minimalCharacter L φ Q hφ hQ m hm n o)))
  else 0

theorem power_of_bound (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) (hj : 0 < j)
    (hn : degree φ m ℂ n o * j ≤ n) :
    letI : Finite (fixedTorus φ (degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n o * j)) := Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n o j =
      fourierPower φ n _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj) hn
        (LinearCharacterGalois.closure
          (FiniteTorusNormR3.inflate φ _ j (minimalCharacter L φ Q hφ hQ m hm n o))) := by
  classical
  simp only [power, dif_pos (And.intro hj hn)]

theorem power_eq_atDegree (o : BoundedDualOrbits φ m ℂ n)
    (d : ℕ) (hd : degree φ m ℂ n o = d) (j : ℕ) (hj : 0 < j) (hn : d*j ≤ n) :
    letI : Finite (fixedTorus φ (d*j)) :=
      hfinite _ (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ n o).1) hj)
    letI : Fintype (fixedTorus φ (d*j)) := Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n o j =
      fourierPower φ n (d*j) (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ n o).1) hj) hn
        (LinearCharacterGalois.closure (FiniteTorusNormR3.inflate φ d j
          (minimalCharacterAt L φ Q hφ hQ m hm n o d hd))) := by
  cases hd
  exact power_of_bound L φ Q hφ hQ m hm hfinite n o j hj hn

theorem map_power (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial.map inclusion.toRingHom (power L φ Q hφ hQ m hm hfinite n o j) =
      FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o j := by
  classical
  unfold power FiniteDualOrbitPowersR3.power
  split_ifs with h
  · letI : Finite (fixedTorus φ (degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n o * j)) := Fintype.ofFinite _
    exact map_closure_fourier _ _ _ _ _ _
  · exact map_zero _

variable [Finite (fixedTorus φ m)]

theorem minimalCharacter_galois (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits φ m ℂ n) :
    let e := boundedEquiv φ m n σ
    letI : Finite (fixedTorus φ (degree φ m ℂ n (e o))) :=
      hfinite _ (degree_bounds φ m ℂ n (e o)).1
    Equiv.Perm.SameCycle (characterFrobenius φ (degree φ m ℂ n (e o)) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ m hm n (e o))
      (galoisCharacter φ (degree φ m ℂ n (e o)) σ
        (minimalCharacterAt L φ Q hφ hQ m hm n o (degree φ m ℂ n (e o))
          (boundedEquiv_degree φ m n σ o).symm)) := by
  let e := boundedEquiv φ m n σ
  let d := degree φ m ℂ n (e o)
  letI : Finite (fixedTorus φ d) := hfinite _ (degree_bounds φ m ℂ n (e o)).1
  have heq : degree φ m ℂ n o = d := (boundedEquiv_degree φ m n σ o).symm
  apply minimalCharacter_sameCycle L φ Q hφ hQ m hm n (e o)
    (galoisCharacter φ m σ (representative φ m n o))
  · change Quotient.mk _ (galoisCharacter φ m σ (representative φ m n o)) =
      orbitMap φ m σ o.val
    rw [← representative_orbit φ m n o]
    rfl
  · rw [← galoisCharacter_inflateTo,
      minimalCharacterAt_inflate L φ Q hφ hQ m hm n o d heq]

theorem embedding_power (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial.map (embedding σ).toRingHom (power L φ Q hφ hQ m hm hfinite n o j) =
      FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n
        (boundedEquiv φ m n σ o) j := by
  classical
  let e := boundedEquiv φ m n σ
  have heq : degree φ m ℂ n o = degree φ m ℂ n (e o) :=
    (boundedEquiv_degree φ m n σ o).symm
  by_cases h : 0 < j ∧ degree φ m ℂ n (e o) * j ≤ n
  · letI : Finite (fixedTorus φ (degree φ m ℂ n (e o))) :=
      hfinite _ (degree_bounds φ m ℂ n (e o)).1
    letI : Finite (fixedTorus φ (degree φ m ℂ n (e o) * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n (e o)).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n (e o) * j)) := Fintype.ofFinite _
    rw [power_eq_atDegree L φ Q hφ hQ m hm hfinite n o _ heq j h.1 h.2,
      FiniteDualOrbitPowersR3.power_of_bound L φ Q hφ hQ m hm hfinite n (e o) j h.1 h.2,
      embedding_closure_fourier, galoisCharacter_inflate]
    exact (FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ n _ h.2
      (minimalCharacter_galois L φ Q hφ hQ m hm hfinite n σ o)).symm
  · have hlow : ¬ (0 < j ∧ degree φ m ℂ n o * j ≤ n) := by simpa only [heq] using h
    simp only [power, dif_neg hlow, map_zero]
    unfold FiniteDualOrbitPowersR3.power
    split_ifs with hh
    · exact False.elim (h hh)
    · rfl

end Feit.FiniteTorusCyclotomicPowersR6
