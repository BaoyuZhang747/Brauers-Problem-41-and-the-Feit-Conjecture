import Feit.TorusFourierCoefficientFieldR3

/-! Finite character orthogonality separates genuine automorphism orbits.
The characters are actual homomorphisms to complex units. The test function
is a sum of inverse characters in a genuine dual orbit, and is invariant
under the original automorphism. No Fourier-injectivity or character-label
comparison premise is used. This is finite algebra, not a Green-character
or individual-constituent field assertion. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Feit.FiniteCharacterOrbitSeparationR3
open FiniteTorusDualOrbitsR3 BoundedPermutationOrbitsR3

variable {G : Type*} [Group G] [Fintype G]

theorem character_sum (χ : G →* ℂˣ) :
    (∑ x : G, (χ x : ℂ)) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  by_cases hχ : χ = 1
  · simp [hχ]
  · rw [if_neg hχ]
    obtain ⟨x, hx⟩ : ∃ x, (χ x : ℂ) ≠ 1 := by
      by_contra h
      push Not at h
      exact hχ (MonoidHom.ext fun x => Units.ext (h x))
    apply eq_zero_of_mul_eq_self_left hx
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _
      (fun y => by change (χ x : ℂ) * (χ y : ℂ) = (χ (x * y) : ℂ)
                   rw [map_mul, Units.val_mul])

theorem character_orthogonality (ξ ψ : G →* ℂˣ) :
    (∑ x : G, (ξ x : ℂ) * (ψ x : ℂ)⁻¹) =
      if ξ = ψ then (Fintype.card G : ℂ) else 0 := by
  classical
  have h := character_sum (ξ * ψ⁻¹)
  have he : ξ * ψ⁻¹ = 1 ↔ ξ = ψ := by
    constructor
    · intro he
      apply MonoidHom.ext
      intro x
      have hx := congrArg (fun z : G →* ℂˣ => z x) he
      exact mul_inv_eq_one.mp hx
    · rintro rfl
      apply MonoidHom.ext
      intro x
      exact mul_inv_cancel (ξ x)
  simpa only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
    Units.val_inv_eq_inv_val, he] using h

variable (a : MulAut G)

local instance characterFintype : Fintype (G →* ℂˣ) := Fintype.ofFinite _
local instance scalarOrbitFintype : Fintype (Orbits a.toEquiv) := Fintype.ofFinite _

/-- Sum over distinct actual dual characters, rather than a chosen period. -/
def orbitTest (ξ : G →* ℂˣ) (x : G) : ℂ :=
  ∑ η : G →* ℂˣ, if Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ η
    then (η x : ℂ)⁻¹ else 0

theorem orbitTest_invariant (ξ : G →* ℂˣ) (x : G) :
    orbitTest a ξ (a x) = orbitTest a ξ x := by
  classical
  have h := Equiv.sum_comp (characterAutomorphism a ℂ).toEquiv
    (fun η : G →* ℂˣ =>
      if Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ η
      then (η x : ℂ)⁻¹ else 0)
  simp only [Equiv.Perm.sameCycle_apply_right] at h
  exact h

theorem character_orbitTest (ξ ψ : G →* ℂˣ) :
    (∑ x : G, (ψ x : ℂ) * orbitTest a ξ x) =
      if Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ ψ
      then (Fintype.card G : ℂ) else 0 := by
  classical
  simp only [orbitTest, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have hs (η : G →* ℂˣ) :
      (∑ x : G, if Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ η
        then (ψ x : ℂ) * (η x : ℂ)⁻¹ else 0) =
      if Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ η
        then (if ψ = η then (Fintype.card G : ℂ) else 0) else 0 := by
    by_cases h : Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ η
    · simpa only [if_pos h] using character_orthogonality ψ η
    · simp only [if_neg h, Finset.sum_const_zero]
  simp_rw [hs]
  rw [Finset.sum_eq_single ψ]
  · simp only [if_pos rfl]
    rfl
  · intro η _ hη
    simp [Ne.symm hη]
  · simp

/-- The actual sum of a character over one scalar automorphism orbit. -/
def orbitSum (ξ : G →* ℂˣ) (o : Orbits a.toEquiv) : ℂ :=
  ∑ x : {x : G // Quotient.mk _ x = o}, (ξ x.val : ℂ)

def quotientTest (ξ : G →* ℂˣ) (o : Orbits a.toEquiv) : ℂ :=
  Quotient.lift (orbitTest a ξ)
    (fun _ _ h => invariant_sameCycle a.toEquiv (orbitTest a ξ)
      (orbitTest_invariant a ξ) h) o

theorem character_orbitTest_grouped (ξ ψ : G →* ℂˣ) :
    (∑ x : G, (ψ x : ℂ) * orbitTest a ξ x) =
      ∑ o : Orbits a.toEquiv, orbitSum a ψ o * quotientTest a ξ o := by
  classical
  rw [← Fintype.sum_fiberwise (fun x : G => (Quotient.mk _ x : Orbits a.toEquiv))]
  apply Finset.sum_congr rfl
  intro o _
  unfold orbitSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact congrArg (quotientTest a ξ) x.property

/-- All scalar-orbit sums separate the actual dual automorphism orbits. -/
theorem sameCycle_of_orbitSum_eq (ξ ψ : G →* ℂˣ)
    (h : ∀ o, orbitSum a ξ o = orbitSum a ψ o) :
    Equiv.Perm.SameCycle (characterAutomorphism a ℂ).toEquiv ξ ψ := by
  classical
  have he : (∑ x : G, (ξ x : ℂ) * orbitTest a ξ x) =
      ∑ x : G, (ψ x : ℂ) * orbitTest a ξ x := by
    rw [character_orbitTest_grouped, character_orbitTest_grouped]
    simp_rw [h]
  rw [character_orbitTest, character_orbitTest] at he
  simp only [Equiv.Perm.SameCycle.rfl, if_true] at he
  by_contra hne
  rw [if_neg hne] at he
  exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero) : (Fintype.card G : ℂ) ≠ 0) he

end Feit.FiniteCharacterOrbitSeparationR3
