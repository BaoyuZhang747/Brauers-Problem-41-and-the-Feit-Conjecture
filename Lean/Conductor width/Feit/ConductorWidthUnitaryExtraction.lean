import Feit.VirtualMultiplicityCharacter

/-!
The final characterhood step of the explicit rank-three route.
The input is an actual integral combination of genuine irreducible traces,
not an arbitrary orthonormal class function. Positive degree and norm one
then select a genuine irreducible. Constructing that integral combination
for Ennola's singular-parameter row remains a separate obligation.
-/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary

variable {G : Type*} [Group G] [Finite G]

private theorem inner_add_left (f g h : G → ℂ) :
    characterInnerProduct (f + g) h =
      characterInnerProduct f h + characterInnerProduct g h := by
  unfold characterInnerProduct
  simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem inner_mul_left (f h : G → ℂ) (z : ℂ) :
    characterInnerProduct (fun g => z * f g) h =
      z * characterInnerProduct f h := by
  have he (g : G) : h g * (z * f g⁻¹) = z * (h g * f g⁻¹) := by ring
  unfold characterInnerProduct
  simp only [he, ← Finset.mul_sum]
  ring

/-- Orthogonality computes the norm on the actual integral character lattice. -/
theorem virtual_pairing (v w : VirtualCharacter G) :
    characterInnerProduct (VirtualCharacter.character v) (VirtualCharacter.character w) =
      ((v.sum fun χ n => n * w χ : ℤ) : ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [characterInnerProduct]
  | add v u hv hu =>
    rw [VirtualCharacter.character_add, inner_add_left, hv, hu,
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
    simp
  | single χ n =>
    rw [VirtualCharacter.character_single, inner_mul_left,
      VirtualCharacter.coefficient_eq_pairing]
    simp

theorem virtual_norm (v : VirtualCharacter G) :
    characterInnerProduct (VirtualCharacter.character v) (VirtualCharacter.character v) =
      ((∑ χ ∈ v.support, (v χ) ^ 2 : ℤ) : ℂ) := by
  simpa only [Finsupp.sum, pow_two] using virtual_pairing v v

/-- The sign is forced by the actual virtual degree, not chosen as a premise. -/
theorem virtual_single_of_norm_one (v : VirtualCharacter G)
    (hnorm : characterInnerProduct (VirtualCharacter.character v)
      (VirtualCharacter.character v) = 1)
    (hdegree : 0 < VirtualCharacter.degree v) :
    ∃ χ : Irr G, v = Finsupp.single χ 1 := by
  have hs : ∑ χ ∈ v.support, (v χ) ^ 2 = (1 : ℤ) := by
    rw [virtual_norm] at hnorm
    exact_mod_cast hnorm
  have hne : v.support.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hs
    simp at hs
  obtain ⟨χ, hχ⟩ := hne
  have hc : v χ ≠ 0 := Finsupp.mem_support_iff.mp hχ
  have hle : (v χ) ^ 2 ≤ 1 := hs ▸
    Finset.single_le_sum (fun ψ _ => sq_nonneg (v ψ)) hχ
  have hsq : (v χ) ^ 2 = 1 := by
    have hcases : v χ ≤ -1 ∨ 1 ≤ v χ := by omega
    rcases hcases with hh | hh <;> nlinarith
  have herase : ∑ ψ ∈ v.support.erase χ, (v ψ) ^ 2 = (0 : ℤ) := by
    have he := Finset.sum_erase_add v.support (fun ψ => (v ψ) ^ 2) hχ
    rw [hs, hsq] at he
    omega
  have hzero (ψ : Irr G) (hψ : ψ ≠ χ) : v ψ = 0 := by
    by_cases hmem : ψ ∈ v.support
    · have hm : ψ ∈ v.support.erase χ := Finset.mem_erase.mpr ⟨hψ, hmem⟩
      have hsqzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun ρ (_ : ρ ∈ v.support.erase χ) => sq_nonneg (v ρ))).mp herase ψ hm
      nlinarith [sq_nonneg (v ψ)]
    · by_contra hn
      exact hmem (Finsupp.mem_support_iff.mpr hn)
  have hv : v = Finsupp.single χ (v χ) := by
    ext ψ
    by_cases hψ : ψ = χ
    · subst ψ
      simp
    · simp [hψ, hzero ψ hψ]
  rw [hv, VirtualCharacter.degree_single] at hdegree
  have hpos : (0 : ℤ) < χ.degree := by exact_mod_cast χ.degree_pos
  have hc1 : v χ = 1 := by nlinarith
  exact ⟨χ, hc1 ▸ hv⟩

/-- A real representation-backed irreducible is returned from a verified
integral virtual trace. Its entire trace, not merely its degree, is retained. -/
theorem irreducible_of_virtual_norm_one (v : VirtualCharacter G)
    (hnorm : characterInnerProduct (VirtualCharacter.character v)
      (VirtualCharacter.character v) = 1)
    (hdegree : 0 < VirtualCharacter.degree v) :
    ∃ χ : OrdinaryIrreducibleCharacter G,
      χ.character = VirtualCharacter.character v ∧
      (χ.degree : ℤ) = VirtualCharacter.degree v := by
  obtain ⟨χ, rfl⟩ := virtual_single_of_norm_one v hnorm hdegree
  refine ⟨χ.realization, ?_, ?_⟩
  · simp [Irr.realization_character]
  · simp [Irr.degree]

end Feit.ConductorWidthUnitary
