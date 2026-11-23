import Feit.OrdinaryVirtualExpansionR2
import Feit.FiniteInductionPairingR3
import Feit.GaloisInduction
import Feit.OuterActions

/-!
The actual common-fibre `3 - 2` argument in current `even_d_triality.tex`,
Steps 5--6 (retained original application ED4-O17--O18).

The two virtual characters live on actual subgroups of ONE ambient group.
Their common normal constituent is fixed by the full ambient group.  We
construct induction in the integral character lattice, prove its normal
pairing multiplier from the finite sums, and take the actual difference.
Neither the induced multiplicities nor the final multiplicity-one character
are assumptions.  The geometric constructions of the two input virtual
characters remain separate; in particular this does not replace the
torus-only projector or alter its inverse-right-action convention.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace Feit.EvenDCommonFibreInductionR43

variable {G : Type} [Group G] [Finite G]

private theorem induction_add (H : Subgroup G) (f g : H → ℂ) :
    inducedCharacterFunction H (f + g) =
      inducedCharacterFunction H f + inducedCharacterFunction H g := by
  funext x
  unfold inducedCharacterFunction
  have hs (y : G) : inductionSummand H (f + g) x y =
      inductionSummand H f x y + inductionSummand H g x y := by
    unfold inductionSummand
    split_ifs <;> simp
  simp only [hs, Finset.sum_add_distrib, mul_add, Pi.add_apply]

/-- Ordinary coinduction constructs the integral virtual induction, including
negative coefficients, without a character-lattice-membership premise. -/
theorem exists_virtual_induction (H : Subgroup G) (v : VirtualCharacter H) :
    ∃ w : VirtualCharacter G,
      VirtualCharacter.character w = inducedCharacterFunction H (VirtualCharacter.character v) := by
  letI : Fintype G := Fintype.ofFinite G
  induction v using Finsupp.induction_linear with
  | zero =>
      refine ⟨0, ?_⟩
      rw [VirtualCharacter.character_zero]
      funext g
      simp [inducedCharacterFunction, inductionSummand]
  | add v w hv hw =>
      obtain ⟨V, hV⟩ := hv
      obtain ⟨W, hW⟩ := hw
      exact ⟨V + W, by rw [VirtualCharacter.character_add, hV, hW,
        VirtualCharacter.character_add, induction_add]⟩
  | single chi n =>
      let R := Representation.coind H.subtype chi.realization.representation
      refine ⟨n • OrdinaryVirtualExpansionR2.character R, ?_⟩
      rw [VirtualCharacter.character_zsmul, OrdinaryVirtualExpansionR2.character_values,
        VirtualCharacter.character_single]
      funext g
      simp only [Pi.smul_apply, zsmul_eq_mul]
      change (n : ℂ) * R.character g = _
      have hc : R.character = inducedCharacterFunction H (chi : H → ℂ) := by
        have hc := coind_character_eq_inducedCharacterFunction H chi.realization.representation
        change R.character = inducedCharacterFunction H chi.realization.character at hc
        rwa [chi.realization_character] at hc
      rw [hc]
      exact (inducedCharacterFunctionOver_mul H (chi : H → ℂ) (n : ℂ) g).symm

def induce (H : Subgroup G) (v : VirtualCharacter H) : VirtualCharacter G :=
  (exists_virtual_induction H v).choose

@[simp] theorem induce_character (H : Subgroup G) (v : VirtualCharacter H) :
    VirtualCharacter.character (induce H v) =
      inducedCharacterFunction H (VirtualCharacter.character v) :=
  (exists_virtual_induction H v).choose_spec

/-- Induction preserves the same prescribed value field. -/
theorem induce_values (H : Subgroup G) (v : VirtualCharacter H)
    (K : IntermediateField ℚ ℂ)
    (hv : ∀ h, VirtualCharacter.character v h ∈ K) (g : G) :
    VirtualCharacter.character (induce H v) g ∈ K := by
  rw [induce_character]
  exact (characterField_le_iff.mpr hv)
    (inducedCharacterFunction_mem_characterField H (VirtualCharacter.character v) g)

/-- On a common normal subgroup, induction multiplies the multiplicity of
an ambient-invariant constituent by the ACTUAL subgroup index.  This is
proved for literal finite-sum functions, and hence also for virtual inputs. -/
theorem normal_pairing_induced (N H : Subgroup G) [N.Normal]
    (hNH : N ≤ H) (theta : N → ℂ)
    (hinv : ∀ g : G, ∀ n : N, theta (conjugationAction N g n) = theta n)
    (f : H → ℂ) :
    characterInnerProduct theta (fun n : N => inducedCharacterFunction H f n) =
      (H.index : ℂ) * characterInnerProduct theta
        (fun n : N => f ⟨(n : G), hNH n.property⟩) := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype N := Fintype.ofFinite N
  have hterm (n : N) (g : G) :
      inductionSummand H f (n : G) g =
        f ⟨(conjugationAction N g⁻¹ n : G),
          hNH (conjugationAction N g⁻¹ n).property⟩ := by
    have hm : g⁻¹ * (n : G) * g ∈ H := by
      simpa only [conjugationAction_apply_coe, inv_inv] using
        hNH (conjugationAction N g⁻¹ n).property
    unfold inductionSummand
    rw [dif_pos hm]
    congr 1
    exact Subtype.ext (by simp only [conjugationAction_apply_coe, inv_inv])
  have hsum (g : G) :
      (∑ n : N, f ⟨(conjugationAction N g⁻¹ n : G),
          hNH (conjugationAction N g⁻¹ n).property⟩ * theta n⁻¹) =
        ∑ n : N, f ⟨(n : G), hNH n.property⟩ * theta n⁻¹ := by
    apply Fintype.sum_equiv (conjugationAction N g⁻¹).toEquiv
    intro n
    change _ = f ⟨(conjugationAction N g⁻¹ n : G),
      hNH (conjugationAction N g⁻¹ n).property⟩ * theta (conjugationAction N g⁻¹ n)⁻¹
    rw [← map_inv, hinv]
  unfold characterInnerProduct inducedCharacterFunction
  simp_rw [hterm]
  calc
    _ = (Nat.card N : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ∑ g : G, ∑ n : N,
          f ⟨(conjugationAction N g⁻¹ n : G),
            hNH (conjugationAction N g⁻¹ n).property⟩ * theta n⁻¹ := by
      simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = (Nat.card N : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ((Nat.card G : ℂ) * ∑ n : N, f ⟨(n : G), hNH n.property⟩ * theta n⁻¹) := by
      simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    _ = _ := by
      rw [← H.index_mul_card, Nat.cast_mul]
      have hH : (Nat.card H : ℂ) ≠ 0 := induction_denominator_ne_zero H
      field_simp
      <;> ring_nf
      <;> rfl

/-- The two full preimage subgroups have indices three and two.  Their actual
virtual inductions give one same-field virtual character with coefficient
one on the SAME normal constituent.  No direct-product splitting is used. -/
theorem exists_three_sub_two (N H2 H3 : Subgroup G) [N.Normal]
    (hN2 : N ≤ H2) (hN3 : N ≤ H3)
    (hindex2 : H2.index = 3) (hindex3 : H3.index = 2)
    (theta : N → ℂ)
    (hinv : ∀ g : G, ∀ n : N, theta (conjugationAction N g n) = theta n)
    (v2 : VirtualCharacter H2) (v3 : VirtualCharacter H3)
    (hpair2 : characterInnerProduct theta
      (fun n : N => VirtualCharacter.character v2 ⟨(n : G), hN2 n.property⟩) = 1)
    (hpair3 : characterInnerProduct theta
      (fun n : N => VirtualCharacter.character v3 ⟨(n : G), hN3 n.property⟩) = 1)
    (K : IntermediateField ℚ ℂ)
    (hvalues2 : ∀ h, VirtualCharacter.character v2 h ∈ K)
    (hvalues3 : ∀ h, VirtualCharacter.character v3 h ∈ K) :
    ∃ v : VirtualCharacter G,
      (∀ g, VirtualCharacter.character v g ∈ K) ∧
      characterInnerProduct theta
        (fun n : N => VirtualCharacter.character v (n : G)) = 1 := by
  refine ⟨induce H2 v2 - induce H3 v3, ?_, ?_⟩
  · intro g
    change VirtualCharacter.characterAddHom (induce H2 v2 - induce H3 v3) g ∈ K
    rw [map_sub]
    exact K.sub_mem (induce_values H2 v2 K hvalues2 g)
      (induce_values H3 v3 K hvalues3 g)
  · have h2 := normal_pairing_induced N H2 hN2 theta hinv (VirtualCharacter.character v2)
    have h3 := normal_pairing_induced N H3 hN3 theta hinv (VirtualCharacter.character v3)
    rw [hpair2, hindex2] at h2
    rw [hpair3, hindex3] at h3
    have hs : characterInnerProduct theta
        (fun n : N => VirtualCharacter.character (induce H2 v2 - induce H3 v3) (n : G)) =
        characterInnerProduct theta
          (fun n : N => VirtualCharacter.character (induce H2 v2) (n : G)) -
        characterInnerProduct theta
          (fun n : N => VirtualCharacter.character (induce H3 v3) (n : G)) := by
      change characterInnerProduct theta
        (fun n : N => VirtualCharacter.characterAddHom (induce H2 v2 - induce H3 v3) (n : G)) = _
      rw [map_sub]
      unfold characterInnerProduct
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rfl
    rw [hs]
    simp only [induce_character]
    rw [h2, h3]
    norm_num

end Feit.EvenDCommonFibreInductionR43
