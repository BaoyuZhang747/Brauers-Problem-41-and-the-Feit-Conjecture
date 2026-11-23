import Feit.EvenDCommonFibreInductionR43
import Feit.VirtualFiberProductSource
import Feit.ExternalTensor

/-! The actual integral tensor used in the A2 triality branch. The factors
are virtual characters on the two full acting groups, not just their normal
subgroups. Tensoring with the dual keeps the right-action inverse convention.
The normal coefficient is derived by the literal product pairing; neither
integral tensor membership nor the squared multiplicity is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace Feit.EvenDTrialityTensorR43
open VirtualFiberProduct

variable {A B E : Type} [Group A] [Group B] [Group E] [Finite A] [Finite B]
  (pA : A →* E) (pB : B →* E)

/-- Construct the tensor from the genuine tensor-with-dual representations of
all supported irreducible factors. Negative coefficients are retained. -/
theorem exists_tensor (v : VirtualCharacter A) (w : VirtualCharacter B) :
    ∃ t : VirtualCharacter (Ambient pA pB),
      ∀ x, VirtualCharacter.character t x =
        VirtualCharacter.character v x.val.1 * VirtualCharacter.character w x.val.2⁻¹ := by
  induction v using Finsupp.induction_linear with
  | zero =>
      exact ⟨0, by intro x; simp⟩
  | add v v' hv hv' =>
      obtain ⟨t, ht⟩ := hv
      obtain ⟨t', ht'⟩ := hv'
      refine ⟨t + t', ?_⟩
      intro x
      simp only [VirtualCharacter.character_add, Pi.add_apply, ht, ht', add_mul]
  | single chi n =>
      induction w using Finsupp.induction_linear with
      | zero => exact ⟨0, by intro x; simp⟩
      | add w w' hw hw' =>
          obtain ⟨t, ht⟩ := hw
          obtain ⟨t', ht'⟩ := hw'
          refine ⟨t + t', ?_⟩
          intro x
          simp only [VirtualCharacter.character_add, Pi.add_apply, ht, ht', mul_add]
      | single psi m =>
          let R := tensorRepresentation pA pB chi.realization.representation
            psi.realization.representation
          refine ⟨(n * m) • OrdinaryVirtualExpansionR2.character R, ?_⟩
          intro x
          simp only [VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul,
            OrdinaryVirtualExpansionR2.character_values, VirtualCharacter.character_single]
          change ((n * m : ℤ) : ℂ) * R.character x = _
          rw [tensorRepresentation_character]
          change ((n * m : ℤ) : ℂ) * (chi.realization.character x.val.1 *
            psi.realization.character x.val.2⁻¹) = _
          rw [chi.realization_character, psi.realization_character, Int.cast_mul]
          ring

def tensor (v : VirtualCharacter A) (w : VirtualCharacter B) :
    VirtualCharacter (Ambient pA pB) := (exists_tensor pA pB v w).choose

@[simp] theorem tensor_values (v : VirtualCharacter A) (w : VirtualCharacter B)
    (x : Ambient pA pB) :
    VirtualCharacter.character (tensor pA pB v w) x =
      VirtualCharacter.character v x.val.1 * VirtualCharacter.character w x.val.2⁻¹ :=
  (exists_tensor pA pB v w).choose_spec x

theorem tensor_field (v : VirtualCharacter A) (w : VirtualCharacter B)
    (K : IntermediateField ℚ ℂ)
    (hv : ∀ a, VirtualCharacter.character v a ∈ K)
    (hw : ∀ b, VirtualCharacter.character w b ∈ K) (x : Ambient pA pB) :
    VirtualCharacter.character (tensor pA pB v w) x ∈ K := by
  rw [tensor_values]
  exact K.mul_mem (hv _) (hw _)

private theorem inverse_pairing {M : Type} [Group M] [Finite M] (f g : M → ℂ) :
    characterInnerProduct (fun x => f x⁻¹) (fun x => g x⁻¹) =
      characterInnerProduct f g := by
  letI : Fintype M := Fintype.ofFinite M
  rw [characterInnerProduct_comm f g]
  unfold characterInnerProduct
  simp only [inv_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

/-- The normal coefficient factors on the same literal product group. The
inverse in the second coordinate is precisely the dual-character convention. -/
theorem normal_pairing (v : VirtualCharacter A) (w : VirtualCharacter B)
    (chi : Irr pA.ker) (beta : Irr pB.ker) :
    characterInnerProduct
      (fun x : pA.ker × pB.ker => chi x.1 * star (beta x.2))
      (fun x => VirtualCharacter.character (tensor pA pB v w)
        (normalInclusion pA pB x)) =
      characterInnerProduct (chi : pA.ker → ℂ)
        (fun n => VirtualCharacter.character v n.val) *
      characterInnerProduct (beta : pB.ker → ℂ)
        (fun m => VirtualCharacter.character w m.val) := by
  simp only [tensor_values, ← irr_inv]
  change characterInnerProduct
    (fun x : pA.ker × pB.ker => chi x.1 * beta x.2⁻¹)
    (fun x => VirtualCharacter.character v x.1.val *
      VirtualCharacter.character w (x.2⁻¹).val) = _
  have h := characterInnerProduct_externalProduct
    (fun n : pA.ker => chi n) (fun n : pA.ker => VirtualCharacter.character v n.val)
    (fun m : pB.ker => beta m⁻¹) (fun m : pB.ker => VirtualCharacter.character w (m⁻¹).val)
  exact h.trans (congrArg
    (fun z => characterInnerProduct (chi : pA.ker → ℂ)
      (fun n : pA.ker => VirtualCharacter.character v n.val) * z)
    (inverse_pairing (beta : pB.ker → ℂ) (fun m : pB.ker => VirtualCharacter.character w m.val)))

/-- Lusztig transitivity gives the upper coefficient epsilon*m, while the
lower coefficient is m. Applying the SAME sign once gives m squared. -/
theorem signed_normal_pairing (v : VirtualCharacter A) (w : VirtualCharacter B)
    (chi : Irr pA.ker) (beta : Irr pB.ker) (epsilon m : ℤ)
    (hepsilon : epsilon * epsilon = 1)
    (hupper : characterInnerProduct (chi : pA.ker → ℂ)
      (fun n => VirtualCharacter.character v n.val) = ((epsilon * m : ℤ) : ℂ))
    (hlower : characterInnerProduct (beta : pB.ker → ℂ)
      (fun n => VirtualCharacter.character w n.val) = (m : ℂ)) :
    characterInnerProduct
      (fun x : pA.ker × pB.ker => chi x.1 * star (beta x.2))
      (fun x => VirtualCharacter.character (epsilon • tensor pA pB v w)
        (normalInclusion pA pB x)) = ((m * m : ℤ) : ℂ) := by
  simp only [VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul]
  have hscale : characterInnerProduct
      (fun x : pA.ker × pB.ker => chi x.1 * star (beta x.2))
      (fun x => (epsilon : ℂ) * VirtualCharacter.character (tensor pA pB v w)
        (normalInclusion pA pB x)) =
      (epsilon : ℂ) * characterInnerProduct
        (fun x : pA.ker × pB.ker => chi x.1 * star (beta x.2))
        (fun x => VirtualCharacter.character (tensor pA pB v w)
          (normalInclusion pA pB x)) := by
    unfold characterInnerProduct
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rw [hscale, normal_pairing, hupper, hlower]
  have he : (epsilon : ℂ) * (epsilon : ℂ) = 1 := by exact_mod_cast hepsilon
  simp only [Int.cast_mul]
  calc
    (epsilon : ℂ) * ((epsilon : ℂ) * (m : ℂ) * (m : ℂ)) =
      ((epsilon : ℂ) * (epsilon : ℂ)) * ((m : ℂ) * (m : ℂ)) := by ring
    _ = _ := by rw [he, one_mul]

end Feit.EvenDTrialityTensorR43


