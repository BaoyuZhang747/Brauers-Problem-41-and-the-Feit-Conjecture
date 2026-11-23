import Feit.CyclotomicNormGalois

/-! The original finite cyclotomic generator, including uniqueness from its
two prescribed root actions. All order, generation and ratio facts reuse the
retained construction on the same compatible roots. -/
noncomputable section
namespace Feit.CyclotomicNormOriginalGeneratorR32
open CyclotomicNormUnit

private theorem exponent_eq_of_root_action
    {E : Type*} [Field E] [Algebra ℚ E] {n : ℕ} [NeZero n]
    {z : E} (hz : IsPrimitiveRoot z n) (sigma tau : E ≃ₐ[ℚ] E)
    (h : sigma z = tau z) : hz.autToPow ℚ sigma = hz.autToPow ℚ tau := by
  apply Units.ext
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (hz.autToPow_spec ℚ sigma).trans (h.trans (hz.autToPow_spec ℚ tau).symm)

variable (a : ℕ) {B p : ℕ} [NeZero B] [NeZero p]

/-- The two root actions determine the automorphism of the finite field. -/
theorem eq_automorphism_of_root_actions (hfour : 4 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p)
    (tau : cyclotomicField (B * 2 ^ a * p) ≃ₐ[ℚ] cyclotomicField (B * 2 ^ a * p))
    (hBF : tau (rootBF B p a) = rootBF B p a ^ (1 + B))
    (hP : tau (rootP B p a) = rootP B p a) :
    tau = automorphism a hfour hp hBp := by
  apply exponent_injective a
  apply (crtEquiv (carrier_coprime hp hBp a)).injective
  apply Prod.ext
  · simp only [crtEquiv_fst]
    rw [autToPow_power (dvd_mul_right (B * 2 ^ a) p)
      (totalRoot_primitive B p a) (rootBF_primitive B p a) p rfl tau,
      autToPow_power (dvd_mul_right (B * 2 ^ a) p)
        (totalRoot_primitive B p a) (rootBF_primitive B p a) p rfl
        (automorphism a hfour hp hBp)]
    exact exponent_eq_of_root_action (rootBF_primitive B p a) _ _
      (hBF.trans (automorphism_rootBF a hfour hp hBp).symm)
  · simp only [crtEquiv_snd]
    rw [autToPow_power (dvd_mul_left p (B * 2 ^ a))
      (totalRoot_primitive B p a) (rootP_primitive B p a) (B * 2 ^ a) rfl tau,
      autToPow_power (dvd_mul_left p (B * 2 ^ a))
        (totalRoot_primitive B p a) (rootP_primitive B p a) (B * 2 ^ a) rfl
        (automorphism a hfour hp hBp)]
    exact exponent_eq_of_root_action (rootP_primitive B p a) _ _
      (hP.trans (automorphism_rootP a hfour hp hBp).symm)

/-- The literal finite-field conclusion of `exc:galois-generator`.
The uniqueness quantifier is over all rational automorphisms of the finite
field, while generation is in its relative fixing subgroup. -/
theorem original_galois_generator (height : 8 ∣ B) (hp : Odd p)
    (hBp : B.Coprime p) :
    ∃ tau : cyclotomicField (B * 2 ^ a * p) ≃ₐ[ℚ] cyclotomicField (B * 2 ^ a * p),
      ∃ hTau : tau ∈ (relativeField B p a).fixingSubgroup,
        tau (rootBF B p a) = rootBF B p a ^ (1 + B) ∧
        tau (rootP B p a) = rootP B p a ∧
        (∀ sigma : cyclotomicField (B * 2 ^ a * p) ≃ₐ[ℚ]
            cyclotomicField (B * 2 ^ a * p),
          sigma (rootBF B p a) = rootBF B p a ^ (1 + B) →
          sigma (rootP B p a) = rootP B p a → sigma = tau) ∧
        orderOf tau = 2 ^ a ∧
        Nat.card (relativeField B p a).fixingSubgroup = 2 ^ a ∧
        Subgroup.zpowers (⟨tau, hTau⟩ : (relativeField B p a).fixingSubgroup) = ⊤ ∧
        IsCyclic (relativeField B p a).fixingSubgroup ∧
        tau (rootBF B p a) / rootBF B p a = rootF B p a := by
  have hfour : 4 ∣ B := dvd_trans (by decide : 4 ∣ 8) height
  refine ⟨automorphism a hfour hp hBp,
    automorphism_mem_fixingSubgroup a hfour hp hBp,
    automorphism_rootBF a hfour hp hBp, automorphism_rootP a hfour hp hBp,
    ?_, automorphism_order a hfour hp hBp,
    relativeField_galois_card (NeZero.pos B) (NeZero.pos p)
      (dvd_trans (by decide : 2 ∣ 8) height) a,
    relativeGenerator_generates a hfour hp hBp,
    relativeField_isCyclic a hfour hp hBp,
    relativeGenerator_root_ratio a hfour hp hBp⟩
  intro sigma hBF hP
  exact eq_automorphism_of_root_actions a hfour hp hBp sigma hBF hP

end Feit.CyclotomicNormOriginalGeneratorR32
