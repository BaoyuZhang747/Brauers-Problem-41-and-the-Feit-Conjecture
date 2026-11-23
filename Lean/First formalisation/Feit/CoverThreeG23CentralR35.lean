import Feit.SameCentreInnerMatchedR35
import Feit.FaithfulCyclicCharacterExtensionR12

/-! The original faithful triple-cover character. Raw outer inversion and
the order-three centre imply the full stabilizer; the non-189 table branch
then uses exactly the original centre and its original central character. -/
noncomputable section
namespace Feit.CoverThreeG23CentralR35

variable {G : Type*} [Group G] [Finite G] [IsCyclic (Subgroup.center G)]

/-- Faithfulness of the original representation gives a faithful central line. -/
theorem central_faithful (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation) :
    Function.Injective rho.centralCharacter :=
  rho.centralCharacter_injective_iff.mpr (hfaithful.comp Subtype.val_injective)

/-- Raw inversion of the actual C3 centre excludes every outer stabilizer. -/
theorem stabilizer_eq_inner (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcard : Nat.card (Subgroup.center G) = 3)
    (hinvert : ∀ a : MulAut G, a ∉ innerAutomorphisms G →
      ∀ z : Subgroup.center G, a (z : G) = (z : G)⁻¹) :
    rho.automorphismStabilizer = innerAutomorphisms G := by
  apply le_antisymm _ rho.inner_le_automorphismStabilizer
  intro a ha
  by_contra hn
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Subgroup.center G)
  have ho : orderOf z = 3 := (orderOf_eq_card_of_forall_mem_zpowers hz).trans hcard
  have hv : rho.character (z : G) = rho.character ((z⁻¹ : Subgroup.center G) : G) :=
    (ha (z : G)).symm.trans (congrArg rho.character (hinvert a hn z))
  rw [rho.character_center z, rho.character_center (z⁻¹)] at hv
  have he : rho.centralCharacter z = rho.centralCharacter (z⁻¹) :=
    Units.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr rho.degree_pos.ne') hv)
  have hz' : z = z⁻¹ := central_faithful rho hfaithful he
  have hp : z ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun w => z * w) hz').trans (mul_inv_cancel z)
  have hd : 3 ∣ 2 := ho ▸ (orderOf_dvd_iff_pow_eq_one.mpr hp)
  exact (by decide : ¬ (3 : ℕ) ∣ 2) hd

/-- Properness comes from the actual cardinality, not a matching assumption. -/
theorem proper_of_card_lt (H : Subgroup G) (hcard : Nat.card H < Nat.card G) : H < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro he
  have hc : Nat.card H = Nat.card G :=
    Nat.card_congr ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv).toEquiv
  exact (Nat.ne_of_lt hcard) hc

/-- The same faithful central line has exactly Q(zeta3). -/
theorem central_line_field (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcard : Nat.card (Subgroup.center G) = 3) :
    (OrdinaryIrreducibleCharacter.ofLinearCharacter rho.centralCharacter).field =
      cyclotomicField 3 := by
  letI : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property (a : G)) }
  change characterField _ = _
  have he : (OrdinaryIrreducibleCharacter.ofLinearCharacter rho.centralCharacter).character =
      fun z => (rho.centralCharacter z : ℂ) :=
    funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _)
  rw [he]
  have hfield : characterField (fun z : Subgroup.center G => (rho.centralCharacter z : ℂ)) =
      cyclotomicField (Nat.card (Subgroup.center G)) :=
    FaithfulCyclicCharacterExtensionR12.faithful_field (G := Subgroup.center G)
      rho.centralCharacter (central_faithful rho hfaithful)
  exact hfield.trans (congrArg cyclotomicField hcard)

/-- Original non-189 branch: ambient N, lower Z(N), and the exact central line. -/
theorem original_non189 (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcardZ : Nat.card (Subgroup.center G) = 3)
    (hcardG : Nat.card G = 12737088)
    (hinvert : ∀ a : MulAut G, a ∉ innerAutomorphisms G →
      ∀ z : Subgroup.center G, a (z : G) = (z : G)⁻¹)
    (hdegree : rho.degree ≠ 189)
    (htable : rho.degree ≠ 189 → rho.field = cyclotomicField 3)
    (hG : BrauerRealisationInput G)
    (hZ : BrauerRealisationInput (Subgroup.center G)) :
    ∃ P : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      P.ambient = G ∧ HEq P.lower (Subgroup.center G) ∧
      P.pair.alpha.degree = 1 ∧ P.pair.alpha.field = cyclotomicField 3 := by
  rw [stabilizer_eq_inner rho hfaithful hcardZ hinvert]
  let psi := OrdinaryIrreducibleCharacter.ofLinearCharacter rho.centralCharacter
  have hp : Subgroup.center G < ⊤ := proper_of_card_lt _ (by rw [hcardZ, hcardG]; decide)
  have hf : psi.field = cyclotomicField 3 := central_line_field rho hfaithful hcardZ
  have hc (z : Subgroup.center G) :
      psi.character ⟨z, z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ) := by
    simp only [psi, OrdinaryIrreducibleCharacter.ofLinearCharacter_character,
      OrdinaryIrreducibleCharacter.ofLinearCharacter_degree, Nat.cast_one, one_mul]
  let P := SameCentreInnerMatchedR35.realization rho (Subgroup.center G) le_rfl hp psi hc
    ((htable hdegree).trans hf.symm).le hG hZ
  exact ⟨P, rfl, HEq.rfl, rfl,
    (SameCentreInnerMatchedR35.realization_alpha_field rho _ le_rfl hp psi hc
      ((htable hdegree).trans hf.symm).le hG hZ).trans hf⟩

end Feit.CoverThreeG23CentralR35
