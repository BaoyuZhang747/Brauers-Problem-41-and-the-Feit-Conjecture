import Feit.CoverThreeG23CentralR35
import Feit.ExternalTensor
import Feit.TensorCharacterFields

/-! The original degree189 branch. The precise Borel input supplies its
induced irreducible character and literal values; field generation, tensor
irreducibility, the same central scalar and matched pair are native deductions. -/
noncomputable section
namespace Feit.CoverThreeG23BorelR35

/-- The two Gaussian periods generate exactly the stated quadratic field. -/
theorem period_value_field {B : Type*} [Group B]
    (mu : OrdinaryIrreducibleCharacter B) (t r : ℂ)
    (hperiod : 2 * t + 1 = r)
    (hvalues : ∀ b, mu.character b = 6 ∨ mu.character b = 0 ∨
      mu.character b = t ∨ mu.character b = -1 - t)
    (hattained : ∃ b, mu.character b = t) :
    mu.field = IntermediateField.adjoin ℚ {r} := by
  let K := IntermediateField.adjoin ℚ {r}
  have hr : r ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have ht : t ∈ K := by
    have he : t = (r - 1) / 2 := by rw [← hperiod]; ring
    rw [he]
    exact K.div_mem (K.sub_mem hr K.one_mem) (K.natCast_mem 2)
  apply le_antisymm
  · apply characterField_le_iff.mpr
    intro b
    rcases hvalues b with h | h | h | h
    · rw [h]; exact K.natCast_mem 6
    · rw [h]; exact K.zero_mem
    · rw [h]; exact ht
    · rw [h]; exact K.sub_mem (K.neg_mem K.one_mem) ht
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have he : x = r := Set.mem_singleton_iff.mp hx
    subst x
    obtain ⟨b, hb⟩ := hattained
    rw [← hperiod]
    exact mu.field.add_mem (mu.field.mul_mem (mu.field.natCast_mem 2)
      (hb ▸ mem_characterField mu.character b)) mu.field.one_mem

/-- Existing native external tensor irreducibility supplies an actual ordinary
product character, with its exact compositum field and literal product values. -/
theorem exists_product {Z B : Type*} [Group Z] [Group B] [Finite Z] [Finite B]
    (nu : OrdinaryIrreducibleCharacter Z) (mu : OrdinaryIrreducibleCharacter B) :
    ∃ theta : OrdinaryIrreducibleCharacter (Z × B),
      theta.character = (fun x => nu.character x.1 * mu.character x.2) ∧
      theta.field = nu.field ⊔ mu.field := by
  letI : Representation.IsIrreducible nu.representation := nu.irreducible
  letI : Representation.IsIrreducible mu.representation := mu.irreducible
  letI : Representation.IsIrreducible (externalTensor nu.representation mu.representation) :=
    externalTensor_irreducible nu.representation mu.representation
  let theta := ordinaryRealization (externalTensor nu.representation mu.representation)
  have ht : theta.character = (fun x => nu.character x.1 * mu.character x.2) :=
    (ordinaryRealization_character _).trans (externalTensor_character _ _)
  exact ⟨theta, ht, (congrArg characterField ht).trans (characterField_external_product nu mu)⟩

/-- The original189 character uses the SAME multiplication copy of Z times B,
the SAME central line, and exactly Q(zeta3,sqrt13). -/
theorem original_189 {G B : Type*} [Group G] [Finite G]
    [IsCyclic (Subgroup.center G)] [Group B] [Finite B]
    (rho : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective rho.representation)
    (hcardZ : Nat.card (Subgroup.center G) = 3)
    (hcardG : Nat.card G = 12737088)
    (hinvert : ∀ a : MulAut G, a ∉ innerAutomorphisms G →
      ∀ z : Subgroup.center G, a (z : G) = (z : G)⁻¹)
    (hdegree : rho.degree = 189)
    (htable : rho.degree = 189 → rho.field = cyclotomicField 3 ⊔
      IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)})
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H)
    (e : H ≃* Subgroup.center G × B)
    (he : ∀ z : Subgroup.center G, e ⟨z, hZ z.property⟩ = (z, 1))
    (hcardB : Nat.card B = 78)
    (mu : OrdinaryIrreducibleCharacter B) (t : ℂ)
    (hmu_one : mu.character 1 = 6)
    (hperiod : 2 * t + 1 = (Real.sqrt 13 : ℂ))
    (hvalues : ∀ b, mu.character b = 6 ∨ mu.character b = 0 ∨
      mu.character b = t ∨ mu.character b = -1 - t)
    (hattained : ∃ b, mu.character b = t)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H) :
    ∃ P : CyclotomicMatchedPairRealization G rho rho.automorphismStabilizer,
      P.ambient = G ∧ HEq P.lower H ∧ P.pair.alpha.degree = 6 ∧
      P.pair.alpha.field = cyclotomicField 3 ⊔
        IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)} := by
  rw [CoverThreeG23CentralR35.stabilizer_eq_inner rho hfaithful hcardZ hinvert]
  let nu := OrdinaryIrreducibleCharacter.ofLinearCharacter rho.centralCharacter
  have hnu : nu.field = cyclotomicField 3 :=
    CoverThreeG23CentralR35.central_line_field rho hfaithful hcardZ
  have hmu := period_value_field mu t (Real.sqrt 13 : ℂ) hperiod hvalues hattained
  obtain ⟨theta, htheta, hthetafield⟩ := exists_product nu mu
  let psi := theta.pullbackOfEquiv e
  have hpsi (h : H) : psi.character h =
      (rho.centralCharacter (e h).1 : ℂ) * mu.character (e h).2 := by
    exact (congrFun htheta (e h)).trans
      (congrArg (fun c : ℂ => c * mu.character (e h).2)
        (OrdinaryIrreducibleCharacter.ofLinearCharacter_character rho.centralCharacter (e h).1))
  have hpsidegree : psi.degree = 6 := by
    have hh := hpsi 1
    rw [psi.character_one, map_one] at hh
    change (psi.degree : ℂ) = (rho.centralCharacter 1 : ℂ) * mu.character 1 at hh
    rw [map_one, Units.val_one, one_mul, hmu_one] at hh
    exact_mod_cast hh
  have hpsifield : psi.field = cyclotomicField 3 ⊔
      IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)} := by
    have htransport : psi.field = theta.field :=
      characterField_comp_eq_of_surjective theta.character e e.surjective
    exact htransport.trans (hthetafield.trans (congrArg₂ (fun K L : IntermediateField ℚ ℂ => K ⊔ L) hnu hmu))
  have hc (z : Subgroup.center G) :
      psi.character ⟨z, hZ z.property⟩ = (psi.degree : ℂ) * (rho.centralCharacter z : ℂ) := by
    rw [hpsi, he, hmu_one, hpsidegree]
    simp only [Nat.cast_ofNat]
    exact mul_comm _ _
  have hcardH : Nat.card H = 234 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, hcardZ, hcardB]
  have hp : H < ⊤ := CoverThreeG23CentralR35.proper_of_card_lt H
    (by rw [hcardH, hcardG]; decide)
  let P := SameCentreInnerMatchedR35.realization rho H hZ hp psi hc
    ((htable hdegree).trans hpsifield.symm).le hG hH
  refine ⟨P, rfl, HEq.rfl, ?_, ?_⟩
  · exact hpsidegree
  · exact (SameCentreInnerMatchedR35.realization_alpha_field rho H hZ hp psi hc
      ((htable hdegree).trans hpsifield.symm).le hG hH).trans hpsifield

end Feit.CoverThreeG23BorelR35
