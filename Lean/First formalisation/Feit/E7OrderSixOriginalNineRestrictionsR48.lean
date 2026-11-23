import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7OrderSixMovedJordanR48

/-! The original nine exceptional order-six constituents are literal
irreducible restrictions of their same regular Jordan parents. Their
singleton packets were already derived from the original component source;
retained cyclic multiplicity one and integral character expansion now
identify the actual traces. No irreducibility or restriction outcome is
supplied. The final theorem retains the same nine traces on the original group.
Their field and full-extension conclusions remain subsequent applications. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalNineRestrictionsR48
open E7OrderSixOriginalLabelsR48 E7OrderSixOriginalCensusR48
open E7D4OriginalSeriesCensusR45 E7A7OriginalFamilyR44
open E7OrderSixOriginalFamilyInputsR48

private theorem literal_single_restriction {H : Type} [Group H] [Finite H]
    (M : Subgroup H) [M.Normal] [IsCyclic (H ⧸ M)] (chi : Irr H) (rho : Irr M)
    (hAbove : Irr.LiesAbove M.subtype rho chi)
    (hcard : Nat.card {theta : Irr M // Irr.LiesAbove M.subtype theta chi}=1) :
    ∀ n : M, chi (n : H)=rho n := by
  classical
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
  have huniq (tau : Irr M) (ht : Irr.LiesAbove M.subtype tau chi) : tau=rho :=
    congrArg Subtype.val (hsub.elim ⟨tau,ht⟩ ⟨rho,hAbove⟩)
  let R := chi.realization.representation.comp M.subtype
  have hR : Representation.character R=(chi : H → ℂ) ∘ M.subtype := by
    change chi.realization.character ∘ M.subtype = _
    rw [Irr.realization_character]
  have hv : OrdinaryVirtualExpansionR2.character R=Finsupp.single rho 1 := by
    apply Finsupp.ext
    intro tau
    have he := OrdinaryVirtualExpansionR2.coefficient_pairing R tau
    rw [hR] at he
    by_cases ht : tau=rho
    · subst tau
      rw [CyclicOrdinaryRestrictionR3.pairing_eq_one M chi rho hAbove] at he
      have hz : (OrdinaryVirtualExpansionR2.character R) rho=1 := by exact_mod_cast he
      simpa using hz
    · have hn : ¬ Irr.LiesAbove M.subtype tau chi := fun ha => ht (huniq tau ha)
      rw [not_ne_iff.mp hn] at he
      have hz : (OrdinaryVirtualExpansionR2.character R) tau=0 := by exact_mod_cast he
      simpa [ht] using hz
  intro n
  have he := congrFun (OrdinaryVirtualExpansionR2.character_values R) n
  rw [hv,hR] at he
  simpa only [VirtualCharacter.character_single,Int.cast_one,one_mul,Function.comp_apply,
    Subgroup.subtype_apply]
    using he.symm

/-- Every singleton packet is the actual restricted irreducible trace. -/
theorem original_nine_restrictions (P : ComponentSource FactorFixedLabel component) :
    Nat.card (singleSeries P)=9 ∧
    ∀ rho ∈ singleSeries P, ∃ i : SingleIndex,
      ∀ n : P.M, P.character P.s (singleLabel i) (n : P.H)=rho n := by
  refine ⟨(original_factor_fixed_partition P).2.2.2,?_⟩
  rintro rho ⟨i,hi⟩
  refine ⟨i,?_⟩
  exact literal_single_restriction P.M (P.character P.s (singleLabel i)) rho hi
    ((original_factor_fixed27 P).2.2 i)

/-- The same nine are retained on the actual original normal group. -/
theorem original_nine_on_group (P : ComponentSource FactorFixedLabel component)
    {N : Type} [Group N] (e : N ≃* P.M) :
    Nat.card (originalSeries e (singleSeries P))=9 ∧
    ∀ rho ∈ originalSeries e (singleSeries P), ∃ i : SingleIndex,
      ∀ n : N, P.character P.s (singleLabel i) (e n : P.H)=rho n := by
  refine ⟨(original_factor_fixed_partition_on_group P e).2.2.2,?_⟩
  intro rho hrho
  obtain ⟨i,hi⟩ := (original_nine_restrictions P).2
    (VirtualFiberProduct.pullbackIrr e.symm rho) hrho
  refine ⟨i,?_⟩
  intro n
  simpa only [VirtualFiberProduct.pullbackIrr_apply,MulEquiv.symm_apply_apply]
    using hi (e n)

end Feit.E7OrderSixOriginalNineRestrictionsR48
