import Feit.LadischReplacementInput

/-!
# Returning an actual replacement subgroup to the original group

For any proper subgroup containing the replacement normal group, the actual
quotient isomorphism constructs its corresponding original subgroup. The
published correspondence then supplies an ordinary character with precisely
the same field. Properness follows from equality of the actual indices, not
from comparing the sizes of the two ambient groups.
-/

noncomputable section
namespace Feit.LadischReplacement

variable {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
  {Z₀ : Subgroup G} [Z₀.Normal] {η₀ : OrdinaryIrreducibleCharacter Z₀}
  {Z : Subgroup A} [Z.Normal] {η : OrdinaryIrreducibleCharacter Z}

/-- Transport a character above the same normal character across equality
of the actual ambient subgroups. -/
def aboveOfSubgroupEq {K L : Subgroup A} (h : K = L) (hZK : Z ≤ K) (hZL : Z ≤ L)
    (χ : IrrAbove (Subgroup.inclusion hZK) (Irr.ofOrdinary η)) :
    IrrAbove (Subgroup.inclusion hZL) (Irr.ofOrdinary η) := by
  subst L
  exact χ

omit [Z.Normal] in
theorem aboveOfSubgroupEq_field {K L : Subgroup A} (h : K = L)
    (hZK : Z ≤ K) (hZL : Z ≤ L)
    (χ : IrrAbove (Subgroup.inclusion hZK) (Irr.ofOrdinary η)) :
    (aboveOfSubgroupEq h hZK hZL χ).val.field = χ.val.field := by
  subst L
  rfl

namespace Data

variable (D : Data Z₀ η₀ Z η) (K : Subgroup A)

/-- The quotient subgroup transported through the actual published isomorphism. -/
def returnQuotient : Subgroup (G ⧸ Z₀) :=
  (K.map (QuotientGroup.mk' Z)).map D.quotientEquiv.toMonoidHom

/-- The actual corresponding subgroup of the original group. -/
def returnSubgroup : Subgroup G := preimage Z₀ (D.returnQuotient K)

theorem returnSubgroup_contains : Z₀ ≤ D.returnSubgroup K := le_preimage _ _

/-- The replacement subgroup recovered by the two literal inverse images is K itself. -/
theorem returnQuotient_preimage (hZK : Z ≤ K) :
    preimage Z ((D.returnQuotient K).comap D.quotientEquiv.toMonoidHom) = K := by
  change (((K.map (QuotientGroup.mk' Z)).map D.quotientEquiv.toMonoidHom).comap
    D.quotientEquiv.toMonoidHom).comap (QuotientGroup.mk' Z) = K
  rw [Subgroup.comap_map_eq_self (show D.quotientEquiv.toMonoidHom.ker ≤
      K.map (QuotientGroup.mk' Z) from by
        rw [MonoidHom.ker_eq_bot _ D.quotientEquiv.injective]
        exact bot_le)]
  exact Subgroup.comap_map_eq_self (by simpa using hZK)

theorem returnSubgroup_index (hZK : Z ≤ K) : (D.returnSubgroup K).index = K.index := by
  rw [returnSubgroup, ← D.intermediate_index, D.returnQuotient_preimage K hZK]

theorem returnSubgroup_proper (hZK : Z ≤ K) (hK : K < ⊤) : D.returnSubgroup K < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have hi := D.returnSubgroup_index K hZK
  rw [he, Subgroup.index_top] at hi
  exact ne_of_lt hK (Subgroup.index_eq_one.mp hi.symm)

/-- An actual irreducible above eta on any replacement subgroup containing Z
returns to an actual irreducible above eta0, with exactly the same field. -/
theorem return_character (hZK : Z ≤ K)
    (Ψ : OrdinaryIrreducibleCharacter K)
    (hΨ : Irr.LiesAbove (Subgroup.inclusion hZK) (Irr.ofOrdinary η) (Irr.ofOrdinary Ψ)) :
    ∃ ψ : OrdinaryIrreducibleCharacter (D.returnSubgroup K),
      Irr.LiesAbove (Subgroup.inclusion (D.returnSubgroup_contains K))
        (Irr.ofOrdinary η₀) (Irr.ofOrdinary ψ) ∧ ψ.field = Ψ.field := by
  change ∃ ψ : OrdinaryIrreducibleCharacter (preimage Z₀ (D.returnQuotient K)),
    Irr.LiesAbove (Subgroup.inclusion (le_preimage Z₀ (D.returnQuotient K)))
      (Irr.ofOrdinary η₀) (Irr.ofOrdinary ψ) ∧ ψ.field = Ψ.field
  let target : Characters Z η ((D.returnQuotient K).comap D.quotientEquiv.toMonoidHom) :=
    aboveOfSubgroupEq (D.returnQuotient_preimage K hZK).symm hZK (le_preimage _ _)
      ⟨Irr.ofOrdinary Ψ, hΨ⟩
  let original := (D.correspondence (D.returnQuotient K)).symm target
  refine ⟨original.val.realization, ?_, ?_⟩
  · simpa only [Irr.ofOrdinary_realization] using original.property
  · rw [Irr.realization_field]
    have hf := D.preserves_field (D.returnQuotient K) original
    have he : D.correspondence (D.returnQuotient K) original = target :=
      (D.correspondence (D.returnQuotient K)).apply_symm_apply target
    rw [he] at hf
    exact hf.symm.trans (aboveOfSubgroupEq_field _ _ _ _)

include D in
/-- The final return in red:primitive, once a replacement-group character
has been constructed. It uses no order comparison between A and G. -/
theorem return_field_descent (χ : OrdinaryIrreducibleCharacter G)
    (Ξ : OrdinaryIrreducibleCharacter A) (hχΞ : χ.field = Ξ.field)
    (hZK : Z ≤ K) (hK : K < ⊤)
    (Ψ : OrdinaryIrreducibleCharacter K)
    (hΨ : Irr.LiesAbove (Subgroup.inclusion hZK) (Irr.ofOrdinary η) (Irr.ofOrdinary Ψ))
    (hfields : Ξ.field ≤ Ψ.field) :
    ∃ H : Subgroup G, H < ⊤ ∧ H.index = K.index ∧
      ∃ ψ : OrdinaryIrreducibleCharacter H, χ.field ≤ ψ.field := by
  obtain ⟨ψ, _, hψ⟩ := D.return_character K hZK Ψ hΨ
  refine ⟨D.returnSubgroup K, D.returnSubgroup_proper K hZK hK,
    D.returnSubgroup_index K hZK, ψ, ?_⟩
  rw [hψ, hχΞ]
  exact hfields

end Data
end Feit.LadischReplacement
