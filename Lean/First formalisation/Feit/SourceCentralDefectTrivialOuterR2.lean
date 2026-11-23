import Feit.RationalInnerMatchedPairR2
import Feit.SimpleProductInner

/-! The `B = 1` branch of `fin:central-two-defect`, on the original group.
The full inverse image of the trivial outer subgroup is the actual inner
automorphism subgroup. Nontriviality of the source central quotient derives
the required properness of the center. The fixed rational inner realization
then supplies the matched pair with the original rho and a rational lower
normal character. No cover, block or new realization outcome is assumed.
-/

noncomputable section
namespace Feit.SourceCentralDefectTrivialOuterR2

variable {T : Type*} [Group T]

/-- The literal full outer inverse image at the trivial subgroup. -/
@[simp] theorem full_preimage_bot :
    (⊥ : Subgroup (MulAut T ⧸ innerAutomorphisms T)).comap
      (outerAutomorphismMap T) = innerAutomorphisms T := by
  ext a
  change outerAutomorphismMap T a = 1 ↔ a ∈ innerAutomorphisms T
  exact QuotientGroup.eq_one_iff a

/-- In particular the source nonabelian simple central quotient forces the
center to be proper; only its nontriviality is needed for this step. -/
theorem center_lt_top [Nontrivial (T ⧸ Subgroup.center T)] :
    Subgroup.center T < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  have hs : Subsingleton (T ⧸ Subgroup.center T) := by
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top
  exact not_subsingleton (T ⧸ Subgroup.center T) hs

variable [Finite T] [Nontrivial (T ⧸ Subgroup.center T)]
  (ρ : OrdinaryIrreducibleCharacter T)

/-- Exact source action image and original upper character for the trivial
outer branch. The lower subgroup is the original center and its normal
character has rational values. Only the original-group Brauer input is used. -/
theorem exists_realization
    (hrational : ρ.field = ⊥) (hBrauer : BrauerRealisationInput T)
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T)) (hB : B = ⊥) :
    ∃ D : CyclotomicMatchedPairRealization T ρ (B.comap (outerAutomorphismMap T)),
      (D.lower.subgroupOf D.normal).map D.normalEquiv.toMonoidHom = Subgroup.center T ∧
      D.pair.alpha.field = ⊥ := by
  subst B
  rw [full_preimage_bot]
  refine ⟨RationalInnerMatchedPairR2.realization ρ hrational center_lt_top hBrauer, ?_,
    RationalInnerMatchedPairR2.realization_lower_field ρ hrational center_lt_top hBrauer⟩
  change ((FiniteCyclicCarrier.carrier (Subgroup.center T) (1 : T)).subgroupOf
    (⊤ : Subgroup T)).map (⊤ : Subgroup T).subtype = Subgroup.center T
  rw [RationalInnerMatchedPairR2.identity_carrier]
  exact Subgroup.map_subgroupOf_eq_of_le le_top

end Feit.SourceCentralDefectTrivialOuterR2
