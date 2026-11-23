import Feit.EvenDPrimitiveCoverClauseR54
import Feit.D4TwoOriginalCasesR54

/-! First immutable stage of the characteristic-two type-D case assembly.
This joins the original cyclic proper-Levi construction and exceptional
D4(2) cover cases on the SAME prescribed universal cover and character.
It does not exhaust the family: split/twisted unipotent raw constructors
and the separate triality route still have to be included. Inhabiting a
raw case for every character is an INTERNAL original application obligation.
No source conclusion, matched pair or branch theorem is stored as input. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCasesPartialR54

inductive RawCase (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier) : Type 1 where
  | primitive (D : EvenDPrimitiveCoverClauseR54.Data cover.Carrier (Irr.ofOrdinary rho)) :
      RawCase simple cover rho
  | exceptional (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
      (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
      (D : D4TwoOriginalCasesR54.RawCase simple cover rho) : RawCase simple cover rho

/-- Execute the selected original construction on the same cover and full
preimage of the prescribed nilpotent outer subgroup. -/
theorem prescribed_cover_clause
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho : OrdinaryIrreducibleCharacter cover.Carrier) (D : RawCase simple cover rho)
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent B)
    (hB : B ≤ rho.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  cases D with
  | primitive D =>
      exact EvenDPrimitiveCoverClauseR54.prescribed_cover_clause simple cover rho D B hnil hB
  | exceptional hcenter hBrauer D =>
      exact D4TwoOriginalCasesR54.prescribed_cover_clause simple cover hcenter hBrauer rho D B hnil hB

/-- The conditional assembly interface; no all-character population or
complete type-D classification is asserted by this partial stage. -/
theorem source_condition
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho, Nonempty (RawCase simple cover rho)) :
    CyclotomicSourceConditionOnCover cover.cover := by
  intro rho B hnil hB
  obtain ⟨D⟩ := hcases rho
  exact prescribed_cover_clause simple cover rho D B hnil hB

theorem has_source
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho, Nonempty (RawCase simple cover rho)) : HasCyclotomicSource simple :=
  ⟨cover, source_condition simple cover hcases⟩

end Feit.EvenDOriginalCasesPartialR54
