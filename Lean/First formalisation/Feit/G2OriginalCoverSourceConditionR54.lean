import Feit.G2OriginalKernelCoverR54
import Feit.CoverThreeG23OriginalUnionR43
import Feit.CoverTwoG24MovedOriginalR36
import Feit.CoverTwoG24FixedOriginalApplicationR37

/-! Original raw branches on the same finite cover character. Faithful
exceptional branches retain the literal published fields, Borel or fixed
subgroup data, and prescribed extension. The kernel branch constructs its
quotient representation and pair internally. No constructor takes a matched
pair or family source condition. Exhaustion and actual cover identification
are separate INTERNAL obligations, not asserted by this dispatcher. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2OriginalCoverSourceConditionR54

open CyclicAutomorphismAmbient

inductive RawCase (T : Type) [Group T] [Finite T] (chi : Irr T) : Type 1
  | ordinary (D : G2OriginalSourceConditionR54.RawCase T chi) : RawCase T chi
  | faithfulThree [IsCyclic (Subgroup.center T)]
      (hfaithful : Function.Injective chi.realization.representation)
      (hcardZ : Nat.card (Subgroup.center T) = 3)
      (hcardT : Nat.card T = 12737088)
      (hinvert : ∀ a : MulAut T, a ∉ innerAutomorphisms T →
        ∀ z : Subgroup.center T, a (z : T) = (z : T)⁻¹)
      (htable : chi.realization.field = if chi.realization.degree = 189 then
        cyclotomicField 3 ⊔ IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}
        else cyclotomicField 3)
      (D : CoverThreeG23OriginalUnionR43.BorelInput T)
      (hBrauer : ∀ (V : Type) [Group V] [Finite V], BrauerRealisationInput V) :
      RawCase T chi
  | faithfulTwoMoved {Q : Type} [Group Q] [Nontrivial T] [Group.IsPerfect T]
      (p : T →* Q) (hp : Function.Surjective p)
      (hker : p.ker = Subgroup.center T) (hcard : Nat.card p.ker = 2)
      (hindex : (innerAutomorphisms Q).index = 2) (gamma : MulAut T)
      (houter : CenterQuotientAutomorphisms.automorphismHom p hp hker gamma ∉
        innerAutomorphisms Q)
      (hfaithful : Function.Injective chi.realization.representation)
      (hmoved : ∃ t : T, chi.realization.character (gamma t) ≠ chi.realization.character t)
      (u : Q) (hodd : Odd (orderOf u))
      (htable : chi.realization.field ≤ cyclotomicField (orderOf u))
      (hBrauer : BrauerRealisationInput T) : RawCase T chi
  | faithfulTwoFixed {Omega : Type} [Group Omega] [Finite Omega]
      [Nontrivial T] [Group.IsPerfect T]
      (j : T →* Omega) (hj : Function.Injective j) [j.range.Normal]
      (hindexOmega : Nat.card (Omega ⧸ j.range) = 2)
      (t : Omega) (ht : t ^ 2 = 1) (hout : t ∉ j.range)
      (gamma : MulAut T) (hcov : ∀ g, j (gamma g) = t * j g * t⁻¹)
      (hindex : (innerAutomorphisms (T ⧸ Subgroup.center T)).index = 2)
      (houter : CenterQuotientAutomorphisms.automorphismHom
        (QuotientGroup.mk' (Subgroup.center T)) (QuotientGroup.mk'_surjective _)
        (QuotientGroup.ker_mk' _) gamma ∉ innerAutomorphisms (T ⧸ Subgroup.center T))
      (z : Subgroup.center T) (hz : ∀ c : Subgroup.center T, c ∈ Subgroup.zpowers z)
      (hzorder : orderOf z = 2)
      (U : Subgroup (T ⧸ Subgroup.center T)) [Group.IsPerfect U]
      (hM : FixedCoverDerivedR36.TrivialMultiplierInput U)
      (hgamma : ∀ g : T, QuotientGroup.mk' (Subgroup.center T) g ∈ U →
        QuotientGroup.mk' (Subgroup.center T) (gamma g) = QuotientGroup.mk' (Subgroup.center T) g)
      (u3 u7 u8 : U) (hu3 : orderOf u3 = 3) (hu7 : orderOf u7 = 7) (hu8 : orderOf u8 = 8)
      (hfaithful : Function.Injective chi.realization.representation)
      (hfixed : ∀ g : T, chi.realization.character (gamma g) = chi.realization.character g)
      (X : OrdinaryIrreducibleCharacter Omega)
      (hext : ∀ g : T, X.character (j g) = chi.realization.character g)
      (hfield : X.field = IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)} ∨
        X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 2 : ℂ)} ∨
        X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 7 : ℂ)} ∨
        X.field = IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 3 : ℂ)})
      (hBrauer : BrauerRealisationInput (Ambient gamma)) : RawCase T chi
  | kernelContained {S : Type} [Group S]
      (C : UniversalPerfectCentralCover T S) (hS : Subgroup.center S = ⊥)
      (hker : C.projection.ker ≤ chi.realization.representation.ker)
      (D : G2OriginalSourceConditionR54.RawCase S
        (G2OriginalKernelCoverR54.quotientCharacter C chi.realization hker)) : RawCase T chi

/-- Each raw constructor builds its own pair for the same full stabilizer. -/
theorem full_stabilizer {T : Type} [Group T] [Finite T] (chi : Irr T)
    (D : RawCase T chi) :
    Nonempty (CyclotomicMatchedPairRealization T chi.realization
      chi.realization.automorphismStabilizer) := by
  cases D with
  | ordinary D => exact G2OriginalSourceConditionR54.full_stabilizer chi D
  | faithfulThree hf hZ hT hinv htable D hB =>
      obtain ⟨P, _⟩ := CoverThreeG23OriginalUnionR43.original_faithful_relation
        chi.realization hf hZ hT hinv htable D hB
      exact ⟨P⟩
  | faithfulTwoMoved p hp hker hc hi gamma ho hf hm u hu ht hB =>
      obtain ⟨x, hx, hxo, P, _⟩ := CoverTwoG24MovedOriginalR36.original_moved
        p hp hker hc hi gamma ho chi.realization hf hm u hu ht hB
      exact ⟨P⟩
  | faithfulTwoFixed j hj hiO t ht ho gamma hcov hi houter z hz hzo U hM hg
      u3 u7 u8 hu3 hu7 hu8 hf hfixed X hext hfield hB =>
      obtain ⟨n, u, x, P, e, _⟩ := CoverTwoG24FixedOriginalApplicationR37.original_fixed
        j hj hiO t ht ho gamma hcov hi houter z hz hzo U hM hg
        u3 u7 u8 hu3 hu7 hu8 chi.realization hf hfixed X hext hfield hB
      exact ⟨P⟩
  | kernelContained C hS hker D =>
      exact G2OriginalKernelCoverR54.relation C hS chi.realization hker D

/-- The still-internal all-character classification produces a source condition. -/
theorem source_condition {T : Type} [Group T] [Finite T]
    (hcases : ∀ chi : Irr T, Nonempty (RawCase T chi)) : CyclotomicSourceCondition T := by
  apply IrrSourceConditionAssemblyR54.sourceCondition_of_irr_fullStabilizer
  intro chi
  obtain ⟨D⟩ := hcases chi
  exact full_stabilizer chi D

/-- The literal chosen cover is retained in the final source witness. -/
theorem has_source (S : NonabelianFiniteSimpleGroup) (C : FiniteUniversalCover S)
    (hcases : ∀ chi : Irr C.Carrier, Nonempty (RawCase C.Carrier chi)) :
    HasCyclotomicSource S :=
  ⟨C, source_condition hcases⟩

end Feit.G2OriginalCoverSourceConditionR54
