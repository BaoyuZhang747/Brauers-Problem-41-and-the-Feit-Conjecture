import Feit.TrialityAllOriginalCasesR55
import Feit.IrrSourceConditionAssemblyR54

/-! Transport the original 3D4 raw-case construction to the literal selected
finite universal cover and every prescribed ordinary realization. The common
trace and cover isomorphism are used explicitly. The producer of raw cases for
all actual characters remains an INTERNAL obligation; this module does not
assert the classification, its population, or a universal family inhabitant.
This twisted 3D4 family is distinct from split D4 graph-triality cases. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalCoverSourceConditionR55
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)]

/-- The all-character input here supplies raw mathematical antecedents, never
a source condition or a matched-pair conclusion. It must still be constructed
from the actual triality family and the cited semisimple classification. -/
theorem ordinary_full
    (hcases : ∀ chi : Irr (fixedPoints k F),
      TrialityAllOriginalCasesR55.RawCase k G F chi)
    (rho : OrdinaryIrreducibleCharacter (fixedPoints k F)) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      rho rho.automorphismStabilizer) := by
  obtain ⟨P⟩ := TrialityAllOriginalCasesR55.full_stabilizer
    k G F (Irr.ofOrdinary rho) (hcases (Irr.ofOrdinary rho))
  have hs : CyclicAutomorphismAmbient.characterStabilizer (Irr.ofOrdinary rho) =
      (Irr.ofOrdinary rho).realization.automorphismStabilizer := by
    ext a
    change (∀ m, (Irr.ofOrdinary rho) (a m) = (Irr.ofOrdinary rho) m) ↔
      (∀ m, (Irr.ofOrdinary rho).realization.character (a m) =
        (Irr.ofOrdinary rho).realization.character m)
    rw [Irr.realization_character]
  rw [hs] at P
  exact ⟨IrrSourceConditionAssemblyR54.ordinaryFullOfIrr rho P⟩

/-- The precise cover equivalence is applied before the full-preimage
restriction, retaining the prescribed ordinary character and outer subgroup. -/
theorem source_condition {T : Type} [Group T]
    (e : fixedPoints k F ≃* T)
    (hcases : ∀ chi : Irr (fixedPoints k F),
      TrialityAllOriginalCasesR55.RawCase k G F chi) :
    CyclotomicSourceCondition T :=
  TypeASourceTransportR43.sourceCondition_of_equiv_fullStabilizer
    e (ordinary_full k G F hcases)

theorem has_source (S : NonabelianFiniteSimpleGroup.{0})
    (C : FiniteUniversalCover S) (e : fixedPoints k F ≃* C.Carrier)
    (hcases : ∀ chi : Irr (fixedPoints k F),
      TrialityAllOriginalCasesR55.RawCase k G F chi) : HasCyclotomicSource S :=
  ⟨C, source_condition k G F e hcases⟩

end Feit.TrialityOriginalCoverSourceConditionR55
