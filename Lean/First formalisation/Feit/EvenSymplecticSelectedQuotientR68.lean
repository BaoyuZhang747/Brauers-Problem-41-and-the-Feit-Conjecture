import Feit.CyclicLiftQuotientR14
import Feit.CyclicCharacterStabilizerR12

/-! R68 source proposal only. No native attempt or acceptance is claimed.
The quotient is the literal intersection MC used by the Type C caller.
No hgen, order equality, stability, field or matching outcome is assumed. -/
noncomputable section
namespace Feit.EvenSymplecticSelectedQuotientR68
open CyclicAutomorphismAmbient

variable {S : Type} [Group S]

/-- The exact carrier/intersection quotient, with the original generator. -/
theorem literal_quotient_data (psi : MulAut S) (L : Subgroup S) :
    let B := CyclicLiftQuotientR14.carrier psi L 1
    let M := (normal psi).subgroupOf B
    let b := CyclicLiftQuotientR14.generator psi L 1
    Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
      orderOf (QuotientGroup.mk' M b) = orderOf psi := by
  let B := CyclicLiftQuotientR14.carrier psi L 1
  let M := (normal psi).subgroupOf B
  let b := CyclicLiftQuotientR14.generator psi L 1
  let e := CoprimeMultiplicitySourceGeometryR2.quotientEquiv
    (normal psi) B (CyclicLiftQuotientR14.ambient_cover psi L 1)
  have hb : e (QuotientGroup.mk' M b) = generator psi := by
    calc
      e (QuotientGroup.mk' M b) = QuotientGroup.mk' (normal psi) (b : Ambient psi) :=
        CoprimeMultiplicitySourceGeometryR2.quotientEquiv_mk
          (normal psi) B (CyclicLiftQuotientR14.ambient_cover psi L 1) b
      _ = generator psi := CyclicLiftGeometryR14.lift_quotient psi 1
  constructor
  · apply top_unique
    intro q _
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (generator_spans psi (e q))
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨z, ?_⟩
    apply e.injective
    calc
      e ((QuotientGroup.mk' M b) ^ z) = e (QuotientGroup.mk' M b) ^ z :=
        map_zpow e (QuotientGroup.mk' M b) z
      _ = (generator psi) ^ z :=
        congrArg (fun g : Ambient psi ⧸ normal psi => g ^ z) hb
      _ = e q := hz
  · calc
      orderOf (QuotientGroup.mk' M b) = orderOf (e (QuotientGroup.mk' M b)) :=
        (e.orderOf_eq _).symm
      _ = orderOf (generator psi) := congrArg orderOf hb
      _ = orderOf psi := generator_order psi

/-- Specialization to the SAME prescribed character's canonical field power. -/
theorem selected_quotient_data [Finite S] (phi : MulAut S) (chi : Irr S)
    (L : Subgroup S) :
    let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
    let B := CyclicLiftQuotientR14.carrier psi L 1
    let M := (normal psi).subgroupOf B
    let b := CyclicLiftQuotientR14.generator psi L 1
    Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
      orderOf (QuotientGroup.mk' M b) =
        Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) := by
  dsimp only
  have h := literal_quotient_data
    (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) L
  exact ⟨h.1, h.2.trans (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.1⟩

end Feit.EvenSymplecticSelectedQuotientR68
