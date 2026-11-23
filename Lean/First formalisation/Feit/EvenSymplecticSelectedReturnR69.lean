import Feit.EvenSymplecticSelectedQuotientR68
import Feit.CyclicLeviPrescribedRepresentationR29

/-! The actual positive period for the SAME prescribed character.  The geometry
uses c factors, indexed by Fin (rGeom+1), where c is the actual stabilizer order
and rGeom=c-1.  No arbitrary rGeom, period equality, generator or return outcome
is assumed.  Previously accepted literal quotient and generator-period proofs
are reused.  This does not construct the remaining image/constant geometries. -/
noncomputable section
namespace Feit.EvenSymplecticSelectedReturnR69
open CyclicAutomorphismAmbient

variable {S : Type} [Group S] [Finite S]

/-- The chosen tail index and step multiply back to the original field period. -/
theorem canonical_period_data (phi : MulAut S) (chi : Irr S)
    (f : ℕ) (hFieldOrder : orderOf phi = f) :
    let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
    let d := orderOf phi / c
    let rGeom := c - 1
    0 < c ∧ rGeom + 1 = c ∧ 0 < d ∧ d * (rGeom + 1) = f := by
  letI : Finite (MulAut S) :=
    Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
  have hc : 0 < c := Nat.card_pos
  have htail : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.succ_le_of_lt hc)
  have hdiv : c ∣ orderOf phi := by
    simpa only [Nat.card_zpowers] using
      Subgroup.card_subgroup_dvd_card (CyclicCharacterStabilizerR12.stabilizer phi chi)
  refine ⟨hc, htail, (CyclicCharacterStabilizerR12.selected_data phi chi).1, ?_⟩
  change (orderOf phi / c) * (c - 1 + 1) = f
  rw [htail, Nat.div_mul_cancel hdiv, hFieldOrder]

/-- Exact original return data on the literal MC quotient, with an arbitrary
endomorphism monoid so that Phi can be the SAME original scheme endomorphism.
The final two clauses retain both the literal carrier power and its powerElement. -/
theorem selected_return_data {E : Type*} [Monoid E]
    (phi : MulAut S) (chi : Irr S) (L : Subgroup S)
    (f : ℕ) (hFieldOrder : orderOf phi = f) (Phi : E) :
    let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
    let d := orderOf phi / c
    let rGeom := c - 1
    let psi := phi ^ d
    let B := CyclicLiftQuotientR14.carrier psi L 1
    let M := (normal psi).subgroupOf B
    let b := CyclicLiftQuotientR14.generator psi L 1
    rGeom + 1 = c ∧
      0 < d ∧
      d * (rGeom + 1) = f ∧
      Subgroup.zpowers (QuotientGroup.mk' M b) = ⊤ ∧
      orderOf (QuotientGroup.mk' M b) = rGeom + 1 ∧
      (Phi ^ d) ^ (rGeom + 1) = Phi ^ f ∧
      b ^ (rGeom + 1) = 1 ∧
      CyclicQuotientActionExtension.powerElement M b = 1 := by
  letI : Fintype S := Fintype.ofFinite S
  let c := Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)
  let d := orderOf phi / c
  let rGeom := c - 1
  let psi := phi ^ d
  let B := CyclicLiftQuotientR14.carrier psi L 1
  let M := (normal psi).subgroupOf B
  let b := CyclicLiftQuotientR14.generator psi L 1
  have hp := canonical_period_data phi chi f hFieldOrder
  have hq := EvenSymplecticSelectedQuotientR68.selected_quotient_data phi chi L
  have hpsi : orderOf psi = c := (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.1
  have horder : orderOf (QuotientGroup.mk' M b) = rGeom + 1 :=
    hq.2.trans hp.2.1.symm
  have hreturn : (Phi ^ d) ^ (rGeom + 1) = Phi ^ f := by
    rw [← pow_mul, hp.2.2.2]
  have hb : b ^ (rGeom + 1) = 1 := by
    calc
      b ^ (rGeom + 1) = b ^ c := congrArg (fun k : ℕ => b ^ k) hp.2.1
      _ = b ^ orderOf psi := congrArg (fun k : ℕ => b ^ k) hpsi.symm
      _ = 1 := CyclicLeviPrescribedRepresentationR29.generator_period psi L
  have hpower : CyclicQuotientActionExtension.powerElement M b = 1 := by
    apply Subtype.ext
    change b ^ orderOf (QuotientGroup.mk' M b) = 1
    rw [horder]
    exact hb
  exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2, hq.1, horder, hreturn, hb, hpower⟩

end Feit.EvenSymplecticSelectedReturnR69
