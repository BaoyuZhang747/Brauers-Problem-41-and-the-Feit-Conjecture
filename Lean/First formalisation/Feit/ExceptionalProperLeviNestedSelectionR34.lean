import Feit.CyclicCharacterStabilizerR12

/-! The original series stabilizer selects the first positive field power.
An equivariant actual rational-series label puts the SAME character's
stabilizer inside it. Nested canonical positive powers then agree literally
with the full outer character-stabilizer power used by the finite endpoint.
The original label/action and its published covariance remain source inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.ExceptionalProperLeviNestedSelectionR34

variable {S : Type} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S)
variable {I : Type*} [MulAction (Subgroup.zpowers phi) I]
  (label : Irr S → I)
  (hlabel : ∀ (g : Subgroup.zpowers phi) (psi : Irr S),
    label (Irr.automorphism g.val psi) = g • label psi)

include hlabel

/-- A fixed character lies in its same rational-series block. -/
theorem character_le_series :
    CyclicCharacterStabilizerR12.stabilizer phi chi ≤
      MulAction.stabilizer (Subgroup.zpowers phi) (label chi) := by
  intro g hg
  change g • label chi = label chi
  rw [← hlabel g chi]
  exact congrArg label hg

/-- The nested positive power is exactly the canonical full-outer power. -/
theorem nested_selected_data :
    let Es := MulAction.stabilizer (Subgroup.zpowers phi) (label chi)
    let Ec := CyclicCharacterStabilizerR12.stabilizer phi chi
    Nat.card Ec ∣ Nat.card Es ∧
      0 < Nat.card Es / Nat.card Ec ∧
      (orderOf phi / Nat.card Es) * (Nat.card Es / Nat.card Ec) =
        orderOf phi / Nat.card Ec ∧
      (phi ^ (orderOf phi / Nat.card Es)) ^ (Nat.card Es / Nat.card Ec) =
        phi ^ (orderOf phi / Nat.card Ec) := by
  letI : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) DFunLike.coe_injective
  let Es := MulAction.stabilizer (Subgroup.zpowers phi) (label chi)
  let Ec := CyclicCharacterStabilizerR12.stabilizer phi chi
  change Nat.card Ec ∣ Nat.card Es ∧ _
  have hdiv : Nat.card Ec ∣ Nat.card Es :=
    Subgroup.card_dvd_of_le (character_le_series phi chi label hlabel)
  have houter : Nat.card Es ∣ orderOf phi := by
    simpa only [Nat.card_zpowers] using Subgroup.card_subgroup_dvd_card Es
  have hpos : 0 < Nat.card Es / Nat.card Ec :=
    Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdiv) Nat.card_pos
  have hmul : (orderOf phi / Nat.card Es) *
      (Nat.card Es / Nat.card Ec) * Nat.card Ec = orderOf phi := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel hdiv, Nat.div_mul_cancel houter]
  have hstep : (orderOf phi / Nat.card Es) * (Nat.card Es / Nat.card Ec) =
      orderOf phi / Nat.card Ec := by
    calc
      _ = ((orderOf phi / Nat.card Es) * (Nat.card Es / Nat.card Ec) *
          Nat.card Ec) / Nat.card Ec := (Nat.mul_div_cancel _ Nat.card_pos).symm
      _ = _ := congrArg (fun n => n / Nat.card Ec) hmul
  refine ⟨hdiv, hpos, hstep, ?_⟩
  rw [← pow_mul, hstep]

/-- The normalized original Levi is stable under the endpoint's exact power. -/
theorem selected_range_stable (L : Subgroup S)
    (hL : ∀ n : ℕ, L.map
      ((phi ^ (orderOf phi / Nat.card
        (MulAction.stabilizer (Subgroup.zpowers phi) (label chi)))) ^ n).toMonoidHom = L) :
    L.map (phi ^ (orderOf phi / Nat.card
      (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom = L := by
  have hp := (nested_selected_data phi chi label hlabel).2.2.2
  rw [← hp]
  exact hL _

end Feit.ExceptionalProperLeviNestedSelectionR34
