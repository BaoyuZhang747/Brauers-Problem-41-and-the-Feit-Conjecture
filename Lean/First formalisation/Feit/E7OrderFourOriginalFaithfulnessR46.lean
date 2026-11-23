import Feit.E7OrderFourOriginalCensusR46
import Feit.E7A7OriginalCentralFaithfulnessR44

/-! The central assertions in original order-four parts (ii) and (iii).
The same scalar/Jordan source gives positive or negative central sign.
For the negative series, the standard quasisimple normal-subgroup property
is an explicit structural source input; it converts the derived central
faithfulness into whole-group faithfulness. No character kernel or
faithfulness conclusion is an input to the public series theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderFourOriginalFaithfulnessR46
open E7D4OriginalCentralCensusR45 E7OrderFourOriginalLabelsR46
open E7A7OriginalCentralFaithfulnessR44

variable {N : Type} [Group N]

private theorem faithful_from_center (rho : OrdinaryIrreducibleCharacter N)
    (z : Subgroup.center N) (hz : z ≠ 1)
    (hcenter : Function.Injective (rho.representation.comp (Subgroup.center N).subtype))
    (hproperNormal : ∀ K : Subgroup N, K.Normal → K ≠ ⊤ → K ≤ Subgroup.center N) :
    Function.Injective rho.representation := by
  have hproper : rho.representation.ker ≠ ⊤ := by
    intro he
    apply hz
    apply hcenter
    change rho.representation z.val = rho.representation 1
    rw [map_one]
    exact (show z.val ∈ rho.representation.ker by rw [he]; exact Subgroup.mem_top _)
  have hker := hproperNormal rho.representation.ker inferInstance hproper
  apply (MonoidHom.ker_eq_bot_iff rho.representation).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro n hn
  let c : Subgroup.center N := ⟨n, hker hn⟩
  have hc : c = 1 := by
    apply hcenter
    change rho.representation n = rho.representation 1
    rw [map_one]
    exact hn
  exact congrArg (fun x : Subgroup.center N => x.val) hc

/-- The split forty are trivial on the whole original centre. -/
theorem original_split_trivial_center (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (hZ : Nat.card (Subgroup.center N) = 2)
    (split : SignSource N zN SplitLabel component) (ht : split.t = 1) :
    ∀ chi : split.series, chi.val.realization.centralCharacter = 1 := by
  intro chi
  have hratio := split.original_positive ht chi
  apply trivial_center_of_positive chi.val.realization hZ zN hzN
  apply Units.ext
  rw [chi.val.realization.centralCharacter_coe_eq_character_div_degree,
    chi.val.realization_character]
  simpa only [Irr.apply_one, Irr.degree, Units.val_one] using hratio

/-- The twisted twenty are faithful on the whole original group. -/
theorem original_twisted_faithful (zN : Subgroup.center N) (hzN : zN ≠ 1)
    (hZ : Nat.card (Subgroup.center N) = 2)
    (twisted : SignSource N zN TwistedLabel id)
    (v m : ℕ) (hm : Odd m) (hcard : Nat.card twisted.Fscalarˣ = 2 ^ (v + 1) * m)
    (ht : orderOf twisted.t = 2 ^ (v + 2))
    (hproperNormal : ∀ K : Subgroup N, K.Normal → K ≠ ⊤ → K ≤ Subgroup.center N) :
    ∀ chi : twisted.series, Function.Injective chi.val.realization.representation := by
  intro chi
  have hratio := twisted.original_negative v m hm hcard ht chi
  have hvalue : chi.val.realization.centralCharacter zN = -1 := by
    apply Units.ext
    rw [chi.val.realization.centralCharacter_coe_eq_character_div_degree,
      chi.val.realization_character]
    simpa only [Irr.apply_one, Irr.degree, Units.coe_neg_one] using hratio
  exact faithful_from_center chi.val.realization zN hzN
    (faithful_center_of_negative chi.val.realization hZ zN hzN hvalue) hproperNormal

end Feit.E7OrderFourOriginalFaithfulnessR46
