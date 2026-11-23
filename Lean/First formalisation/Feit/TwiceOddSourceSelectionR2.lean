import Feit.TwiceOddRestrictionDegreesR2
import Feit.TwiceOddJointSelectionR2
import Feit.TwiceOddSylowTransferR2

/-! Selection from the actual restriction of the original ordinary character.
Rationality, domain stability and the odd degree-two weight are derived from
the original character, and transfer supplies the actual Sylow commutator
membership. The same selected character retains the genuine Hom multiplicity,
the central value minus two, rationality and the complete prescribed action. -/

noncomputable section
namespace Feit.TwiceOddSourceSelectionR2
open TwiceOddRestrictionScalarsR2 TwiceOddRestrictionDegreesR2

section Action
variable {G Q : Type*} [Group G] [Group Q]
    (S : Subgroup G) (a : Q →* MulAut G)
    (hstable : ∀ q : Q, ∀ g ∈ S, a q g ∈ S)

/-- Restriction of an actual ambient automorphism action to its stable subgroup. -/
def restrictedAction : Q →* MulAut S where
  toFun q := {
    toFun := fun x => ⟨a q x.val, hstable q x.val x.property⟩
    invFun := fun x => ⟨a q⁻¹ x.val, hstable q⁻¹ x.val x.property⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp)
    map_mul' := fun x y => Subtype.ext (map_mul (a q) x.val y.val) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change a 1 x.val = x.val
    simp
  map_mul' := by
    intro q r
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change a (q * r) x.val = a q (a r x.val)
    simp

@[simp] theorem restrictedAction_coe (q : Q) (x : S) :
    (restrictedAction S a hstable q x : G) = a q x.val := rfl

end Action

variable {G : Type} [Group G] [Finite G] (S : Subgroup G) (ρ : Irr G)

/-- Rationality is inherited by the constructed actual restriction character. -/
theorem restrictionVirtual_rational (hrational : ρ.field = ⊥) :
    VirtualCharacter.RationalValuesR2 (restrictionVirtual S ρ) := by
  intro x
  rw [restrictionVirtual_values]
  have hx : ρ x.val ∈ (⊥ : IntermediateField ℚ ℂ) :=
    hrational ▸ mem_characterField ρ x.val
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hx
  exact ⟨r, hr.symm⟩

theorem restrictionVirtual_fixed {Q : Type*} [Group Q]
    (a : Q →* MulAut G) (hstable : ∀ q : Q, ∀ g ∈ S, a q g ∈ S)
    (hinvariant : ∀ q g, ρ (a q g) = ρ g) (q : Q) (x : S) :
    VirtualCharacter.character (restrictionVirtual S ρ)
        (restrictedAction S a hstable q x) =
      VirtualCharacter.character (restrictionVirtual S ρ) x := by
  rw [restrictionVirtual_values, restrictionVirtual_values]
  exact hinvariant q x.val

/-- The selected constituent of the original restriction simultaneously has
all source properties; no expansion, parity or selected-character data are supplied. -/
theorem exists_constituent_of_derived
    (hdegree : OrdinaryDegreeDividesOrderInput) (hBrauer : BrauerRealisationInput S)
    {Q : Type*} [Group Q] (a : Q →* MulAut G)
    (hstable : ∀ q : Q, ∀ g ∈ S, a q g ∈ S)
    (hinvariant : ∀ q g, ρ (a q g) = ρ g)
    (hQ : IsPGroup 2 Q) (hS : IsPGroup 2 S)
    (hrational : ρ.field = ⊥)
    (hfaithful : Function.Injective ρ.realization.representation)
    (hcenter : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) (hz : z ≠ 1) (hzS : z.val ∈ S)
    (hderived : (⟨z.val, hzS⟩ : S) ∈ commutator S)
    (s : ℕ) (hs : Odd s) (hsize : ρ.degree = 2 * s) :
    ∃ ψ : Irr S, ψ ∈ (restrictionVirtual S ρ).support ∧
      ψ.degree = 2 ∧ ψ.field = ⊥ ∧
      (∀ q x, ψ (restrictedAction S a hstable q x) = ψ x) ∧
      Odd (Module.finrank ℂ (Representation.IntertwiningMap
        ψ.realization.representation (restriction S ρ))) ∧
      ψ ⟨z.val, hzS⟩ = (-2 : ℂ) := by
  have hodd := faithful_restriction_degree_two_multiplicity_odd
    hdegree S ρ hfaithful hcenter z hz hzS hderived hS s hs hsize
  obtain ⟨ψ, hψ, hψdegree, hψodd, hψrat, hψfixed⟩ :=
    TwiceOddJointSelectionR2.exists_rational_fixed_degree_two
      hBrauer (restrictedAction S a hstable) hS hQ (restrictionVirtual S ρ)
      (restrictionVirtual_rational S ρ hrational)
      (restrictionVirtual_fixed S ρ a hstable hinvariant) hodd
  refine ⟨ψ, hψ, hψdegree, hψrat, hψfixed, ?_, ?_⟩
  · change Odd (multiplicity (restriction S ρ) ψ) at hψodd
    rwa [multiplicity_eq_hom_finrank] at hψodd
  · have he := constituent_scalar_value (restriction S ρ) ψ
      (Finsupp.mem_support_iff.mp hψ) ⟨z.val, hzS⟩ (-1)
      (faithful_restriction_sign S ρ hfaithful hcenter z hz hzS)
    simpa only [hψdegree, Nat.cast_ofNat, neg_one_mul] using he

end Feit.TwiceOddSourceSelectionR2

namespace Feit.TwiceOddSourceSelectionR2
open TwiceOddRestrictionScalarsR2 TwiceOddRestrictionDegreesR2 TwiceOddSylowTransferR2

variable {G : Type} [Group G] [Finite G] [Group.IsPerfect G]

/-- Source Sylow form. Actual transfer derives the central commutator
membership before selecting the same rational degree-two constituent. -/
theorem exists_sylow_constituent
    (hdegree : OrdinaryDegreeDividesOrderInput) (P : Sylow 2 G)
    (hBrauer : BrauerRealisationInput P) (ρ : Irr G)
    {Q : Type*} [Group Q] (a : Q →* MulAut G)
    (hstable : ∀ q : Q, ∀ g ∈ (P : Subgroup G), a q g ∈ (P : Subgroup G))
    (hinvariant : ∀ q g, ρ (a q g) = ρ g) (hQ : IsPGroup 2 Q)
    (hrational : ρ.field = ⊥)
    (hfaithful : Function.Injective ρ.realization.representation)
    (hcenter : Nat.card (Subgroup.center G) = 2)
    (z : Subgroup.center G) (hz : z ≠ 1)
    (s : ℕ) (hs : Odd s) (hsize : ρ.degree = 2 * s) :
    ∃ ψ : Irr P, ψ ∈ (restrictionVirtual (P : Subgroup G) ρ).support ∧
      ψ.degree = 2 ∧ ψ.field = ⊥ ∧
      (∀ q x, ψ (restrictedAction (P : Subgroup G) a hstable q x) = ψ x) ∧
      Odd (Module.finrank ℂ (Representation.IntertwiningMap
        ψ.realization.representation (restriction (P : Subgroup G) ρ))) ∧
      ψ ⟨z.val, center_le_sylow P hcenter z.property⟩ = (-2 : ℂ) := by
  obtain ⟨hzP, hderived⟩ :=
    source_central_mem_sylow_commutator P hcenter z.val z.property
  exact exists_constituent_of_derived (P : Subgroup G) ρ hdegree hBrauer a
    hstable hinvariant hQ P.isPGroup' hrational hfaithful hcenter z hz hzP
    hderived s hs hsize

end Feit.TwiceOddSourceSelectionR2
