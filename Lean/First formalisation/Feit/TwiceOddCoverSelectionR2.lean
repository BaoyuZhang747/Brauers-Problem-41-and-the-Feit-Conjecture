import Feit.TwiceOddSourceSelectionR2
import Feit.TwiceOddSylowCoverR2
import Feit.TwiceOddNormalCharacterR2

/-! The rational degree-two constituent selected inside the actual operator
cover. The subgroup action, stability, character invariance, normal centre
and original degree are derived from that cover. A single chosen constituent
is exposed before any later Brauer realizations depending on it. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddCoverSelectionR2
open TwiceOddOperatorCoverR2 TwiceOddSylowCoverR2 TwiceOddNormalCharacterR2
open TwiceOddRestrictionScalarsR2 TwiceOddRestrictionDegreesR2 TwiceOddSourceSelectionR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

/-- The literal action by conjugation of the actual chosen ambient Sylow subgroup. -/
def sourceSelectionAction : (sylow χ R hχ hfaithful B) →*
    MulAut (normal χ R hχ hfaithful B) :=
  (conjugationAction (normal χ R hχ hfaithful B)).domRestrict
    (sylow χ R hχ hfaithful B).toSubgroup

theorem sourceSelectionStable :
    ∀ q : sylow χ R hχ hfaithful B,
    ∀ n ∈ (normalSylow χ R hχ hfaithful B).toSubgroup,
      sourceSelectionAction χ R hχ hfaithful B q n ∈
        (normalSylow χ R hχ hfaithful B).toSubgroup := by
  intro q n hn
  change q.val * n.val * q.val⁻¹ ∈ (sylow χ R hχ hfaithful B).toSubgroup
  exact (sylow χ R hχ hfaithful B).toSubgroup.mul_mem
    ((sylow χ R hχ hfaithful B).toSubgroup.mul_mem q.property hn)
    ((sylow χ R hχ hfaithful B).toSubgroup.inv_mem q.property)

theorem sourceSelectionInvariant (q : sylow χ R hχ hfaithful B)
    (n : normal χ R hχ hfaithful B) :
    normalCharacter χ R hχ hfaithful B (sourceSelectionAction χ R hχ hfaithful B q n) =
      normalCharacter χ R hχ hfaithful B n :=
  normalCharacter_invariant χ R hχ hfaithful B q.val n

theorem normal_center_card (hZ : Nat.card (Subgroup.center T) = 2) :
    Nat.card (Subgroup.center (normal χ R hχ hfaithful B)) = 2 := by
  rw [← Nat.card_congr (Subgroup.centerCongr (normalEquiv χ R hχ hfaithful B)).toEquiv]
  exact hZ

theorem normal_degree (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) :
    (normalCharacter χ R hχ hfaithful B).degree = 2 * s := by
  have he := hχ 1
  rw [Representation.char_one, Irr.apply_one] at he
  have hdim : χ.degree = Module.finrank ℂ V := by exact_mod_cast he.symm
  rw [normalCharacter_degree, hdim, hd]

theorem exists_normal_central_nonidentity (hZ : Nat.card (Subgroup.center T) = 2) :
    ∃ z : Subgroup.center (normal χ R hχ hfaithful B), z ≠ 1 := by
  let : Nontrivial (Subgroup.center (normal χ R hχ hfaithful B)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [normal_center_card χ R hχ hfaithful B hZ]; omega)
  exact exists_ne 1

variable (hdegree : OrdinaryDegreeDividesOrderInput)
    (hBrauer : BrauerRealisationInput (normalSylow χ R hχ hfaithful B))
    (hrational : χ.field = ⊥) (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s)

include hdegree hBrauer hrational hZ s hd hs in
/-- All selection hypotheses are discharged in the actual operator cover. -/
theorem exists_selected :
    ∃ ψ : Irr (normalSylow χ R hχ hfaithful B),
      ψ ∈ (restrictionVirtual (normalSylow χ R hχ hfaithful B).toSubgroup
        (normalCharacter χ R hχ hfaithful B)).support ∧
      ψ.degree = 2 ∧ ψ.field = ⊥ ∧
      (∀ q x, ψ (restrictedAction (normalSylow χ R hχ hfaithful B).toSubgroup
        (sourceSelectionAction χ R hχ hfaithful B)
        (sourceSelectionStable χ R hχ hfaithful B) q x) = ψ x) ∧
      Odd (Module.finrank ℂ (Representation.IntertwiningMap ψ.realization.representation
        (restriction (normalSylow χ R hχ hfaithful B).toSubgroup
          (normalCharacter χ R hχ hfaithful B)))) := by
  obtain ⟨z, hz⟩ := exists_normal_central_nonidentity χ R hχ hfaithful B hZ
  obtain ⟨ψ, hψ, hdψ, hrψ, hiψ, hoψ, _⟩ :=
    exists_sylow_constituent hdegree (normalSylow χ R hχ hfaithful B) hBrauer
      (normalCharacter χ R hχ hfaithful B) (sourceSelectionAction χ R hχ hfaithful B)
      (sourceSelectionStable χ R hχ hfaithful B)
      (sourceSelectionInvariant χ R hχ hfaithful B)
      (sylow χ R hχ hfaithful B).isPGroup'
      (by rw [normalCharacter_field]; exact hrational)
      (normalCharacter_realization_faithful χ R hχ hfaithful B)
      (normal_center_card χ R hχ hfaithful B hZ) z hz s hs
      (normal_degree χ R hχ hfaithful B s hd)
  exact ⟨ψ, hψ, hdψ, hrψ, hiψ, hoψ⟩

/-- One fixed actual constituent, constructed before its later realization inputs. -/
def selected : Irr (normalSylow χ R hχ hfaithful B) :=
  (exists_selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).choose

theorem selected_spec :
    let ψ := selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs
    ψ ∈ (restrictionVirtual (normalSylow χ R hχ hfaithful B).toSubgroup
      (normalCharacter χ R hχ hfaithful B)).support ∧
    ψ.degree = 2 ∧ ψ.field = ⊥ ∧
    (∀ q x, ψ (restrictedAction (normalSylow χ R hχ hfaithful B).toSubgroup
      (sourceSelectionAction χ R hχ hfaithful B)
      (sourceSelectionStable χ R hχ hfaithful B) q x) = ψ x) ∧
    Odd (Module.finrank ℂ (Representation.IntertwiningMap ψ.realization.representation
      (restriction (normalSylow χ R hχ hfaithful B).toSubgroup
        (normalCharacter χ R hχ hfaithful B)))) :=
  (exists_selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).choose_spec

theorem selected_degree :
    (selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).degree = 2 :=
  (selected_spec χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).2.1

theorem selected_field :
    (selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).field = ⊥ :=
  (selected_spec χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).2.2.1

theorem selected_invariant (q : sylow χ R hχ hfaithful B)
    (x : normalSylow χ R hχ hfaithful B) :
    selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs
      (restrictedAction (normalSylow χ R hχ hfaithful B).toSubgroup
        (sourceSelectionAction χ R hχ hfaithful B)
        (sourceSelectionStable χ R hχ hfaithful B) q x) =
      selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs x :=
  (selected_spec χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).2.2.2.1 q x

theorem selected_odd_multiplicity :
    Odd (Module.finrank ℂ (Representation.IntertwiningMap
      (selected χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).realization.representation
      (restriction (normalSylow χ R hχ hfaithful B).toSubgroup
        (normalCharacter χ R hχ hfaithful B)))) :=
  (selected_spec χ R hχ hfaithful B hdegree hBrauer hrational hZ s hd hs).2.2.2.2

end Feit.TwiceOddCoverSelectionR2
