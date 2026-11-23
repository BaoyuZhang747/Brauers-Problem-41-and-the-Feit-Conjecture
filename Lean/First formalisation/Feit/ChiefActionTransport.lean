import Feit.ChiefFactorStructure
import Feit.CenterQuotientAutomorphisms
import Feit.OuterActions

/-! # Transporting actual chief-factor actions

These lemmas transfer invariant-subgroup minimality through actual quotient
actions and discard a factor that acts trivially. They contain no transitivity
or source-condition conclusion among their hypotheses.
-/

noncomputable section
namespace Feit.ChiefActionTransport
open ChiefFactorStructure

variable {G A Q P : Type*} [Group G] [Group A] [Group Q] [Group P]

theorem isActionSimple_of_action_lifts (a : G →* MulAut Q) (b : A →* MulAut Q)
    (hmin : IsActionSimple a) (hlift : ∀ g, ∃ x, b x = a g) : IsActionSimple b := by
  intro K hK
  apply hmin K
  intro g q hq
  obtain ⟨x, hx⟩ := hlift g
  rw [← hx]
  exact hK x q hq

theorem isActionSimple_of_equivariant_quotient
    (a : G →* MulAut Q) (b : A →* MulAut P) (φ : P →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.center P)
    (hmin : IsActionSimple a)
    (hlift : ∀ g, ∃ x, ∀ p, φ (b x p) = a g (φ p)) :
    IsActionSimple ((CenterQuotientAutomorphisms.automorphismHom φ hφ hker).comp b) := by
  apply isActionSimple_of_action_lifts a _ hmin
  intro g
  obtain ⟨x, hx⟩ := hlift g
  refine ⟨x, ?_⟩
  ext q
  obtain ⟨p, rfl⟩ := hφ q
  exact (CenterQuotientAutomorphisms.automorphismHom_projection φ hφ hker (b x) p).trans (hx p)

theorem isActionSimple_restrict_factor (V Z : Subgroup A) [Z.Normal]
    (hcover : V ⊔ Z = ⊤) (b : A →* MulAut Q)
    (hZ : ∀ z : Z, b z = 1) (hmin : IsActionSimple b) :
    IsActionSimple (b.comp V.subtype) := by
  intro K hK
  apply hmin K
  intro a q hq
  have ha : a ∈ V ⊔ Z := hcover.symm ▸ Subgroup.mem_top a
  obtain ⟨v, hv, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  rw [map_mul, hZ ⟨z, hz⟩, mul_one]
  exact hK ⟨v, hv⟩ q hq

/-- The ambient conjugation action on N, transported to the identical
normal subgroup considered inside V. -/
def insideAction (N V : Subgroup A) [N.Normal] (hNV : N ≤ V) :
    A →* MulAut (N.subgroupOf V) :=
  (MulAut.congr (Subgroup.subgroupOfEquivOfLe hNV).symm).toMonoidHom.comp
    (conjugationAction N)

@[simp] theorem insideAction_coe (N V : Subgroup A) [N.Normal] (hNV : N ≤ V)
    (a : A) (n : N.subgroupOf V) :
    ((insideAction N V hNV a n : V) : A) = a * (n : V) * a⁻¹ := rfl

theorem insideAction_on_V (N V : Subgroup A) [N.Normal] (hNV : N ≤ V) (v : V) :
    insideAction N V hNV v = conjugationAction (N.subgroupOf V) v := by
  ext n
  rfl

theorem insideAction_trivial_of_centralizes (N V Z : Subgroup A) [N.Normal]
    (hNV : N ≤ V) (hZ : Z ≤ Subgroup.centralizer (N : Set A)) (z : Z) :
    insideAction N V hNV z = 1 := by
  ext n
  change (z : A) * (n : V) * (z : A)⁻¹ = (n : V)
  have hcomm := hZ z.property (n : V) n.property
  rw [← hcomm, mul_inv_cancel_right]

end Feit.ChiefActionTransport
