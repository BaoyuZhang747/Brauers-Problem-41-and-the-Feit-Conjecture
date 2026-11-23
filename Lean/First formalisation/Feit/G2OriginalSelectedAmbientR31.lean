import Feit.CyclicSquareAmbientR19
import Feit.CyclicCharacterStabilizerR12
import Feit.G2OriginalIsolatedOddR29

/-! The canonical character stabilizer ambient is a literal subgroup of the
original full cyclic ambient. Its faithful action and actual inertia image
are inherited from the same automorphism recognition. No inertia equality,
quotient return, or replacement cyclic action is supplied as an input. -/
noncomputable section
namespace Feit.G2OriginalSelectedAmbientR31
open CyclicAutomorphismAmbient

section Inclusion
variable {G : Type*} [Group G] (phi : MulAut G) (d : ℕ)

def automorphismInclusion : Subgroup.zpowers (phi ^ d) →* Subgroup.zpowers phi :=
  Subgroup.inclusion
    (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers phi d))

def inclusion : Ambient (phi ^ d) →* Ambient phi :=
  SemidirectProduct.map (MonoidHom.id G) (automorphismInclusion phi d)
    (fun _ => rfl)

theorem inclusion_injective : Function.Injective (inclusion phi d) := by
  intro a b h
  apply SemidirectProduct.ext
  · exact congrArg (fun x : Ambient phi => x.left) h
  · apply Subtype.ext
    exact congrArg (fun x : Ambient phi => (x.right : MulAut G)) h

@[simp] theorem inclusion_inl (g : G) :
    inclusion phi d (SemidirectProduct.inl g) = SemidirectProduct.inl g := by
  exact SemidirectProduct.map_inl _ _ _ g

def powerSubgroup : Subgroup (Ambient phi) := (inclusion phi d).range

theorem mem_powerSubgroup (a : Ambient phi) :
    a ∈ powerSubgroup phi d ↔ (a.right : MulAut G) ∈ Subgroup.zpowers (phi ^ d) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.right.property
  · intro h
    refine ⟨⟨a.left, ⟨(a.right : MulAut G), h⟩⟩, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · apply Subtype.ext
      rfl

theorem action_power [Fintype G] :
    CyclicLiftSourceTransportR14.action (phi ^ d) =
      (CyclicLiftSourceTransportR14.action phi).comp (inclusion phi d) := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro g
  rw [MonoidHom.comp_apply, CyclicLiftSourceTransportR14.action_apply,
    CyclicLiftSourceTransportR14.action_apply]
  rfl

end Inclusion

variable {T : Type} [Group T] [Fintype T] (phi : MulAut T) (f : ℕ)
  (A : G2OriginalIsolatedOddR29.FieldRecognition phi f)

theorem character_value_outer (chi : Irr T) (x : Ambient phi) (g : T) :
    chi (A.equivalence x g) = chi (x.right.val g) := by
  change chi (A.equivalence.toMonoidHom x g) = chi (x.right.val g)
  rw [← G2OriginalIsolatedOddR29.action_eq phi f A,
    CyclicLiftSourceTransportR14.action_apply, Irr.apply_conj]

include A in
theorem centralizer_eq_bot (d : ℕ) :
    Subgroup.centralizer (normal (phi ^ d) : Set (Ambient (phi ^ d))) = ⊥ := by
  have hf : Function.Injective (CyclicLiftSourceTransportR14.action (phi ^ d)) := by
    rw [action_power, G2OriginalIsolatedOddR29.action_eq phi f A]
    exact A.equivalence.injective.comp (inclusion_injective phi d)
  calc
    Subgroup.centralizer (normal (phi ^ d) : Set (Ambient (phi ^ d))) =
        (conjugationAction (normal (phi ^ d))).ker := (conjugationAction_ker _).symm
    _ = (CyclicLiftSourceTransportR14.action (phi ^ d)).ker :=
      (MonoidHom.ker_mulEquiv_comp (conjugationAction (normal (phi ^ d)))
        (MulAut.congr (normalEquiv (phi ^ d)).symm)).symm
    _ = ⊥ := MonoidHom.ker_eq_bot _ hf

variable (chi : Irr T)
local notation "d" => orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)

theorem selected_positive : 0 < d :=
  (CyclicCharacterStabilizerR12.selected_data phi chi).1

theorem selected_fixed : Irr.automorphism (phi ^ d) chi = chi :=
  (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.2

theorem fixed_iff_selected (x : Ambient phi) :
    (∀ g, chi (A.equivalence x g) = chi g) ↔ x ∈ powerSubgroup phi d := by
  have heq := (CyclicCharacterStabilizerR12.selected_data phi chi).2.1
  rw [CyclicCharacterStabilizerR12.stabilizer_image] at heq
  rw [mem_powerSubgroup, ← heq]
  change (∀ g, chi (A.equivalence x g) = chi g) ↔
    x.right.val ∈ Subgroup.zpowers phi ∧ Irr.automorphism x.right.val chi = chi
  constructor
  · intro hx
    refine ⟨x.right.property, (Irr.automorphism_eq_self_iff _ chi).mpr ?_⟩
    intro g
    exact (character_value_outer phi f A chi x g).symm.trans
      (hx g)
  · rintro ⟨_, hx⟩ g
    exact (character_value_outer phi f A chi x g).trans
      ((Irr.automorphism_eq_self_iff _ chi).mp hx g)

theorem selected_stabilizer :
    characterStabilizer chi = (powerSubgroup phi d).map A.equivalence.toMonoidHom := by
  ext a
  obtain ⟨x, rfl⟩ := A.equivalence.surjective a
  change (∀ g, chi (A.equivalence x g) = chi g) ↔ _
  rw [fixed_iff_selected phi f A chi x]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (A.equivalence.injective he) ▸ hy

include A in
theorem selected_action_image :
    (conjugationImage (normal (phi ^ d))).map
      (MulAut.congr (normalEquiv (phi ^ d)).symm).toMonoidHom =
        characterStabilizer chi := by
  rw [← MonoidHom.range_comp]
  change (CyclicLiftSourceTransportR14.action (phi ^ d)).range = _
  rw [action_power, G2OriginalIsolatedOddR29.action_eq phi f A,
    MonoidHom.range_comp, selected_stabilizer phi f A chi]
  rfl

end Feit.G2OriginalSelectedAmbientR31
