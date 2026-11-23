import Feit.FaithfulInvariantOperatorGroupR2
import Feit.SylowSupplementR2

/-! The literal inverse image of a prescribed subgroup of Out(T), inside
the finite determinant-one operator group. Surjectivity of the action and
the quotient by inner automorphisms are proved from the constructed group,
not supplied as cover data. -/

noncomputable section
namespace Feit.CentralDefectOuterPreimageR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

abbrev automorphisms := B.comap (outerAutomorphismMap T)
abbrev inner : Subgroup (automorphisms B) := (innerAutomorphisms T).subgroupOf (automorphisms B)

omit [Finite T] [Group.IsPerfect T] in
theorem inner_le_automorphisms : innerAutomorphisms T ≤ automorphisms B := by
  intro a ha
  change outerAutomorphismMap T a ∈ B
  have he : outerAutomorphismMap T a = 1 :=
    (QuotientGroup.eq_one_iff a).mpr ha
  rw [he]
  exact B.one_mem

omit [Finite T] [Group.IsPerfect T] in
theorem automorphisms_le_stabilizer
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T)) :
    automorphisms B ≤ SelectorStabilizerGeometryR2.automorphisms χ := by
  have h := Subgroup.comap_mono (f := outerAutomorphismMap T) hB
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_of_le_left (SelectorStabilizerGeometryR2.inner_le_automorphisms χ)] at h
  exact h

abbrev operatorPreimage : Subgroup (FaithfulInvariantOperatorGroupR2.Operators χ R hχ) :=
  (automorphisms B).comap (FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful)

abbrev E0 := operatorPreimage χ R hχ hfaithful B

theorem normal_le_operatorPreimage :
    FaithfulInvariantOperatorGroupR2.normal χ R hχ ≤ operatorPreimage χ R hχ hfaithful B := by
  rintro x ⟨t, rfl⟩
  change FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful
    (FaithfulInvariantOperatorGroupR2.embedding χ R hχ t) ∈ automorphisms B
  rw [FaithfulInvariantOperatorGroupR2.action_embedding]
  exact inner_le_automorphisms B ⟨t, rfl⟩

def embedding : T →* E0 χ R hχ hfaithful B :=
  (FaithfulInvariantOperatorGroupR2.embedding χ R hχ).codRestrict
    (operatorPreimage χ R hχ hfaithful B)
    (fun t => normal_le_operatorPreimage χ R hχ hfaithful B ⟨t, rfl⟩)

theorem embedding_injective : Function.Injective (embedding χ R hχ hfaithful B) := by
  intro t u h
  exact FaithfulInvariantOperatorGroupR2.embedding_injective χ R hχ hfaithful
    (congrArg Subtype.val h)

abbrev normal : Subgroup (E0 χ R hχ hfaithful B) :=
  (FaithfulInvariantOperatorGroupR2.normal χ R hχ).subgroupOf
    (operatorPreimage χ R hχ hfaithful B)

theorem normal_eq_range : normal χ R hχ hfaithful B = (embedding χ R hχ hfaithful B).range := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

def normalEquiv : T ≃* normal χ R hχ hfaithful B :=
  (MonoidHom.ofInjective (embedding_injective χ R hχ hfaithful B)).trans
    (MulEquiv.subgroupCongr (normal_eq_range χ R hχ hfaithful B).symm)

@[simp] theorem normalEquiv_val (t : T) :
    (normalEquiv χ R hχ hfaithful B t).val = embedding χ R hχ hfaithful B t := rfl

def action : E0 χ R hχ hfaithful B →* automorphisms B :=
  (FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful).restrict (fun _ hx => hx)

@[simp] theorem action_embedding (t : T) :
    (action χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) : MulAut T) =
      MulAut.conj t := FaithfulInvariantOperatorGroupR2.action_embedding χ R hχ hfaithful t

theorem action_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T)) :
    Function.Surjective (action χ R hχ hfaithful B) := by
  intro a
  have ha := automorphisms_le_stabilizer χ B hB a.property
  rw [← FaithfulInvariantOperatorGroupR2.action_range χ R hχ hfaithful] at ha
  obtain ⟨g, hg⟩ := ha
  refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
  change FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful g ∈ automorphisms B
  rw [hg]
  exact a.property

theorem normal_map_action :
    (normal χ R hχ hfaithful B).map (action χ R hχ hfaithful B) = inner B := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [normal_eq_range] at hg
    obtain ⟨t, rfl⟩ := hg
    change (action χ R hχ hfaithful B (embedding χ R hχ hfaithful B t) : MulAut T) ∈
      innerAutomorphisms T
    rw [action_embedding]
    exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    refine ⟨embedding χ R hχ hfaithful B t, ⟨t, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [action_embedding]
    exact ht

def outerProjection : automorphisms B →* B where
  toFun a := ⟨outerAutomorphismMap T a.val, a.property⟩
  map_one' := Subtype.ext (map_one (outerAutomorphismMap T))
  map_mul' a b := Subtype.ext (map_mul (outerAutomorphismMap T) a.val b.val)

omit [Finite T] [Group.IsPerfect T] in
theorem outerProjection_surjective : Function.Surjective (outerProjection B) := by
  intro b
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (innerAutomorphisms T) b.val
  refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
  change outerAutomorphismMap T a ∈ B
  rw [ha]
  exact b.property

omit [Finite T] [Group.IsPerfect T] in
theorem outerProjection_ker : (outerProjection B).ker = inner B := by
  ext a
  change (outerProjection B a = 1) ↔ a.val ∈ innerAutomorphisms T
  rw [Subtype.ext_iff]
  exact @QuotientGroup.eq_one_iff (MulAut T) _ (innerAutomorphisms T) _ a.val

def outerQuotientEquiv : automorphisms B ⧸ inner B ≃* B :=
  QuotientGroup.liftEquiv _ (outerProjection_surjective B) (outerProjection_ker B).symm

omit [Finite T] [Group.IsPerfect T] in
theorem outerQuotient_isPGroup (p : ℕ) (hB : IsPGroup p B) :
    IsPGroup p (automorphisms B ⧸ inner B) :=
  hB.of_equiv (outerQuotientEquiv B).symm

end Feit.CentralDefectOuterPreimageR2
