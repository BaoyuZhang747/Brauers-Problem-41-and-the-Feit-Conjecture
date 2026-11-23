import Feit.TypeASourceTransportR43

/-!
# Transporting the prescribed-B source condition between cover models

The exceptional type-A cases A3/A5/A6/A7 provide the source condition for
each prescribed nilpotent outer subgroup.  They do not uniformly provide a
full character-stabilizer witness.  This file transports the actual outer
subgroup, its nilpotence, the prescribed character and the entire matched
realization across a group isomorphism.  It proves the original cover-model
connection without strengthening an exceptional input.
-/

noncomputable section
namespace Feit.TypeAPrescribedSourceEquivR43

universe u
variable {T U : Type u} [Group T] [Group U]

/-- Group isomorphisms take each actual inner automorphism to the
corresponding inner automorphism, not merely to an abstract inner group. -/
theorem congr_conj (e : T ≃* U) (t : T) :
    MulAut.congr e (MulAut.conj t) = MulAut.conj (e t) := by
  ext x
  simp [MulAut.congr, MulAut.conj_apply]

theorem inner_map (e : T ≃* U) :
    (innerAutomorphisms T).map (MulAut.congr e).toMonoidHom =
      innerAutomorphisms U := by
  ext a
  constructor
  · rintro ⟨b, ⟨t, rfl⟩, rfl⟩
    exact ⟨e t, (congr_conj e t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨MulAut.conj (e.symm t), ⟨e.symm t, rfl⟩, ?_⟩
    simpa using congr_conj e (e.symm t)

/-- The actual induced isomorphism of outer automorphism groups. -/
def outerEquiv (e : T ≃* U) :
    (MulAut T ⧸ innerAutomorphisms T) ≃*
      (MulAut U ⧸ innerAutomorphisms U) :=
  QuotientGroup.congr (innerAutomorphisms T) (innerAutomorphisms U)
    (MulAut.congr e) (inner_map e)

@[simp] theorem outerEquiv_projection (e : T ≃* U) (a : MulAut T) :
    outerEquiv e (outerAutomorphismMap T a) =
      outerAutomorphismMap U (MulAut.congr e a) := rfl

/-- The transported subgroup is precisely the inverse image of the
prescribed subgroup, with an explicit group isomorphism preserving
nilpotence. -/
def outerSubgroupEquiv (e : T ≃* U)
    (B : Subgroup (MulAut U ⧸ innerAutomorphisms U)) :
    B.comap (outerEquiv e).toMonoidHom ≃* B where
  toFun b := ⟨outerEquiv e b, b.property⟩
  invFun b := ⟨(outerEquiv e).symm b, by
    change outerEquiv e ((outerEquiv e).symm b) ∈ B
    simpa using b.property⟩
  left_inv b := by apply Subtype.ext; exact (outerEquiv e).symm_apply_apply b
  right_inv b := by apply Subtype.ext; exact (outerEquiv e).apply_symm_apply b
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (outerEquiv e) (a : MulAut T ⧸ innerAutomorphisms T)
      (b : MulAut T ⧸ innerAutomorphisms T)

/-- The full automorphism preimages are transported exactly.  No selected
lift subgroup is substituted for the full preimage. -/
theorem full_preimage_map (e : T ≃* U)
    (B : Subgroup (MulAut U ⧸ innerAutomorphisms U)) :
    ((B.comap (outerEquiv e).toMonoidHom).comap (outerAutomorphismMap T)).map
        (MulAut.congr e).toMonoidHom = B.comap (outerAutomorphismMap U) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro ha
    refine ⟨(MulAut.congr e).symm a, ?_, (MulAut.congr e).apply_symm_apply a⟩
    change outerAutomorphismMap U
      ((MulAut.congr e) ((MulAut.congr e).symm a)) ∈ B
    rw [(MulAut.congr e).apply_symm_apply]
    exact ha

/-- The prescribed character and prescribed nilpotent outer subgroup
are both pulled to the selected cover model.  The already constructed
source witness is then transported back with its entire pair unchanged. -/
theorem sourceCondition_of_equiv (e : T ≃* U)
    (hsource : CyclotomicSourceCondition T) : CyclotomicSourceCondition U := by
  intro psi B hnil hB
  let rho := psi.pullbackOfEquiv e
  let B0 := B.comap (outerEquiv e).toMonoidHom
  letI : Group.IsNilpotent B := hnil
  have hnil0 : Group.IsNilpotent B0 :=
    Group.nilpotent_of_mulEquiv (outerSubgroupEquiv e B).symm
  have hpre : B0.comap (outerAutomorphismMap T) ≤ rho.automorphismStabilizer := by
    intro a ha
    have hb : MulAut.congr e a ∈ B.comap (outerAutomorphismMap U) := ha
    have hfix := ((psi.outer_subgroup_le_stabilizer_image_iff B).mp hB) hb
    intro t
    change psi.character (e (a t)) = psi.character (e t)
    have h := hfix (e t)
    simpa [MulAut.congr] using h
  have hB0 : B0 ≤ rho.automorphismStabilizer.map (outerAutomorphismMap T) :=
    (rho.outer_subgroup_le_stabilizer_image_iff B0).mpr hpre
  obtain ⟨P⟩ := hsource rho B0 hnil0 hB0
  exact ⟨TypeASourceTransportR43.onEquiv P psi e (fun _ => rfl)
    (B.comap (outerAutomorphismMap U)) (full_preimage_map e B)⟩

/-- The literal source condition is independent of the chosen isomorphic
cover model, including the exceptional prescribed-subgroup cases. -/
theorem sourceCondition_iff_of_equiv (e : T ≃* U) :
    CyclotomicSourceCondition T ↔ CyclotomicSourceCondition U :=
  ⟨sourceCondition_of_equiv e, sourceCondition_of_equiv e.symm⟩

end Feit.TypeAPrescribedSourceEquivR43
