import Feit.BKNTOrdinaryInertiaR51

/-! The ordinary inertia ambient attached to the SAME inductive certificate
induces the full actual automorphism stabilizer of its prescribed character.
The normal-group coordinate is the original semidirect-product embedding.
This supplies the full-actor step of `red:bknt-implies-source`; it does not
assume the final matched pair or strengthen to the Galois-orbit actor. -/

noncomputable section
namespace Feit.BKNTOriginalAmbientR51
open BKNT BKNTOrdinaryActorR51 BKNTOrdinaryInertiaR51

universe u
variable {X : Type u} [Group X] [Finite X]
  (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X)

def ambientAction : InductiveAmbient χ U →* MulAut X :=
  (MulAut.congr (inductiveNormalEquiv χ U).symm).toMonoidHom.comp
    (conjugationAction (inductiveNormal χ U))

theorem ambientAction_apply (g : InductiveAmbient χ U) (x : X) :
    ambientAction χ U g x = g.left * g.right.val x * g.left⁻¹ := by
  change (g * SemidirectProduct.inl x * g⁻¹).left = _
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.inv_left, mul_one, map_mul]
  simp

abbrev normalCharacter := χ.pullbackOfEquiv (inductiveNormalEquiv χ U).symm

abbrev ordinaryAmbient := inertia (inductiveNormal χ U) (normalCharacter χ U)

theorem mem_ordinaryAmbient (g : InductiveAmbient χ U) :
    g ∈ ordinaryAmbient χ U ↔ ambientAction χ U g ∈ χ.automorphismStabilizer := by
  constructor
  · intro hg x
    have h := hg (inductiveNormalEquiv χ U x)
    change χ.character ((inductiveNormalEquiv χ U).symm
      (conjugationAction (inductiveNormal χ U) g (inductiveNormalEquiv χ U x))) =
        χ.character ((inductiveNormalEquiv χ U).symm (inductiveNormalEquiv χ U x)) at h
    simpa only [ambientAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_symm,
      MulEquiv.symm_apply_apply] using h
  · intro hg n
    have h := hg ((inductiveNormalEquiv χ U).symm n)
    change χ.character ((inductiveNormalEquiv χ U).symm
      (conjugationAction (inductiveNormal χ U) g
        (inductiveNormalEquiv χ U ((inductiveNormalEquiv χ U).symm n)))) =
      χ.character ((inductiveNormalEquiv χ U).symm n) at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h

def originalAction : ordinaryAmbient χ U →* MulAut X :=
  (ambientAction χ U).comp (ordinaryAmbient χ U).subtype

variable {U}

/-- Intravariance, rather than an assumed actor equality, supplies every
automorphism of the prescribed character as an actual ambient conjugation. -/
theorem originalAction_range (C : InductiveCharacterCertificate χ) :
    (originalAction χ C.subgroup).range = χ.automorphismStabilizer := by
  apply le_antisymm
  · rintro a ⟨g, rfl⟩
    exact (mem_ordinaryAmbient χ C.subgroup g.val).mp g.property
  · intro a ha
    obtain ⟨x, b, hb⟩ := ordinary_factor χ C ⟨a, ha⟩
    let b' : orbitAutomorphisms χ C.subgroup :=
      ⟨b.val, ordinary_le_orbit χ C.subgroup b.property⟩
    let g : InductiveAmbient χ C.subgroup := ⟨x, b'⟩
    change a = MulAut.conj x * b.val at hb
    have hga : ambientAction χ C.subgroup g = a := by
      ext y
      rw [ambientAction_apply, hb]
      rfl
    have hg : g ∈ ordinaryAmbient χ C.subgroup :=
      (mem_ordinaryAmbient χ C.subgroup g).mpr (hga.symm ▸ ha)
    exact ⟨⟨g, hg⟩, hga⟩

end Feit.BKNTOriginalAmbientR51

run_cmd do
  for n in [``Feit.BKNTOriginalAmbientR51.ambientAction_apply,
      ``Feit.BKNTOriginalAmbientR51.mem_ordinaryAmbient,
      ``Feit.BKNTOriginalAmbientR51.originalAction_range] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
