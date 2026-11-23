import Feit.G2OriginalIsolatedOddR29

/-! Transport the full field-automorphism recognition through one automorphism
of the SAME original group. The exponent and the entire automorphism group
are retained. No proper selected power or character/family outcome is an input.
This is the finite-group join for the later rational-inner conjugation in Ree. -/
noncomputable section
set_option Elab.async false

namespace Feit.ReeFullGeneratorFieldRecognitionTransportR63
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open G2OriginalIsolatedOddR29

variable {S : Type*} [Group S]

/-- The full cyclic group is transported by automorphism conjugation. -/
def cyclicEquiv (e phi : MulAut S) :
    Subgroup.zpowers phi ≃* Subgroup.zpowers (MulAut.congr e phi) :=
  ((MulAut.congr e).subgroupMap (Subgroup.zpowers phi)).trans
    (MulEquiv.subgroupCongr ((MulAut.congr e).toMonoidHom.map_zpowers phi))

@[simp] theorem cyclicEquiv_val (e phi : MulAut S) (t : Subgroup.zpowers phi) :
    (cyclicEquiv e phi t : MulAut S) = MulAut.congr e t.val := rfl

/-- The original normal group and full cyclic actor move by the SAME e. -/
def ambientEquiv (e phi : MulAut S) : Ambient phi ≃* Ambient (MulAut.congr e phi) :=
  SemidirectProduct.congr e (cyclicEquiv e phi) (by
    intro t
    apply MulEquiv.ext
    intro x
    change e (t.val x) = (MulAut.congr e t.val) (e x)
    change e (t.val x) = e (t.val (e.symm (e x)))
    rw [MulEquiv.symm_apply_apply])

@[simp] theorem ambientEquiv_inl (e phi : MulAut S) (x : S) :
    ambientEquiv e phi (SemidirectProduct.inl x) = SemidirectProduct.inl (e x) := by
  apply SemidirectProduct.ext
  · rfl
  · change cyclicEquiv e phi 1 = 1
    exact map_one _

@[simp] theorem ambientEquiv_generator (e phi : MulAut S) :
    ambientEquiv e phi (generatorElement phi) =
      generatorElement (MulAut.congr e phi) := by
  apply SemidirectProduct.ext
  · change e 1 = 1
    exact map_one e
  · apply Subtype.ext
    rfl

@[simp] theorem ambientEquiv_symm_inl (e phi : MulAut S) (x : S) :
    (ambientEquiv e phi).symm (SemidirectProduct.inl x) =
      SemidirectProduct.inl (e.symm x) := by
  apply (ambientEquiv e phi).injective
  simp only [MulEquiv.apply_symm_apply, ambientEquiv_inl]

@[simp] theorem ambientEquiv_symm_generator (e phi : MulAut S) :
    (ambientEquiv e phi).symm (generatorElement (MulAut.congr e phi)) =
      generatorElement phi := by
  apply (ambientEquiv e phi).injective
  simp only [MulEquiv.apply_symm_apply, ambientEquiv_generator]

/-- Conjugation of automorphisms transports the literal inner action. -/
theorem automorphismCongr_conj (e : MulAut S) (x : S) :
    MulAut.congr e (MulAut.conj x) = MulAut.conj (e x) := by
  apply MulEquiv.ext
  intro y
  change e (x * e.symm y * x⁻¹) = e x * y * (e x)⁻¹
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- Full FieldRecognition survives actual conjugation, with the SAME exponent. -/
def conjugateRecognition (e phi : MulAut S) (f : ℕ) (A : FieldRecognition phi f) :
    FieldRecognition (MulAut.congr e phi) f where
  order := (MulEquiv.orderOf_eq (MulAut.congr e) phi).trans A.order
  equivalence := (ambientEquiv e phi).symm.trans
    (A.equivalence.trans (MulAut.congr e))
  normal_value x := by
    change MulAut.congr e
      (A.equivalence ((ambientEquiv e phi).symm (SemidirectProduct.inl x))) =
        MulAut.conj x
    rw [ambientEquiv_symm_inl, A.normal_value, automorphismCongr_conj,
      MulEquiv.apply_symm_apply]
  generator_value := by
    change MulAut.congr e
      (A.equivalence ((ambientEquiv e phi).symm
        (generatorElement (MulAut.congr e phi)))) = MulAut.congr e phi
    rw [ambientEquiv_symm_generator, A.generator_value]

end Feit.ReeFullGeneratorFieldRecognitionTransportR63
