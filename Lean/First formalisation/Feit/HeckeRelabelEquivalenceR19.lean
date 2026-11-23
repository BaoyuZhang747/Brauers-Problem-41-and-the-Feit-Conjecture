import Feit.HeckeDiagramAutomorphismR18

/-! Relabel a literal Hecke quotient across different generator types.
The maps are constructed from the quadratic and braid relations. Matrix
and parameter identities are retained explicitly; no algebra equivalence,
basis, or injectivity is assumed. -/
noncomputable section
namespace Feit.HeckeRelabelEquivalenceR19
open CoxeterHeckePresentationR2 HeckeDiagramAutomorphismR18

variable (R : Type*) [CommRing R] {ι κ : Type*}
  (M : CoxeterMatrix ι) (q : ι → R)
  (N : CoxeterMatrix κ) (p : κ → R) (e : ι ≃ κ)
  (hM : ∀ i j, N (e i) (e j) = M i j)
  (hq : ∀ i, p (e i) = q i)

include hM in
theorem inverse_matrix (i j : κ) :
    M (e.symm i) (e.symm j) = N i j := by
  simpa only [Equiv.apply_symm_apply] using (hM (e.symm i) (e.symm j)).symm

include hq in
theorem inverse_parameters (i : κ) : q (e.symm i) = p i := by
  simpa only [Equiv.apply_symm_apply] using (hq (e.symm i)).symm

def hom : CoxeterHeckePresentationR2.Algebra R M q →ₐ[R]
    CoxeterHeckePresentationR2.Algebra R N p :=
  evaluate R M q (fun i => generator R N p (e i))
    (by
      intro i
      rw [← hq i]
      exact quadratic R N p (e i))
    (by
      intro i j
      change word (fun k => generator R N p (e k))
          (CoxeterSystem.alternatingWord i j (M i j)) =
        word (fun k => generator R N p (e k))
          (CoxeterSystem.alternatingWord j i (M j i))
      rw [word_alternating_relabel (generator R N p) e i j (M i j),
        word_alternating_relabel (generator R N p) e j i (M j i)]
      simpa only [CoxeterSystem.braidWord, hM] using braid R N p (e i) (e j))

@[simp] theorem hom_generator (i : ι) :
    hom R M q N p e hM hq (generator R M q i) = generator R N p (e i) :=
  evaluate_generator R M q (fun k => generator R N p (e k)) _ _ i

theorem hom_comp_inverse :
    (hom R M q N p e hM hq).comp
      (hom R N p M q e.symm (inverse_matrix M N e hM)
        (inverse_parameters R q p e hq)) =
      AlgHom.id R (CoxeterHeckePresentationR2.Algebra R N p) := by
  apply CoxeterHeckePresentationR2.hom_ext R N p
  intro i
  simp only [AlgHom.comp_apply, hom_generator, Equiv.apply_symm_apply, AlgHom.id_apply]

theorem inverse_comp_hom :
    (hom R N p M q e.symm (inverse_matrix M N e hM)
      (inverse_parameters R q p e hq)).comp (hom R M q N p e hM hq) =
      AlgHom.id R (CoxeterHeckePresentationR2.Algebra R M q) := by
  apply CoxeterHeckePresentationR2.hom_ext R M q
  intro i
  simp only [AlgHom.comp_apply, hom_generator, Equiv.symm_apply_apply, AlgHom.id_apply]

def equivalence : CoxeterHeckePresentationR2.Algebra R M q ≃ₐ[R]
    CoxeterHeckePresentationR2.Algebra R N p :=
  AlgEquiv.ofAlgHom (hom R M q N p e hM hq)
    (hom R N p M q e.symm (inverse_matrix M N e hM)
      (inverse_parameters R q p e hq))
    (hom_comp_inverse R M q N p e hM hq) (inverse_comp_hom R M q N p e hM hq)

@[simp] theorem equivalence_generator (i : ι) :
    equivalence R M q N p e hM hq (generator R M q i) =
      generator R N p (e i) :=
  hom_generator R M q N p e hM hq i

@[simp] theorem equivalence_symm_generator (i : κ) :
    (equivalence R M q N p e hM hq).symm (generator R N p i) =
      generator R M q (e.symm i) :=
  hom_generator R N p M q e.symm (inverse_matrix M N e hM)
    (inverse_parameters R q p e hq) i

end Feit.HeckeRelabelEquivalenceR19
