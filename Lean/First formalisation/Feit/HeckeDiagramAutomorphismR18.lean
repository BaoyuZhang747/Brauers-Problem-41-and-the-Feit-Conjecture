import Feit.CoxeterHeckePresentationR2

/-! A permutation preserving the literal Coxeter matrix and parameters acts
by an algebra automorphism of the presented Hecke algebra. The inverse is
constructed from the inverse permutation and checked on generators. -/
noncomputable section
namespace Feit.HeckeDiagramAutomorphismR18
open CoxeterHeckePresentationR2

theorem map_alternatingWord {ι κ : Type*} (f : ι → κ) (i j : ι) (n : ℕ) :
    (CoxeterSystem.alternatingWord i j n).map f =
      CoxeterSystem.alternatingWord (f i) (f j) n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, List.map_concat, ih,
      CoxeterSystem.alternatingWord_succ]

theorem word_alternating_relabel {ι κ A : Type*} [Monoid A]
    (t : κ → A) (f : ι → κ) (i j : ι) (n : ℕ) :
    word (fun k => t (f k)) (CoxeterSystem.alternatingWord i j n) =
      word t (CoxeterSystem.alternatingWord (f i) (f j) n) := by
  rw [← map_alternatingWord f i j n]
  simp only [word, List.map_map, Function.comp_def]

variable (R : Type*) [CommRing R] {ι : Type*}
  (M : CoxeterMatrix ι) (q : ι → R) (tau : Equiv.Perm ι)
  (hM : ∀ i j, M (tau i) (tau j) = M i j)
  (hq : ∀ i, q (tau i) = q i)

include hM in
theorem inverse_matrix (i j : ι) :
    M (tau.symm i) (tau.symm j) = M i j := by
  simpa only [Equiv.apply_symm_apply] using (hM (tau.symm i) (tau.symm j)).symm

include hq in
theorem inverse_parameters (i : ι) : q (tau.symm i) = q i := by
  simpa only [Equiv.apply_symm_apply] using (hq (tau.symm i)).symm

def hom : CoxeterHeckePresentationR2.Algebra R M q →ₐ[R] CoxeterHeckePresentationR2.Algebra R M q :=
  evaluate R M q (fun i => generator R M q (tau i))
    (by
      intro i
      rw [← hq i]
      exact quadratic R M q (tau i))
    (by
      intro i j
      change word (fun k => generator R M q (tau k))
          (CoxeterSystem.alternatingWord i j (M i j)) =
        word (fun k => generator R M q (tau k))
          (CoxeterSystem.alternatingWord j i (M j i))
      rw [word_alternating_relabel (generator R M q) tau i j (M i j),
        word_alternating_relabel (generator R M q) tau j i (M j i)]
      simpa only [CoxeterSystem.braidWord, hM] using braid R M q (tau i) (tau j))

@[simp] theorem hom_generator (i : ι) :
    hom R M q tau hM hq (generator R M q i) = generator R M q (tau i) := by
  exact evaluate_generator R M q (fun k => generator R M q (tau k)) _ _ i

theorem hom_comp_inverse :
    (hom R M q tau hM hq).comp
        (hom R M q tau.symm (inverse_matrix M tau hM) (inverse_parameters R q tau hq)) =
      AlgHom.id R (CoxeterHeckePresentationR2.Algebra R M q) := by
  apply CoxeterHeckePresentationR2.hom_ext R M q
  intro i
  simp only [AlgHom.comp_apply, hom_generator, Equiv.apply_symm_apply, AlgHom.id_apply]

theorem inverse_comp_hom :
    (hom R M q tau.symm (inverse_matrix M tau hM) (inverse_parameters R q tau hq)).comp
        (hom R M q tau hM hq) =
      AlgHom.id R (CoxeterHeckePresentationR2.Algebra R M q) := by
  apply CoxeterHeckePresentationR2.hom_ext R M q
  intro i
  simp only [AlgHom.comp_apply, hom_generator, Equiv.symm_apply_apply, AlgHom.id_apply]

def automorphism : CoxeterHeckePresentationR2.Algebra R M q ≃ₐ[R] CoxeterHeckePresentationR2.Algebra R M q :=
  AlgEquiv.ofAlgHom (hom R M q tau hM hq)
    (hom R M q tau.symm (inverse_matrix M tau hM) (inverse_parameters R q tau hq))
    (hom_comp_inverse R M q tau hM hq) (inverse_comp_hom R M q tau hM hq)

@[simp] theorem automorphism_generator (i : ι) :
    automorphism R M q tau hM hq (generator R M q i) = generator R M q (tau i) :=
  hom_generator R M q tau hM hq i

@[simp] theorem automorphism_symm_generator (i : ι) :
    (automorphism R M q tau hM hq).symm (generator R M q i) =
      generator R M q (tau.symm i) :=
  hom_generator R M q tau.symm (inverse_matrix M tau hM)
    (inverse_parameters R q tau hq) i

end Feit.HeckeDiagramAutomorphismR18
