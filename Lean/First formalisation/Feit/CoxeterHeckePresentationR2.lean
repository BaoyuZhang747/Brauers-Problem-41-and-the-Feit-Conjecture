import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

/-! Literal Hecke presentations as quotients of the free associative algebra.
The only quotient relations are the displayed quadratic relations and the
alternating braid relations of the specified Coxeter matrix. Type B is
reindexed so that its distinguished generator is numbered zero, as in the
manuscript. Type A on n letters uses the n-1-generator Coxeter matrix.

The universal evaluator, algebraic generation and regular matrix action are
derived. A basis, when supplied to the regular action, is an actual module
basis of this quotient. Faithfulness follows from evaluating multiplication
at one, not from a premise. No Coxeter basis theorem, positivity, cellularity,
semisimplicity or splitting statement is assumed or proved in this module.
-/

noncomputable section
namespace Feit.CoxeterHeckePresentationR2

variable (R : Type*) [CommRing R] {ι : Type*}

def word {A : Type*} [Monoid A] (t : ι → A) (w : List ι) : A :=
  (w.map t).prod

@[simp] theorem word_nil {A : Type*} [Monoid A] (t : ι → A) : word t [] = 1 := rfl

@[simp] theorem word_cons {A : Type*} [Monoid A] (t : ι → A) (i : ι) (w : List ι) :
    word t (i :: w) = t i * word t w := rfl

inductive Relation (M : CoxeterMatrix ι) (q : ι → R) :
    FreeAlgebra R ι → FreeAlgebra R ι → Prop
  | quadratic (i : ι) : Relation M q
      ((FreeAlgebra.ι R i - algebraMap R _ (q i)) * (FreeAlgebra.ι R i + 1)) 0
  | braid (i j : ι) : Relation M q
      (word (FreeAlgebra.ι R) (CoxeterSystem.braidWord M i j))
      (word (FreeAlgebra.ι R) (CoxeterSystem.braidWord M j i))

abbrev Algebra (M : CoxeterMatrix ι) (q : ι → R) := RingQuot (Relation R M q)

def quotientMap (M : CoxeterMatrix ι) (q : ι → R) :
    FreeAlgebra R ι →ₐ[R] Algebra R M q := RingQuot.mkAlgHom R _

def generator (M : CoxeterMatrix ι) (q : ι → R) (i : ι) : Algebra R M q :=
  quotientMap R M q (FreeAlgebra.ι R i)

theorem quadratic (M : CoxeterMatrix ι) (q : ι → R) (i : ι) :
    (generator R M q i - algebraMap R _ (q i)) * (generator R M q i + 1) = 0 := by
  simpa [generator, quotientMap] using
    RingQuot.mkAlgHom_rel R (Relation.quadratic (R := R) (M := M) (q := q) i)

theorem braid (M : CoxeterMatrix ι) (q : ι → R) (i j : ι) :
    word (generator R M q) (CoxeterSystem.braidWord M i j) =
      word (generator R M q) (CoxeterSystem.braidWord M j i) := by
  change word (fun k => RingQuot.mkAlgHom R (Relation R M q) (FreeAlgebra.ι R k)) _ =
    word (fun k => RingQuot.mkAlgHom R (Relation R M q) (FreeAlgebra.ι R k)) _
  simpa only [word, map_list_prod, List.map_map, Function.comp_def] using
    RingQuot.mkAlgHom_rel R (Relation.braid (R := R) (M := M) (q := q) i j)

theorem braid_two (M : CoxeterMatrix ι) (q : ι → R) (i j : ι) (hM : M i j = 2) :
    generator R M q i * generator R M q j = generator R M q j * generator R M q i := by
  have hM' : M j i = 2 := (M.symmetric j i).trans hM
  simpa [CoxeterSystem.braidWord, hM, hM', CoxeterSystem.alternatingWord, word] using
    braid R M q i j

theorem braid_three (M : CoxeterMatrix ι) (q : ι → R) (i j : ι) (hM : M i j = 3) :
    generator R M q i * generator R M q j * generator R M q i =
      generator R M q j * generator R M q i * generator R M q j := by
  have hM' : M j i = 3 := (M.symmetric j i).trans hM
  simpa [CoxeterSystem.braidWord, hM, hM', CoxeterSystem.alternatingWord, word, mul_assoc] using
    (braid R M q i j).symm

theorem braid_four (M : CoxeterMatrix ι) (q : ι → R) (i j : ι) (hM : M i j = 4) :
    generator R M q i * generator R M q j * generator R M q i * generator R M q j =
      generator R M q j * generator R M q i * generator R M q j * generator R M q i := by
  have hM' : M j i = 4 := (M.symmetric j i).trans hM
  simpa [CoxeterSystem.braidWord, hM, hM', CoxeterSystem.alternatingWord, word, mul_assoc] using
    braid R M q i j

theorem generator_sq (M : CoxeterMatrix ι) (q : ι → R) (i : ι) :
    generator R M q i * generator R M q i =
      (algebraMap R _ (q i) - 1) * generator R M q i + algebraMap R _ (q i) := by
  apply sub_eq_zero.mp
  calc
    _ = (generator R M q i - algebraMap R _ (q i)) * (generator R M q i + 1) := by
      simp only [sub_mul, mul_add, mul_one, one_mul]
      abel
    _ = 0 := quadratic R M q i

section Evaluation
variable {A : Type*} [Ring A] [_root_.Algebra R A]

def evaluate (M : CoxeterMatrix ι) (q : ι → R) (t : ι → A)
    (hquad : ∀ i, (t i - algebraMap R A (q i)) * (t i + 1) = 0)
    (hbraid : ∀ i j, word t (CoxeterSystem.braidWord M i j) =
      word t (CoxeterSystem.braidWord M j i)) : Algebra R M q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R t, by
    intro x y h
    cases h with
    | quadratic i => simpa using hquad i
    | braid i j =>
      simpa [word, map_list_prod, List.map_map, Function.comp_def] using hbraid i j⟩

@[simp] theorem evaluate_generator (M : CoxeterMatrix ι) (q : ι → R) (t : ι → A)
    (hquad : ∀ i, (t i - algebraMap R A (q i)) * (t i + 1) = 0)
    (hbraid : ∀ i j, word t (CoxeterSystem.braidWord M i j) =
      word t (CoxeterSystem.braidWord M j i)) (i : ι) :
    evaluate R M q t hquad hbraid (generator R M q i) = t i := by
  simp [evaluate, generator, quotientMap]

theorem hom_ext (M : CoxeterMatrix ι) (q : ι → R)
    {f g : Algebra R M q →ₐ[R] A} (h : ∀ i, f (generator R M q i) = g (generator R M q i)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  exact h i

end Evaluation

theorem generator_induction (M : CoxeterMatrix ι) (q : ι → R)
    {P : Algebra R M q → Prop}
    (hscalar : ∀ r, P (algebraMap R _ r))
    (hgen : ∀ i, P (generator R M q i))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : Algebra R M q) : P x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Relation R M q) x
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using hscalar r
  | grade1 i => exact hgen i
  | add a b ha hb => simpa using hadd _ _ ha hb
  | mul a b ha hb => simpa using hmul _ _ ha hb

theorem adjoin_generators (M : CoxeterMatrix ι) (q : ι → R) :
    _root_.Algebra.adjoin R (Set.range (generator R M q)) = ⊤ := by
  apply top_unique
  intro x _
  apply generator_induction R M q
  · exact fun r => (_root_.Algebra.adjoin R (Set.range (generator R M q))).algebraMap_mem r
  · exact fun i => _root_.Algebra.subset_adjoin (Set.mem_range_self i)
  · exact fun _ _ => Subalgebra.add_mem _
  · exact fun _ _ => Subalgebra.mul_mem _

section Regular
variable {W : Type*} [Fintype W] [DecidableEq W]

def regularMatrix (M : CoxeterMatrix ι) (q : ι → R)
    (b : Module.Basis W R (Algebra R M q)) : Algebra R M q →ₐ[R] Matrix W W R :=
  _root_.Algebra.leftMulMatrix b

theorem regularMatrix_injective (M : CoxeterMatrix ι) (q : ι → R)
    (b : Module.Basis W R (Algebra R M q)) : Function.Injective (regularMatrix R M q b) :=
  _root_.Algebra.leftMulMatrix_injective b

theorem regularMatrix_apply (M : CoxeterMatrix ι) (q : ι → R)
    (b : Module.Basis W R (Algebra R M q)) (x : Algebra R M q) (u v : W) :
    regularMatrix R M q b x u v = b.repr (x * b v) u :=
  _root_.Algebra.leftMulMatrix_eq_repr_mul b x u v

end Regular

/-- Reverse the pinned type-B indexing: the fourfold braid is at 0,1. -/
def sourceBMatrix (n : ℕ) : CoxeterMatrix (Fin n) :=
  (CoxeterMatrix.B n).reindex Fin.revPerm

theorem sourceBMatrix_apply (n : ℕ) (i j : Fin n) :
    sourceBMatrix n i j =
      if i = j then 1 else
      if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 4 else
      if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := by
  change (if i.rev = j.rev then 1 else
    if (i.rev.val = n - 1 ∧ j.rev.val = n - 2) ∨
      (j.rev.val = n - 1 ∧ i.rev.val = n - 2) then 4 else
    if j.rev.val + 1 = i.rev.val ∨ i.rev.val + 1 = j.rev.val then 3 else 2) = _
  simp only [Fin.rev_inj, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

def typeBParameters (n : ℕ) (q Q : R) (i : Fin n) : R := if i.val = 0 then Q else q

abbrev TypeB (n : ℕ) (q Q : R) := Algebra R (sourceBMatrix n) (typeBParameters R n q Q)

/-- Type A on n letters has n-1 simple generators. -/
abbrev TypeA (n : ℕ) (q : R) := Algebra R (CoxeterMatrix.A (n - 1)) (fun _ => q)

end Feit.CoxeterHeckePresentationR2


