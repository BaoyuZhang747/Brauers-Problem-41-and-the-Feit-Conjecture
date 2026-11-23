import Feit.TwoInvolutionAlternatingCollisionR17
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The parameter-one fibre of the literal Hecke presentation is the group
algebra of the SAME Coxeter system. Both maps and both inverse laws are
constructed from the two universal properties. No basis, semisimplicity,
generic simple, specialization label or isomorphism premise is supplied. -/
noncomputable section
namespace Feit.CoxeterHeckeAtOneR25
open CoxeterHeckePresentationR2

theorem word_alternating_map {I A : Type*} [Monoid A] (f : I → A)
    (i j : I) (n : ℕ) :
    word id (CoxeterSystem.alternatingWord (f i) (f j) n) =
      word f (CoxeterSystem.alternatingWord i j n) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [CoxeterSystem.alternatingWord_succ, word, List.map_concat,
      List.prod_concat, id_eq]
    exact congrArg (fun a => a * f j) (ih j i)

variable (R : Type*) [CommRing R] {I : Type*} (M : CoxeterMatrix I)
local notation "H" => CoxeterHeckePresentationR2.Algebra R M (fun _ => 1)

theorem generator_mul_self (i : I) :
    generator R M (fun _ => 1) i * generator R M (fun _ => 1) i = 1 := by
  simpa using generator_sq R M (fun _ => 1) i

def generatorUnit (i : I) : Hˣ where
  val := generator R M (fun _ => 1) i
  inv := generator R M (fun _ => 1) i
  val_inv := generator_mul_self R M i
  inv_val := generator_mul_self R M i

theorem generatorUnit_mul_self (i : I) :
    generatorUnit R M i * generatorUnit R M i = 1 := by
  apply Units.ext
  exact generator_mul_self R M i

theorem generators_liftable : M.IsLiftable (generator R M (fun _ => 1)) := by
  intro i j
  have hb : word (generatorUnit R M) (CoxeterSystem.alternatingWord i j (M i j)) =
      word (generatorUnit R M) (CoxeterSystem.alternatingWord j i (M i j)) := by
    apply Units.ext
    simp only [HeckeProjectiveBraidR17.units_word_val]
    change word (generator R M (fun _ => 1)) (CoxeterSystem.alternatingWord i j (M i j)) =
      word (generator R M (fun _ => 1)) (CoxeterSystem.alternatingWord j i (M i j))
    simpa only [CoxeterSystem.braidWord, M.symmetric j i] using
      braid R M (fun _ => 1) i j
  have hu : (generatorUnit R M i * generatorUnit R M j) ^ M i j = 1 := by
    apply (TwoInvolutionAlternatingCollisionR17.alternating_eq_iff_pow_eq_one
      (generatorUnit R M i) (generatorUnit R M j)
      (generatorUnit_mul_self R M i) (generatorUnit_mul_self R M j) (M i j)).mp
    simpa only [word_alternating_map] using hb
  exact congrArg (fun a : Hˣ => (a : H)) hu

variable {M} {W : Type*} [Group W] (cs : CoxeterSystem M W)

def toGroupAlgebra : H →ₐ[R] MonoidAlgebra R W :=
  evaluate R M (fun _ => 1) (fun i => MonoidAlgebra.of R W (cs.simple i))
    (by
      intro i
      have hs : MonoidAlgebra.of R W (cs.simple i) *
          MonoidAlgebra.of R W (cs.simple i) = 1 := by
        rw [← map_mul, cs.simple_mul_simple_self, map_one]
      simp only [map_one]
      calc
        _ = MonoidAlgebra.of R W (cs.simple i) *
            MonoidAlgebra.of R W (cs.simple i) - 1 := by noncomm_ring
        _ = 0 := by rw [hs, sub_self])
    (by
      intro i j
      simpa only [word, CoxeterSystem.wordProd, map_list_prod,
        List.map_map, Function.comp_def] using
        congrArg (MonoidAlgebra.of R W) (cs.wordProd_braidWord_eq i j))

@[simp] theorem toGroupAlgebra_generator (i : I) :
    toGroupAlgebra R cs (generator R M (fun _ => 1) i) =
      MonoidAlgebra.of R W (cs.simple i) :=
  evaluate_generator R M (fun _ => 1) _ _ _ i

def groupToHecke : W →* H :=
  cs.lift ⟨generator R M (fun _ => 1), generators_liftable R M⟩

@[simp] theorem groupToHecke_simple (i : I) :
    groupToHecke R cs (cs.simple i) = generator R M (fun _ => 1) i :=
  cs.lift_apply_simple (generators_liftable R M) i

def fromGroupAlgebra : MonoidAlgebra R W →ₐ[R] H :=
  MonoidAlgebra.lift R H W (groupToHecke R cs)

@[simp] theorem fromGroupAlgebra_of (w : W) :
    fromGroupAlgebra R cs (MonoidAlgebra.of R W w) = groupToHecke R cs w :=
  MonoidAlgebra.lift_of (groupToHecke R cs) w

theorem fromGroupAlgebra_comp_toGroupAlgebra :
    (fromGroupAlgebra R cs).comp (toGroupAlgebra R cs) = AlgHom.id R H := by
  apply hom_ext R M (fun _ => 1)
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, toGroupAlgebra_generator,
    fromGroupAlgebra_of, groupToHecke_simple]

theorem toGroupAlgebra_comp_fromGroupAlgebra :
    (toGroupAlgebra R cs).comp (fromGroupAlgebra R cs) =
      AlgHom.id R (MonoidAlgebra R W) := by
  apply (MonoidAlgebra.lift R (MonoidAlgebra R W) W).symm.injective
  apply cs.ext_simple
  intro i
  change toGroupAlgebra R cs
      (fromGroupAlgebra R cs (MonoidAlgebra.of R W (cs.simple i))) =
    MonoidAlgebra.of R W (cs.simple i)
  rw [fromGroupAlgebra_of, groupToHecke_simple, toGroupAlgebra_generator]

def equiv : H ≃ₐ[R] MonoidAlgebra R W :=
  AlgEquiv.ofAlgHom (toGroupAlgebra R cs) (fromGroupAlgebra R cs)
    (toGroupAlgebra_comp_fromGroupAlgebra R cs)
    (fromGroupAlgebra_comp_toGroupAlgebra R cs)

@[simp] theorem equiv_generator (i : I) :
    equiv R cs (generator R M (fun _ => 1) i) =
      MonoidAlgebra.of R W (cs.simple i) :=
  toGroupAlgebra_generator R cs i

@[simp] theorem equiv_symm_of (w : W) :
    (equiv R cs).symm (MonoidAlgebra.of R W w) = groupToHecke R cs w :=
  fromGroupAlgebra_of R cs w

end Feit.CoxeterHeckeAtOneR25
