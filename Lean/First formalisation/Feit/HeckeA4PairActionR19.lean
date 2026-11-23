import Feit.HeckeA4PairDecompositionR19
import Mathlib.Data.Fin.Rev

/-! The same quotient dictionary carries the actual diagram action to
swap followed by opposition in the second factor. The formula on arbitrary
pure tensors is derived from the two original labeling laws; it is not an
extra action premise. Actual E8 labels and the one parameter anchor remain
explicit obligations. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeA4PairActionR19
open CoxeterHeckePresentationR2 HeckeA4PairDecompositionR19

theorem a4_reverse_matrix (i j : Fin 4) :
    CoxeterMatrix.A 4 i.rev j.rev = CoxeterMatrix.A 4 i j := by
  fin_cases i <;> fin_cases j <;> decide

def opposition (q : ℚ) : TypeA ℚ 5 q ≃ₐ[ℚ] TypeA ℚ 5 q :=
  HeckeDiagramAutomorphismR18.automorphism ℚ (CoxeterMatrix.A 4)
    (fun _ => q) Fin.revPerm a4_reverse_matrix (fun _ => rfl)

@[simp] theorem opposition_generator (q : ℚ) (i : Fin 4) :
    opposition q (generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i) =
      generator ℚ (CoxeterMatrix.A 4) (fun _ => q) i.rev :=
  HeckeDiagramAutomorphismR18.automorphism_generator ℚ _ _ _ _ _ i

def swapOpposition (q : ℚ) :
    TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q ≃ₐ[ℚ] TypeA ℚ 5 q ⊗[ℚ] TypeA ℚ 5 q :=
  (Algebra.TensorProduct.comm ℚ (TypeA ℚ 5 q) (TypeA ℚ 5 q)).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : TypeA ℚ 5 q ≃ₐ[ℚ] TypeA ℚ 5 q)
      (opposition q))

@[simp] theorem swapOpposition_tmul (q : ℚ) (x y : TypeA ℚ 5 q) :
    swapOpposition q (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] opposition q x := by
  rw [swapOpposition, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

variable {ι : Type*} (M : CoxeterMatrix ι) (param : ι → ℚ)
  (ell : (Fin 4 ⊕ Fin 4) ≃ ι)
  (hleft : ∀ i j : Fin 4,
    M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j)
  (hright : ∀ i j : Fin 4,
    M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j)
  (hcross : ∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2)
  (hodd : ∀ i j, ¬Even (M i j) → param i = param j)
  (tau : Equiv.Perm ι)
  (htau : ∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i))
  (htauLeft : ∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev))
  (hM : ∀ i j, M (tau i) (tau j) = M i j)
  (hparam : ∀ i, param (tau i) = param i)
  (q : ℚ) (hanchor : param (ell (Sum.inl 0)) = q)

include htauLeft in
theorem decomposition_action_square :
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).toAlgHom.comp
      (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam).toAlgHom =
    (swapOpposition q).toAlgHom.comp
      (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).toAlgHom := by
  let f :=
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).toAlgHom.comp
      (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam).toAlgHom
  let g := (swapOpposition q).toAlgHom.comp
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).toAlgHom
  change f = g
  apply AlgHom.ext
  intro x
  refine CoxeterHeckePresentationR2.generator_induction ℚ M param
    (P := fun z => f z = g z) ?_ ?_ ?_ ?_ x
  · intro r
    exact (f.commutes r).trans (g.commutes r).symm
  · intro a
    obtain ⟨b, rfl⟩ := ell.surjective a
    cases b with
    | inl i =>
        change
          decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
            (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam
              (generator ℚ M param (ell (Sum.inl i)))) =
          swapOpposition q
            (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
              (generator ℚ M param (ell (Sum.inl i))))
        rw [HeckeDiagramAutomorphismR18.automorphism_generator, htauLeft,
          decomposition_right_generator, decomposition_left_generator,
          swapOpposition_tmul, opposition_generator]
    | inr i =>
        change
          decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
            (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam
              (generator ℚ M param (ell (Sum.inr i)))) =
          swapOpposition q
            (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
              (generator ℚ M param (ell (Sum.inr i))))
        rw [HeckeDiagramAutomorphismR18.automorphism_generator, htau,
          decomposition_left_generator, decomposition_right_generator,
          swapOpposition_tmul, map_one]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro x y hx hy
    simp only [map_mul, hx, hy]

include htauLeft in
theorem decomposition_action (x : CoxeterHeckePresentationR2.Algebra ℚ M param) :
    decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor
      (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam x) =
    swapOpposition q
      (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor x) :=
  AlgHom.congr_fun (decomposition_action_square M param ell hleft hright hcross hodd
    tau htau htauLeft hM hparam q hanchor) x

include htauLeft in
theorem action_on_pure_tensor (x y : TypeA ℚ 5 q) :
    HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hparam
      ((decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).symm
        (x ⊗ₜ[ℚ] y)) =
    (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).symm
      (y ⊗ₜ[ℚ] opposition q x) := by
  apply (decomposition M param ell hleft hright hcross hodd tau htau hparam q hanchor).injective
  rw [decomposition_action M param ell hleft hright hcross hodd tau htau htauLeft hM hparam,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, swapOpposition_tmul]

end Feit.HeckeA4PairActionR19
