import Feit.HeckeDiagramAutomorphismR18
import Mathlib.RingTheory.TensorProduct.Maps

/-! A literal Hecke presentation whose two generator families commute is the
tensor product of its two restricted presentations. Both maps and inverse
laws are constructed from the quadratic and braid relations. No basis,
finiteness or splitting hypothesis is used. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeCommutingFactorsTensorR19
open CoxeterHeckePresentationR2 HeckeDiagramAutomorphismR18

variable {ι κ : Type*} (M : CoxeterMatrix (ι ⊕ κ))

def leftMatrix : CoxeterMatrix ι where
  M i j := M (Sum.inl i) (Sum.inl j)
  isSymm := M.isSymm.submatrix Sum.inl
  diagonal i := M.diagonal (Sum.inl i)
  off_diagonal i j hij := M.off_diagonal _ _ (fun h => hij (Sum.inl.inj h))

def rightMatrix : CoxeterMatrix κ where
  M i j := M (Sum.inr i) (Sum.inr j)
  isSymm := M.isSymm.submatrix Sum.inr
  diagonal i := M.diagonal (Sum.inr i)
  off_diagonal i j hij := M.off_diagonal _ _ (fun h => hij (Sum.inr.inj h))

variable (R : Type*) [CommRing R] (q : (ι ⊕ κ) → R)

local notation "H" => CoxeterHeckePresentationR2.Algebra R M q
local notation "HL" => CoxeterHeckePresentationR2.Algebra R (leftMatrix M) (fun i => q (Sum.inl i))
local notation "HR" => CoxeterHeckePresentationR2.Algebra R (rightMatrix M) (fun j => q (Sum.inr j))

def leftHom : HL →ₐ[R] H :=
  evaluate R (leftMatrix M) (fun i => q (Sum.inl i))
    (fun i => generator R M q (Sum.inl i))
    (fun i => quadratic R M q (Sum.inl i))
    (by
      intro i j
      change word (fun k : ι => generator R M q (Sum.inl k))
          (CoxeterSystem.alternatingWord i j (M (Sum.inl i) (Sum.inl j))) =
        word (fun k : ι => generator R M q (Sum.inl k))
          (CoxeterSystem.alternatingWord j i (M (Sum.inl j) (Sum.inl i)))
      rw [word_alternating_relabel (generator R M q) Sum.inl i j
          (M (Sum.inl i) (Sum.inl j)),
        word_alternating_relabel (generator R M q) Sum.inl j i
          (M (Sum.inl j) (Sum.inl i))]
      exact braid R M q (Sum.inl i) (Sum.inl j))

def rightHom : HR →ₐ[R] H :=
  evaluate R (rightMatrix M) (fun i => q (Sum.inr i))
    (fun i => generator R M q (Sum.inr i))
    (fun i => quadratic R M q (Sum.inr i))
    (by
      intro i j
      change word (fun k : κ => generator R M q (Sum.inr k))
          (CoxeterSystem.alternatingWord i j (M (Sum.inr i) (Sum.inr j))) =
        word (fun k : κ => generator R M q (Sum.inr k))
          (CoxeterSystem.alternatingWord j i (M (Sum.inr j) (Sum.inr i)))
      rw [word_alternating_relabel (generator R M q) Sum.inr i j
          (M (Sum.inr i) (Sum.inr j)),
        word_alternating_relabel (generator R M q) Sum.inr j i
          (M (Sum.inr j) (Sum.inr i))]
      exact braid R M q (Sum.inr i) (Sum.inr j))

@[simp] theorem leftHom_generator (i : ι) :
    leftHom M R q (generator R (leftMatrix M) (fun k => q (Sum.inl k)) i) =
      generator R M q (Sum.inl i) :=
  evaluate_generator R (leftMatrix M) _ _ _ _ i

@[simp] theorem rightHom_generator (j : κ) :
    rightHom M R q (generator R (rightMatrix M) (fun k => q (Sum.inr k)) j) =
      generator R M q (Sum.inr j) :=
  evaluate_generator R (rightMatrix M) _ _ _ _ j

variable (hcross : ∀ (i : ι) (j : κ), M (Sum.inl i) (Sum.inr j) = 2)

include hcross in
theorem factor_commute (x : HL) (y : HR) :
    Commute (leftHom M R q x) (rightHom M R q y) := by
  apply generator_induction R (leftMatrix M) (fun i => q (Sum.inl i))
    (P := fun x => ∀ y : HR, Commute (leftHom M R q x) (rightHom M R q y))
    ?_ ?_ ?_ ?_ x y
  · intro a y
    rw [AlgHom.commutes]
    exact _root_.Algebra.commutes a _
  · intro i y
    apply generator_induction R (rightMatrix M) (fun j => q (Sum.inr j))
      (P := fun y => Commute
        (leftHom M R q (generator R (leftMatrix M) (fun k => q (Sum.inl k)) i))
        (rightHom M R q y)) ?_ ?_ ?_ ?_ y
    · intro a
      rw [AlgHom.commutes]
      exact (_root_.Algebra.commutes a _).symm
    · intro j
      rw [leftHom_generator, rightHom_generator]
      exact braid_two R M q (Sum.inl i) (Sum.inr j) (hcross i j)
    · intro y₁ y₂ h₁ h₂
      rw [map_add]
      exact h₁.add_right h₂
    · intro y₁ y₂ h₁ h₂
      rw [map_mul]
      exact h₁.mul_right h₂
  · intro x₁ x₂ h₁ h₂ y
    rw [map_add]
    exact (h₁ y).add_left (h₂ y)
  · intro x₁ x₂ h₁ h₂ y
    rw [map_mul]
    exact (h₁ y).mul_left (h₂ y)

def fromTensor : HL ⊗[R] HR →ₐ[R] H :=
  _root_.Algebra.TensorProduct.lift (leftHom M R q) (rightHom M R q)
    (factor_commute M R q hcross)

@[simp] theorem fromTensor_tmul (x : HL) (y : HR) :
    fromTensor M R q hcross (x ⊗ₜ[R] y) =
      leftHom M R q x * rightHom M R q y := rfl

def tensorGenerator : (ι ⊕ κ) → HL ⊗[R] HR :=
  Sum.elim
    (fun i => generator R (leftMatrix M) (fun k => q (Sum.inl k)) i ⊗ₜ[R] 1)
    (fun j => 1 ⊗ₜ[R] generator R (rightMatrix M) (fun k => q (Sum.inr k)) j)

theorem tensor_quadratic (a : ι ⊕ κ) :
    (tensorGenerator M R q a - algebraMap R (HL ⊗[R] HR) (q a)) *
      (tensorGenerator M R q a + 1) = 0 := by
  cases a with
  | inl i =>
    have h := congrArg
      (_root_.Algebra.TensorProduct.includeLeft : HL →ₐ[R] HL ⊗[R] HR)
      (quadratic R (leftMatrix M) (fun k => q (Sum.inl k)) i)
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes,
      _root_.Algebra.TensorProduct.includeLeft_apply, tensorGenerator, Sum.elim_inl] using h
  | inr j =>
    have h := congrArg
      (_root_.Algebra.TensorProduct.includeRight : HR →ₐ[R] HL ⊗[R] HR)
      (quadratic R (rightMatrix M) (fun k => q (Sum.inr k)) j)
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes,
      _root_.Algebra.TensorProduct.includeRight_apply, tensorGenerator, Sum.elim_inr] using h

include hcross in
theorem tensor_braid (a b : ι ⊕ κ) :
    word (tensorGenerator M R q) (CoxeterSystem.braidWord M a b) =
      word (tensorGenerator M R q) (CoxeterSystem.braidWord M b a) := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change word (tensorGenerator M R q)
          (CoxeterSystem.alternatingWord (Sum.inl i) (Sum.inl j)
            (M (Sum.inl i) (Sum.inl j))) =
        word (tensorGenerator M R q)
          (CoxeterSystem.alternatingWord (Sum.inl j) (Sum.inl i)
            (M (Sum.inl j) (Sum.inl i)))
      rw [← word_alternating_relabel (tensorGenerator M R q) Sum.inl i j,
        ← word_alternating_relabel (tensorGenerator M R q) Sum.inl j i]
      have hword (l : List ι) :
          word (fun a => generator R (leftMatrix M) (fun k => q (Sum.inl k)) a ⊗ₜ[R]
            (1 : HR)) l =
          word (generator R (leftMatrix M) (fun k => q (Sum.inl k))) l ⊗ₜ[R] (1 : HR) := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          rw [word_cons, word_cons, ih, _root_.Algebra.TensorProduct.tmul_mul_tmul,
            one_mul]
      change word (fun a => generator R (leftMatrix M) (fun k => q (Sum.inl k)) a ⊗ₜ[R]
          (1 : HR)) (CoxeterSystem.alternatingWord i j (M (Sum.inl i) (Sum.inl j))) =
        word (fun a => generator R (leftMatrix M) (fun k => q (Sum.inl k)) a ⊗ₜ[R]
          (1 : HR)) (CoxeterSystem.alternatingWord j i (M (Sum.inl j) (Sum.inl i)))
      rw [hword, hword]
      exact congrArg (fun x : HL => x ⊗ₜ[R] (1 : HR))
        (braid R (leftMatrix M) (fun k => q (Sum.inl k)) i j)
    | inr j =>
      have hji : M (Sum.inr j) (Sum.inl i) = 2 :=
        (M.symmetric (Sum.inr j) (Sum.inl i)).trans (hcross i j)
      simp [CoxeterSystem.braidWord, hcross i j, hji,
        CoxeterSystem.alternatingWord, word, tensorGenerator]
  | inr j =>
    cases b with
    | inl i =>
      have hji : M (Sum.inr j) (Sum.inl i) = 2 :=
        (M.symmetric (Sum.inr j) (Sum.inl i)).trans (hcross i j)
      simp [CoxeterSystem.braidWord, hcross i j, hji,
        CoxeterSystem.alternatingWord, word, tensorGenerator]
    | inr k =>
      change word (tensorGenerator M R q)
          (CoxeterSystem.alternatingWord (Sum.inr j) (Sum.inr k)
            (M (Sum.inr j) (Sum.inr k))) =
        word (tensorGenerator M R q)
          (CoxeterSystem.alternatingWord (Sum.inr k) (Sum.inr j)
            (M (Sum.inr k) (Sum.inr j)))
      rw [← word_alternating_relabel (tensorGenerator M R q) Sum.inr j k,
        ← word_alternating_relabel (tensorGenerator M R q) Sum.inr k j]
      have hword (l : List κ) :
          word (fun a => (1 : HL) ⊗ₜ[R]
            generator R (rightMatrix M) (fun k => q (Sum.inr k)) a) l =
          (1 : HL) ⊗ₜ[R] word (generator R (rightMatrix M) (fun k => q (Sum.inr k))) l := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          rw [word_cons, word_cons, ih, _root_.Algebra.TensorProduct.tmul_mul_tmul,
            one_mul]
      change word (fun a => (1 : HL) ⊗ₜ[R]
          generator R (rightMatrix M) (fun k => q (Sum.inr k)) a)
          (CoxeterSystem.alternatingWord j k (M (Sum.inr j) (Sum.inr k))) =
        word (fun a => (1 : HL) ⊗ₜ[R]
          generator R (rightMatrix M) (fun k => q (Sum.inr k)) a)
          (CoxeterSystem.alternatingWord k j (M (Sum.inr k) (Sum.inr j)))
      rw [hword, hword]
      exact congrArg (fun x : HR => (1 : HL) ⊗ₜ[R] x)
        (braid R (rightMatrix M) (fun a => q (Sum.inr a)) j k)

def toTensor : H →ₐ[R] HL ⊗[R] HR :=
  evaluate R M q (tensorGenerator M R q)
    (tensor_quadratic M R q) (tensor_braid M R q hcross)

@[simp] theorem toTensor_generator (a : ι ⊕ κ) :
    toTensor M R q hcross (generator R M q a) = tensorGenerator M R q a :=
  evaluate_generator R M q _ _ _ a

theorem fromTensor_comp_toTensor :
    (fromTensor M R q hcross).comp (toTensor M R q hcross) = AlgHom.id R H := by
  apply hom_ext R M q
  intro a
  cases a <;>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toTensor_generator,
      tensorGenerator, Sum.elim_inl, Sum.elim_inr, fromTensor_tmul,
      map_one, mul_one, one_mul, leftHom_generator, rightHom_generator]

theorem toTensor_comp_fromTensor :
    (toTensor M R q hcross).comp (fromTensor M R q hcross) =
      AlgHom.id R (HL ⊗[R] HR) := by
  apply _root_.Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    refine generator_induction R (leftMatrix M) (fun i => q (Sum.inl i))
      (P := fun z : HL =>
        (((toTensor M R q hcross).comp (fromTensor M R q hcross)).comp
          _root_.Algebra.TensorProduct.includeLeft) z =
        ((AlgHom.id R (HL ⊗[R] HR)).comp _root_.Algebra.TensorProduct.includeLeft) z)
      ?_ ?_ ?_ ?_ x
    · intro a
      simp only [AlgHom.commutes]
    · intro i
      change toTensor M R q hcross
        (fromTensor M R q hcross
          (generator R (leftMatrix M) (fun k => q (Sum.inl k)) i ⊗ₜ[R] 1)) = _
      rw [fromTensor_tmul, map_one, mul_one, leftHom_generator, toTensor_generator]
      rfl
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro x y hx hy
      simp only [map_mul, hx, hy]
  · apply AlgHom.ext
    intro y
    refine generator_induction R (rightMatrix M) (fun j => q (Sum.inr j))
      (P := fun z : HR =>
        ((((toTensor M R q hcross).comp (fromTensor M R q hcross)).restrictScalars R).comp
          _root_.Algebra.TensorProduct.includeRight) z =
        (((AlgHom.id R (HL ⊗[R] HR)).restrictScalars R).comp
          _root_.Algebra.TensorProduct.includeRight) z)
      ?_ ?_ ?_ ?_ y
    · intro a
      simp only [AlgHom.commutes]
    · intro j
      change toTensor M R q hcross
        (fromTensor M R q hcross
          (1 ⊗ₜ[R] generator R (rightMatrix M) (fun k => q (Sum.inr k)) j)) = _
      rw [fromTensor_tmul, map_one, one_mul, rightHom_generator, toTensor_generator]
      rfl
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro x y hx hy
      simp only [map_mul, hx, hy]

def decomposition : H ≃ₐ[R] HL ⊗[R] HR :=
  AlgEquiv.ofAlgHom (toTensor M R q hcross) (fromTensor M R q hcross)
    (toTensor_comp_fromTensor M R q hcross) (fromTensor_comp_toTensor M R q hcross)

@[simp] theorem decomposition_left_generator (i : ι) :
    decomposition M R q hcross (generator R M q (Sum.inl i)) =
      generator R (leftMatrix M) (fun k => q (Sum.inl k)) i ⊗ₜ[R] 1 :=
  toTensor_generator M R q hcross (Sum.inl i)

@[simp] theorem decomposition_right_generator (j : κ) :
    decomposition M R q hcross (generator R M q (Sum.inr j)) =
      1 ⊗ₜ[R] generator R (rightMatrix M) (fun k => q (Sum.inr k)) j :=
  toTensor_generator M R q hcross (Sum.inr j)

@[simp] theorem decomposition_symm_tmul (x : HL) (y : HR) :
    (decomposition M R q hcross).symm (x ⊗ₜ[R] y) =
      leftHom M R q x * rightHom M R q y := rfl

@[simp] theorem decomposition_symm_left_generator (i : ι) :
    (decomposition M R q hcross).symm
      (generator R (leftMatrix M) (fun k => q (Sum.inl k)) i ⊗ₜ[R] 1) =
        generator R M q (Sum.inl i) := by
  rw [decomposition_symm_tmul, map_one, mul_one, leftHom_generator]

@[simp] theorem decomposition_symm_right_generator (j : κ) :
    (decomposition M R q hcross).symm
      (1 ⊗ₜ[R] generator R (rightMatrix M) (fun k => q (Sum.inr k)) j) =
        generator R M q (Sum.inr j) := by
  rw [decomposition_symm_tmul, map_one, one_mul, rightHom_generator]

end Feit.HeckeCommutingFactorsTensorR19
