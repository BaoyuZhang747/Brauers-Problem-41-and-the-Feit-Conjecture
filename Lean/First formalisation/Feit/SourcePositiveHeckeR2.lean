import Feit.SourcePositiveHeckeSplitR2
import Feit.FiniteSplitTensorR2

/-! Full source `red:positive-hecke`, including every finite tensor family.
The factors are the literal rational braid/quadratic quotients, and the
tensor algebra is an explicit iteration of actual algebra tensor products.
Every decomposition is an actual algebra equivalence with full rational
matrix factors. Positive parameters may equal one. The empty tensor is Q.

Only the independently reviewed universal Coxeter-basis and DJM
absolute-simplicity inputs remain explicit. No factor decomposition, tensor
splitting, semisimplicity, faithful image or selected simple module is a
source input. All passed components are reused without modification.
-/

noncomputable section
namespace Feit.SourcePositiveHeckeR2
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2

def typeBTensor (r : ℕ) (n : Fin r → ℕ) (q Q : Fin r → ℚ) : AlgCat ℚ :=
  FiniteSplitTensorR2.iterated ℚ r (fun i => AlgCat.of ℚ (TypeB ℚ (n i) (q i) (Q i)))

theorem typeBTensor_split (hBasis : TypeBBasisInput.{0})
    (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (r : ℕ) (n : Fin r → ℕ) (q Q : Fin r → ℚ)
    (hn : ∀ i, 1 ≤ n i) (hq : ∀ i, 0 < q i) (hQ : ∀ i, 0 < Q i) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (typeBTensor r n q Q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ) := by
  classical
  choose m d hd he using fun i =>
    SourcePositiveHeckeSplitR2.typeB_split hBasis hAbsolute (n i) (hn i)
      (q i) (Q i) (hq i) (hQ i)
  let J := ∀ i : Fin r, Fin (m i)
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let dimensions : Fin (Fintype.card J) → ℕ := fun j => ∏ i, d i ((eJ.symm j) i)
  let e := FiniteSplitTensorR2.decompositionFin ℚ r
    (fun i => AlgCat.of ℚ (TypeB ℚ (n i) (q i) (Q i)))
    (fun i => Fin (m i)) d (fun i => Classical.choice (he i))
  refine ⟨Fintype.card J, dimensions, ?_, ?_⟩
  · intro j
    refine ⟨Finset.prod_ne_zero_iff.mpr ?_⟩
    intro i _
    let : NeZero (d i ((eJ.symm j) i)) := hd i ((eJ.symm j) i)
    exact NeZero.ne _
  · exact ⟨e.trans (AlgEquiv.piCongrLeft' ℚ _ eJ)⟩

/-- A finite family with any finite index type, using its canonical finite
enumeration to specify the tensor bracketing. -/
def indexedTypeBTensor {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (q Q : ι → ℚ) : AlgCat ℚ :=
  typeBTensor (Fintype.card ι) (fun i => n ((Fintype.equivFin ι).symm i))
    (fun i => q ((Fintype.equivFin ι).symm i))
    (fun i => Q ((Fintype.equivFin ι).symm i))

theorem indexedTypeBTensor_split (hBasis : TypeBBasisInput.{0})
    (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (q Q : ι → ℚ)
    (hn : ∀ i, 1 ≤ n i) (hq : ∀ i, 0 < q i) (hQ : ∀ i, 0 < Q i) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (indexedTypeBTensor n q Q ≃ₐ[ℚ]
        Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ) := by
  exact typeBTensor_split hBasis hAbsolute (Fintype.card ι)
    (fun i => n ((Fintype.equivFin ι).symm i))
    (fun i => q ((Fintype.equivFin ι).symm i))
    (fun i => Q ((Fintype.equivFin ι).symm i))
    (fun i => hn _) (fun i => hq _) (fun i => hQ _)

/-- All three clauses of the literal positive-Hecke lemma. The positivity
binders include q=1 and Q=1 without any exceptional or genericity premise. -/
theorem source_positive_hecke
    (hABasis : TypeABasisInput.{0}) (hBBasis : TypeBBasisInput.{0})
    (hAAbsolute : TypeAAbsoluteSimpleInput.{0,0})
    (hBAbsolute : TypeBAbsoluteSimpleInput.{0,0}) :
    (∀ (n : ℕ), 1 ≤ n → ∀ q Q : ℚ, 0 < q → 0 < Q →
      ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
        Nonempty (TypeB ℚ n q Q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ)) ∧
    (∀ (r : ℕ) (n : Fin r → ℕ) (q Q : Fin r → ℚ),
      (∀ i, 1 ≤ n i) → (∀ i, 0 < q i) → (∀ i, 0 < Q i) →
      ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
        Nonempty (typeBTensor r n q Q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ q : ℚ, 0 < q →
      ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
        Nonempty (TypeA ℚ n q ≃ₐ[ℚ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℚ)) := by
  exact ⟨SourcePositiveHeckeSplitR2.typeB_split hBBasis hBAbsolute,
    typeBTensor_split hBBasis hBAbsolute,
    SourcePositiveHeckeSplitR2.typeA_split hABasis hAAbsolute⟩

end Feit.SourcePositiveHeckeR2
