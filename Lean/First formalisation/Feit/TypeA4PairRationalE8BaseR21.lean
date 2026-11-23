import Feit.TypeA4PairRationalRootBaseR21

/-! The constructed rational base has the literal E8 Cartan matrix on its
original eight root labels. This records a labelled base on the actual glued
lattice, without assuming a comparison with another root system or group. -/
noncomputable section
namespace Feit.TypeA4PairRationalE8BaseR21
open TypeA4PairRootDatumR21 TypeA4PairRationalRootPairingR21
open TypeA4PairRationalRootBaseR21

def label (i : Fin 8) : base.support :=
  ⟨basisRoot i, basisRoot_mem_support i⟩

theorem label_bijective : Function.Bijective label := by
  constructor
  · intro i j h
    exact basisRoot_injective (congrArg Subtype.val h)
  · intro r
    have hr : r.val ∈ (support : Set Root) := r.property
    rw [support_coe] at hr
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, Subtype.ext hi⟩

def labelEquiv : Fin 8 ≃ base.support := Equiv.ofBijective label label_bijective

theorem labelEquiv_val (i : Fin 8) : (labelEquiv i).val = basisRoot i := rfl

theorem labelled_root (i : Fin 8) : pairing.root (labelEquiv i) = basis i := by
  change rootQ (basisRoot i) = basis i
  exact rootQ_basisRoot i

theorem labelled_pairing (i j : Fin 8) :
    pairing.pairing (labelEquiv i) (labelEquiv j) = (CartanMatrix.E₈ i j : ℚ) := by
  change pairing.pairing (basisRoot i) (basisRoot j) = _
  rw [pairing_value, basisRoot_pairing]

theorem labelled_coroot (i j : Fin 8) :
    pairing.coroot (labelEquiv j) (basis i) = (CartanMatrix.E₈ i j : ℚ) := by
  rw [← labelled_root i]
  exact labelled_pairing i j

def labelledMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  fun i j => pairing.pairing (labelEquiv i) (labelEquiv j)

theorem labelledMatrix_eq_E8 :
    labelledMatrix = CartanMatrix.E₈.map (Int.castRingHom ℚ) := by
  funext i j
  exact labelled_pairing i j

/-- The same root pairing admits the explicitly labelled E8 base, with the
actual rational basis vectors as its simple roots. -/
theorem has_E8_base :
    ∃ b : pairing.Base, ∃ e : Fin 8 ≃ b.support,
      (∀ i, (e i).val = basisRoot i) ∧
      (∀ i, pairing.root (e i) = basis i) ∧
      (∀ i j, pairing.pairing (e i) (e j) = (CartanMatrix.E₈ i j : ℚ)) :=
  ⟨base, labelEquiv, labelEquiv_val, labelled_root, labelled_pairing⟩

end Feit.TypeA4PairRationalE8BaseR21
