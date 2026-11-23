import Feit.OrdinarySelectedExistenceR6
import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.OrdinaryCliffordOrbitR3

/-! Transfer an actual multiplicity-one subgroup-character pair to every
constituent of a normal restriction, using proved Clifford conjugacy. The
subgroup and its character are constructed by literal conjugation; their
field and proper normalizer-character stabilizer are preserved. The total
source multiplicity-one statement remains an explicit OPEN obligation. -/

noncomputable section
namespace Feit.OrdinarySelectedConjugationR6
open OrdinarySelectorCoordinateTransportR6 SelectorStabilizerGeometryR2

variable {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (U : Subgroup N) (η : Irr U)
  (ρ : Irr G) (θ ψ : Irr N)

theorem selected_pair_conjugate
    (hθ : Irr.LiesAbove N.subtype θ ρ) (hψ : Irr.LiesAbove N.subtype ψ ρ)
    (hselect : characterInnerProduct (η : U → ℂ) ((θ : N → ℂ) ∘ U.subtype) = 1) :
    ∃ g : G,
      characterInnerProduct
        (eta (MulAut.conjNormal g) U η : upper (MulAut.conjNormal g) U → ℂ)
        (fun u => ψ u.val) = 1 ∧
      (eta (MulAut.conjNormal g) U η).field = η.field := by
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N ρ θ ψ hθ hψ
  have hpull : VirtualFiberProduct.pullbackIrr (MulAut.conjNormal g) ψ = θ := by
    ext n
    rw [VirtualFiberProduct.pullbackIrr_apply, ← hg, Irr.automorphism_apply,
      MulEquiv.symm_apply_apply]
  refine ⟨g, ?_, eta_field (MulAut.conjNormal g) U η⟩
  rw [← restriction_pairing (MulAut.conjNormal g) U η ψ, hpull]
  exact hselect

omit θ in
theorem exists_selected_pair_for_constituent
    (htotal : characterInnerProduct (η : U → ℂ)
      ((ρ : G → ℂ) ∘ N.subtype ∘ U.subtype) = 1)
    (hψ : Irr.LiesAbove N.subtype ψ ρ)
    (hproper : originalLower U η < ⊤) :
    ∃ g : G,
      characterInnerProduct
        (eta (MulAut.conjNormal g) U η : upper (MulAut.conjNormal g) U → ℂ)
        (fun u => ψ u.val) = 1 ∧
      (eta (MulAut.conjNormal g) U η).field = η.field ∧
      originalLower (upper (MulAut.conjNormal g) U)
        (eta (MulAut.conjNormal g) U η) < ⊤ := by
  obtain ⟨θ, hθ, hselect⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    N.subtype U.subtype ρ η htotal
  have hθ' : Irr.LiesAbove N.subtype θ ρ := by
    change _ ≠ 0
    rw [hθ]
    exact one_ne_zero
  obtain ⟨g, hg, hfield⟩ := selected_pair_conjugate N U η ρ θ ψ hθ' hψ hselect
  exact ⟨g, hg, hfield, lower_lt_top (MulAut.conjNormal g) U η hproper⟩

end Feit.OrdinarySelectedConjugationR6
