import Feit.OrdinarySelectedConjugationR6
import Feit.OrdinaryKernelPacketFieldR6

/-! Literal conjugation of subgroup-character pairs in the original kernel
coordinates. The total source multiplicity-one hypothesis remains OPEN.
No constituent, selected pair, or conjugation comparison is supplied. -/

noncomputable section
namespace Feit.OrdinaryKernelSelectedConjugationR6
open DeterminantRestrictionCountsR4 OrdinarySelectorCoordinateTransportR6
open SelectorStabilizerGeometryR2

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range)

def conjugation (g : G) : H ≃* H :=
  (kernelEquiv δ j hj hker).trans
    ((MulAut.conjNormal g).trans (kernelEquiv δ j hj hker).symm)

theorem conjugation_original (g : G) (x : H) :
    j (conjugation δ j hj hker g x) = g * j x * g⁻¹ := by
  change j ((kernelEquiv δ j hj hker).symm
    (MulAut.conjNormal g (kernelEquiv δ j hj hker x))) = _
  rw [kernelEquiv_symm_val]
  rfl

theorem constituents_pullback (ρ : Irr G) (θ ψ : Irr H)
    (hθ : Irr.LiesAbove j θ ρ) (hψ : Irr.LiesAbove j ψ ρ) :
    ∃ g : G, VirtualFiberProduct.pullbackIrr (conjugation δ j hj hker g) ψ = θ := by
  have ht : Irr.LiesAbove δ.ker.subtype (kernelCharacter δ j hj hker θ) ρ := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  have hs : Irr.LiesAbove δ.ker.subtype (kernelCharacter δ j hj hker ψ) ρ := by
    unfold Irr.LiesAbove
    rwa [kernel_pairing]
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate δ.ker ρ
    (kernelCharacter δ j hj hker θ) (kernelCharacter δ j hj hker ψ) ht hs
  refine ⟨g, ?_⟩
  ext x
  have hv := congrArg (fun ξ : Irr δ.ker =>
    ξ (MulAut.conjNormal g (kernelEquiv δ j hj hker x))) hg
  simp only [Irr.automorphism_apply, MulEquiv.symm_apply_apply,
    kernelCharacter_original] at hv
  simpa only [VirtualFiberProduct.pullbackIrr_apply, conjugation,
    MulEquiv.trans_apply, kernelCharacter] using hv.symm

theorem exists_selected_pair_for_constituent (U : Subgroup H) (η : Irr U)
    (ρ : Irr G) (ψ : Irr H)
    (htotal : characterInnerProduct (η : U → ℂ)
      ((ρ : G → ℂ) ∘ j ∘ U.subtype) = 1)
    (hψ : Irr.LiesAbove j ψ ρ) (hproper : originalLower U η < ⊤) :
    ∃ g : G,
      characterInnerProduct
        (eta (conjugation δ j hj hker g) U η :
          upper (conjugation δ j hj hker g) U → ℂ)
        (fun u => ψ u.val) = 1 ∧
      (eta (conjugation δ j hj hker g) U η).field = η.field ∧
      originalLower (upper (conjugation δ j hj hker g) U)
        (eta (conjugation δ j hj hker g) U η) < ⊤ := by
  obtain ⟨θ, hθ, hselect⟩ := OrdinarySelectedExistenceR6.exists_pairings_one
    j U.subtype ρ η htotal
  have hθ' : Irr.LiesAbove j θ ρ := by
    change _ ≠ 0
    rw [hθ]
    exact one_ne_zero
  obtain ⟨g, hg⟩ := constituents_pullback δ j hj hker ρ θ ψ hθ' hψ
  refine ⟨g, ?_, eta_field _ U η, lower_lt_top _ U η hproper⟩
  rw [← restriction_pairing, hg]
  exact hselect

end Feit.OrdinaryKernelSelectedConjugationR6
