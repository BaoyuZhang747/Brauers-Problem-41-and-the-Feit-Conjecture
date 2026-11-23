import Feit.FiniteSchurMultiplicationCoordinatesR6

/-! Read the coordinate of an actual polynomial vector from the literal
product proved in the universal multiplication identities. These lemmas
allow an independently constructed polynomial vector to be compared with
the proved one-box/two-hook expansions. No character is involved. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteSchurDominoMultiplicationR6
open FiniteSchurMultiplicationCoordinatesR6 FiniteSchurBranchingInputR6
open FiniteSchurTransposeR6 FiniteHomogeneousSymmetricR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3 FiniteJacobiTrudiR3
open YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6 MvPolynomial

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem schur_coordinate (n d : ℕ) (hd : d≤n) (Λ : PartitionOf d)
    (p : space ℚ n d) (hp : p.val=schur (Fin n) ℚ Λ.val) :
    (schurBasis h hb ht ℚ n d).repr p ((allEquiv n d hd).symm Λ)=1 := by
  have he : p=partitionBasis h hb ht n d hd Λ := by
    apply Subtype.ext
    rw [hp,partitionBasis_val]
  rw [he]
  simp only [partitionBasis,Module.Basis.reindex_apply,Module.Basis.repr_self,Finsupp.single_eq_same]

theorem twoHook_coordinate (hm : TwoHookMurnaghanNakayamaInput)
    (n d : ℕ) (hd : d≤n) (μ : YoungDiagram) (Λ : PartitionOf d)
    (hdom : RemovableDomino Λ.val μ) (p : space ℚ n d)
    (hp : p.val=psum (Fin n) ℚ 2*schur (Fin n) ℚ μ) :
    (schurBasis h hb ht ℚ n d).repr p ((allEquiv n d hd).symm Λ)=
      (-1:ℚ)^leg Λ.val μ := by
  have he : μ.card+2=d := hdom.card_add_two.trans Λ.property
  subst d
  have hpv : p=twoHookVector h hb ht n μ.card hd ⟨μ,rfl⟩ := by
    apply Subtype.ext
    rw [hp,twoHookVector_val h hb ht hm]
  have hc := twoHookVector_repr h hb ht n μ.card hd ⟨μ,rfl⟩ Λ
  rw [if_pos hdom,← hpv] at hc
  simpa only [partitionBasis,Module.Basis.repr_reindex_apply] using hc

theorem twoBox_coordinate (hpieri : OneBoxPieriInput)
    (n d : ℕ) (hd : d≤n) (μ : YoungDiagram) (Λ : PartitionOf d)
    (hdom : RemovableDomino Λ.val μ) (p : space ℚ n d)
    (hp : p.val=(psum (Fin n) ℚ 1)^2*schur (Fin n) ℚ μ) :
    (schurBasis h hb ht ℚ n d).repr p ((allEquiv n d hd).symm Λ)=1 := by
  have he : μ.card+2=d := hdom.card_add_two.trans Λ.property
  subst d
  have hpv : p=twoBoxVector h hb ht n μ.card hd ⟨μ,rfl⟩ := by
    apply Subtype.ext
    rw [hp,twoBoxVector_val h hb ht hpieri]
  have hc := twoBoxVector_repr_domino h hb ht n μ.card hd ⟨μ,rfl⟩ Λ hdom
  rw [← hpv] at hc
  simpa only [partitionBasis,Module.Basis.repr_reindex_apply] using hc

end Feit.FiniteSchurDominoMultiplicationR6
