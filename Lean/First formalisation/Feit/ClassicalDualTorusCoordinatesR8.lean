import Feit.ClassicalTorusCoordinatesR8
import Feit.ProjectiveBlockFixedQuotientR7
import Feit.SourceTorusExponentCoordinatesR7
import Feit.ClassicalToralDualityEvaluationInterfaceR7

/-! Every actual rational dual-torus point has a literally fixed diagonal
lift after scalar correction. A positive prime-to-characteristic common
root and the SAME-psi integer lattice coordinates are then constructed.
No duality-evaluation or DL premise occurs in this construction. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalDualTorusCoordinatesR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDiagonalTorusR7
open ProjectiveDiagonalCentralizerR6 FiniteFieldFixedMatricesR3
open SourceTorusExponentCoordinatesR7 ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_fixed_coordinates (D : BlockDatum F L) (lower : Bool)
    (T : TorusPair F L D lower) (s : dualTorusPoints F L D lower T) :
    ∃v : Fin D.n→Lˣ,
      s.val.val=ProjGenLinGroup.mk (T.dualConjugator*diagonalUnit L (Fin D.n) v*T.dualConjugator⁻¹) ∧
      ∀i,v (T.permutation i)^signedCard F D.graph=v i := by
  obtain ⟨g,hg,hgs⟩ := s.property
  obtain ⟨d,hd,hdg⟩ := hg
  obtain ⟨u,hdu⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L D.n d hd
  have hs : s.val.val=ProjGenLinGroup.mk
      (T.dualConjugator*diagonalUnit L (Fin D.n) u*T.dualConjugator⁻¹) := by
    change T.dualConjugator*d*T.dualConjugator⁻¹=g at hdg
    rw [hdu] at hdg
    exact hgs.symm.trans (congrArg ProjGenLinGroup.mk hdg.symm)
  have hsfix : D.projective s.val.val=s.val.val := by
    have hh:=s.val.property
    cases lower
    · exact hh
    · exact hh.1
  rw [hs,ProjectiveMatrixFrobeniusR7.action_unique (Fin D.n) L D.permutation.symm
    D.graph (qFrobeniusEquiv F L) D.projective D.projective_square,
    ProjectiveMatrixFrobeniusR7.action_mk] at hsfix
  change ProjGenLinGroup.mk (matrixFrobenius F L D.n D.permutation.symm D.graph _)=_ at hsfix
  rw [T.dual_equation] at hsfix
  have hdiag : ProjGenLinGroup.mk (diagonalUnit L (Fin D.n)
      (diagonalFrobenius F L D.n T.permutation.symm D.graph u))=
      ProjGenLinGroup.mk (diagonalUnit L (Fin D.n) u) := by
    apply (MulAut.conj (ProjGenLinGroup.mk T.dualConjugator)).injective
    change ProjGenLinGroup.mk T.dualConjugator *
      ProjGenLinGroup.mk (diagonalUnit L (Fin D.n)
        (diagonalFrobenius F L D.n T.permutation.symm D.graph u)) *
          (ProjGenLinGroup.mk T.dualConjugator)⁻¹ =
      ProjGenLinGroup.mk T.dualConjugator * ProjGenLinGroup.mk (diagonalUnit L (Fin D.n) u) *
        (ProjGenLinGroup.mk T.dualConjugator)⁻¹
    simpa only [map_mul,map_inv] using hsfix
  have hx : ProjGenLinGroup.mk (diagonalUnit L (Fin D.n) u)∈
      ProjectiveBlockFixedQuotientR7.fixedProjectiveBlock (Fin D.n) L
        (fun i=>(i.val:ℤ)) F T.permutation.symm D.graph := by
    refine ⟨⟨_,diagonal_mem_torus L D.n u,rfl⟩,?_⟩
    change ProjectiveMatrixFrobeniusR7.action (Fin D.n) L T.permutation.symm D.graph
      (qFrobeniusEquiv F L) _=_
    rw [ProjectiveMatrixFrobeniusR7.action_mk]
    change ProjGenLinGroup.mk (matrixFrobenius F L D.n T.permutation.symm D.graph _)=_
    rw [matrixFrobenius_diagonal]
    exact hdiag
  obtain ⟨g,⟨hg,hgf⟩,hgm⟩ := ProjectiveBlockFixedQuotientR7.exists_fixed_block_lift
    (Fin D.n) L (fun i=>(i.val:ℤ)) F T.permutation.symm D.graph _ hx
  obtain ⟨v,hgv⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L D.n g hg
  refine ⟨v,?_,?_⟩
  · rw [hs,map_mul,map_mul,map_inv,←hgm,hgv,map_mul,map_mul,map_inv]
  · change matrixFrobenius F L D.n T.permutation.symm D.graph g=g at hgf
    rw [hgv] at hgf
    intro i
    cases hb:D.graph
    · exact SourceFixedDiagonalExponentR7.linear_fixed_power F L D.n T.permutation v
        (by simpa only [hb] using hgf) i
    · exact SourceFixedDiagonalExponentR7.unitary_fixed_power F L D.n T.permutation v
        (by simpa only [hb] using hgf) i

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem exists_lattice_coordinates (D : BlockDatum F L) (lower : Bool)
    (T : TorusPair F L D lower) (s : dualTorusPoints F L D lower T) :
    ∃h : ℕ,0<h ∧ h.Coprime p ∧ ∃xi : Lˣ,
      (psi xi).val=SignedComplexRootsR4.root (h:ℤ) ∧ ∃a b : Fin D.n→ℤ,
      s.val.val=ProjGenLinGroup.mk (T.dualConjugator*
        diagonalUnit L (Fin D.n) (fun i=>xi^a i)*T.dualConjugator⁻¹) ∧
      ∀i,signedCard F D.graph* a (T.permutation i)-a i=(h:ℤ)*b i+0 := by
  obtain ⟨v,hsv,hv⟩ := exists_fixed_coordinates F L D lower T s
  let h : ℕ := ∏i,orderOf (v i)
  have hh : 0<h := Finset.prod_pos (fun i _=>AlgebraicFiniteFieldUnitsR5.unit_order_pos F L (v i))
  have hp : h.Coprime p := Nat.coprime_prod_left_iff.mpr
    (fun i _=>AlgebraicFiniteFieldUnitsR5.unit_order_coprime F L p (v i))
  let vroot : Fin D.n→ rootsOfUnity h L := fun i=>⟨v i,
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem (fun j=>orderOf (v j)) (Finset.mem_univ i))⟩
  let xi := (positiveRoot F L p psi h hh hp).val
  let a : Fin D.n→ℤ := fun i=>exponent F L p psi h hh hp (vroot i)
  let b := latticeCoefficient F L p psi h hh hp (Fin D.n) T.permutation
    (signedCard F D.graph) vroot
  refine ⟨h,hh,hp,xi,positiveRoot_psi F L p psi h hh hp,a,b,?_,?_⟩
  · have ha : v=(fun i=>xi^a i) := by
      funext i
      exact (exponent_value F L p psi h hh hp (vroot i)).symm
    simpa only [ha] using hsv
  · exact fun i=>by simpa only [add_zero] using
      lattice_relation F L p psi h hh hp (Fin D.n) T.permutation (signedCard F D.graph) vroot hv i

end Feit.ClassicalDualTorusCoordinatesR8
