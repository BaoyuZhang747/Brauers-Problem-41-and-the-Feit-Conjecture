import Feit.TypeANativeTorusCoordinatesR10
import Feit.ClassicalDiagonalTorusCoordinatesR7

/-! Diagonal coordinates for every native primal torus point, with the
determinant-one condition derived separately in every actual factor. -/
noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativePrimalCoordinatesR11
open Matrix PairedCyclicProductToralDomainR9 ProjectiveDiagonalCentralizerR6
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  {r n : ℕ} (D : WordDatum L p r n) (lower : Bool) (T : TorusPair L p D lower)

theorem exists_coordinates (t : torusPoints L p D lower T) :
    ∃u : Index r→Fin n→Lˣ,
      (∀j,t.val.val j=T.primalConjugator j*diagonalUnit L (Fin n) (u j)*
        (T.primalConjugator j)⁻¹) ∧ (∀j,∏i,u j i=1) := by
  have hex (j : Index r) : ∃u : Fin n→Lˣ,
      t.val.val j=T.primalConjugator j*diagonalUnit L (Fin n) u*
        (T.primalConjugator j)⁻¹ ∧ (∏i,u i)=1 := by
    have ht : t.val.val j∈ClassicalBlockRationalDLInterfaceR7.torusConjugate
        L n (T.primalConjugator j) := t.property j
    obtain ⟨g,hg,hgt⟩ := ht
    obtain ⟨u,hu⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L n g hg
    have htu : t.val.val j=T.primalConjugator j*diagonalUnit L (Fin n) u*
        (T.primalConjugator j)⁻¹ := by
      change T.primalConjugator j*g*(T.primalConjugator j)⁻¹=t.val.val j at hgt
      rw [hu] at hgt
      exact hgt.symm
    have hd : GeneralLinearGroup.det (diagonalUnit L (Fin n) u)=1 := by
      have he : GeneralLinearGroup.det (t.val.val j)=1 := t.val.property.2.1 j
      rw [htu] at he
      simpa [map_mul,map_inv,mul_comm,mul_left_comm,mul_assoc] using he
    refine ⟨u,htu,?_⟩
    apply Units.ext
    have he := congrArg (fun v : Lˣ=>(v:L)) hd
    change (Matrix.diagonal (fun i=>(u i:L))).det=1 at he
    rw [Matrix.det_diagonal] at he
    simpa only [Units.coe_prod,Units.val_one] using he
  choose u hu hp using hex
  exact ⟨u,hu,hp⟩

end Feit.TypeANativePrimalCoordinatesR11
