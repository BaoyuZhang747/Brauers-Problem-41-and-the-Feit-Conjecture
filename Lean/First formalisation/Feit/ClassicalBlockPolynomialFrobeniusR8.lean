import Feit.SpecialLinearPolynomialSchemeR8
import Feit.ClassicalBlockRationalDLInterfaceR7

/-! The genuine polynomial scheme word on L-points is exactly the old
matrix Frobenius for q=p^f. This identifies its fixed points with the
literal primal finite group, without asserting a scheme Frobenius-form
recognition theorem from a point calculation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalBlockPolynomialFrobeniusR8
open ClassicalBlockRationalDLInterfaceR7 SpecialLinearAmbientSchemeR6
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (f : ℕ) (hq : Nat.card F=p^f) (n : ℕ)

include hq

theorem power_toGL (g : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL (SpecialLinearPolynomialActionsR8.power L (Fin n) p f L g)=
      GeneralLinearGroup.map (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L).toRingHom
        (SpecialLinearGroup.toGL g) := by
  apply Units.ext
  ext i j
  change g.val i j^(p^f)=FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L (g.val i j)
  rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,hq]

theorem operation_toGL (e : Equiv.Perm (Fin n)) (b : Bool)
    (g : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex (Fin n) L e
      (if b then SpecialLinearCorrectedGraphR6.inverseTranspose (Fin n) L
        (SpecialLinearPolynomialActionsR8.power L (Fin n) p f L g)
       else SpecialLinearPolynomialActionsR8.power L (Fin n) p f L g))=
    matrixFrobenius F L n e b (SpecialLinearGroup.toGL g) := by
  have hreindex (s : SpecialLinearGroup (Fin n) L) :
      SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex (Fin n) L e s)=
      WeightCentralizerSemilinearR6.reindex (Fin n) L e (SpecialLinearGroup.toGL s) :=
    Units.ext rfl
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [hreindex,power_toGL F L p f hq n]
    rfl
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected (Fin n) L e
      (SpecialLinearPolynomialActionsR8.power L (Fin n) p f L g))=_
    rw [SpecialLinearCorrectedGraphR6.corrected_toGL,power_toGL F L p f hq n]
    rfl

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "A" => CommAlgCat.of L L

theorem word_point_toGL (e : Equiv.Perm (Fin n)) (b : Bool)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A
      (x ≫ (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f b e).hom.hom))=
    matrixFrobenius F L n e b
      (SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A x)) := by
  rw [SpecialLinearPolynomialSchemeR8.word_point]
  exact operation_toGL F L p f hq n e b _

theorem fixed_point_iff (e : Equiv.Perm (Fin n)) (b : Bool)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    x ≫ (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f b e).hom.hom=x ↔
      matrixFrobenius F L n e b
        (SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A x))=
        SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A x) := by
  rw [←word_point_toGL F L p f hq n e b x]
  exact (SpecialLinearGroup.toGL_injective.comp
    (ambientPointEquiv L (Fin n) A).injective).eq_iff.symm
end Feit.ClassicalBlockPolynomialFrobeniusR8
