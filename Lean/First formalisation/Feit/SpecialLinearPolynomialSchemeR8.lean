import Feit.SpecialLinearPolynomialActionsR8
import Feit.SpecialLinearNaturalSchemeMapR8

/-! Genuine polynomial Frobenius, graph and permutation maps on the SAME
represented zero-weight SL group scheme. Their formulas hold on all test
algebras. Only graph and permutations are asserted to be isomorphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearPolynomialSchemeR8
open SpecialLinearNaturalSchemeMapR8
universe u
section Ring
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)

def graph : G ⟶ G :=
  schemeMap K I (fun A _ _=>(SpecialLinearCorrectedGraphR6.inverseTranspose I A).toMonoidHom)
    (fun A B _ _ _ _ f g=>SpecialLinearPolynomialActionsR8.graph_natural I A B f.toRingHom g)

def reindex (e : Equiv.Perm I) : G ⟶ G :=
  schemeMap K I (fun A _ _=>(SpecialLinearCorrectedGraphR6.reindex I A e).toMonoidHom)
    (fun A B _ _ _ _ f g=>SpecialLinearPolynomialActionsR8.reindex_natural I A B f.toRingHom e g)

theorem graph_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ (graph K I).hom.hom)=
      SpecialLinearCorrectedGraphR6.inverseTranspose I A
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x) :=
  schemeMap_point K I _ _ A x

theorem reindex_point (e : Equiv.Perm I) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ (reindex K I e).hom.hom)=
      SpecialLinearCorrectedGraphR6.reindex I A e
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x) :=
  schemeMap_point K I _ _ A x

theorem graph_involution : graph K I ≫ graph K I=𝟙 G := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc,Grp.id_hom_hom,Category.comp_id]
  rw [graph_point,graph_point]
  exact SpecialLinearPolynomialActionsR8.graph_square I A _

theorem reindex_identity : reindex K I 1=𝟙 G := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.id_hom_hom,Category.comp_id]
  rw [reindex_point]
  exact SpecialLinearPolynomialActionsR8.reindex_one I A _

theorem reindex_comp (e f : Equiv.Perm I) :
    reindex K I e ≫ reindex K I f=reindex K I (f*e) := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [reindex_point,reindex_point,reindex_point]
  exact (SpecialLinearPolynomialActionsR8.reindex_mul I A f e _).symm

theorem graph_reindex (e : Equiv.Perm I) :
    graph K I ≫ reindex K I e=reindex K I e ≫ graph K I := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [reindex_point,graph_point,graph_point,reindex_point]
  exact (SpecialLinearPolynomialActionsR8.graph_reindex I A e _).symm

def graphIso : G ≅ G where
  hom := graph K I
  inv := graph K I
  hom_inv_id := graph_involution K I
  inv_hom_id := graph_involution K I

def reindexIso (e : Equiv.Perm I) : G ≅ G where
  hom := reindex K I e
  inv := reindex K I e⁻¹
  hom_inv_id := by rw [reindex_comp,inv_mul_cancel,reindex_identity]
  inv_hom_id := by rw [reindex_comp,mul_inv_cancel,reindex_identity]
end Ring

section Frobenius
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP K p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)

def power (r : ℕ) : G ⟶ G :=
  schemeMap K I (fun A _ _=>SpecialLinearPolynomialActionsR8.power K I p r A)
    (fun A B _ _ _ _ f g=>SpecialLinearPolynomialActionsR8.power_natural K I p r A B f g)

theorem power_point (r : ℕ) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ (power K I p r).hom.hom)=
      SpecialLinearPolynomialActionsR8.power K I p r A
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x) :=
  schemeMap_point K I _ _ A x

theorem power_entry (r : ℕ) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) (i j : I) :
    (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ (power K I p r).hom.hom)).val i j=
    (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x).val i j^(p^r) := by
  rw [power_point]
  rfl

theorem power_zero : power K I p 0=𝟙 G := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.id_hom_hom,Category.comp_id]
  rw [power_point]
  exact SpecialLinearPolynomialActionsR8.power_zero K I p A _

theorem power_add (r s : ℕ) : power K I p (r+s)=power K I p s ≫ power K I p r := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [power_point,power_point,power_point]
  exact SpecialLinearPolynomialActionsR8.power_add K I p r s A _

theorem graph_power (r : ℕ) : graph K I ≫ power K I p r=power K I p r ≫ graph K I := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [power_point,graph_point,graph_point,power_point]
  exact (SpecialLinearPolynomialActionsR8.graph_power K I p r A _).symm

theorem reindex_power (r : ℕ) (e : Equiv.Perm I) :
    reindex K I e ≫ power K I p r=power K I p r ≫ reindex K I e := by
  apply scheme_hom_ext K I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [power_point,reindex_point,reindex_point,power_point]
  exact (SpecialLinearPolynomialActionsR8.reindex_power K I p r A e _).symm

def word (r : ℕ) (b : Bool) (e : Equiv.Perm I) : G ⟶ G :=
  power K I p r ≫ (if b then graph K I else 𝟙 G) ≫ reindex K I e

theorem word_point (r : ℕ) (b : Bool) (e : Equiv.Perm I) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ (word K I p r b e).hom.hom)=
      SpecialLinearCorrectedGraphR6.reindex I A e
        (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A
          (SpecialLinearPolynomialActionsR8.power K I p r A
            (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x))
         else SpecialLinearPolynomialActionsR8.power K I p r A
            (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x)) := by
  cases b
  · simp only [word,Bool.false_eq_true,↓reduceIte,Category.id_comp,Category.comp_id,
      Grp.comp_hom_hom,←Category.assoc]
    rw [reindex_point,power_point]
  · simp only [word,↓reduceIte,Grp.comp_hom_hom,←Category.assoc]
    rw [reindex_point,graph_point,power_point]
end Frobenius
end Feit.SpecialLinearPolynomialSchemeR8
