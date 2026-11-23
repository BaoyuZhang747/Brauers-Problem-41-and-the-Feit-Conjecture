import Feit.ScalarLabelGraphPermutationR6

/-! The finite orbit set of the ORIGINAL eigenvalue support modulo its
full weighted scalar stabilizer. Multiplicity coordinates are identified
by the literal scalar-orbit relation. The graph involution descends by an
explicit inverse-of-ratio calculation. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphOrbitQuotientR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphPermutationR6 WeightedScalarStabilizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def orbitSetoid : Setoid (Index L phi d n lam) where
  r i j := (eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam j∈
    stabilizer (weight L phi d n lam)
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro i
      simp
    · intro i j hij
      have h := (stabilizer (weight L phi d n lam)).inv_mem hij
      simpa using h
    · intro i j k hij hjk
      have h := (stabilizer (weight L phi d n lam)).mul_mem hij hjk
      have he : ((eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam j)*
          ((eigenvalue L phi d n lam j)⁻¹*eigenvalue L phi d n lam k)=
            (eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam k := by group
      rwa [he] at h

abbrev Orbit := Quotient (orbitSetoid L phi d n lam)

def orbitClass (i : Index L phi d n lam) : Orbit L phi d n lam :=
  Quotient.mk (orbitSetoid L phi d n lam) i

theorem orbitClass_eq_iff (i j : Index L phi d n lam) :
    orbitClass L phi d n lam i=orbitClass L phi d n lam j ↔
      (eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam j∈
        stabilizer (weight L phi d n lam) := Quotient.eq

theorem orbitClass_surjective : Function.Surjective (orbitClass L phi d n lam) :=
  Quotient.mk_surjective

theorem orbitClass_eq_of_scalar (c : Lˣ) (hc : c∈stabilizer (weight L phi d n lam))
    (i j : Index L phi d n lam)
    (hij : eigenvalue L phi d n lam j=c*eigenvalue L phi d n lam i) :
    orbitClass L phi d n lam i=orbitClass L phi d n lam j := by
  apply (orbitClass_eq_iff L phi d n lam i j).mpr
  rw [hij]
  simpa [mul_comm,mul_left_comm,mul_assoc] using hc

variable (z : Lˣ)
  (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem graph_rel (i j : Index L phi d n lam) :
    (orbitSetoid L phi d n lam).r
      (permutation L phi d n lam z hgraph i) (permutation L phi d n lam z hgraph j) ↔
        (orbitSetoid L phi d n lam).r i j := by
  change (eigenvalue L phi d n lam (permutation L phi d n lam z hgraph i))⁻¹*
    eigenvalue L phi d n lam (permutation L phi d n lam z hgraph j)∈_ ↔ _
  rw [permutation_eigenvalue,permutation_eigenvalue]
  have he : (z*(eigenvalue L phi d n lam i)⁻¹)⁻¹*(z*(eigenvalue L phi d n lam j)⁻¹)=
      ((eigenvalue L phi d n lam i)⁻¹*eigenvalue L phi d n lam j)⁻¹ := by
    simp [mul_comm,mul_left_comm,mul_assoc]
  rw [he]
  exact (stabilizer (weight L phi d n lam)).inv_mem_iff

def graphMap : Orbit L phi d n lam → Orbit L phi d n lam :=
  Quotient.map (permutation L phi d n lam z hgraph)
    (fun i j hij => (graph_rel L phi d n lam z hgraph i j).mpr hij)

theorem graphMap_class (i : Index L phi d n lam) :
    graphMap L phi d n lam z hgraph (orbitClass L phi d n lam i)=
      orbitClass L phi d n lam (permutation L phi d n lam z hgraph i) := rfl

theorem graphMap_involutive : Function.Involutive (graphMap L phi d n lam z hgraph) := by
  intro y
  induction y using Quotient.inductionOn with
  | h i =>
    change orbitClass L phi d n lam
      (indexMap L phi d n lam z hgraph (indexMap L phi d n lam z hgraph i))=_
    rw [indexMap_involutive]
    rfl

def graph : Equiv.Perm (Orbit L phi d n lam) where
  toFun := graphMap L phi d n lam z hgraph
  invFun := graphMap L phi d n lam z hgraph
  left_inv := graphMap_involutive L phi d n lam z hgraph
  right_inv := graphMap_involutive L phi d n lam z hgraph

theorem graph_class (i : Index L phi d n lam) :
    graph L phi d n lam z hgraph (orbitClass L phi d n lam i)=
      orbitClass L phi d n lam (permutation L phi d n lam z hgraph i) := rfl

theorem graph_involutive : Function.Involutive (graph L phi d n lam z hgraph) :=
  graphMap_involutive L phi d n lam z hgraph

theorem graph_fixed_class_iff (i : Index L phi d n lam) :
    graph L phi d n lam z hgraph (orbitClass L phi d n lam i)=orbitClass L phi d n lam i ↔
      (eigenvalue L phi d n lam i)⁻¹*(z*(eigenvalue L phi d n lam i)⁻¹)∈
        stabilizer (weight L phi d n lam) := by
  rw [graph_class,eq_comm,orbitClass_eq_iff,permutation_eigenvalue]

end Feit.ScalarLabelGraphOrbitQuotientR6
