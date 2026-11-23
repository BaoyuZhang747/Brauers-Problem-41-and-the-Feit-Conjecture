import Feit.ScalarLabelGraphPermutationR6
import Feit.ScalarGraphOrbitWeightsR6

/-! Equal dimensions of the actual exchanged full scalar-orbit spaces.
The equivalence uses the literal original index involution and keeps every
multiplicity coordinate; equality of dimensions is a conclusion. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphOrbitDimensionsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelGraphPermutationR6 WeightedScalarStabilizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z a : Lˣ)
variable (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def orbitEquiv :
    {i : Index L phi d n lam // a⁻¹*eigenvalue L phi d n lam i∈stabilizer (weight L phi d n lam)} ≃
    {i : Index L phi d n lam // (z*a⁻¹)⁻¹*eigenvalue L phi d n lam i∈stabilizer (weight L phi d n lam)} where
  toFun i := ⟨permutation L phi d n lam z hgraph i.val,by
    rw [permutation_eigenvalue,ScalarGraphOrbitWeightsR6.graph_mem_swap]
    have he : z*(z*a⁻¹)⁻¹=a := by simp
    rw [he]
    exact i.property⟩
  invFun i := ⟨permutation L phi d n lam z hgraph i.val,by
    rw [permutation_eigenvalue,ScalarGraphOrbitWeightsR6.graph_mem_swap]
    exact i.property⟩
  left_inv i := Subtype.ext (indexMap_involutive L phi d n lam z hgraph i.val)
  right_inv i := Subtype.ext (indexMap_involutive L phi d n lam z hgraph i.val)

theorem orbitEquiv_val
    (i : {i : Index L phi d n lam // a⁻¹*eigenvalue L phi d n lam i∈stabilizer (weight L phi d n lam)}) :
    (orbitEquiv L phi d n lam z a hgraph i).val=permutation L phi d n lam z hgraph i.val := rfl

theorem orbit_dimensions_equal :
    Fintype.card {i : Index L phi d n lam // a⁻¹*eigenvalue L phi d n lam i∈stabilizer (weight L phi d n lam)}=
      Fintype.card {i : Index L phi d n lam // (z*a⁻¹)⁻¹*eigenvalue L phi d n lam i∈stabilizer (weight L phi d n lam)} :=
  Fintype.card_congr (orbitEquiv L phi d n lam z a hgraph)

end Feit.ScalarLabelGraphOrbitDimensionsR6
