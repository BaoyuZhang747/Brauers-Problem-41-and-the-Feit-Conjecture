import Feit.WreathCoordinateAction
import Feit.WreathMatchedCharacters
import Feit.WreathMatchedGeometry
import Feit.WreathFunctor
import Feit.ComponentSourceCondition

/-!
The actual action of a source witness's ambient wreath group on the product
of the prescribed abstract normal group. Both its range and its relation
to ambient conjugation are proved from the witness.
-/
noncomputable section
namespace Feit.PermutationWreathProduct

variable {Ω T I : Type*} [Group Ω] [Group T] (N : Subgroup Ω) [N.Normal]
  (e : N ≃* T)

local notation "idPerm" => MonoidHom.id (Equiv.Perm I)
local instance ambientWreathNormal : (baseSubgroup (rho := idPerm) N).Normal :=
  baseSubgroup_normal idPerm N

/-- Coordinates of the actual normal base, with each coordinate identified by e. -/
def normalCoordinates : baseSubgroup (rho := idPerm) N ≃* (I → T) :=
  (baseSubgroupEquiv idPerm N).symm.trans (MulEquiv.piCongrRight (fun _ : I => e))

@[simp] theorem normalCoordinates_apply (x : baseSubgroup (rho := idPerm) N) (i : I) :
    normalCoordinates N e x i =
      e ⟨x.val.left i, ((mem_baseSubgroup_iff N x.val).mp x.property).2 i⟩ := rfl

@[simp] theorem normalCoordinates_base (x : I → N) :
    normalCoordinates N e (baseSubgroupEquiv idPerm N x) = fun i => e (x i) := rfl

variable (r : Ω →* MulAut T)
  (hcompat : ∀ g n, e (conjugationAction N g n) = r g (e n))

include hcompat in
/-- Ambient conjugation on the normal base is exactly the componentwise
transported action followed by the actual place permutation. -/
theorem normalCoordinates_conjugation
    (g : PermutationWreathProduct Ω idPerm) (x : baseSubgroup (rho := idPerm) N) :
    normalCoordinates N e (conjugationAction (baseSubgroup (rho := idPerm) N) g x) =
      coordinateAction (mapCoefficients idPerm r g) (normalCoordinates N e x) := by
  funext j
  obtain ⟨i, rfl⟩ := g.right.surjective j
  change _ = coordinateAction (mapCoefficients idPerm r g)
    (normalCoordinates N e x) ((mapCoefficients idPerm r g).right i)
  rw [coordinateAction_coordinate]
  have hx : x.val.right = 1 := ((mem_baseSubgroup_iff N x.val).mp x.property).1
  change e _ = r (g.left i) (e _)
  rw [← hcompat]
  apply congrArg e
  apply Subtype.ext
  change (g * x.val * g⁻¹).left (g.right i) =
    g.left i * x.val.left i * (g.left i)⁻¹
  simp [hx]

include hcompat in
/-- On the normal subgroup the transported ambient action is literal inner conjugation. -/
theorem transportedAction_on_normal (n : N) : r (n : Ω) = MulAut.conj (e n) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨m, rfl⟩ := e.surjective t
  rw [← hcompat]
  change e (n * m * n⁻¹) = e n * e m * (e n)⁻¹
  simp only [map_mul, map_inv]

end Feit.PermutationWreathProduct

namespace Feit.CyclotomicMatchedPairRealization
open PermutationWreathProduct
universe u
variable {T : Type u} [Group T] {ρ : OrdinaryIrreducibleCharacter T}
  {C : Subgroup (MulAut T)} (P : CyclotomicMatchedPairRealization T ρ C) (I : Type u)

/-- Apply the actual transported ambient action in every coefficient. -/
def ambientWreathAction : PermutationWreathProduct P.ambient (MonoidHom.id (Equiv.Perm I)) →*
    PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)) :=
  mapCoefficients (MonoidHom.id (Equiv.Perm I)) P.action

theorem ambientWreathAction_range :
    (P.ambientWreathAction I).range = coefficientSubgroup C := by
  rw [ambientWreathAction, mapCoefficients_range, P.action_range]

theorem action_conjugation (g : P.ambient) (n : P.normal) :
    P.normalEquiv (conjugationAction P.normal g n) = P.action g (P.normalEquiv n) := by
  rw [P.action_on_normal]
  apply congrArg P.normalEquiv
  apply Subtype.ext
  exact (P.pair.action_conjugation g n).symm

local instance sourceAmbientNormal :
    (baseSubgroup (rho := MonoidHom.id (Equiv.Perm I)) P.normal).Normal :=
  baseSubgroup_normal _ P.normal

theorem ambientWreathAction_conjugation
    (g : PermutationWreathProduct P.ambient (MonoidHom.id (Equiv.Perm I)))
    (x : baseSubgroup (rho := MonoidHom.id (Equiv.Perm I)) P.normal) :
    normalCoordinates P.normal P.normalEquiv
      (conjugationAction (baseSubgroup (rho := MonoidHom.id (Equiv.Perm I)) P.normal) g x) =
      coordinateAction (P.ambientWreathAction I g) (normalCoordinates P.normal P.normalEquiv x) :=
  normalCoordinates_conjugation P.normal P.normalEquiv P.action P.action_conjugation g x

theorem ambientWreathAction_base (x : I → P.normal) :
    P.ambientWreathAction I (baseEmbedding (fun i => (x i : P.ambient))) =
      baseEmbedding (fun i => MulAut.conj (P.normalEquiv (x i))) := by
  apply PermutationWreathProduct.ext
  · funext i
    exact transportedAction_on_normal P.normal P.normalEquiv P.action P.action_conjugation (x i)
  · rfl

end Feit.CyclotomicMatchedPairRealization
