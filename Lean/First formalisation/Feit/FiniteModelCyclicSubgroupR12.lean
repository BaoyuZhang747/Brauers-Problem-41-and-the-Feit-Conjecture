import Feit.CyclicImageStepR8
import Feit.FiniteModelSteinbergPowerR11

/-! Select the canonical positive power for a subgroup of the original cyclic
image. The SAME scheme endomorphism retains its finite-field model and its
return is exactly F at the order of the selected subgroup. Identification of
that cyclic image with a character stabilizer remains an explicit source step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelCyclicSubgroupR12

variable (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {Q : Type*} [CommGroup Q] [Finite Q]

theorem selected_power (sigma F : End G)
    (hD : FiniteModelSteinbergR11.Domain K k G sigma)
    (phi : Q) (E : Subgroup Q) (hE : E ≤ Subgroup.zpowers phi)
    (hreturn : sigma ^ orderOf phi = F) :
    0 < orderOf phi / Nat.card E ∧
    E = Subgroup.zpowers (phi ^ (orderOf phi / Nat.card E)) ∧
    orderOf (phi ^ (orderOf phi / Nat.card E)) = Nat.card E ∧
    FiniteModelSteinbergR11.Domain K k G
      (sigma ^ (orderOf phi / Nat.card E)) ∧
    (sigma ^ (orderOf phi / Nat.card E)) ^ Nat.card E = F := by
  obtain ⟨_, hpos, hmul, hgen, horder⟩ :=
    CyclicImageStepR8.subgroup_data phi E hE
  refine ⟨hpos, hgen, horder,
    FiniteModelSteinbergPowerR11.domain_power K k G sigma hD _ hpos, ?_⟩
  rw [← pow_mul, hmul, hreturn]

end Feit.FiniteModelCyclicSubgroupR12
