import Feit.CoinducedRadicalBaseChangeR13

/-! Literal coefficient inclusion on the actual coinduced function carrier.
It is injective and commutes with the same rationally normalized radical sum. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedCoefficientEmbeddingR13
open CoinducedScalarExtensionR13 CoinducedRadicalBaseChangeR13

variable {K F G I : Type*} [Field K] [Field F] [Algebra K F]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]

local instance subgroupFintype (P : Subgroup G) : Fintype P := Fintype.ofFinite _

def embed (P : Subgroup G) (rho : Representation K P (I → K))
    (f : Representation.coindV P.subtype rho) :
    Representation.coindV P.subtype (coordinateScalarExtension (algebraMap K F) rho) :=
  ⟨fun x i => algebraMap K F (f.val x i), by
    intro p x
    funext i
    rw [coordinate_apply]
    exact congrArg (algebraMap K F) (congrFun (f.property p x) i)⟩

theorem embed_apply (P : Subgroup G) (rho : Representation K P (I → K))
    (f : Representation.coindV P.subtype rho) (x : G) (i : I) :
    (embed (F := F) P rho f).val x i = algebraMap K F (f.val x i) := rfl

theorem embed_injective (P : Subgroup G) (rho : Representation K P (I → K)) :
    Function.Injective (embed (F := F) P rho) := by
  intro f g h
  apply Subtype.ext
  funext x i
  apply (algebraMap K F).injective
  exact congrArg (fun z => z.val x i) h

variable (P Q M W : Subgroup G)
  (rhoP : Representation K P (I → K)) (rhoQ : Representation K Q (I → K))
  (hMP : M ≤ P) (hMQ : M ≤ Q) (hWQ : W ≤ Q)
  (hnorm : M ≤ Subgroup.normalizer (W : Set G))
  (hfactor : ∀ q : Q, ∃ m : M, ∃ w : W, (q : G) = (m : G) * (w : G))
  (hcommon : ∀ m : M, rhoP (Subgroup.inclusion hMP m) =
    rhoQ (Subgroup.inclusion hMQ m))
  (hkernel : ∀ w : W, rhoQ (Subgroup.inclusion hWQ w) = 1)

theorem normalized_transfer_embed (k : ℕ) (f : Representation.coindV P.subtype rhoP) :
    embed (F := F) Q rhoQ ((k : K)⁻¹ •
      CoinducedRadicalFieldR13.transfer P Q M W rhoP rhoQ hMP hMQ hWQ
        hnorm hfactor hcommon hkernel f) =
      (k : F)⁻¹ • CoinducedRadicalFieldR13.transfer P Q M W
        (coordinateScalarExtension (algebraMap K F) rhoP)
        (coordinateScalarExtension (algebraMap K F) rhoQ) hMP hMQ hWQ hnorm hfactor
        (mapped_common P Q M rhoP rhoQ hMP hMQ hcommon)
        (mapped_kernel Q W rhoQ hWQ hkernel) (embed P rhoP f) := by
  apply Subtype.ext
  funext x i
  change algebraMap K F ((k : K)⁻¹ * _) = (k : F)⁻¹ * _
  simp only [CoinducedRadicalFieldR13.transfer_apply, Finset.sum_apply,
    embed_apply, map_mul, map_inv₀, map_natCast, map_sum]

end Feit.CoinducedCoefficientEmbeddingR13
