import Feit.CoinducedCoefficientEmbeddingR13
import Feit.CoinducedRadicalEquivalenceR13

/-! The same normalized sums are inverse over the original coefficient field.
Their inverse identities are reflected through literal coefficient inclusion
from the proved complex radical equivalence, without assuming a field model. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CoinducedRadicalFieldEquivalenceR13
open CoinducedCoefficientEmbeddingR13 CoinducedRadicalBaseChangeR13

variable {K G I : Type*} [Field K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]

local instance subgroupFintype (P : Subgroup G) : Fintype P := Fintype.ofFinite _

variable (P Q M U W : Subgroup G)
  (rhoP : Representation K P (I → K)) (rhoQ : Representation K Q (I → K))
  (hMP : M ≤ P) (hMQ : M ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hnormU : M ≤ Subgroup.normalizer (U : Set G))
  (hnormW : M ≤ Subgroup.normalizer (W : Set G))
  (hfactorP : ∀ p : P, ∃ m : M, ∃ u : U, (p : G) = (m : G) * (u : G))
  (hfactorQ : ∀ q : Q, ∃ m : M, ∃ w : W, (q : G) = (m : G) * (w : G))
  (hcommon : ∀ m : M, rhoP (Subgroup.inclusion hMP m) =
    rhoQ (Subgroup.inclusion hMQ m))
  (hkernelP : ∀ u : U, rhoP (Subgroup.inclusion hUP u) = 1)
  (hkernelQ : ∀ w : W, rhoQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥) (hMU : M ⊓ U = ⊥) (hMW : M ⊓ W = ⊥)
  (k : ℕ) (hk : 0 < k) (hU : Nat.card U = k ^ 2) (hW : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap K ℂ) rhoP))]

def normalizedEquiv :
    (Representation.coind P.subtype rhoP).Equiv (Representation.coind Q.subtype rhoQ) := by
  let F := (k : K)⁻¹ • CoinducedRadicalFieldR13.transfer P Q M W rhoP rhoQ
    hMP hMQ hWQ hnormW hfactorQ hcommon hkernelQ
  let B := (k : K)⁻¹ • CoinducedRadicalFieldR13.transfer Q P M U rhoQ rhoP
    hMQ hMP hUP hnormU hfactorP (fun m => (hcommon m).symm) hkernelP
  let E := CoinducedRadicalEquivalenceR13.normalizedEquiv P Q M U W
    (coordinateScalarExtension (algebraMap K ℂ) rhoP)
    (coordinateScalarExtension (algebraMap K ℂ) rhoQ)
    hMP hMQ hUP hWQ hnormU hnormW hfactorP hfactorQ
    (mapped_common P Q M rhoP rhoQ hMP hMQ hcommon)
    (mapped_kernel P U rhoP hUP hkernelP)
    (mapped_kernel Q W rhoQ hWQ hkernelQ) hWP hMU hMW k hk hU hW
  have hf (f : Representation.coindV P.subtype rhoP) :
      embed (F := ℂ) Q rhoQ (F f) = E (embed P rhoP f) := by
    rw [show F f = (k : K)⁻¹ • CoinducedRadicalFieldR13.transfer
      P Q M W rhoP rhoQ hMP hMQ hWQ hnormW hfactorQ hcommon hkernelQ f from rfl]
    rw [normalized_transfer_embed]
    apply Subtype.ext
    rfl
  have hb (f : Representation.coindV Q.subtype rhoQ) :
      embed (F := ℂ) P rhoP (B f) = E.symm (embed Q rhoQ f) := by
    rw [show B f = (k : K)⁻¹ • CoinducedRadicalFieldR13.transfer
      Q P M U rhoQ rhoP hMQ hMP hUP hnormU hfactorP
        (fun m => (hcommon m).symm) hkernelP f from rfl]
    rw [normalized_transfer_embed]
    apply Subtype.ext
    rfl
  have hBF : B.toLinearMap.comp F.toLinearMap = 1 := by
    apply LinearMap.ext
    intro f
    apply embed_injective (F := ℂ) P rhoP
    change embed P rhoP (B (F f)) = embed P rhoP f
    rw [hb, hf, Representation.Equiv.symm_apply_apply]
  have hFB : F.toLinearMap.comp B.toLinearMap = 1 := by
    apply LinearMap.ext
    intro f
    apply embed_injective (F := ℂ) Q rhoQ
    change embed Q rhoQ (F (B f)) = embed Q rhoQ f
    rw [hf, hb, Representation.Equiv.apply_symm_apply]
  exact Representation.Equiv.mk
    (LinearEquiv.ofLinearMap F.toLinearMap B.toLinearMap hFB hBF) F.isIntertwining'

theorem normalizedEquiv_apply (f : Representation.coindV P.subtype rhoP) (x : G) :
    (normalizedEquiv P Q M U W rhoP rhoQ hMP hMQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hMU hMW k hk hU hW f).val x =
      (k : K)⁻¹ • ∑ w : W, f.val ((w : G)⁻¹ * x) := rfl

theorem normalizedEquiv_symm_apply (f : Representation.coindV Q.subtype rhoQ) (x : G) :
    ((normalizedEquiv P Q M U W rhoP rhoQ hMP hMQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hMU hMW k hk hU hW).symm f).val x =
      (k : K)⁻¹ • ∑ u : U, f.val ((u : G)⁻¹ * x) := rfl

end Feit.CoinducedRadicalFieldEquivalenceR13
