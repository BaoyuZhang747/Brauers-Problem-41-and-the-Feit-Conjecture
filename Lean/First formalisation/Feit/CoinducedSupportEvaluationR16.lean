import Feit.CoinductionSupport

/-! Actual coinduced maps are determined by their supported inducing vectors.
On one literal double coset, evaluation at its representative is injective.
No support basis, spanning assertion for double-coset operators, or Hom dimension is assumed. -/
noncomputable section
namespace Feit.CoinducedSupportEvaluationR16
open Representation CoinductionSupport

attribute [local instance] Classical.propDecidable

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (P : Subgroup G) (X : Representation K P V)

theorem indToCoind_mk (g : G) (v : V) :
    Rep.indToCoind (Rep.of X) (IndV.mk P.subtype X g v) =
      coind P.subtype X g⁻¹ (supportedUnit P X v) := by
  classical
  apply Subtype.ext
  funext x
  change (Rep.indToCoind (Rep.of X) (IndV.mk P.subtype X g v)).val x =
    (supportedUnit P X v).val (x * g⁻¹)
  calc
    _ = Rep.indToCoindAux (Rep.of X) g v x := by
      simp [Rep.indToCoind]
      rfl
    _ = _ := by
      change Rep.indToCoindAux (Rep.of X) g v x =
        Rep.indToCoindAux (Rep.of X) 1 v (x * g⁻¹)
      simpa only [one_mul] using
        (Rep.indToCoindAux_snd_mul_inv (A := Rep.of X) 1 x g v).symm

theorem hom_ext_supportedUnit [P.FiniteIndex] (Y : Representation K G W)
    (A B : IntertwiningMap (coind P.subtype X) Y)
    (h : ∀ v : V, A (supportedUnit P X v) = B (supportedUnit P X v)) : A = B := by
  classical
  have he : A.toLinearMap.comp (Rep.indToCoind (Rep.of X)) =
      B.toLinearMap.comp (Rep.indToCoind (Rep.of X)) := by
    apply IndV.hom_ext
    intro g
    apply LinearMap.ext
    intro v
    change A (Rep.indToCoind (Rep.of X) (IndV.mk P.subtype X g v)) =
      B (Rep.indToCoind (Rep.of X) (IndV.mk P.subtype X g v))
    rw [indToCoind_mk, A.isIntertwining, B.isIntertwining, h v]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hf := LinearMap.congr_fun (Rep.coindToInd_indToCoind (Rep.of X)) f
  change Rep.indToCoind (Rep.of X) (Rep.coindToInd (Rep.of X) f) = f at hf
  have hval := LinearMap.congr_fun he (Rep.coindToInd (Rep.of X) f)
  change A (Rep.indToCoind (Rep.of X) (Rep.coindToInd (Rep.of X) f)) =
    B (Rep.indToCoind (Rep.of X) (Rep.coindToInd (Rep.of X) f)) at hval
  exact (congrArg A hf).symm.trans (hval.trans (congrArg B hf))

def kernel (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (g : G) : Module.End K V :=
  (LinearMap.proj g).comp ((coindV P.subtype X).subtype.comp
    (A.toLinearMap.comp (supportedUnit P X).toLinearMap))

theorem kernel_left (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (p : P) (g : G) (v : V) :
    kernel P X A ((p : G) * g) v = X p (kernel P X A g v) :=
  (A (supportedUnit P X v)).property p g

theorem kernel_right (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (g : G) (p : P) (v : V) :
    kernel P X A (g * (p : G)) v = kernel P X A g (X p v) := by
  have hs := LinearMap.congr_fun ((supportedUnit P X).isIntertwining' p) v
  have hA := LinearMap.congr_fun (A.isIntertwining' (p : G)) (supportedUnit P X v)
  exact (congrArg (fun f : coindV P.subtype X => f.val g)
    ((congrArg A hs).trans hA)).symm

theorem kernel_doubleCoset
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (p q : P) (n : G) (v : V) :
    kernel P X A ((p : G) * n * (q : G)) v =
      X p (kernel P X A n (X q v)) := by
  rw [kernel_right, kernel_left]

theorem hom_ext_of_doubleCoset [P.FiniteIndex] (n : G)
    (A B : IntertwiningMap (coind P.subtype X) (coind P.subtype X))
    (hA : ∀ v x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) →
      kernel P X A x v = 0)
    (hB : ∀ v x, (¬ ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)) →
      kernel P X B x v = 0)
    (he : kernel P X A n = kernel P X B n) : A = B := by
  classical
  apply hom_ext_supportedUnit P X (coind P.subtype X)
  intro v
  apply Subtype.ext
  funext x
  change kernel P X A x v = kernel P X B x v
  by_cases hx : ∃ p : P, ∃ q : P, x = (p : G) * n * (q : G)
  · obtain ⟨p, q, rfl⟩ := hx
    rw [kernel_doubleCoset, kernel_doubleCoset, he]
  · rw [hA v x hx, hB v x hx]

end Feit.CoinducedSupportEvaluationR16
