import Feit.F4ProductCyclePointsR35

/-! The actual component torus conjugations give an action on the radical
product. Its normalizer equation is proved for the same descending tuple;
no stability of the radical under delta is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.F4ProductRadicalActionR35
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 F4ProductCyclePointsR35
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
  (delta : End G) (r : ℕ) {M : Type} [Group M] (phi : MulAut M)
  (e : M →* (base k ⟶ G.X))
  (he : ∀ m, e (phi m) = e m ≫ delta.hom.hom)
  (v0 : M →* Aut U)
  (hv0 : ∀ m, Normalizes k (i := i) (e m) (v0 m).hom)

def radicalAction : M →* Aut (product U (r+1)) :=
  FiniteProductAutomorphismActionR8.action (fun _ : Fin (r+1) => U)
    (fun j => v0.comp (phi^(r+1-j.val)).toMonoidHom)

include he hv0 in
theorem tuple_normalizes (m : M) :
    Normalizes k (i := productMap i (r+1)) (tuple k delta r e m)
      (radicalAction k r phi v0 m).hom := by
  change Normalizes k
    (i := HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r+1))
      (fun _ => G) (fun _ => U) (fun _ => i)) (tuple k delta r e m)
    (FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (r+1) => U)
      (fun j => v0 ((phi^(r+1-j.val)) m))).hom
  apply GroupSchemeProductNormalizerR8.normalizes
  intro j
  rw [tuple_projection k delta r phi e he]
  exact hv0 _

end Feit.F4ProductRadicalActionR35
