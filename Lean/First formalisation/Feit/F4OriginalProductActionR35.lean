import Feit.F4RawLangActionR35
import Feit.F4ProductCycleActionsR35
import Feit.F4ProductRadicalActionR35
import Feit.F4ProductFixedPointsR35
import Feit.F4EqualTorusStabilizerR35

/-! The original product action on the literal raw Lang inverse image.
All fixed-tuple, radical normalization and cyclic compatibility inputs are
the native constructions for the same positive delta and the same carrier. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.F4OriginalProductActionR35
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 F4ProductCycleR35 F4ProductCyclePointsR35
open F4ProductCycleActionsR35 F4ProductRadicalActionR35 F4ProductFixedPointsR35
open FixedFrobeniusRestrictionR6 F4EqualTorusStabilizerR35
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
  [Mono i.hom.hom] (delta : End G) (r : ℕ)
  {N M : Type} [Group N] [CommGroup M]
  (phiN : MulAut N) (phiM : MulAut M)
  (eN : N →* (base k ⟶ G.X)) (eM : M →* (base k ⟶ G.X))
  (heN : ∀ n, eN (phiN n) = eN n ≫ delta.hom.hom)
  (heM : ∀ m, eM (phiM m) = eM m ≫ delta.hom.hom)
  (hN : phiN^(r+1) = 1) (hM : phiM^(r+1) = 1)
  (v0 : M →* Aut U) (hv0 : ∀ m, Normalizes k (i := i) (eM m) (v0 m).hom)

def action : Carrier (cyclicHom (r+1) phiN hN) (cyclicHom (r+1) phiM hM) →*
    Aut (pullback (F4RawLangActionR35.langMap k (frobenius G delta r))
      (productMap i (r+1)).hom.hom) := by
  letI : Mono (productMap i (r+1)).hom.hom := product_mono k r i
  exact F4RawLangActionR35.action k (productMap i (r+1)) (frobenius G delta r)
    (tuple k delta r eN) (tuple k delta r eM) (radicalAction k r phiM v0)
    (tuple_normalizes k i delta r phiM eM heM v0 hv0)
    (tuple_fixed k delta r phiN eN heN hN) (tuple_fixed k delta r phiM eM heM hM)
    (rotationAction G r) (rotationAction U r)
    (inclusion_cyclic i r) (cyclic_commutes r delta)
    (productAction (cyclicHom (r+1) phiN hN) (cyclicHom (r+1) phiM hM))
    (fun z x => tuple_cyclic k delta r phiN eN heN hN z x.1)
    (fun z x => tuple_cyclic k delta r phiM eM heM hM z x.2)

theorem action_on_raw
    (x : Carrier (cyclicHom (r+1) phiN hN) (cyclicHom (r+1) phiM hM)) :
    (action k i delta r phiN phiM eN eM heN heM hN hM v0 hv0 x).hom ≫
        pullback.fst (F4RawLangActionR35.langMap k (frobenius G delta r))
          (productMap i (r+1)).hom.hom =
      pullback.fst (F4RawLangActionR35.langMap k (frobenius G delta r))
          (productMap i (r+1)).hom.hom ≫ (rotationAction G r x.right).hom.hom.hom ≫
        SchemeGroupTranslationsR8.translate k (product G (r+1))
          (tuple k delta r eN x.left.1) (tuple k delta r eM x.left.2) := by
  letI : Mono (productMap i (r+1)).hom.hom := product_mono k r i
  exact F4RawLangActionR35.action_on_raw k (productMap i (r+1)) (frobenius G delta r)
    (tuple k delta r eN) (tuple k delta r eM) (radicalAction k r phiM v0)
    (tuple_normalizes k i delta r phiM eM heM v0 hv0)
    (tuple_fixed k delta r phiN eN heN hN) (tuple_fixed k delta r phiM eM heM hM)
    (rotationAction G r) (rotationAction U r)
    (inclusion_cyclic i r) (cyclic_commutes r delta)
    (productAction (cyclicHom (r+1) phiN hN) (cyclicHom (r+1) phiM hM))
    (fun z y => tuple_cyclic k delta r phiN eN heN hN z y.1)
    (fun z y => tuple_cyclic k delta r phiM eM heM hM z y.2) x

end Feit.F4OriginalProductActionR35
