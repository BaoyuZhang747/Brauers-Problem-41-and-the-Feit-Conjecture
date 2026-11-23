import Feit.EvenDRightTorusProjectorR44
import Feit.F4RawLangActionR35

/-! Bind the A2 torus projector to the literal raw Lang pullback.
The full semidirect action is constructed from translations and the original
scheme automorphisms; it is not supplied as an abstract cohomological action.
The original actor E is retained even when its action has a kernel.

The original D4 product scheme, radical normalization, automorphism/translation
dictionary, finite-type/separatedness properties and normal DL comparison
remain explicit inputs. The same construction applies to the upper and lower
raw varieties. Here c must be an actual scheme automorphism action, such as
the constructed cyclic permutation on the product scheme; positive Frobenius
on the original scheme must not be substituted for such an automorphism.
This does not assert that the original geometric inputs have already been
instantiated for the manuscript's chosen torus and parabolics. -/

noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.EvenDRawTorusGeometryR44
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8 F4EqualTorusStabilizerR35

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

variable {G U : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) [Mono i.hom.hom] (F : End G)
  {S T E : Type} [Group S] [CommGroup T] [Group E]
  [Finite S] [Finite T] [Finite E]
  (a : E →* MulAut S) (b : E →* MulAut T)
  (eS : S →* (base k ⟶ G.X)) (eT : T →* (base k ⟶ G.X))
  (v : T →* Aut U)
  (hv : ∀ t, Normalizes k (i := i) (eT t) (v t).hom)
  (hS : ∀ s, eS s ≫ F.hom.hom = eS s)
  (hT : ∀ t, eT t ≫ F.hom.hom = eT t)
  (c : E →* Aut G) (u : E →* Aut U)
  (hu : ∀ e, i ≫ (c e).hom = (u e).hom ≫ i)
  (hc : ∀ e, (c e).hom ≫ F = F ≫ (c e).hom)
  (hca : ∀ e s, eS (a e s) = eS s ≫ (c e).hom.hom.hom)
  (hcb : ∀ e t, eT (b e t) = eT t ≫ (c e).hom.hom.hom)

local notation "Y" => pullback (F4RawLangActionR35.langMap k F) i.hom.hom

/-- The original full actor acts on the actual inverse-image scheme. -/
def action : Carrier a b →* Aut Y :=
  F4RawLangActionR35.action k i F eS eT v hv hS hT c u hu hc
    (productAction a b) (fun e x => hca e x.1) (fun e x => hcb e x.2)

/-- On the normal subgroup it is the same literal left/right translation,
with no change of torus parameter or group carrier. -/
theorem action_normal (s : S) (t : T) :
    action k i F a b eS eT v hv hS hT c u hu hc hca hcb
      (SemidirectProduct.inl (s,t)) =
      F4RawLangActionR35.normalAction k i F eS eT v hv hS hT (s,t) := by
  simp [action, F4RawLangActionR35.action]

theorem action_on_raw (x : Carrier a b) :
    (action k i F a b eS eT v hv hS hT c u hu hc hca hcb x).hom ≫
      pullback.fst (F4RawLangActionR35.langMap k F) i.hom.hom =
      pullback.fst (F4RawLangActionR35.langMap k F) i.hom.hom ≫
        (c x.right).hom.hom.hom ≫
          SchemeGroupTranslationsR8.translate k G (eS x.left.1) (eT x.left.2) :=
  F4RawLangActionR35.action_on_raw k i F eS eT v hv hS hT c u hu hc
    (productAction a b) (fun e y => hca e y.1) (fun e y => hcb e y.2) x

variable
  (hft : LocallyOfFiniteType
    (pullback (F4RawLangActionR35.langMap k F) i.hom.hom).hom)
  (hqc : QuasiCompact
    (pullback (F4RawLangActionR35.langMap k F) i.hom.hom).hom)
  (hdiag : IsClosedImmersion (pullback.diagonal
    (pullback (F4RawLangActionR35.langMap k F) i.hom.hom).hom))

/-- The cohomology geometry has exactly the raw Lang inverse image as object. -/
def geometry : Geometry k where
  obj := Y
  locallyOfFiniteType := hft
  quasiCompact := hqc
  closedDiagonal := hdiag

local notation "X" => geometry k i F hft hqc hdiag
local notation "rho" => action k i F a b eS eT v hv hS hT c u hu hc hca hcb
local notation "normal" => F4RawLangActionR35.normalAction k i F eS eT v hv hS hT

variable {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
  (eta : Irr T) (heta : ∀ e : E, ∀ t : T, eta (b e t) = eta t)

/-- Project only on the right torus, retaining S semidirect the full E. -/
def projected : VirtualCharacter (S ⋊[a] E) :=
  EvenDRightTorusProjectorR44.cohomological a b eta heta C X ell rho

theorem projected_field [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (K : IntermediateField ℚ ℂ)
    (hfield : eta.field ≤ K) (x : S ⋊[a] E) :
    VirtualCharacter.character
      (projected k i F a b eS eT v hv hS hT c u hu hc hca hcb
        hft hqc hdiag C ell eta heta) x ∈ K :=
  EvenDRightTorusProjectorR44.cohomological_field a b eta heta C X ell rho
    hp hInt K hfield x

local instance torusFintype : Fintype T := Fintype.ofFinite _

/-- Only the NORMAL raw-trace comparison is supplied. The restriction of
the actually constructed full-actor projected character is a deduction. -/
theorem projected_restriction (hdegree : eta.degree = 1)
    (R : VirtualCharacter S)
    (hDL : ∀ s : S, (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C X ell normal (s,t) = VirtualCharacter.character R s) (s : S) :
    VirtualCharacter.character
      (projected k i F a b eS eT v hv hS hT c u hu hc hca hcb
        hft hqc hdiag C ell eta heta) (SemidirectProduct.inl s) =
      VirtualCharacter.character R s := by
  apply EvenDRightTorusProjectorR44.cohomological_restriction a b eta heta C X ell rho
    hdegree R
  intro n
  have htrace (t : T) : eulerTrace C X ell rho (SemidirectProduct.inl (n,t)) =
      eulerTrace C X ell normal (n,t) := by
    exact congrArg (fun f : Aut (X).obj => eulerTrace C X ell (MonoidHom.id _) f)
      (action_normal k i F a b eS eT v hv hS hT c u hu hc hca hcb n t)
  simp_rw [htrace]
  exact hDL n

end Feit.EvenDRawTorusGeometryR44
