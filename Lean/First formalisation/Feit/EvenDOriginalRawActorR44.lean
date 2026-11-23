import Feit.EvenDRawTorusGeometryR44
import Feit.HomogeneousSkewOriginalSemidirectR8
import Feit.SchemeAutomorphismRestrictionR8
import Feit.SkewFaithfulRestrictionR8
import Feit.F4ProductFixedPointsR35
import Feit.EvenDOriginalSplitWrapR43

/-! Construct the raw-torus action from the original field/graph actor.
Only the kernel H has an action by automorphisms on the original group
scheme. The positive field map is an endomorphism. Their categorical skew
construction produces actual automorphisms on the product scheme, with the
same B and any action kernel retained. The original generator period gives
the pure cyclic rotation in the split case by the retained R43 theorem.

No full product action, torus-tuple normalization or product-point covariance
is supplied: these are constructed from the original maps and inclusion
squares. The original D4 scheme/radical/torus realization is still an input;
no DL comparison or final character is assumed or claimed in this module. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalRawActorR44
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {G U : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) [Mono i] [Mono i.hom.hom]
  {B : Type} [Group B] (H : Subgroup B) [H.Normal] (a : B)
  (K : H →* Aut G) (sU : H → Aut U)
  (hsU : ∀ h, i ≫ (K h).hom = (sU h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a) = r+1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom)

local notation "inc" => productMap i (r+1)
local notation "Phi" => skewEnd G (K (powerElement H a)) psi (r+1)
local notation "c" => CategoricalSkewAmbientActionR8.ambientAction G H a K r horder hgen
local notation "hpres" => CategoricalSkewRadicalActionR8.ambient_normalizes i H a K sU hsU r horder hgen

local instance productMono : Mono (productMap i (r+1)) :=
  SkewFaithfulRestrictionR8.productMap_mono i (r+1)
local instance productUnderlyingMono : Mono (productMap i (r+1)).hom.hom :=
  F4ProductFixedPointsR35.product_mono k r i

/-- Coherence of radical restrictions is derived from the original monic
inclusion, instead of assuming a full B-action on the radical. -/
def radicalAction : B →* Aut (product U (r+1)) :=
  SchemeAutomorphismRestrictionR8.action inc c hpres

theorem radical_square (b : B) :
    inc ≫ (c b).hom =
      (radicalAction k i H a K sU hsU r horder hgen b).hom ≫ inc :=
  SchemeAutomorphismRestrictionR8.action_square inc c hpres b

variable {S T : Type} [Group S] [CommGroup T]
  (phiS : B →* MulAut S) (phiT : B →* MulAut T)
  (eS : S →* (base k ⟶ G.X)) (eT : T →* (base k ⟶ G.X))
  (hKS : ∀ (h : H) n, eS n ≫ (K h).hom.hom.hom = eS (phiS h n))
  (hKT : ∀ (h : H) t, eT t ≫ (K h).hom.hom.hom = eT (phiT h t))
  (haS : ∀ n, eS n ≫ psi.hom.hom = eS (phiS a n))
  (haT : ∀ t, eT t ≫ psi.hom.hom = eT (phiT a t))
  (F : End G)
  (hFS : ∀ n, eS n ≫ F.hom.hom = eS n)
  (hFT : ∀ t, eT t ≫ F.hom.hom = eT t)
  (hpower : (psi^(r+1) : End G) = F ≫ (K (powerElement H a)).hom)
  (v : T →* Aut U)
  (hv : ∀ t, Normalizes k (i := i) (eT t) (v t).hom)

local notation "eST" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eS
local notation "eTT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eT
local notation "cU" => radicalAction k i H a K sU hsU r horder hgen
local notation "hcU" => radical_square k i H a K sU hsU r horder hgen
local notation "hcF" => CategoricalSkewAmbientCommutationR8.ambient_commutes G H a K r horder hgen psi hpsi
local notation "hcovS" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eS phiS H a K horder hgen hKS haS
local notation "hcovT" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eT phiT H a K horder hgen hKT haT
local notation "hfixS" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H a K r psi eS F hFS hpower
local notation "hfixT" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H a K r psi eT F hFT hpower

/-- Torus conjugation is taken component by component on the forward tuple. -/
def torusRadicalAction : T →* Aut (product U (r+1)) :=
  FiniteProductAutomorphismActionR8.action (fun _ : Fin (r+1) => U)
    (fun j => v.comp ((phiT a)^j.val).toMonoidHom)

include haT hv in
theorem torus_tuple_normalizes (t : T) :
    Normalizes k (i := inc) (eTT t)
      (torusRadicalAction k a r phiT v t).hom := by
  change Normalizes k
    (i := HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r+1))
      (fun _ => G) (fun _ => U) (fun _ => i)) (eTT t)
    (FiniteProductAutomorphismActionR8.automorphism (fun _ : Fin (r+1) => U)
      (fun j => v (((phiT a)^j.val) t))).hom
  apply GroupSchemeProductNormalizerR8.normalizes
  intro j
  rw [HomogeneousSkewOriginalPointCovarianceR8.tuple_coordinate,
    HomogeneousSkewOriginalPointCovarianceR8.power_point k G psi eT phiT a haT]
  exact hv _

/-- The actual full actor acts on the literal raw skew-Lang inverse image.
Every action/covariance/normalization argument is the construction above. -/
def action : F4EqualTorusStabilizerR35.Carrier phiS phiT →*
    Aut (pullback (F4RawLangActionR35.langMap k Phi) (inc).hom.hom) :=
  F4RawLangActionR35.action k inc Phi eST eTT
    (torusRadicalAction k a r phiT v)
    (torus_tuple_normalizes k i a r psi phiT eT haT v hv)
    hfixS hfixT c cU hcU hcF
    (F4EqualTorusStabilizerR35.productAction phiS phiT)
    (fun b x => (hcovS b x.1).symm) (fun b x => (hcovT b x.2).symm)

/-- The defining translation formula on the original same-group tuples. -/
theorem action_on_raw (x : F4EqualTorusStabilizerR35.Carrier phiS phiT) :
    (action k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT
      hKS hKT haS haT F hFS hFT hpower v hv x).hom ≫
      pullback.fst (F4RawLangActionR35.langMap k Phi) (inc).hom.hom =
      pullback.fst (F4RawLangActionR35.langMap k Phi) (inc).hom.hom ≫
        (c x.right).hom.hom.hom ≫
          SchemeGroupTranslationsR8.translate k (product G (r+1))
            (eST x.left.1) (eTT x.left.2) :=
  F4RawLangActionR35.action_on_raw k inc Phi eST eTT
    (torusRadicalAction k a r phiT v)
    (torus_tuple_normalizes k i a r psi phiT eT haT v hv)
    hfixS hfixT c cU hcU hcF
    (F4EqualTorusStabilizerR35.productAction phiS phiT)
    (fun b y => (hcovS b y.1).symm) (fun b y => (hcovT b y.2).symm) x

end Feit.EvenDOriginalRawActorR44
