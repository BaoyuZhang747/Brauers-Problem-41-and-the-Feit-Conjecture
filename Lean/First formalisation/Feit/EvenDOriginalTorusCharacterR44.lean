import Feit.EvenDOriginalRawActorR44

/-! The A2 projected character from the original same-actor raw construction.
Only kernel automorphisms and a positive field endomorphism are input. The
full product scheme action is constructed by OriginalRawActor, and the torus
projector retains that full original B and the original eta. The only trace
comparison is on the same literal normal S x T action; field values and the
full-actor integral projected character are derived.

Original D4 scheme/radical/source identification and the ordinary DL normal
comparison are still explicit application obligations. This is not a claim
of a completed whole triality proposition. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.EvenDOriginalTorusCharacterR44
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open ClassicalCompactSupportInterfaceR8 EvenDOriginalRawActorR44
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

local notation "rho" => EvenDOriginalRawActorR44.action k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT F hFS hFT hpower v hv
local notation "normal" => F4RawLangActionR35.normalAction k inc Phi eST eTT (torusRadicalAction k a r phiT v) (torus_tuple_normalizes k i a r psi phiT eT haT v hv) hfixS hfixT

variable [Finite S] [Finite T] [Finite B]
  (hft : LocallyOfFiniteType
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hqc : QuasiCompact
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom)
  (hdiag : IsClosedImmersion (pullback.diagonal
    (pullback (F4RawLangActionR35.langMap k
      (skewEnd G (K (powerElement H a)) psi (r+1)))
      (productMap i (r+1)).hom.hom).hom))

local notation "X" => EvenDRawTorusGeometryR44.geometry k inc Phi hft hqc hdiag

variable {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
  (eta : Irr T) (heta : ∀ b : B, ∀ t : T, eta (phiT b t) = eta t)

/-- Actual integral projected character on the original S semidirect B. -/
def projected : VirtualCharacter (S ⋊[phiS] B) :=
  EvenDRightTorusProjectorR44.cohomological phiS phiT eta heta C X ell rho

local notation "Theta" => projected k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT F hFS hFT hpower v hv hft hqc hdiag C ell eta heta

/-- The field bound is inherited from the SAME original torus eta. -/
theorem projected_field [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (L : IntermediateField ℚ ℂ)
    (hetaL : eta.field ≤ L) (x : S ⋊[phiS] B) :
    VirtualCharacter.character Theta x ∈ L :=
  EvenDRightTorusProjectorR44.cohomological_field phiS phiT eta heta C X ell rho
    hp hInt L hetaL x

local instance torusFintype : Fintype T := Fintype.ofFinite _

/-- No full-fibre trace comparison is input. The normal comparison is on
this construction's original positive-power tuples and raw inverse image. -/
theorem projected_restriction (hdegree : eta.degree = 1)
    (R : VirtualCharacter S)
    (hDL : ∀ n : S, (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C X ell normal (n,t) = VirtualCharacter.character R n) (n : S) :
    VirtualCharacter.character Theta (SemidirectProduct.inl n) =
      VirtualCharacter.character R n := by
  refine EvenDRightTorusProjectorR44.cohomological_restriction
    phiS phiT eta heta C X ell rho hdegree R ?_ n
  intro z
  have hnormal (t : T) : rho (SemidirectProduct.inl (z,t)) = normal (z,t) := by
    simp only [EvenDOriginalRawActorR44.action, F4RawLangActionR35.action,
      SemidirectProduct.lift_inl]
  have htrace (t : T) : eulerTrace C X ell rho (SemidirectProduct.inl (z,t)) =
      eulerTrace C X ell normal (z,t) :=
    congrArg (fun f : Aut (X).obj => eulerTrace C X ell (MonoidHom.id _) f) (hnormal t)
  simp_rw [htrace]
  exact hDL z

end Feit.EvenDOriginalTorusCharacterR44