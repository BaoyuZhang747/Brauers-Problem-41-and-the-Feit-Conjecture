import Feit.EvenDOriginalTorusCharacterR44
import Feit.EvenDOriginalActorTensorR44
import Feit.EvenDOriginalVirtualMatchedR44
import Feit.EvenDTrialityA2FieldsR44

/-! The original regular-toral triality branch, after the same torus and
its original outer complement have been identified. The raw skew scheme
action and torus-only projection are constructed by the retained R44
producer. The lower extension is the actual eta(m,b)=eta(m) line on the
same full actor. Its tensor with the projected upper character, corrected
by the one ordinary DL sign, supplies the finite-cover/matched endpoint.
Upper invariance and field containment are deduced from this construction.

The explicit normal trace premise is the ordinary DL comparison on this
exact raw inverse image, together with its regular-series sign. It is not
a desired virtual pairing or a full-actor cohomology comparison. The O15
selected cocharacter-to-Borel binding, graph-kernel radical normalization,
original torus/parameter invariance, positive-power relations and O13/O14
true complement remain original application inputs; the positive field map
need not preserve the radical, and the full B action is constructed only
on the skew product;
this theorem does not cite those manuscript conclusions as background. The
returned actor is the transported conjugation image of S semidirect B; its
equality with the intended full chi stabilizer remains the original
complement/source identification. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators IsMulCommutative
namespace Feit.EvenDTrialityToralRawMatchedR44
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

variable {S : Type} [Group S] (T : Subgroup S) [IsMulCommutative T]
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
  (eta : T →* ℂˣ) (heta : ∀ b : B, ∀ t : T, eta (phiT b t) = eta t)


open EvenDTrialityA2FieldsR44 (line line_apply)
local notation "et" => line eta
include heta in
private theorem line_invariant (z : B) (t : T) : et (phiT z t) = et t := by
  simp only [line_apply, heta]
local notation "heti" => line_invariant T phiT eta heta
local notation "Theta" => EvenDOriginalTorusCharacterR44.projected k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT F hFS hFT hpower v hv hft hqc hdiag C ell et heti

/-- The lower line extends on the literal original torus-by-B group. -/
def lowerLine : T ⋊[phiT] B →* ℂˣ where
  toFun x := eta x.left
  map_one' := map_one eta
  map_mul' x y := by
    change eta (x.left * phiT x.right y.left) = eta x.left * eta y.left
    rw [map_mul, heta]

local instance lowerFinite : Finite (T ⋊[phiT] B) :=
  Finite.of_equiv (T × B) SemidirectProduct.equivProd.symm
local instance upperFinite : Finite (S ⋊[phiS] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

local notation "W" => (Finsupp.single (line (lowerLine T phiT eta heta)) 1 : VirtualCharacter (T ⋊[phiT] B))

private theorem lower_values (x : T ⋊[phiT] B) :
    VirtualCharacter.character W x = et x.left := by
  simp only [VirtualCharacter.character_single, Int.cast_one, one_mul, line_apply,
    lowerLine, MonoidHom.coe_mk, OneHom.coe_mk]

private theorem virtual_conjugate {G : Type} [Group G]
    (w : VirtualCharacter G) (g h : G) :
    VirtualCharacter.character w (h*g*h⁻¹) = VirtualCharacter.character w g := by
  unfold VirtualCharacter.character
  apply Finsupp.sum_congr
  intro xi coeff
  rw [Irr.apply_conj]

local instance torusFintype : Fintype T := Fintype.ofFinite _

include hsU horder hgen hpsi hKS hKT haS haT heta in
/-- In the toral A=A3 branch, construct the original matched pair from the
same raw normal DL trace. No upper extension, lower extension, virtual
coefficient-one character, invariance or upper field containment is assumed. -/
theorem exists_toral_original_matched
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hab : ∀ z t, (phiT z t : S) = phiS z t)
    (hT : T ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, phiS z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (chi : Irr S) (epsilon : ℤ) (hepsilon : epsilon*epsilon=1)
    (hDL : ∀ n : S, (Nat.card T : ℂ)⁻¹ * ∑ t : T, et t *
      eulerTrace C X ell normal (n,t) = (epsilon : ℂ) * chi n)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage (EvenDOriginalAmbientFibreR44.normal phiS)).map
          (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv phiS).symm).toMonoidHom),
      P.pair.alpha.field = (et).field := by
  have he : (epsilon : ℂ)*(epsilon : ℂ)=1 := by exact_mod_cast hepsilon
  have hdeg : (et).degree = 1 := by
    simp only [line, Irr.degree_ofOrdinary,
      OrdinaryIrreducibleCharacter.ofLinearCharacter_degree]
  have hrestriction (n : S) : VirtualCharacter.character Theta (SemidirectProduct.inl n) =
      (epsilon : ℂ)*chi n := by
    have hh := EvenDOriginalTorusCharacterR44.projected_restriction
      k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT
      F hFS hFT hpower v hv hft hqc hdiag C ell et heti hdeg
      (Finsupp.single chi epsilon) (by
        intro n
        simpa only [VirtualCharacter.character_single] using hDL n) n
    simpa only [VirtualCharacter.character_single] using hh
  have hvalues (x : S ⋊[phiS] B) : VirtualCharacter.character Theta x ∈ (et).field :=
    EvenDOriginalTorusCharacterR44.projected_field
      k i H a K sU hsU r horder hgen psi hpsi phiS phiT eS eT hKS hKT haS haT
      F hFS hFT hpower v hv hft hqc hdiag C ell et heti hp hInt (et).field le_rfl x
  have hrecover (n : S) : chi n =
      (epsilon : ℂ)*VirtualCharacter.character Theta (SemidirectProduct.inl n) := by
    rw [hrestriction, ← mul_assoc, he, one_mul]
  have hchi (z : B) (n : S) : chi (phiS z n) = chi n := by
    rw [hrecover, hrecover, SemidirectProduct.inl_aut]
    rw [map_inv (SemidirectProduct.inr : B →* S ⋊[phiS] B) z, virtual_conjugate]
  have hfields : chi.field ≤ (et).field := by
    apply characterField_le_iff.mpr
    intro n
    rw [hrecover]
    exact (et).field.mul_mem ((et).field.intCast_mem epsilon) (hvalues _)
  let V := epsilon • EvenDOriginalActorTensorR44.tensor phiS phiT Theta W
  have hV (x : EvenDOriginalActorTensorR44.D phiS phiT) :
      VirtualCharacter.character V x ∈ (et).field := by
    simp only [V, VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul]
    apply (et).field.mul_mem ((et).field.intCast_mem epsilon)
    apply EvenDOriginalActorTensorR44.tensor_field phiS phiT Theta W (et).field hvalues
    intro y
    rw [lower_values]
    exact mem_characterField (et : T → ℂ) y.left
  have hp0 := EvenDOriginalActorTensorR44.coefficient_from_restrictions
    phiS phiT Theta W (Finsupp.single chi epsilon) (Finsupp.single et 1)
    (fun n => by simpa only [VirtualCharacter.character_single] using hrestriction n)
    (fun t => by simp only [lower_values, VirtualCharacter.character_single,
      Int.cast_one, one_mul, SemidirectProduct.left_inl])
    chi et epsilon 1 (by simp) (by simp)
  have hp1 : characterInnerProduct
      (fun x : S × T => chi x.1 * star (et x.2))
      (fun x => VirtualCharacter.character V (SemidirectProduct.inl x)) = 1 := by
    simp only [V, VirtualCharacter.character_zsmul, Pi.smul_apply, zsmul_eq_mul]
    have hscale : characterInnerProduct
        (fun x : S × T => chi x.1 * star (et x.2))
        (fun x => (epsilon : ℂ) * VirtualCharacter.character
          (EvenDOriginalActorTensorR44.tensor phiS phiT Theta W) (SemidirectProduct.inl x)) =
        (epsilon : ℂ) * characterInnerProduct
          (fun x : S × T => chi x.1 * star (et x.2))
          (fun x => VirtualCharacter.character
            (EvenDOriginalActorTensorR44.tensor phiS phiT Theta W) (SemidirectProduct.inl x)) := by
      unfold characterInnerProduct
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      ring
    rw [hscale, hp0]
    simpa only [mul_one, Int.cast_one] using he
  apply EvenDOriginalVirtualMatchedR44.exists_original_matched
    phiS T phiT hab hT hcentre houter chi et hchi heti hfields V hV
  · letI : Fintype (S × T) := Fintype.ofFinite _
    rw [characterInnerProduct_comm]
    exact hp1
  · exact hBrauer

end Feit.EvenDTrialityToralRawMatchedR44
