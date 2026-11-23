import Feit.EvenDTrialityToralRawMatchedR44
import Feit.TrialityCoprimeOriginalVirtualReturnR44

/-! The original toral complementary-factor pair on the actual semidirect
upper and lower groups. Reuse the raw cohomology projector and same-actor
tensor to expose the virtual character already constructed in the R44
matched route; feed it directly to the retained ordinary determinant
endpoint. No central-cover descent, extension-existence, virtual pairing
or character-field conclusion is supplied. The true complement/positive
period/original torus source identification is still required when this
semidirect pair is placed on the manuscript's Am and Um. This is not an
application to the nonsplit U3. The repeated short composition exposes
previously internal data; it has no separate background-theory credit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators IsMulCommutative
namespace Feit.TrialityToralOriginalCoprimeR44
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

local instance lowerFinite : Finite (T ⋊[phiT] B) :=
  Finite.of_equiv (T × B) SemidirectProduct.equivProd.symm
local instance upperFinite : Finite (S ⋊[phiS] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

local notation "W" => (Finsupp.single (line (EvenDTrialityToralRawMatchedR44.lowerLine T phiT eta heta)) 1 : VirtualCharacter (T ⋊[phiT] B))

private theorem lower_values (x : T ⋊[phiT] B) :
    VirtualCharacter.character W x = et x.left := by
  simp only [VirtualCharacter.character_single, Int.cast_one, one_mul, line_apply,
    EvenDTrialityToralRawMatchedR44.lowerLine, MonoidHom.coe_mk, OneHom.coe_mk]

private theorem virtual_conjugate {G : Type} [Group G]
    (w : VirtualCharacter G) (g h : G) :
    VirtualCharacter.character w (h*g*h⁻¹) = VirtualCharacter.character w g := by
  unfold VirtualCharacter.character
  apply Finsupp.sum_congr
  intro xi coeff
  rw [Irr.apply_conj]

local instance torusFintype : Fintype T := Fintype.ofFinite _

include hsU horder hgen hpsi hKS hKT haS haT heta in
theorem original_coprime_pair
    [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hab : ∀ z t, (phiT z t : S) = phiS z t)
    [IsCyclic B]
    (chi : Irr S) (epsilon : ℤ) (hepsilon : epsilon*epsilon=1)
    (hDL : ∀ n : S, (Nat.card T : ℂ)⁻¹ * ∑ t : T, et t *
      eulerTrace C X ell normal (n,t) = (epsilon : ℂ) * chi n)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ Xo : CharacterExtensions (EvenDOriginalAmbientFibreR44.normal phiS)
        (EvenDOriginalVirtualMatchedR44.upper phiS chi),
    ∃ Yo : CharacterExtensions
        ((EvenDOriginalAmbientFibreR44.normal phiS).subgroupOf
          (EvenDOriginalAmbientFibreR44.lower phiS T phiT hab))
        (EvenDOriginalVirtualMatchedR44.lowerCharacter phiS T phiT hab et),
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure (et).field tau →
        ∃ ell : ((S ⋊[phiS] B) ⧸ EvenDOriginalAmbientFibreR44.normal phiS) →* ℂˣ,
          (∀ g : S ⋊[phiS] B, (tau (Xo.val.closureValue g) : ℂ) =
            (ell (QuotientGroup.mk' (EvenDOriginalAmbientFibreR44.normal phiS) g) : ℂ) * Xo g) ∧
          (∀ h : EvenDOriginalAmbientFibreR44.lower phiS T phiT hab,
            (tau (Yo.val.closureValue h) : ℂ) =
              (ell (QuotientGroup.mk' (EvenDOriginalAmbientFibreR44.normal phiS) (h : S ⋊[phiS] B)) : ℂ) * Yo h) := by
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
  let N0 := EvenDOriginalAmbientFibreR44.normal phiS
  let H0 := EvenDOriginalAmbientFibreR44.lower phiS T phiT hab
  let upper := EvenDOriginalVirtualMatchedR44.upper phiS chi
  let lower := EvenDOriginalVirtualMatchedR44.lowerCharacter phiS T phiT hab et
  let beta := EvenDOriginalAmbientFibreR44.fibreVirtual phiS T phiT hab V
  letI : IsCyclic ((S ⋊[phiS] B) ⧸ N0) :=
    (EvenDOriginalAmbientFibreR44.quotientEquiv phiS).isCyclic.mpr inferInstance
  have hbeta (x : VirtualDiagonalCentralizer.Ambient N0 H0) :
      VirtualCharacter.character beta x ∈ lower.field := by
    simp only [lower, EvenDOriginalVirtualMatchedR44.lowerCharacter,
      VirtualCentralizer.pullbackIrr_field]
    exact EvenDOriginalAmbientFibreR44.fibreVirtual_field phiS T phiT hab V (et).field hV x
  have hpair : characterInnerProduct
      (fun x : N0 × N0.subgroupOf H0 => VirtualCharacter.character beta
        (VirtualDiagonalCentralizer.normalProductInclusion N0 H0 x))
      (fun x => upper x.1 * star (lower x.2)) = 1 := by
    have htransport := EvenDOriginalAmbientFibreR44.fibreVirtual_pairing
      phiS T phiT hab V chi et
    have hsource : characterInnerProduct
        (fun x : S × T => VirtualCharacter.character V (SemidirectProduct.inl x))
        (fun x => chi x.1 * star (et x.2)) = 1 := by
      letI : Fintype (S × T) := Fintype.ofFinite _
      rw [characterInnerProduct_comm]
      exact hp1
    simpa only [beta, upper, lower, EvenDOriginalVirtualMatchedR44.upper,
      EvenDOriginalVirtualMatchedR44.lowerCharacter] using htransport.trans hsource
  have hf : upper.field ≤ lower.field := by
    simpa only [upper, lower, EvenDOriginalVirtualMatchedR44.upper,
      EvenDOriginalVirtualMatchedR44.lowerCharacter,
      VirtualCentralizer.pullbackIrr_field] using hfields
  obtain ⟨Xo, Yo, hreturn⟩ := TrialityCoprimeOriginalVirtualReturnR44.original_cyclic_pair
    N0 H0 (EvenDOriginalAmbientFibreR44.supplement phiS T phiT hab) upper lower
    (EvenDOriginalVirtualMatchedR44.upper_invariant phiS chi hchi)
    (EvenDOriginalVirtualMatchedR44.lower_invariant phiS T phiT hab et heti)
    hf beta hbeta hpair (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
  refine ⟨Xo, Yo, ?_⟩
  intro tau hfix
  exact hreturn tau (by simpa only [lower, EvenDOriginalVirtualMatchedR44.lowerCharacter,
    VirtualCentralizer.pullbackIrr_field] using hfix)

end Feit.TrialityToralOriginalCoprimeR44
