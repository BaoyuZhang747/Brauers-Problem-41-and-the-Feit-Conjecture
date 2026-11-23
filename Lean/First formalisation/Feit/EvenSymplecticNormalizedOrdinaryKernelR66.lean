import Feit.EvenSymplecticNormalizedOrdinaryGeometryR66
import Feit.HomogeneousConjugateLangR8
import Feit.CompactSupportIsomorphismR8
import Feit.FiniteBimoduleContractionR8
import Feit.VirtualFiberProductTransport
import Feit.IrrGaloisActions
import Feit.GroupSchemeInnerEndR12

/-! Actual ordinary DL kernel transport at the SAME rational normalization witness.
The original and normalized radical/image inclusions, quotient geometries and
translation actions are constructed literally. Conjugacy of the scheme actions
is derived through the quotient universal property and both Lang projections.
Only the original ordinary-DL definition is an operator premise; its normalized
form, for every character in the transported series, is the conclusion.
This is not the later selected-power product/BDR comparison or matched result. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
namespace Feit.EvenSymplecticNormalizedOrdinaryKernelR66
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientOrbitR8 HomogeneousLangFiberR8
open GroupSchemeImageNormalizerR8 GroupSchemeConjugatedFixedInclusionR12
open GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open ClassicalCompactSupportInterfaceR8 VirtualFiberProduct

/- Private mechanism, consumed only by the SAME-h ordinary-geometry theorem. -/
private theorem conjugate_action_square
    (k : Type) [Field k]
    {G G' U J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (j : J ⟶ G) (a : G ≅ G')
    (Q : QuotientData k G U i) (T : QuotientData k G J j)
    (Q' : QuotientData k G' U (i ≫ a.hom))
    (T' : QuotientData k G' J (j ≫ a.hom))
    (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
      (GroupSchemeIntersectionR8.inclusion k i j))
    (W' : QuotientData k G'
      (GroupSchemeIntersectionR8.group k (i ≫ a.hom) (j ≫ a.hom))
      (GroupSchemeIntersectionR8.inclusion k (i ≫ a.hom) (j ≫ a.hom)))
    (O : W.quotient ⟶ Q.quotient ⨯ T.quotient)
    (O' : W'.quotient ⟶ Q'.quotient ⨯ T'.quotient)
    (hO : W.quotientMap ≫ O = prod.lift Q.quotientMap T.quotientMap)
    (hO' : W'.quotientMap ≫ O' = prod.lift Q'.quotientMap T'.quotientMap)
    (F : G ⟶ G) (F' : G' ⟶ G') (step : U ⟶ J)
    (hstep : i ≫ F = step ≫ j) (hF : a.hom ≫ F' = F ≫ a.hom)
    {N M N' M' : Type} [Group N] [Group M] [Group N'] [Group M']
    (eN : N ≃* N') (eM : M ≃* M')
    (left : N →* (base k ⟶ G.X)) (right : M →* (base k ⟶ G.X))
    (left' : N' →* (base k ⟶ G'.X)) (right' : M' →* (base k ⟶ G'.X))
    (hleft : ∀ n, left n ≫ a.hom.hom.hom = left' (eN n))
    (hright : ∀ m, right m ≫ a.hom.hom.hom = right' (eM m))
    (s : M → CategoryTheory.Aut U) (t : M → CategoryTheory.Aut J)
    (s' : M' → CategoryTheory.Aut U) (t' : M' → CategoryTheory.Aut J)
    (hs : ∀ m, Normalizes k (i := i) (right m) (s m).hom)
    (ht : ∀ m, Normalizes k (i := j) (right m) (t m).hom)
    (hs' : ∀ m, Normalizes k (i := i ≫ a.hom) (right' m) (s' m).hom)
    (ht' : ∀ m, Normalizes k (i := j ≫ a.hom) (right' m) (t' m).hom)
    (hlF : ∀ n, left n ≫ F.hom.hom = left n)
    (hrF : ∀ m, right m ≫ F.hom.hom = right m)
    (hlF' : ∀ n, left' n ≫ F'.hom.hom = left' n)
    (hrF' : ∀ m, right' m ≫ F'.hom.hom = right' m) (x : N × M) :
    (HomogeneousLangTranslationActionR8.action k i j Q T W O hO F step hstep
      left right s t hs ht hlF hrF x).hom ≫
        (HomogeneousConjugateLangR8.iso k i j a Q T Q' T' W W' O O' hO hO'
          F F' step hstep hF).hom =
    (HomogeneousConjugateLangR8.iso k i j a Q T Q' T' W W' O O' hO hO'
      F F' step hstep hF).hom ≫
        (HomogeneousLangTranslationActionR8.action k (i ≫ a.hom) (j ≫ a.hom)
          Q' T' W' O' hO' F' step
          (HomogeneousConjugateLangR8.conjugate_square k i j a F F' step hstep hF)
          left' right' s' t' hs' ht' hlF' hrF' (eN x.1, eM x.2)).hom := by
  have hq :
      (HomogeneousLangTranslationActionR8.quotientAction k i Q left right s hs x).hom ≫
        (HomogeneousConjugateLangR8.sourceIso k i a Q Q').hom =
      (HomogeneousConjugateLangR8.sourceIso k i a Q Q').hom ≫
        (HomogeneousLangTranslationActionR8.quotientAction k (i ≫ a.hom) Q'
          left' right' s' hs' (eN x.1, eM x.2)).hom := by
    have hsx : Normalizes k (i := i ≫ a.hom)
        (right x.2 ≫ a.hom.hom.hom) (s' (eM x.2)).hom := by
      rw [hright x.2]
      exact hs' (eM x.2)
    change translate k Q (left x.1) (right x.2) (s x.2).hom (hs x.2) ≫
        HomogeneousQuotientDescentR8.inducedMap k Q Q' a.hom (𝟙 U)
          (by simp only [Category.id_comp]) =
      HomogeneousQuotientDescentR8.inducedMap k Q Q' a.hom (𝟙 U)
        (by simp only [Category.id_comp]) ≫
        translate k Q' (left' (eN x.1)) (right' (eM x.2))
          (s' (eM x.2)).hom (hs' (eM x.2))
    simpa only [hleft x.1, hright x.2] using
      HomogeneousQuotientTranslationNaturalityR8.natural k Q Q' a.hom (𝟙 U)
        (by simp only [Category.id_comp]) (left x.1) (right x.2)
        (s x.2).hom (s' (eM x.2)).hom (hs x.2) hsx
  have hw :
      (HomogeneousLangTranslationActionR8.intersectionAction k i j W
        left right s t hs ht x).hom ≫
          (HomogeneousConjugateLangR8.intersectionIso k i j a W W').hom =
      (HomogeneousConjugateLangR8.intersectionIso k i j a W W').hom ≫
        (HomogeneousLangTranslationActionR8.intersectionAction k (i ≫ a.hom) (j ≫ a.hom)
          W' left' right' s' t' hs' ht' (eN x.1, eM x.2)).hom := by
    have htx := GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k
      (i ≫ a.hom) (j ≫ a.hom) (right' (eM x.2))
      (s' (eM x.2)) (t' (eM x.2)) (hs' (eM x.2)) (ht' (eM x.2))
    have htx' : Normalizes k
        (i := GroupSchemeIntersectionR8.inclusion k (i ≫ a.hom) (j ≫ a.hom))
        (right x.2 ≫ a.hom.hom.hom)
        (GroupSchemeIntersectionNormalizerR8.automorphism k (i ≫ a.hom) (j ≫ a.hom)
          (right' (eM x.2)) (s' (eM x.2)) (t' (eM x.2))
          (hs' (eM x.2)) (ht' (eM x.2))).hom := by
      rw [hright x.2]
      exact htx
    change translate k W (left x.1) (right x.2)
        (GroupSchemeIntersectionNormalizerR8.automorphism k i j (right x.2)
          (s x.2) (t x.2) (hs x.2) (ht x.2)).hom
        (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j
          (right x.2) (s x.2) (t x.2) (hs x.2) (ht x.2)) ≫
        HomogeneousQuotientDescentR8.inducedMap k W W' a.hom
          (GroupSchemeConjugateIntersectionR8.iso k i j a).hom
          (GroupSchemeConjugateIntersectionR8.inclusion_square k i j a) =
      HomogeneousQuotientDescentR8.inducedMap k W W' a.hom
        (GroupSchemeConjugateIntersectionR8.iso k i j a).hom
        (GroupSchemeConjugateIntersectionR8.inclusion_square k i j a) ≫
        translate k W' (left' (eN x.1)) (right' (eM x.2))
          (GroupSchemeIntersectionNormalizerR8.automorphism k (i ≫ a.hom) (j ≫ a.hom)
            (right' (eM x.2)) (s' (eM x.2)) (t' (eM x.2))
            (hs' (eM x.2)) (ht' (eM x.2))).hom htx
    simpa only [hleft x.1, hright x.2] using
      HomogeneousQuotientTranslationNaturalityR8.natural k W W' a.hom
        (GroupSchemeConjugateIntersectionR8.iso k i j a).hom
        (GroupSchemeConjugateIntersectionR8.inclusion_square k i j a)
        (left x.1) (right x.2)
        (GroupSchemeIntersectionNormalizerR8.automorphism k i j (right x.2)
          (s x.2) (t x.2) (hs x.2) (ht x.2)).hom
        (GroupSchemeIntersectionNormalizerR8.automorphism k (i ≫ a.hom) (j ≫ a.hom)
          (right' (eM x.2)) (s' (eM x.2)) (t' (eM x.2))
          (hs' (eM x.2)) (ht' (eM x.2))).hom
        (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j (right x.2)
          (s x.2) (t x.2) (hs x.2) (ht x.2)) htx'
  apply HomogeneousLangDiagramActionR8.hom_ext k Q' T' F' step
    (HomogeneousConjugateLangR8.conjugate_square k i j a F F' step hstep hF) O'
  · unfold HomogeneousLangTranslationActionR8.action
    rewrite [Category.assoc,
      HomogeneousConjugateLangR8.iso_toOrbit k i j a Q T Q' T' W W' O O' hO hO' F F' step hstep hF,
      ← Category.assoc, HomogeneousLangDiagramActionR8.action_toOrbit,
      Category.assoc, hw, ← Category.assoc,
      ← HomogeneousConjugateLangR8.iso_toOrbit k i j a Q T Q' T' W W' O O' hO hO' F F' step hstep hF]
    simp only [Category.assoc, HomogeneousLangDiagramActionR8.action_toOrbit]
  · rewrite [Category.assoc,
      HomogeneousConjugateLangR8.iso_toQuotient k i j a Q T Q' T' W W' O O' hO hO' F F' step hstep hF,
      ← Category.assoc, HomogeneousLangTranslationActionR8.action_toQuotient,
      Category.assoc, hq, ← Category.assoc,
      ← HomogeneousConjugateLangR8.iso_toQuotient k i j a Q T Q' T' W W' O O' hO hO' F F' step hstep hF]
    simp only [Category.assoc, HomogeneousLangTranslationActionR8.action_toQuotient]

/- Private source-only fragment for the integrated Type C actual Euler kernels.
hKernel is derived by the caller from its SAME-C geometric action isomorphism.
No native acceptance or standalone manuscript progress is claimed. -/
private theorem contract_reindex
    {S M Mprime : Type} [Group S] [Group M] [Group Mprime]
    [Finite M] [Finite Mprime]
    (eN : S ≃* S) (eM : M ≃* Mprime)
    (kernel : S × M → ℂ) (kernelPrime : S × Mprime → ℂ)
    (hKernel : ∀ n m, kernelPrime (eN n, eM m) = kernel (n, m))
    (betaPrime : Mprime → ℂ) (nPrime : S) :
    Feit.FiniteBimoduleContractionR8.contract kernelPrime betaPrime nPrime =
    Feit.FiniteBimoduleContractionR8.contract kernel
      (fun m => betaPrime (eM m)) (eN.symm nPrime) := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  letI : Fintype Mprime := Fintype.ofFinite Mprime
  change (Nat.card Mprime : ℂ)⁻¹ *
      (∑ m : Mprime, kernelPrime (nPrime, m) * betaPrime m) =
    (Nat.card M : ℂ)⁻¹ *
      (∑ m : M, kernel (eN.symm nPrime, m) * betaPrime (eM m))
  rw [Nat.card_congr eM.toEquiv]
  apply congrArg (fun z : ℂ => (Nat.card Mprime : ℂ)⁻¹ * z)
  apply Fintype.sum_equiv eM.symm.toEquiv
  intro mPrime
  change kernelPrime (nPrime, mPrime) * betaPrime mPrime =
    kernel (eN.symm nPrime, eM.symm mPrime) * betaPrime (eM (eM.symm mPrime))
  simpa only [MulEquiv.apply_symm_apply] using
    congrArg (fun value : ℂ => value * betaPrime mPrime)
      (hKernel (eN.symm nPrime) (eM.symm mPrime))


variable (k : Type) [Field k] [IsAlgClosed k]
variable {G U J : Grp (Over (Spec (CommRingCat.of k)))}
variable {S : Type} [Group S] (eta : S →* (base k ⟶ G.X)) (M : Subgroup S) (u : S)
variable (i : U ⟶ G) (j : J ⟶ G) (F : G ⟶ G)
variable (step : U ⟶ J) (hstep : i ≫ F = step ≫ j)
variable (hEtaF : ∀ n : S, eta n ≫ F.hom.hom = eta n)
variable (s : M → CategoryTheory.Aut U)
variable (hs : ∀ m : M, Normalizes k (i := i) (eta (m : S)) (s m).hom)
variable (hi0 : IsClosedImmersion i.hom.hom.left)
variable (hj0 : IsClosedImmersion j.hom.hom.left)
variable (hi : IsClosedImmersion (conjugatedInclusion k i ((eta u)⁻¹)).hom.hom.left)
variable (hj : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q0 : QuotientData k G U i) (T0 : QuotientData k G J j)
variable (Q : QuotientData k G U (conjugatedInclusion k i ((eta u)⁻¹)))
variable (T : QuotientData k G J (conjugatedInclusion k j ((eta u)⁻¹)))
variable (hImage0 : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)
variable (hImage : ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ F).hom.hom.left.ker =
    (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left.ker)

private def originalImageAction : M →* CategoryTheory.Aut J := by
  letI : IsClosedImmersion j.hom.hom.left := hj0
  exact GroupSchemeImageNormalizerR8.action k i j F hImage0 (eta.comp M.subtype) s hs

include hEtaF in
private theorem originalImageNormalizes (m : M) :
    Normalizes k (i := j) (eta (m : S))
      (originalImageAction k eta M i j F s hs hj0 hImage0 m).hom := by
  letI : IsClosedImmersion j.hom.hom.left := hj0
  have ht := GroupSchemeImageNormalizerR8.normalizes k i j F hImage0
    (eta.comp M.subtype) s hs m
  change Normalizes k (i := j) (eta (m : S) ≫ F.hom.hom)
    (originalImageAction k eta M i j F s hs hj0 hImage0 m).hom at ht
  rw [hEtaF (m : S)] at ht
  exact ht

local notation "ip" => conjugatedInclusion k i ((eta u)⁻¹)
local notation "jp" => conjugatedInclusion k j ((eta u)⁻¹)
local notation "hstepPrime" => EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
  k eta u i j F step hstep hEtaF
local notation "W0" => intersectionQuotient k i j hi0 hj0 hft hqc haff hQuotient
local notation "W1" => intersectionQuotient k ip jp hi hj hft hqc haff hQuotient
local notation "O0" => canonicalOrbit k i j hi0 hj0 hft hqc haff hQuotient Q0 T0
local notation "O1" => canonicalOrbit k ip jp hi hj hft hqc haff hQuotient Q T
local notation "hO0" => canonicalOrbit_square k i j hi0 hj0 hft hqc haff hQuotient Q0 T0
local notation "hO1" => canonicalOrbit_square k ip jp hi hj hft hqc haff hQuotient Q T
local notation "X0" => HomogeneousLangGeometryR8.geometry k i j hi0 hj0 hft hqc haff hred
  hQuotient hOrbit Q0 T0 F step hstep
local notation "X1" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
  k eta u i j F step hstep hEtaF hi hj hft hqc haff hred hQuotient hOrbit Q T
local notation "A0" => HomogeneousLangTranslationActionR8.action k i j Q0 T0 W0 O0 hO0
  F step hstep eta (eta.comp M.subtype) s
  (originalImageAction k eta M i j F s hs hj0 hImage0)
  hs (originalImageNormalizes k eta M i j F hEtaF s hs hj0 hImage0)
  hEtaF (fun m => hEtaF (m : S))
local notation "A1" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
  k eta M u i j F step hstep hEtaF s hs hi hj hft hqc haff hred hQuotient hOrbit Q T hImage
local notation "eN" => MulAut.conj u⁻¹
local notation "eM" => MulEquiv.subgroupMap (MulAut.conj u⁻¹) M
local notation "MP" => M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))
local notation "a" => innerHom k G ((eta u)⁻¹)
local notation "hF" => EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes k eta u F hEtaF
local notation "E" => HomogeneousConjugateLangR8.iso k i j a Q0 T0 Q T W0 W1
  O0 O1 hO0 hO1 F F step hstep hF

/-- The original ordinary-DL definition is transported through the constructed
SAME-h scheme isomorphism. The last line is exactly the coordinate formula of
the already accepted normalized Rprime, on every transported series member. -/
theorem ordinary_kernel_and_operator_transport
    [Finite S] [CharP k 2]
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime 2)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series : Set (Irr M))
    (hDL : ∀ theta ∈ series,
      FiniteBimoduleContractionR8.contract (eulerTrace C X0 ell A0) theta =
        fun n => (R theta.closureValue n : ℂ)) :
    (∀ n m, eulerTrace C X1 ell A1 (eN n, eM m) = eulerTrace C X0 ell A0 (n,m)) ∧
    (∀ (betaPrime : MP → ℂ) nPrime,
      FiniteBimoduleContractionR8.contract (eulerTrace C X1 ell A1) betaPrime nPrime =
        FiniteBimoduleContractionR8.contract (eulerTrace C X0 ell A0)
          (fun m => betaPrime (eM m)) ((eN).symm nPrime)) ∧
    (∀ thetaPrime ∈ (pullbackIrr (eM).symm) '' series, ∀ nPrime,
      FiniteBimoduleContractionR8.contract (eulerTrace C X1 ell A1) thetaPrime nPrime =
        (R (fun m => thetaPrime.closureValue (eM m)) ((eN).symm nPrime) : ℂ)) := by
  classical
  have heta (n : S) : eta n ≫ (a).hom.hom.hom = eta (eN n) := by
    change pointEnd k (innerEnd k G ((eta u)⁻¹)) (eta n) =
      eta (u⁻¹ * n * (u⁻¹)⁻¹)
    simp only [innerEnd_point, map_mul, map_inv]
  have he : ∀ x : S × M,
      CategoryTheory.Aut.autMulEquivOfIso E (A0 x) = A1 (((eN).prodCongr eM) x) := by
    intro x
    have hx := conjugate_action_square k i j a Q0 T0 Q T W0 W1 O0 O1 hO0 hO1
      F F step hstep hF eN eM eta (eta.comp M.subtype) eta (eta.comp (MP).subtype)
      heta (fun m => heta (m : S)) s
      (originalImageAction k eta M i j F s hs hj0 hImage0)
      (fun m => s ((eM).symm m))
      (EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction k eta M u i j F s hs hj hImage)
      hs (originalImageNormalizes k eta M i j F hEtaF s hs hj0 hImage0)
      (EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes k eta M u i s hs)
      (EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
        k eta M u i j F hEtaF s hs hj hImage)
      hEtaF (fun m => hEtaF (m : S)) hEtaF (fun m => hEtaF (m : S)) x
    apply CategoryTheory.Aut.ext
    change (E).inv ≫ (A0 x).hom ≫ (E).hom = (A1 (((eN).prodCongr eM) x)).hom
    rewrite [hx, ← Category.assoc, (E).inv_hom_id, Category.id_comp]
    rfl
  have hKernel : ∀ n m,
      eulerTrace C X1 ell A1 (eN n, eM m) = eulerTrace C X0 ell A0 (n,m) := by
    intro n m
    exact (CompactSupportIsomorphismR8.eulerTrace_isomorphism Nat.prime_two
      C hSupport hIso X0 X1 ell E A0 A1 ((eN).prodCongr eM).toMonoidHom he (n,m)).symm
  refine ⟨hKernel, ?_, ?_⟩
  · intro betaPrime nPrime
    exact contract_reindex eN eM (eulerTrace C X0 ell A0)
      (eulerTrace C X1 ell A1) hKernel betaPrime nPrime
  · intro thetaPrime hthetaPrime nPrime
    obtain ⟨theta, htheta, rfl⟩ := hthetaPrime
    have hc := contract_reindex eN eM (eulerTrace C X0 ell A0)
      (eulerTrace C X1 ell A1) hKernel (pullbackIrr (eM).symm theta) nPrime
    have hthetaC : (fun m => (pullbackIrr (eM).symm theta) (eM m)) =
        (theta : M → ℂ) := by
      funext m
      simp only [pullbackIrr_apply, MulEquiv.symm_apply_apply]
    rw [hthetaC] at hc
    have hthetaClosure : (fun m => (pullbackIrr (eM).symm theta).closureValue (eM m)) =
        theta.closureValue := by
      funext m
      apply Subtype.ext
      simp only [Irr.closureValue_coe, pullbackIrr_apply, MulEquiv.symm_apply_apply]
    rw [hthetaClosure]
    exact hc.trans (congrFun (hDL theta htheta) ((eN).symm nPrime))

end Feit.EvenSymplecticNormalizedOrdinaryKernelR66
