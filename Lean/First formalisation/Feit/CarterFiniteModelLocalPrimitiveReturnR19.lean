import Feit.CarterFiniteModelLocalPrimitiveExtensionR19
import Feit.CarterFiniteModelRationalReturnR18
import Feit.HeckeOriginalPrimitiveReturnR18
import Feit.CoefficientBasisTraceR13

/-! The selected local extension is fixed before coefficient automorphisms.
For each allowed automorphism, one response from SAME W works for every
selected corner with explicit rational antecedents. Range preservation,
restriction, whole return and its character identity are derived here.
No global matrix decomposition or arbitrary K-coefficient fixedness is used. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelLocalPrimitiveReturnR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open Representation PrimitiveIdempotentR2

local instance returnInvPair {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv gamma
local instance returnInvPairSymm {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm gamma

private theorem rational_element_fixed
    {K G V I : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V]
    (M : CoxeterMatrix I) (q : I → ℚ) (rho : Representation K G V)
    (Psi : CoxeterHeckePresentationR2.Algebra K M
      (fun i => algebraMap ℚ K (q i)) ≃ₐ[K] IntertwiningMap rho rho)
    (gamma : K ≃+* K) (S : V ≃ₛₗ[gamma.toRingHom] V)
    (hfixed : RationalHeckeSemilinearR2.FixesRationalAction rho
      (HeckeRationalActionRecognitionR18.rationalEquiv K M q rho Psi) gamma S)
    (a : CoxeterHeckePresentationR2.Algebra ℚ M q) (x : V) :
    S (Psi (HeckeScalarExtensionR18.coefficientMap ℚ K M q a) x) =
      Psi (HeckeScalarExtensionR18.coefficientMap ℚ K M q a) (S x) := by
  have h := (RationalHeckeSemilinearR2.commutes_rationalAction rho
    (HeckeRationalActionRecognitionR18.rationalEquiv K M q rho Psi)
    gamma S hfixed a x).symm
  change S (Psi (HeckeScalarExtensionR18.scalarExtension ℚ K M q
      (1 ⊗ₜ[ℚ] a)) x) =
    Psi (HeckeScalarExtensionR18.scalarExtension ℚ K M q (1 ⊗ₜ[ℚ] a)) (S x) at h
  simpa only [HeckeScalarExtensionR18.scalarExtension_tmul, one_smul] using h

private theorem trace_return
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (gamma : K ≃+* K) (T : V ≃ₛₗ[gamma.toRingHom] V)
    (A : Module.End K V) (c : K)
    (hT : ∀ x, T (A x) = c • A (T x)) :
    gamma (LinearMap.trace K V A) = c * LinearMap.trace K V A := by
  let e := (Module.finBasis K V).equivFun
  let M : (Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K)ˣ :=
    SemilinearBasisMatrixReturnR13.returnMatrix e gamma T
  let N : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
    SemilinearBasisMatrixReturnR13.matrixAlgEquiv e A
  have hm : M.val * N.map gamma = c • (N * M.val) :=
    SemilinearBasisMatrixReturnR13.returnMatrix_eq e gamma T A c hT
  have hc : M.val * N.map gamma * M.inv = c • N := by
    rw [hm, smul_mul_assoc, Matrix.mul_assoc, M.val_inv, Matrix.mul_one]
  have ht := (Matrix.trace_units_conj M (N.map gamma)).symm.trans
    (congrArg Matrix.trace hc)
  have hmap := (AddMonoidHom.map_trace gamma N).trans ht
  simpa only [Matrix.trace_smul, N, CoefficientBasisTraceR13.matrix_trace,
    smul_eq_mul] using hmap

private theorem restriction_character_of_return
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (phi : MulAut G) (E : Representation K (CyclicAutomorphismAmbient.Ambient phi) V)
    (gamma : K ≃+* K) (T : V ≃ₛₗ[gamma.toRingHom] V)
    (nu : CyclicAutomorphismAmbient.Ambient phi ⧸
      CyclicAutomorphismAmbient.normal phi →* Kˣ)
    (hret : ∀ a x, T (E a x) =
      (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K) • E a (T x)) :
    (∀ g x, T (E (SemidirectProduct.inl g) x) = E (SemidirectProduct.inl g) (T x)) ∧
    (∀ a, gamma (E.character a) =
      (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K) *
        E.character a) := by
  constructor
  · intro g x
    have hq : QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi)
        (SemidirectProduct.inl g) = 1 := by
      apply (CyclicAutomorphismAmbient.quotientEquiv phi).injective
      rw [map_one, CyclicAutomorphismAmbient.quotientEquiv_mk]
      rfl
    simpa only [hq, map_one, Units.val_one, one_smul] using
      hret (SemidirectProduct.inl g) x
  · intro a
    exact trace_return gamma T (E a)
      (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K) (hret a)

private theorem selected_elements_of_return
    {K G V H A0 : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Ring H] [Algebra K H]
    (rho : Representation K G V) (Phi : H ≃ₐ[K] IntertwiningMap rho rho)
    (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
    (hQ : ∀ a : H, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
    (phi : MulAut G) (hcov : ∀ g, Q.val * rho g * Q.inv = rho (phi g))
    (hQr : Q ^ orderOf phi = 1)
    (sigma : K ≃+* K) (S : V ≃ₛₗ[sigma.toRingHom] V)
    (nu : CyclicAutomorphismAmbient.Ambient phi ⧸
      CyclicAutomorphismAmbient.normal phi →* Kˣ)
    (coef : A0 → H) (hfix : ∀ a x, S (Phi (coef a) x) = Phi (coef a) (S x))
    (hgroup : ∀ g x, S (rho g x) = rho g (S x))
    (hgen : ∀ x, S (Q.val x) =
      (nu (CyclicAutomorphismAmbient.generator phi) : K) • Q.val (S x)) :
    ∀ (e : H) (he : IsIdempotentElem e) (B : he.Cornerˣ)
      (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
      (hBr : B ^ orderOf phi = 1) (p : he.Corner)
      (e0 p0 b0 : A0) (he0 : coef e0 = e)
      (hp0 : coef p0 = p.val) (hb0 : coef b0 = B.val.val),
    letI : AddCommGroup (LinearMap.range (Phi p.val).toLinearMap) :=
      Submodule.addCommGroup (R := K) (M := V) _
    letI : Module K (LinearMap.range (Phi p.val).toLinearMap) :=
      Submodule.module (R := K) (M := V) _
    let R := HeckeOriginalPrimitiveExtensionR18.extension
      rho Phi e he Q delta hQ B hinner phi hcov hQr hBr p
    ∃ T : LinearEquiv (σ' := sigma.symm.toRingHom) sigma.toRingHom
        (LinearMap.range (Phi p.val).toLinearMap) (LinearMap.range (Phi p.val).toLinearMap),
      (∀ x, ((T x).val : V) = S (x.val : V)) ∧
      (∀ x, ((T.symm x).val : V) = S.symm (x.val : V)) ∧
      (∀ g x, T (R (SemidirectProduct.inl g) x) = R (SemidirectProduct.inl g) (T x)) ∧
      (∀ a x, T (R a x) =
        @SMul.smul K (LinearMap.range (Phi p.val).toLinearMap)
          (Submodule.module (R := K) (M := V)
            (LinearMap.range (Phi p.val).toLinearMap)).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
          (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K)
          (R a (T x))) ∧
      (∀ a, sigma (R.character a) =
        (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K) *
          R.character a) := by
  intro e he B hinner hBr p e0 p0 b0 he0 hp0 hb0
  letI : AddCommGroup (LinearMap.range (Phi p.val).toLinearMap) :=
    Submodule.addCommGroup (R := K) (M := V) _
  letI : Module K (LinearMap.range (Phi p.val).toLinearMap) :=
    Submodule.module (R := K) (M := V) _
  have hE (x : V) : S (Phi e x) = Phi e (S x) :=
    (congrArg (fun a : H => S (Phi a x)) he0).symm.trans
      ((hfix e0 x).trans (congrArg (fun a : H => Phi a (S x)) he0))
  have hP (x : V) : S (Phi p.val x) = Phi p.val (S x) :=
    (congrArg (fun a : H => S (Phi a x)) hp0).symm.trans
      ((hfix p0 x).trans (congrArg (fun a : H => Phi a (S x)) hp0))
  have hB (x : V) : S (Phi B.val.val x) = Phi B.val.val (S x) :=
    (congrArg (fun a : H => S (Phi a x)) hb0).symm.trans
      ((hfix b0 x).trans (congrArg (fun a : H => Phi a (S x)) hb0))
  let R := HeckeOriginalPrimitiveExtensionR18.extension
    rho Phi e he Q delta hQ B hinner phi hcov hQr hBr p
  let T := HeckeOriginalPrimitiveReturnR18.originalResponse rho Phi e he sigma S p hP
  have hret (a : CyclicAutomorphismAmbient.Ambient phi)
      (x : LinearMap.range (Phi p.val).toLinearMap) :
      T (R a x) = (nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : K) •
        R a (T x) :=
    HeckeOriginalPrimitiveReturnR18.extension_semilinear_return
      rho Phi e he sigma S p hP Q delta hQ B hinner phi hcov hQr hBr
      hE nu hgroup hgen hB a x
  letI : FiniteDimensional K (LinearMap.range (Phi p.val).toLinearMap) :=
    FiniteDimensional.finiteDimensional_submodule _
  have hc := restriction_character_of_return phi R sigma T nu hret
  exact ⟨T, (fun _ => rfl), (fun _ => rfl), hc.1, hret, hc.2⟩

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "Mdl" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "CPC" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => CarterOriginalCoefficientActionR16.induced C (hg) J hJ (rhoK)
local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W.extension
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho

variable {ι : Type*} (hproduct : ReducedWordProduct C) (rayIndex : ι → (CarterOriginalExtremeFamilyR18.EligibleRay C hstruct hroot hlevi J rho))
  (A : ι → Representation.IntertwiningMap
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ))))
    (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp rho
        (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (hA : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
    (C.parabolic b J)
    (MonoidHom.comp rho
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))
    (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho
      (rayIndex i).val (rayIndex i).property.1)))
  (parameter : ι → ℚ) (hp : ∀ i, 1 < parameter i)
  (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    ((parameter i : ℂ) - 1) • (A i).toLinearMap + (parameter i : ℂ) • 1)
  (Q : (Module.End ℂ (standardInducedSpace C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho))ˣ)
  (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
    (hroot hstruct) (original_geometry C hstruct hroot hlevi)
    F J hJ u hu rho Xi hext W.extension.z)
  (tau : Equiv.Perm ι)
  (hact : ∀ i, Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap)
  (mat : CoxeterMatrix ι)
  (hmat : ∀ i j, mat (tau i) (tau j) = mat i j)
  (hparam : ∀ i, parameter (tau i) = parameter i)

local notation "qK" => fun i : ι => (parameter i : Kc)
local notation "H" => CoxeterHeckePresentationR2.Algebra Kc mat (qK)
local notation "delta" => HeckeDiagramAutomorphismR18.automorphism Kc mat (qK)
  tau hmat (fun i => congrArg (fun a : ℚ => (a : Kc)) (hparam i))

variable (Psi : (CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat (fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))] Representation.IntertwiningMap ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))) ((CarterOriginalCoefficientActionR16.induced C (original_geometry C hstruct hroot hlevi) J hJ (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))))
  (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat ((fun i : ι => (parameter i : FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) i)).toLinearMap =
    (W.normalizations.data (rayIndex i)).2.2.2)

local notation "HQ" => CoxeterHeckePresentationR2.Algebra ℚ mat parameter
local notation "coef" => HeckeScalarExtensionR18.coefficientMap ℚ Kc mat parameter
local notation "alpha" => HeckeRationalActionRecognitionR18.rationalEquiv
  Kc mat parameter (RK) Psi
local notation "Ext" => CarterFiniteModelLocalPrimitiveExtensionR19.extension
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W
  hproduct rayIndex A hA parameter hp hquad Q hQ tau hact mat hmat hparam Psi hPsi
local notation "hHecke" => CarterFiniteModelLocalPrimitiveExtensionR19.hecke_conjugacy
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W
  hproduct rayIndex A hA parameter hp hquad Q hQ tau hact mat hmat hparam Psi hPsi
local notation "hCov" => CyclicRepresentationGeneratorR18.covariance
  F.phi (RK) W.extension.E W.extension.restriction
local notation "hPeriod" => CyclicRepresentationGeneratorR18.period F.phi W.extension.E
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct)))))
    (hroot hstruct) J u hu
local notation "line" => CyclicLiftQuotientR14.transportedLine F.phi
  (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
  (F.fixes_representatives u) (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)

private theorem returns_selected_elements
    (gamma : Kc ≃+* Kc)
    (response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension.E gamma)
    (hfixed : RationalHeckeSemilinearR2.FixesRationalAction
      (RK) (alpha) gamma response.AC) :
      ∀ (e : H) (he : IsIdempotentElem e) (B : he.Cornerˣ)
        (hinner : ∀ a : he.Corner, (delta) a.val = (B.val * a * B.inv).val)
        (hBr : B ^ orderOf F.phi = 1) (p : he.Corner)
        (e0 p0 b0 : HQ) (he0 : (coef) e0 = e)
        (hp0 : (coef) p0 = p.val) (hb0 : (coef) b0 = B.val.val),
      letI : AddCommGroup (LinearMap.range (Psi p.val).toLinearMap) :=
        Submodule.addCommGroup (R := Kc) (M := CPK) _
      letI : Module Kc (LinearMap.range (Psi p.val).toLinearMap) :=
        Submodule.module (R := Kc) (M := CPK) _
      ∃ T : LinearEquiv (σ' := gamma.symm.toRingHom) gamma.toRingHom
          (LinearMap.range (Psi p.val).toLinearMap)
          (LinearMap.range (Psi p.val).toLinearMap),
        (∀ x, ((T x).val : CPK) = response.AC (x.val : CPK)) ∧
        (∀ x, ((T.symm x).val : CPK) = response.AC.symm (x.val : CPK)) ∧
        (∀ g x, T ((Ext) e he B hinner hBr p (SemidirectProduct.inl g) x) =
          (Ext) e he B hinner hBr p (SemidirectProduct.inl g) (T x)) ∧
        (∀ a x, T ((Ext) e he B hinner hBr p a x) =
          @SMul.smul Kc (LinearMap.range (Psi p.val).toLinearMap)
            (Submodule.module (R := Kc) (M := CPK)
              (LinearMap.range (Psi p.val).toLinearMap)).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
            (line response.nu
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : Kc)
            ((Ext) e he B hinner hBr p a (T x))) ∧
        (∀ a, gamma (((Ext) e he B hinner hBr p).character a) =
          (line response.nu
            (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : Kc) *
            ((Ext) e he B hinner hBr p).character a) := by
  letI : FiniteDimensional Kc CPK := by
    dsimp only [CarterOriginalCoefficientPeriodR16.space]
    infer_instance
  have hfix (a : HQ) (x : CPK) :
      response.AC (Psi ((coef) a) x) = Psi ((coef) a) (response.AC x) :=
    rational_element_fixed mat parameter (RK) Psi gamma response.AC hfixed a x
  have hreturnE (a : CyclicAutomorphismAmbient.Ambient F.phi) (x : CPK) :
      response.AC (W.extension.E a x) =
        (line response.nu
          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : Kc) •
          W.extension.E a (response.AC x) := response.ambient_return a x
  have hgroup (g : G) (x : CPK) : response.AC ((RK) g x) = (RK) g (response.AC x) := by
    have hx := hreturnE (SemidirectProduct.inl g) x
    have hq : QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi)
        (SemidirectProduct.inl g) = 1 := by
      apply (CyclicAutomorphismAmbient.quotientEquiv F.phi).injective
      rw [map_one, CyclicAutomorphismAmbient.quotientEquiv_mk]
      rfl
    have hx0 : response.AC (W.extension.E (SemidirectProduct.inl g) x) =
        W.extension.E (SemidirectProduct.inl g) (response.AC x) := by
      simpa only [hq, map_one, Units.val_one, one_smul] using hx
    exact (congrArg (fun A : Module.End Kc CPK => response.AC (A x))
      (W.extension.restriction g)).symm.trans
        (hx0.trans (congrArg (fun A : Module.End Kc CPK => A (response.AC x))
          (W.extension.restriction g)))
  have hgen (x : CPK) : response.AC ((U).val x) =
      (line response.nu (CyclicAutomorphismAmbient.generator F.phi) : Kc) •
        (U).val (response.AC x) :=
    hreturnE (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x
  exact selected_elements_of_return (K := Kc) (G := G) (V := CPK)
    (RK) Psi (U) (delta) (hHecke) F.phi (hCov) (hPeriod)
    gamma response.AC (line response.nu) (coef) hfix hgroup hgen

/-- One response at gamma returns every rationally specified selected local
range, retaining the already defined extension and the SAME transported nu. -/
theorem exists_response (gamma : Kc ≃+* Kc)
    (hfield : ∀ x : Kc, (x : ℂ) ∈ characterField rho.character → gamma x = x) :
    ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W.extension.E gamma,
      RationalHeckeSemilinearR2.FixesRationalAction (RK) (alpha) gamma response.AC ∧
      ∀ (e : H) (he : IsIdempotentElem e) (B : he.Cornerˣ)
        (hinner : ∀ a : he.Corner, (delta) a.val = (B.val * a * B.inv).val)
        (hBr : B ^ orderOf F.phi = 1) (p : he.Corner)
        (e0 p0 b0 : HQ) (he0 : (coef) e0 = e)
        (hp0 : (coef) p0 = p.val) (hb0 : (coef) b0 = B.val.val),
      letI : AddCommGroup (LinearMap.range (Psi p.val).toLinearMap) :=
        Submodule.addCommGroup (R := Kc) (M := CPK) _
      letI : Module Kc (LinearMap.range (Psi p.val).toLinearMap) :=
        Submodule.module (R := Kc) (M := CPK) _
      ∃ T : LinearEquiv (σ' := gamma.symm.toRingHom) gamma.toRingHom
          (LinearMap.range (Psi p.val).toLinearMap)
          (LinearMap.range (Psi p.val).toLinearMap),
        (∀ x, ((T x).val : CPK) = response.AC (x.val : CPK)) ∧
        (∀ x, ((T.symm x).val : CPK) = response.AC.symm (x.val : CPK)) ∧
        (∀ g x, T ((Ext) e he B hinner hBr p (SemidirectProduct.inl g) x) =
          (Ext) e he B hinner hBr p (SemidirectProduct.inl g) (T x)) ∧
        (∀ a x, T ((Ext) e he B hinner hBr p a x) =
          @SMul.smul Kc (LinearMap.range (Psi p.val).toLinearMap)
            (Submodule.module (R := Kc) (M := CPK)
              (LinearMap.range (Psi p.val).toLinearMap)).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
            (line response.nu
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : Kc)
            ((Ext) e he B hinner hBr p a (T x))) ∧
        (∀ a, gamma (((Ext) e he B hinner hBr p).character a) =
          (line response.nu
            (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : Kc) *
            ((Ext) e he B hinner hBr p).character a) := by
  have hresponse := W.response gamma hfield
  let response := Classical.choose hresponse
  have hfixedGenerators := Classical.choose_spec hresponse
  have hfixed : RationalHeckeSemilinearR2.FixesRationalAction
      (RK) (alpha) gamma response.AC :=
    HeckeRationalActionRecognitionR18.fixes_rationalAction
      Kc mat parameter (RK) Psi
      (fun i => (W.normalizations.data (rayIndex i)).2.2.2)
      hPsi gamma response.AC (fun i f => hfixedGenerators (rayIndex i) f)
  exact ⟨response, hfixed,
    returns_selected_elements C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W hproduct rayIndex A hA parameter hp hquad Q hQ tau hact
      mat hmat hparam Psi hPsi gamma response hfixed⟩

end Feit.CarterFiniteModelLocalPrimitiveReturnR19
