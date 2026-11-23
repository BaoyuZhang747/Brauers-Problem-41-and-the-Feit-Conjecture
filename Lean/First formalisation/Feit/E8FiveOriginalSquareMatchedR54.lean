import Feit.E8FiveOrdinarySquareRangeR54
import Feit.CyclicSquareLowerLineR30
import Feit.CyclicLiftOppositeMatchedPairR28
import Feit.CyclotomicMatchedConstructor

/-! Derive the literal square matched pair from the already constructed
ordinary eta range on the SAME original W and lower finite model. The lower
character is transported through the actual intersection equivalence.
Geometry, scalar agreement and field inclusion are derived, not inputs.
Actual full-stabilizer identification remains a separate original join. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.E8FiveOriginalSquareMatchedR54
open RepresentationIdempotentCornerR2 RationalHeckeCornerR2

section SameModels
universe uSquare
open CyclicAutomorphismAmbient CyclicSquareAmbientR19
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open RepresentationHomBaseChangeR2 (coordinates)

private theorem square_pair_from_actual_models
    {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    {V : Type uSquare} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (eta : Irr G) (tau : Representation K G V)
    (eEta : Representation.Equiv eta.realization.representation
      (IntegralReduction.baseChange (k := ℂ) tau))
    (R : Representation K (Ambient (phi ^ 2)) V)
    (hrest : ∀ g, R (SemidirectProduct.inl g) = tau g)
    (lam : OrdinaryIrreducibleCharacter L) {d : ℕ}
    (Y : Representation K (carrier phi L n) (Fin d → K))
    (hY : ∀ l : L, (Y.character (lowerHom phi L n l) : ℂ) = lam.character l)
    (hcommon :
      letI : Algebra K cyclotomicClosure := (IntermediateField.inclusion hK).toAlgebra
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure lam.field sigma →
        Nonempty (CyclotomicCommonReturn (normal (phi ^ 2))
          ((carrier phi L n).comap (inclusion phi))
          (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) R))
          (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure)
            (Y.comp ((inclusion phi).subgroupComap (carrier phi L n))))) sigma)) :
    ∃ P : CyclotomicMatchedPairData (normal (phi ^ 2))
      ((carrier phi L n).comap (inclusion phi))
      (eta.realization.pullbackOfEquiv (normalEquiv (phi ^ 2)).symm)
      (conjugationImage (normal (phi ^ 2))), P.alpha.field = lam.field := by
  letI : Algebra K cyclotomicClosure := (IntermediateField.inclusion hK).toAlgebra
  let H := carrier phi L n
  let H2 := H.comap (inclusion phi)
  let eL := (CyclicSquareLowerLineR30.intersectionEquiv phi H).trans
    (CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
      phi L n hL hn r horder hfix hpow)
  let alpha := lam.pullbackOfEquiv eL
  have halpha : alpha.field = lam.field :=
    OrdinaryIrreducibleCharacter.pullback_field lam eL.toMonoidHom eL.surjective
  let geo := CyclicSquareLowerLineR30.geometry phi H
    (CyclicOuterFaithfulGeometryR24.geometry phi houter hcenter
      L n hL hn r horder hfix hpow hproper)
  let upper := coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) R)
  let lower := coordinates (IntegralReduction.baseChange (k := cyclotomicClosure)
    (Y.comp ((inclusion phi).subgroupComap H)))
  have hupper (x : normal (phi ^ 2)) :
      (upper.character x.val : ℂ) =
        (eta.realization.pullbackOfEquiv (normalEquiv (phi ^ 2)).symm).character x := by
    have hx : (SemidirectProduct.inl ((normalEquiv (phi ^ 2)).symm x) :
        Ambient (phi ^ 2)) = x.val :=
      congrArg Subtype.val ((normalEquiv (phi ^ 2)).apply_symm_apply x)
    have hc := congrFun (Representation.char_iso eEta) ((normalEquiv (phi ^ 2)).symm x)
    have ht := LinearMap.trace_baseChange
      (tau ((normalEquiv (phi ^ 2)).symm x)) ℂ
    change (upper.character x.val : ℂ) =
      eta.realization.character ((normalEquiv (phi ^ 2)).symm x)
    rw [CyclotomicSemilinearCommonReturnR22.baseChange_coordinates_character]
    change (R.character x.val : ℂ) = _
    rw [← hx]
    change (LinearMap.trace K V (R (SemidirectProduct.inl _)) : ℂ) = _
    rw [hrest]
    exact (hc.trans ht).symm
  have hlower (x : (normal (phi ^ 2) ⊓ H2 : Subgroup (Ambient (phi ^ 2)))) :
      (lower.character ⟨x.val, x.property.2⟩ : ℂ) = alpha.character x := by
    have hx : lowerHom phi L n (eL x) =
        (inclusion phi).subgroupComap H ⟨x.val, x.property.2⟩ := by
      apply Subtype.ext
      exact CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
        phi L n hL hn r horder hfix hpow
        (CyclicSquareLowerLineR30.intersectionEquiv phi H x)
    rw [CyclotomicSemilinearCommonReturnR22.baseChange_coordinates_character]
    change (Y.character ((inclusion phi).subgroupComap H ⟨x.val, x.property.2⟩) : ℂ) =
      lam.character (eL x)
    rw [← hx]
    exact hY (eL x)
  have hcentral (x : Subgroup.centralizer (normal (phi ^ 2) : Set (Ambient (phi ^ 2)))) :
      x.val = 1 := by
    let dx := MatchedSurjectivePullback.centralizerMap (inclusion phi)
      (normal (phi ^ 2)) (normal phi)
      (CyclicSquareLowerLineR30.normal_le phi)
      (CyclicSquareLowerLineR30.normal_surjective phi) x
    have hd := CyclicOuterFaithfulGeometryR24.centralizer_eq_one
      phi houter hcenter dx.val dx.property
    apply inclusion_injective phi
    exact hd.trans (map_one (inclusion phi)).symm
  let P := cyclotomicMatchedPairOfRepresentations (normal (phi ^ 2)) H2
    (eta.realization.pullbackOfEquiv (normalEquiv (phi ^ 2)).symm)
    alpha geo upper lower hupper hlower
    (1 : Subgroup.centralizer (normal (phi ^ 2) : Set (Ambient (phi ^ 2))) →*
      cyclotomicClosureˣ)
    (by
      intro x v
      change upper x.val v = (1 : cyclotomicClosure) • v
      rw [hcentral x, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro x v
      have hx : (⟨x.val, geo.centralizer_le x.property⟩ : H2) = 1 :=
        Subtype.ext (hcentral x)
      change lower ⟨x.val, geo.centralizer_le x.property⟩ v = (1 : cyclotomicClosure) • v
      rw [hx, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro sigma hAlpha
      apply hcommon sigma
      rwa [← halpha])
  exact ⟨P, halpha⟩

private theorem square_pair_from_ordinary_range
    {G A ι : Type*} {V : Type uSquare}
    [Group G] [Fintype G] [Semiring A] [Algebra ℚ A]
    (phi : MulAut G) (L : Subgroup G) (n0 : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn0 : n0 ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n0 = n0) (hpow : n0 ^ r ∈ L)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype ι] [DecidableEq ι] (n : ι → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : A ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
    (rho0 : Representation K G V)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho0 rho0)
    (j0 : ∀ i, n i)
    (Payload : ∀ {Vτ : Type uSquare} [AddCommGroup Vτ] [Module K Vτ]
      [FiniteDimensional K Vτ], Representation K G Vτ →
        Representation K (Ambient (phi ^ 2)) Vτ → Prop)
    (lam : OrdinaryIrreducibleCharacter L) {d : ℕ}
    (Y : Representation K (carrier phi L n0) (Fin d → K))
    (hY : ∀ l : L, (Y.character (lowerHom phi L n0 l) : ℂ) = lam.character l)
    (hReturns : ∀ {Vτ : Type uSquare} [AddCommGroup Vτ] [Module K Vτ]
      [FiniteDimensional K Vτ] (tau : Representation K G Vτ)
      (R : Representation K (Ambient (phi ^ 2)) Vτ), Payload tau R →
      letI : Algebra K cyclotomicClosure := (IntermediateField.inclusion hK).toAlgebra
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure lam.field sigma →
        Nonempty (CyclotomicCommonReturn (normal (phi ^ 2))
          ((carrier phi L n0).comap (inclusion phi))
          (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure) R))
          (coordinates (IntegralReduction.baseChange (k := cyclotomicClosure)
            (Y.comp ((inclusion phi).subgroupComap (carrier phi L n0))))) sigma))
    (eta : Irr G)
    (hactual : E8FiveOrdinarySquareRangeR54.OrdinaryRangeSquare
      n eA rho0 alpha j0 (phi ^ 2) Payload eta) :
    ∃ P : CyclotomicMatchedPairData (normal (phi ^ 2))
      ((carrier phi L n0).comap (inclusion phi))
      (eta.realization.pullbackOfEquiv (normalEquiv (phi ^ 2)).symm)
      (conjugationImage (normal (phi ^ 2))), P.alpha.field = lam.field := by
  obtain ⟨i, hi⟩ := hactual
  let ei := rationalImage n eA rho0 alpha i (j0 i)
  letI : AddCommGroup (Range rho0 ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule rho0) _
  letI : Module K (Range rho0 ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule rho0) _
  letI : FiniteDimensional K (Range rho0 ei) :=
    FiniteDimensional.of_injective (rangeEmbedding rho0 ei) (rangeEmbedding_injective rho0 ei)
  obtain ⟨eEta, R, hR, hrest, hReta, hrestEta, hpayload⟩ := hi
  exact square_pair_from_actual_models phi L n0 hL hn0 r horder hfix hpow
    houter hcenter hproper K hK eta _ eEta R hrest lam Y hY
    (hReturns _ R hpayload)

end SameModels

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})

set_option maxHeartbeats 800000 in
include hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem exists_original_square_matched
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k))
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
    ∃ param : T → ℚ,
    ∃ Ψ : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
        Representation.IntertwiningMap (RK) (RK),
      (∀ i : T, 1 < param i) ∧
      (∀ i : T, (Ψ (CoxeterHeckePresentationR2.generator K M
        (fun j => (param j : K)) i)).toLinearMap =
          (W.normalizations.data (rayIndex i)).2.2.2) ∧
      ∃ tau : Equiv.Perm ↥T,
        (∀ i : T, ∃ c : ℚ, 0 < c ∧
          relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
            c • (tau i : X ⧸ C.rootSpan J)) ∧
        (∀ i j, M (tau i) (tau j) = M i j) ∧
        (∀ i, param (tau i) = param i) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
        (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
      ∀ (ell : (Fin 4 ⊕ Fin 4) ≃ ↥T),
        (∀ i j : Fin 4,
          M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4,
          M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2) →
        (∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i)) →
        (∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) →
      ∀ (s : ℚ), param (ell (Sum.inl 0)) = s ^ 2 →
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      (4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
        ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
            ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ (eta : Irr G)
            (fEta : Representation.IntertwiningMap eta.realization.representation
              (Representation.coind (Subgroup.subtype (C.parabolic b J))
                (MonoidHom.comp rho
                  (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))),
            fEta ≠ 0 →
            ∃ P : CyclotomicMatchedPairData
              (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
              ((CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)).comap
                (CyclicSquareAmbientR19.inclusion F.phi))
              (eta.realization.pullbackOfEquiv
                (CyclicAutomorphismAmbient.normalEquiv (F.phi ^ 2)).symm)
              (conjugationImage (CyclicAutomorphismAmbient.normal (F.phi ^ 2))),
              P.alpha.field = characterField rho.character) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hactual := E8FiveOrdinarySquareRangeR54.exists_original_ordinary_square_range
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole
    hBasis hAbsolute r horder hweyl hsquare
  obtain ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, hTensor⟩ := hactual
  refine ⟨W, T, hTall, hlin, hrays, param, Ψ, hparam, hΨ,
    tau, hTau, hmat, hparams, ?_⟩
  intro E U alphaH line ell hleft hright hcross htau htauLeft s hanchor
  obtain ⟨hs, eH, hconstant, haction, hSquare⟩ :=
    hTensor ell hleft hright hcross htau htauLeft s hanchor
  refine ⟨hs, eH, hconstant, ?_⟩
  intro alphaT
  refine ⟨haction, ?_⟩
  intro hfour
  obtain ⟨m, dims, hdims, eA, j0, hfamily⟩ := hSquare hfour
  refine ⟨m, dims, hdims, eA, ?_⟩
  intro n pn ET Phi
  refine ⟨j0, ?_⟩
  intro eta fEta hfEta
  let lam : OrdinaryIrreducibleCharacter (C.levi J) := ⟨d, rho, hirr⟩
  refine square_pair_from_ordinary_range
    F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
    houter hcenter hproper (K) (FiniteCyclotomicRealisation.field_le_closure (FM))
    pn (eH.trans ET) (RK) alphaH j0 _ lam (FM).representation
    (fun l => CyclicLiftFiniteCyclotomicModelR16.lower_character
      F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB l)
    ?_ eta (hfamily eta fEta hfEta)
  intro Vτ hAdd hModule hFinite tauR R hpayload
  obtain ⟨componentIndex, t, B, b0, hB0, hBtwo, hgen, hresponse, hcommon⟩ := hpayload
  exact hcommon

end Feit.E8FiveOriginalSquareMatchedR54
