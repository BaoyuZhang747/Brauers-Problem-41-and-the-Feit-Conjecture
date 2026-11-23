import Feit.CarterFiniteModelRationalReturnR18
import Feit.RationalA4ConstituentResponseExtensionsR19

/-! At the selected original constituent, an actual rational diagonal A4 tensor
identification and the original generator's swap/opposition action construct
the correction. No arbitrary matrix B, rationality, innerness or B-period
premise is added. The diagonal identification is explicit and does not assert
that every constituent lies in a diagonal component. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelA4ConstituentExtensionsR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "FM" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (ρK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J ρ

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]


variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl)

local notation "E" => W.extension.E
local notation "U" => Representation.asGroupHom (E)
  (CyclicAutomorphismRepresentationR14.generatorElement F.phi)

variable {ι : Type*} (rayIndex : ι → (CarterOriginalExtremeFamilyR18.EligibleRay C hstruct hroot hlevi J ρ)) (M : CoxeterMatrix ι) (param : ι → ℚ)
  (Ψ : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)) M
    (fun i => algebraMap ℚ (FiniteCyclotomicRealisation.field (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)) (param i)) ≃ₐ[(FiniteCyclotomicRealisation.field (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB))] Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)
        (LeviSplit.projection (LeviGeometry.full
          (original_geometry C hstruct hroot hlevi) b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)
        (LeviSplit.projection (LeviGeometry.full
          (original_geometry C hstruct hroot hlevi) b J hJ)))))
  (hΨ : ∀ i, (Ψ (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)) M
    (fun j => algebraMap ℚ (FiniteCyclotomicRealisation.field (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)) (param j)) i)).toLinearMap =
      (W.normalizations.data (rayIndex i)).2.2.2)

local notation "α" => HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) J u hu
local notation "line" => CyclicLiftQuotientR14.transportedLine F.phi
  (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
  (F.fixes_representatives u) (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable {A I₀ : Type} [Ring A] [Algebra ℚ A]
  [Fintype I₀] [DecidableEq I₀] [Nonempty I₀]
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (rA : ℚ) (hrA : rA ≠ 0)
  (rhoA : CoxeterHeckePresentationR2.TypeA ℚ 5 (rA ^ 2) →ₐ[ℚ] A)
  (hrhoA : Function.Surjective rhoA) (e : A ≃ₐ[ℚ] Matrix I₀ I₀ ℚ)

include hΨ in
/-- The selected diagonal factor constructs the correction for one extension,
chosen before all coefficient responses. Other components are not classified. -/
theorem selected_diagonal
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : κ → Type*)
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (eA : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
      (∀ k, Matrix (n k) (n k) ℚ))
    (j0 : ∀ k, n k)
    {Vτ : Type*} [AddCommGroup Vτ] [Module K Vτ]
    (τ : Representation K G Vτ) [Representation.IsIrreducible τ]
    (f : Representation.IntertwiningMap τ (RK)) (hf : f ≠ 0) :
    ∃ k, ∃ t : Representation.Equiv τ
        (RationalHeckeCornerR2.rationalImage n eA (RK) (α) k (j0 k)).range.toRepresentation,
      ∀ (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix (n k) (n k) ℚ),
      let B : (Matrix (n k) (n k) K)ˣ := TypeA4SelectedComponentCorrectionR19.matrixUnit
        hBasis hAbsolute rA hrA rhoA hrhoA e eTensor
      (∀ x y : A,
        (U).val.comp
          ((MatrixComponentRangeR14.component n (RK)
            (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (α)) k
            (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
              (x ⊗ₜ[ℚ] y))).toLinearMap.comp (U).inv) =
        (MatrixComponentRangeR14.component n (RK)
          (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (α)) k
          (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
            (y ⊗ₜ[ℚ]
              ((TypeA4SplitTensorCorrectionR14.unit hBasis hAbsolute rA hrA rhoA hrhoA e).val *
                x * ((TypeA4SplitTensorCorrectionR14.unit
                  hBasis hAbsolute rA hrA rhoA hrhoA e)⁻¹).val)))).toLinearMap) →
      4 ∣ orderOf F.phi →
      ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) Vτ,
        Representation.IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = τ g) ∧
        (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x)).val : CP) =
          (U).val (MatrixComponentRangeR14.component n (RK)
            (RationalHeckeCornerR2.matrixDecomposition n eA (RK) (α)) k B.inv ((t x).val : CP))) ∧
        ∀ (γ : K ≃+* K)
          (hfield : ∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x),
          ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
            C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
            r horder hweyl (E) γ,
          ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
            RationalHeckeSemilinearR2.FixesRationalAction (RK) (α) γ response.AC ∧
            (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
            ∀ a x, Sτ (R a x) =
              (line response.nu
                (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                R a (Sτ x) := by
  have hchoose : ∀ γ : K ≃+* K,
      (∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) →
      ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
        C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
        r horder hweyl (E) γ,
        RationalHeckeSemilinearR2.FixesRationalAction (RK) (α) γ response.AC := by
    intro γ hfield
    exact Exists.imp (fun _ h => And.right h)
      (CarterFiniteModelRationalReturnR18.exists_rational_response
        C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
        r horder hweyl W rayIndex M param Ψ hΨ γ hfield)
  exact RationalA4ConstituentResponseExtensionsR19.selected_diagonal
    hBasis hAbsolute rA hrA rhoA hrhoA e n eA (RK) (α) F.phi (E)
    W.extension.restriction τ
    (Response := fun γ => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl (E) γ)
    (S := fun γ response => response.AC)
    (nu := fun γ response => line response.nu)
    (Allowed := fun γ => ∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x)
    hchoose (fun γ response => response.ambient_return) j0 f hf

end Feit.CarterFiniteModelA4ConstituentExtensionsR19
