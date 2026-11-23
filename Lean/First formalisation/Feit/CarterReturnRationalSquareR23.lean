import Feit.CarterReturnRationalGeneratorR23

/-! The retained full square identifies the whole rational action over K
with the constructed complex rational action. Both stored realizations,
the original W and the natural commutant comparison remain the same.
No rational decomposition, matrix index or range is selected here. -/
noncomputable section
open scoped TensorProduct
namespace Feit.CarterReturnRationalSquareR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterReturnRationalRealizationR22

/-- Rational parameters have the same image under the two scalar maps. -/
theorem rational_parameter_map (K L : Type*)
    [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    {T : Type*} (q : T → ℚ) :
    (fun i => algebraMap K L (q i : K)) = (fun i => algebraMap ℚ L (q i)) :=
  funext fun i => (map_ratCast (algebraMap K L) (q i)).trans
    (eq_ratCast (algebraMap ℚ L) (q i)).symm

/-- Equality on the actual rational generators gives the whole action square. -/
theorem square_of_generators (K L E EC : Type*)
    [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [Semiring E] [Algebra K E] [Semiring EC] [Algebra L EC]
    {T : Type*} (M : CoxeterMatrix T) (q : T → ℚ)
    (alphaK : K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[K] E)
    (alphaL : L ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q ≃ₐ[L] EC)
    (comparison : L ⊗[K] E ≃ₐ[L] EC)
    (hgen : ∀ i, comparison (1 ⊗ₜ[K]
      alphaK (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ M q i)) =
        alphaL (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ M q i))
    (x : CoxeterHeckePresentationR2.Algebra ℚ M q) :
    comparison (1 ⊗ₜ[K] alphaK (1 ⊗ₜ[ℚ] x)) = alphaL (1 ⊗ₜ[ℚ] x) := by
  letI : Algebra ℚ E := Algebra.restrictScalars ℚ K E
  letI : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra ℚ EC := Algebra.restrictScalars ℚ L EC
  letI : IsScalarTower ℚ L EC := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : CoxeterHeckePresentationR2.Algebra ℚ M q →ₐ[ℚ] EC :=
    (comparison.toAlgHom.restrictScalars ℚ).comp
      (((_root_.Algebra.TensorProduct.includeRight : E →ₐ[K] L ⊗[K] E).restrictScalars ℚ).comp
        ((alphaK.toAlgHom.restrictScalars ℚ).comp
          (_root_.Algebra.TensorProduct.includeRight :
            CoxeterHeckePresentationR2.Algebra ℚ M q →ₐ[ℚ]
              K ⊗[ℚ] CoxeterHeckePresentationR2.Algebra ℚ M q)))
  let g : CoxeterHeckePresentationR2.Algebra ℚ M q →ₐ[ℚ] EC :=
    (alphaL.toAlgHom.restrictScalars ℚ).comp _root_.Algebra.TensorProduct.includeRight
  have hfg : ∀ y, f y = g y := by
    intro y
    apply CoxeterHeckePresentationR2.generator_induction ℚ M q
      (P := fun a => f a = g a)
    · intro r
      exact (f.commutes r).trans (g.commutes r).symm
    · exact hgen
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
    · intro a b ha hb
      rw [map_mul, map_mul, ha, hb]
  exact hfg x

/-- A full scalar-extension square gives the literal generator square over
semiring targets; the simplification occurs at the abstract algebraic boundary. -/
theorem generator_square_of_square (K L E EC : Type*)
    [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [Semiring E] [Algebra K E] [Semiring EC] [Algebra L EC]
    {T : Type*} (M : CoxeterMatrix T) (q : T → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K M (fun j => (q j : K)) ≃ₐ[K] E)
    (Phi : CoxeterHeckePresentationR2.Algebra L M
      (fun j => algebraMap K L (q j : K)) ≃ₐ[L] EC)
    (comparison : L ⊗[K] E ≃ₐ[L] EC)
    (hSquare : ∀ z : L ⊗[K] CoxeterHeckePresentationR2.Algebra K M
        (fun j => (q j : K)),
      comparison (Psi.toLinearMap.baseChange L z) =
        Phi (HeckeScalarExtensionR18.scalarExtension K L M
          (fun j => (q j : K)) z)) (i : T) :
    comparison (1 ⊗ₜ[K] Psi (CoxeterHeckePresentationR2.generator K M
        (fun j => (q j : K)) i)) =
      Phi (CoxeterHeckePresentationR2.generator L M
        (fun j => algebraMap K L (q j : K)) i) := by
  have hsq := hSquare
    ((1 : L) ⊗ₜ[K] CoxeterHeckePresentationR2.generator K M (fun j => (q j : K)) i)
  rw [LinearMap.baseChange_tmul, HeckeScalarExtensionR18.scalarExtension_generator] at hsq
  exact hsq

/-- Literal evaluation of the scalar-extension composite at a rational generator. -/
theorem scalarExtension_trans_generator (K E : Type*)
    [Field K] [CharZero K] [Semiring E] [Algebra K E]
    {T : Type*} (M : CoxeterMatrix T) (q : T → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K M
      (fun j => algebraMap ℚ K (q j)) ≃ₐ[K] E) (i : T) :
    ((HeckeScalarExtensionR18.scalarExtension ℚ K M q).trans Psi)
        (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ M q i) =
      Psi (CoxeterHeckePresentationR2.generator K M
        (fun j => algebraMap ℚ K (q j)) i) := by
  exact congrArg Psi (HeckeScalarExtensionR18.scalarExtension_generator ℚ K M q i)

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg)
  (CarterConstructedLongestFactsR15.allBaseChoices C) J rho (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

local notation "K" => FiniteCyclotomicRealisation.field
  (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "cmp" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
local notation "alphaK" => HeckeRationalActionRecognitionR18.rationalEquiv
  (K) (mat) data.core.param (RK) data.realizations.Psi
local notation "alphaC" => rationalRealization C hstruct hroot hlevi F J hJ u hu
  rho hirr Xi hext hB r horder hweyl W data

/-- The exact stored Psi action and the exact Phi-derived action agree under
the original scalar-extension comparison at every rational element. -/
theorem rationalRealization_square
    (x : CoxeterHeckePresentationR2.Algebra ℚ mat data.core.param) :
    cmp (1 ⊗ₜ[K] alphaK (1 ⊗ₜ[ℚ] x)) = alphaC (1 ⊗ₜ[ℚ] x) := by
  apply square_of_generators K ℂ
    (Representation.IntertwiningMap (RK) (RK))
    (Representation.IntertwiningMap (R) (R)) mat data.core.param
    (alphaK) (alphaC) (cmp) _ x
  intro i
  have hsq := generator_square_of_square K ℂ
    (Representation.IntertwiningMap (RK) (RK))
    (Representation.IntertwiningMap (R) (R)) mat data.core.param
    data.realizations.Psi data.realizations.Phi (cmp) data.realizations.square i
  have hparam :
      (fun j : data.core.shape.1 => algebraMap K ℂ (data.core.param j : K)) =
        (fun j : data.core.shape.1 => algebraMap ℚ ℂ (data.core.param j)) :=
    rational_parameter_map K ℂ data.core.param
  have hnorm := CarterReturnRationalGeneratorR23.parameter_transport_generator ℂ
    (Representation.IntertwiningMap (R) (R)) mat
    (fun j : data.core.shape.1 => algebraMap K ℂ (data.core.param j : K))
    (fun j : data.core.shape.1 => algebraMap ℚ ℂ (data.core.param j))
    hparam data.realizations.Phi i
  have hc := rationalRealization_generator C hstruct hroot hlevi F J hJ u hu
    rho hirr Xi hext hB r horder hweyl W data i
  calc
    cmp (1 ⊗ₜ[K] alphaK
        (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ mat data.core.param i)) =
      cmp (1 ⊗ₜ[K] data.realizations.Psi
        (CoxeterHeckePresentationR2.generator K mat
          (fun j : data.core.shape.1 => (data.core.param j : K)) i)) := by
      exact congrArg (fun e : Representation.IntertwiningMap (RK) (RK) =>
        cmp (1 ⊗ₜ[K] e))
        (scalarExtension_trans_generator K (Representation.IntertwiningMap (RK) (RK))
          mat data.core.param data.realizations.Psi i)
    _ = data.realizations.Phi (CoxeterHeckePresentationR2.generator ℂ mat
        (fun j : data.core.shape.1 => algebraMap K ℂ (data.core.param j : K)) i) := hsq
    _ = alphaC (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ mat data.core.param i) :=
      (hc.trans hnorm).symm

end Feit.CarterReturnRationalSquareR23
