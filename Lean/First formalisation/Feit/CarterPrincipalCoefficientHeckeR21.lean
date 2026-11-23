import Feit.CarterPrincipalCoefficientFamilyR21
import Feit.HeckeGeneratorSemilinearR16

/-! On the original common root index set, positive supported generators
determine coefficient transport of the entire rational Hecke action. The
same rational matrix coordinate then gives a literal semilinear equivalence
of its two ranges. The two action realizations and rational splitting remain
explicit; no geometric return of the coefficient-transformed source is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.CarterPrincipalCoefficientHeckeR21
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterPrincipalCoefficientReflectionR21
open CarterCoefficientSupportSpaceR16 PrincipalLineCoefficientTransportR21
open ParabolicLeviProjectionR13 RationalHeckeSemilinearR2 RationalHeckeCornerR2
open RationalMatrixBaseChangeR2 StandardMatrixProductCornerR2

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hproduct : ReducedWordProduct C) (hgeo : LeviGeometry C)
  (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)
  (T : Finset (X ⧸ C.rootSpan J))

local notation "ρ₁" => linearCharacterRepresentation lam
local notation "ρ₂" => linearCharacterRepresentation (coefficientLine lam σ)
local notation "π" => LeviSplit.projection (LeviGeometry.full hgeo b J hJ)
local notation "X₁" => MonoidHom.comp ρ₁ π
local notation "X₂" => MonoidHom.comp ρ₂ π
local notation "R₁" => coind (Subgroup.subtype (C.parabolic b J)) X₁
local notation "R₂" => coind (Subgroup.subtype (C.parabolic b J)) X₂
local notation "E" => PrincipalLineCoefficientTransportR21.coindEquiv
  (Subgroup.subtype (C.parabolic b J)) π lam σ

variable (hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J (linearCharacterRepresentation lam))
variable (A₁ : T → IntertwiningMap (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ))))) (A₂ : T → IntertwiningMap (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))))
  (param₁ param₂ : T → ℚ)
  (hA₁ : ∀ i : T, A₁ i ∈ supportSpace (C.parabolic b J) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ))) (C.representative
    (chosenWeyl C hBN hroot hgeo longest J (linearCharacterRepresentation lam) i (hTall i i.property))))
  (hA₂ : ∀ i : T, A₂ i ∈ supportSpace (C.parabolic b J) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ))) (C.representative
    (chosenWeyl C hBN hroot hgeo longest J (linearCharacterRepresentation (coefficientLine lam σ)) i
      (mapped_mem C hgeo longest J lam σ i (hTall i i.property)))))
  (hp₁ : ∀ i, 1 < param₁ i) (hp₂ : ∀ i, 1 < param₂ i)
  (hq₁ : ∀ i, (A₁ i).toLinearMap * (A₁ i).toLinearMap =
    (((param₁ i : ℚ) : ℂ) - 1) • (A₁ i).toLinearMap + ((param₁ i : ℚ) : ℂ) • 1)
  (hq₂ : ∀ i, (A₂ i).toLinearMap * (A₂ i).toLinearMap =
    (((param₂ i : ℚ) : ℂ) - 1) • (A₂ i).toLinearMap + ((param₂ i : ℚ) : ℂ) • 1)
  (M : CoxeterMatrix T)

local notation "H" => CoxeterHeckePresentationR2.Algebra ℚ M param₁

variable (α₁ : ℂ ⊗[ℚ] (CoxeterHeckePresentationR2.Algebra ℚ M param₁) ≃ₐ[ℂ] IntertwiningMap (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))))
  (α₂ : ℂ ⊗[ℚ] (CoxeterHeckePresentationR2.Algebra ℚ M param₁) ≃ₐ[ℂ] IntertwiningMap (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))))
  (hgen₁ : ∀ i, rationalAction (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) α₁ (CoxeterHeckePresentationR2.generator ℚ M param₁ i) =
    (A₁ i).toLinearMap)
  (hgen₂ : ∀ i, rationalAction (coind (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) (LeviSplit.projection (LeviGeometry.full hgeo b J hJ)))) α₂ (CoxeterHeckePresentationR2.generator ℚ M param₁ i) =
    (A₂ i).toLinearMap)

include hBN hroot hproduct pin hTall hA₁ hA₂ hp₁ hp₂ hq₁ hq₂ hgen₁ hgen₂ in
theorem compare_rationalAction :
    param₁ = param₂ ∧ ∀ (a : H) (x : coindV (C.parabolic b J).subtype X₁),
      E (rationalAction R₁ α₁ a x) = rationalAction R₂ α₂ a (E x) := by
  have hf := CarterPrincipalCoefficientFamilyR21.compare_family
    (C := C) (hgeo := hgeo) (J := J) (hJ := hJ) (lam := lam) (σ := σ) (T := T)
    (hBN := hBN) (hroot := hroot) (longest := longest) (hTall := hTall)
    (hproduct := hproduct) (pin := pin) A₁ A₂ param₁ param₂ hA₁ hA₂ hp₁ hp₂ hq₁ hq₂
  let e : coindV (C.parabolic b J).subtype X₁ ≃ₛₗ[σ.toRingHom]
      coindV (C.parabolic b J).subtype X₂ := E
  refine ⟨hf.2.1, ?_⟩
  intro a
  change ∀ x, e (rationalAction R₁ α₁ a x) = rationalAction R₂ α₂ a (e x)
  apply CoxeterHeckePresentationR2.generator_induction ℚ M param₁
    (P := fun a => ∀ x, e (rationalAction R₁ α₁ a x) = rationalAction R₂ α₂ a (e x))
  · intro c x
    rw [HeckeGeneratorSemilinearR16.action_scalar,
      HeckeGeneratorSemilinearR16.action_scalar, e.map_smulₛₗ,
      RingHom.map_rat_algebraMap σ.toRingHom]
  · intro i x
    rw [hgen₁ i, hgen₂ i]
    exact hf.1 i x
  · intro a b ha hb x
    rw [HeckeGeneratorSemilinearR16.action_add,
      HeckeGeneratorSemilinearR16.action_add, map_add, ha, hb]
  · intro a b ha hb x
    rw [HeckeGeneratorSemilinearR16.action_mul,
      HeckeGeneratorSemilinearR16.action_mul, ha, hb]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (n : κ → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : (CoxeterHeckePresentationR2.Algebra ℚ M param₁) ≃ₐ[ℚ] (∀ i, Matrix (n i) (n i) ℚ))

include hBN hroot hproduct pin hTall hA₁ hA₂ hp₁ hp₂ hq₁ hq₂ hgen₁ hgen₂ in
def rationalRangeEquiv (i : κ) (j : n i) :
    LinearMap.range (rationalImage n eA R₁ α₁ i j).toLinearMap ≃ₛₗ[σ.toRingHom]
      LinearMap.range (rationalImage n eA R₂ α₂ i j).toLinearMap := by
  let e : coindV (C.parabolic b J).subtype X₁ ≃ₛₗ[σ.toRingHom]
      coindV (C.parabolic b J).subtype X₂ := E
  let P₁ := (rationalImage n eA R₁ α₁ i j).toLinearMap
  let P₂ := (rationalImage n eA R₂ α₂ i j).toLinearMap
  have hact : ∀ x, e (P₁ x) = P₂ (e x) :=
    (compare_rationalAction (C := C) (hBN := hBN) (hroot := hroot)
      (hproduct := hproduct) (hgeo := hgeo) (longest := longest) (pin := pin)
      (J := J) (hJ := hJ) (lam := lam) (σ := σ) (T := T) (hTall := hTall)
      (A₁ := A₁) (A₂ := A₂) (param₁ := param₁) (param₂ := param₂)
      (hA₁ := hA₁) (hA₂ := hA₂) (hp₁ := hp₁) (hp₂ := hp₂)
      (hq₁ := hq₁) (hq₂ := hq₂) (M := M) (α₁ := α₁) (α₂ := α₂)
      (hgen₁ := hgen₁) (hgen₂ := hgen₂)).2 (rationalIdempotent n eA i j)
  change LinearMap.range P₁ ≃ₛₗ[σ.toRingHom] LinearMap.range P₂
  exact
    { toFun := fun x => ⟨e x.val, by
        obtain ⟨y, hy⟩ := x.property
        exact ⟨e y, (hact y).symm.trans (congrArg e hy)⟩⟩
      invFun := fun x => ⟨e.symm x.val, by
        obtain ⟨y, hy⟩ := x.property
        refine ⟨e.symm y, e.injective ?_⟩
        exact (hact (e.symm y)).trans ((congrArg P₂ (e.apply_symm_apply y)).trans
          (hy.trans (e.apply_symm_apply x.val).symm))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ e c x.val) }

theorem rationalRangeEquiv_apply (i : κ) (j : n i)
    (x : LinearMap.range (rationalImage n eA R₁ α₁ i j).toLinearMap) :
    (rationalRangeEquiv C hBN hroot hproduct hgeo longest pin J hJ lam σ T hTall
      A₁ A₂ param₁ param₂ hA₁ hA₂ hp₁ hp₂ hq₁ hq₂ M α₁ α₂ hgen₁ hgen₂ n eA i j x).val =
        E x.val := rfl

theorem rationalRangeEquiv_coordinate (i : κ) (j : n i)
    (x : LinearMap.range (rationalImage n eA R₁ α₁ i j).toLinearMap)
    (g : G) (a : Fin 1) :
    (rationalRangeEquiv C hBN hroot hproduct hgeo longest pin J hJ lam σ T hTall
      A₁ A₂ param₁ param₂ hA₁ hA₂ hp₁ hp₂ hq₁ hq₂ M α₁ α₂ hgen₁ hgen₂ n eA i j x).val.val g a =
        σ (x.val.val g a) := rfl

end Feit.CarterPrincipalCoefficientHeckeR21
