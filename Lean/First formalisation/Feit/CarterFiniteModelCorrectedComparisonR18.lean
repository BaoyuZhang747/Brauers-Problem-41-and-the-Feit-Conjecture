import Feit.CarterFiniteModelGeneratorComparisonR18
import Feit.CarterOriginalCorrectedValueR16
import Feit.CarterOriginalCoefficientPeriodR16

/-! The natural comparison of the ONE whole-Xi model intertwines the actual
corrected operators at every rational normalization. The source-unit identity
comes from that same whole representation comparison, not from a choice of z. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelCorrectedComparisonR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15 CarterTransportedBaseR15
open CyclicLiftFiniteCyclotomicModelR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)
open CarterThetaCoefficientEmbeddingR16 (mapFunction)
open CarterThetaCoefficientReturnR14 (rationalTheta)
open RadicalSemilinearReturnR13 (transport)

private theorem formula_linear {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V →ₗ[ℂ] W) (U : Subgroup G) (n : G) (z : ℚ) (phi : MulAut G)
    (T : Module.End ℂ V) (S : Module.End ℂ W)
    (hS : ∀ v, e (T v) = S (e v)) (f : G → V) (x : G) :
    e (rationalTheta (K := ℂ) U n z (transport phi T f) x) =
      rationalTheta (K := ℂ) U n z (transport phi S (fun y => e (f y))) x := by
  have ht : (fun y => e (transport phi T f y)) =
      transport phi S (fun y => e (f y)) := funext fun y => hS (f (phi.symm y))
  change e ((z : ℂ) • RadicalAverageTranslationR14.theta (K := ℂ) U n (transport phi T f) x) = _
  rw [map_smul, CarterCoefficientComparisonR18.theta_linear]
  exact congrArg (fun g : G → W =>
    (z : ℂ) • RadicalAverageTranslationR14.theta (K := ℂ) U n g x) ht

private theorem tensor_natural {K V W : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    (E : ℂ ⊗[K] V →ₗ[ℂ] W) (T : Module.End K V) (S : Module.End ℂ W)
    (ht : ∀ (s : ℂ) (v : V), E (s ⊗ₜ[K] T v) = S (E (s ⊗ₜ[K] v)))
    (t : ℂ ⊗[K] V) : E (T.baseChange ℂ t) = S (E t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v => exact ht s v
  | add x y hx hy => simp only [map_add, hx, hy]

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hirr : Representation.IsIrreducible rho)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))

local notation "M" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "rhoK" => lower F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "XiK" => FiniteCyclotomicRealisation.representation (M)
local notation "hK" => lower_restriction F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "e" => Representation.Equiv.symm
  (lowerComparison F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
local notation "split" => hgeo.full b J hJ
local notation "CPK" => CarterOriginalCoefficientPeriodR16.space C hgeo J hJ (rhoK)
local notation "CPC" => standardInducedSpace C (standardGeometry C hgeo) J hJ rho
local notation "E" => CarterFiniteModelGeneratorComparisonR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB hgeo hJ
local notation "SK" => Units.val (sourceUnit F.phi (C.levi J) (C.representative u) (XiK))
local notation "SC" => Units.val (sourceUnit F.phi (C.levi J) (C.representative u) Xi)
local notation "DK" => CarterOriginalCoefficientPeriodR16.corrected
  C hgeo J hJ (rhoK) hBN hroot F u hu (XiK) (hK)
local notation "DC" => CarterOriginalCorrectedPeriodR16.corrected
  C hBN hroot hgeo F J hJ u hu rho Xi hext

local instance coinducedScalarComm : SMulCommClass K K CPK :=
  smulCommClass_self K CPK

theorem source_compatibility (v : Fin d → ℂ) :
    (e) (CoinducedTransportBaseChangeR13.operator (F := ℂ) (SK) v) =
      (SC) ((e) v) := by
  let c := CyclicLiftFiniteCyclotomicModelR16.comparison
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
  exact LinearMap.congr_fun
    (c.symm.isIntertwining' (CyclicLiftQuotientR14.generator
      F.phi (C.levi J) (C.representative u))) v

theorem comparison_tmul (s : ℂ) (f : CPK) :
    ((E) (s ⊗ₜ[K] f)).val = s • (fun x => (e) (mapFunction (F := ℂ) f.val x)) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  funext x
  change (e) ((CarterCoefficientBaseChangeR16.coinducedEquiv
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) (s ⊗ₜ[K] f)).val x) = _
  have h := congrFun (CarterCoefficientBaseChangeR16.coinducedEquiv_tmul
    (F := ℂ) (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (rhoK) s f) x
  exact (congrArg (fun v => (e) v) h).trans ((e).toLinearEquiv.map_smul s _)

theorem coefficient_corrected_value (z : ℚ) (f : CPK) :
    ((DK) z f).val =
      rationalTheta («K» := K) (C.radical b J) (C.representative u)
        (z ^ C.coxeter.length u) (transport F.phi (SK) f.val) := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J
    (CarterOriginalCorrectedPeriodR16.target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  exact CyclicLiftCorrectedCarrierR14.corrected_value
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product (rhoK) F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    (XiK) (hK) (CarterOriginalCorrectedPeriodR16.original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← CarterOriginalCorrectedPeriodR16.original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u) f

theorem corrected_pointwise (z : ℚ) (f : CPK) (x : G) :
    (e) (mapFunction (F := ℂ) ((DK) z f).val x) =
      rationalTheta («K» := ℂ) (C.radical b J) (C.representative u)
        (z ^ C.coxeter.length u)
        (transport F.phi (SC) (fun y => (e) (mapFunction (F := ℂ) f.val y))) x := by
  have hKval := coefficient_corrected_value C hBN hroot hgeo F J hJ u hu
    rho Xi hext hirr hB z f
  have hm := CarterThetaCoefficientEmbeddingR16.formula_map (F := ℂ)
    (C.radical b J) (C.representative u) (z ^ C.coxeter.length u) F.phi (SK) f.val
  have hh := (congrArg (mapFunction (F := ℂ)) hKval).trans hm
  exact (congrArg (fun g : G → Fin d → ℂ => (e) (g x)) hh).trans
    (formula_linear (e).toLinearEquiv.toLinearMap
      (C.radical b J) (C.representative u) (z ^ C.coxeter.length u) F.phi
      (CoinducedTransportBaseChangeR13.operator (F := ℂ) (SK)) (SC)
      (source_compatibility C F J u rho Xi hext hirr hB) (mapFunction f.val) x)

theorem corrected_natural (z : ℚ) (t : ℂ ⊗[K] CPK) :
    (E) (((DK) z).baseChange ℂ t) = (DC) z ((E) t) := by
  apply tensor_natural
    ((E).toLinearMap : ℂ ⊗[K] CPK →ₗ[ℂ] CPC) ((DK) z) ((DC) z) ?_ t
  intro s f
  apply Subtype.ext
  let g : G → Fin d → ℂ := fun x => (e) (mapFunction (F := ℂ) f.val x)
  let A : Module.End ℂ (G → Fin d → ℂ) :=
    (rationalTheta (C.radical b J) (C.representative u)
      (z ^ C.coxeter.length u)).comp (transport F.phi (SC))
  have ht := comparison_tmul C hgeo F J hJ u rho Xi hext hirr hB s f
  have hp : (fun x => (e) (mapFunction (F := ℂ) ((DK) z f).val x)) = A g :=
    funext (corrected_pointwise C hBN hroot hgeo F J hJ u hu rho Xi hext hirr hB z f)
  calc
    _ = s • (fun x => (e) (mapFunction (F := ℂ) ((DK) z f).val x)) :=
      comparison_tmul C hgeo F J hJ u rho Xi hext hirr hB s ((DK) z f)
    _ = s • A g := congrArg (fun a : G → Fin d → ℂ => s • a) hp
    _ = A (s • g) := (A.map_smul s g).symm
    _ = A (((E) (s ⊗ₜ[K] f)).val) := congrArg A ht.symm
    _ = _ := (CarterOriginalCorrectedValueR16.corrected_value
      C hBN hroot hgeo F J hJ u hu rho Xi hext z ((E) (s ⊗ₜ[K] f))).symm

theorem corrected_conjugate (z : ℚ) :
    (E).conj (((DK) z).baseChange ℂ) = (DC) z := by
  apply LinearMap.ext
  intro f
  change (E) (((DK) z).baseChange ℂ ((E).symm f)) = (DC) z f
  exact (corrected_natural C hBN hroot hgeo F J hJ u hu rho Xi hext hirr hB
    z ((E).symm f)).trans (congrArg ((DC) z) ((E).apply_symm_apply f))

end Feit.CarterFiniteModelCorrectedComparisonR18
