import Feit.CarterOppositeGeneratorCommutationR28
import Feit.CarterProjectiveSimpleFamilyR25
import Feit.CarterProjectiveReducedBasisR24
import Feit.CarterConstructedOriginalDataR16
import Feit.CarterPairCoefficientR15

/-! The SAME original corrected opposition operator centralizes the entire
original commutant. The positive generators, their coefficient equivalences,
and the whole reduced-word basis are derived on the original inducing datum.
The published two-source support input and whole-pair/reflection equality
remain explicit; no operator commutation, normalization or range stability
is supplied as a premise. The private word-basis induction below is reused
verbatim from CarterOriginalFieldCommutantR25, not its n=1 field conclusion. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalOppositeCommutantR28
open Representation CoxeterHeckePresentationR2
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterGammaWordMinimumR17
open CarterOffGammaRawReverseR15 InvolutionWordLengthR17 InvolutionReducedWordsR17
open CyclicLiftSourceTransportR14 (lowerHom)

private theorem commutes_of_word_basis
    {K S V AIdx BIdx : Type*} [Field K] [Group S] [AddCommGroup V] [Module K V]
    (rho : Representation K S V) (Q : Module.End K V)
    (A : AIdx → IntertwiningMap rho rho)
    (B : Module.Basis BIdx K (IntertwiningMap rho rho)) (words : BIdx → List AIdx)
    (hB : ∀ j, (B j).toLinearMap = word (fun i => (A i).toLinearMap) (words j))
    (hA : ∀ i x, Q (A i x) = A i (Q x))
    (a : IntertwiningMap rho rho) (x : V) : Q (a x) = a (Q x) := by
  have hw (l : List AIdx) (v : V) :
      Q (word (fun i => (A i).toLinearMap) l v) =
        word (fun i => (A i).toLinearMap) l (Q v) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [word_cons, Module.End.mul_apply, Module.End.mul_apply]
      change Q (A i (word (fun i => (A i).toLinearMap) l v)) =
        A i (word (fun i => (A i).toLinearMap) l (Q v))
      rw [hA, ih]
  let f : IntertwiningMap rho rho →ₗ[K] V :=
    { toFun := fun a => Q (a x)
      map_add' := fun a b => by change Q (a x + b x) = _; exact Q.map_add _ _
      map_smul' := fun c a => by change Q (c • a x) = _; exact Q.map_smul _ _ }
  let g : IntertwiningMap rho rho →ₗ[K] V :=
    { toFun := fun a => a (Q x)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hfg : f = g := B.ext fun j => by
    change Q ((B j).toLinearMap x) = (B j).toLinearMap (Q x)
    rw [hB]
    exact hw (words j) x
  exact congrArg (fun t : IntertwiningMap rho rho →ₗ[K] V => t a) hfg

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
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (longest : StandardLongestChoices C)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n =
    CarterOppositionQuotientR24.opposition C longest J)
  (Xi : Representation ℂ (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)
  (hinput : CarterAssociatedSourceSupportInputR28.AssociatedSourceSupportInput C
    (standardGeometry C (original_geometry C hstruct hroot hlevi))
    hstruct.2.2.2.2.1 (hroot hstruct))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "CP" => standardInducedSpace C (geo) J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "K0" => CarterOppositeSourceEvenPowerR27.rawCorrected
  C longest J hJ hminus (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) n hn
  F (StandardLeviSplits.full (geo) J hJ) Xi rho hext

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hinput in
theorem full_commute
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
        C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho)
    (a : IntertwiningMap R R) (x : CP) : K0 (a x) = a (K0 x) := by
  letI : IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  obtain ⟨ht, hu, he⟩ := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨T, hTall, hpos, hlin, hspan, hgen, hextreme, hgroup, hadapt, A, param, hA⟩ :=
    CarterProjectiveSimpleFamilyR25.exists_normalized_family
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) ht hu he pin
      (hproduct hstruct) hstruct.2.2.2.2.2.2 (hG1 hstruct) (hG2 hstruct)
      J hJ rho hirr hcusp
  let s := simple C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall
  have hs := simple_square C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho T hTall
  choose words hword hlen using (fun w : generated s => exists_reduced s hs w)
  have hred (w : generated s) : IsReduced s hs (words w) := by
    change length s hs (wordElement s (words w)) = (words w).length
    rw [hword]
    exact (hlen w).symm
  obtain ⟨B, hB⟩ := CarterProjectiveReducedBasisR24.exists_basis_of_whole
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) ht hu he pin
    (hproduct hstruct) hstruct.2.2.2.2.2.2 hstruct hG1 hG2 J hJ rho hcusp
    T hTall hextreme hgen hwhole words hword hred A
    (fun i => (hA i).1) (fun i => (hA i).2.1)
  apply commutes_of_word_basis R K0 A B words hB _ a x
  intro i f
  have hp := chosen_pair C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho i (hTall i i.property)
  obtain ⟨U, hU, _⟩ := CarterPairCoefficientR15.exists_normalized_unit
    C hstruct.2.2.2.2.1 (hroot hstruct) J rho (s i) hp
    (orderOf (s i)) (pow_orderOf_eq_one (s i))
  let hm := CarterArbitraryMovingThetaR15.inverse_levi_mem
    C hstruct.2.2.2.2.1 (hroot hstruct) J J (s i) hp.1
    (C.lift (s i)) (C.lift_quotient (s i))
  let S : Representation.Equiv
      (transportedRho C J J ((C.lift (s i) : D.N) : G) hm rho) rho :=
    { toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv U
      isIntertwining' l := by
        apply LinearMap.ext
        intro v
        change U.val (rho (conjugateLeviMap C J J
          ((C.lift (s i) : D.N) : G) hm l) v) = rho l (U.val v)
        have hl : conjugateLeviMap C J J ((C.lift (s i) : D.N) : G) hm l =
            CarterCoefficientIntertwinerR15.inverseLeviAction (C.levi J)
              (C.representative (s i))
              (CarterPairCoefficientR15.representative_mem_normalizer
                C hstruct.2.2.2.2.1 (hroot hstruct) J rho (s i) hp) l := by
          apply Subtype.ext
          rw [CarterCoefficientIntertwinerR15.inverseLeviAction_val]
          change (C.representative (s i))⁻¹ * (l : G) *
            ((C.representative (s i))⁻¹)⁻¹ = _
          rw [inv_inv]
        rw [hl]
        exact hU l v }
  exact CarterOppositeGeneratorCommutationR28.rawCorrected_commutes
    C F J rho longest hJ hminus hstruct.2.2.2.2.1 (hroot hstruct)
    (geo) hinput hirr hcusp n hn Xi hext (s i) hp.1 S
    (A i) (hA i).1 (hA i).2.2.2.2 (param i) (hA i).2.2.1
    (by simpa only [pow_two] using! (hA i).2.2.2.1) f

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hinput in
theorem range_stable
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
        C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho)
    (e : IntertwiningMap R R) (x : CP) (hx : x ∈ LinearMap.range e.toLinearMap) :
    K0 x ∈ LinearMap.range e.toLinearMap := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨K0 y, ?_⟩
  exact (full_commute C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp longest hminus n hn Xi hext hinput hwhole e y).symm

end Feit.CarterOriginalOppositeCommutantR28
