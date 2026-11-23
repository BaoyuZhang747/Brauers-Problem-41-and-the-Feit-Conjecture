import Feit.CarterOriginalFieldOperatorR25
import Feit.CarterProjectiveSimpleFamilyR25
import Feit.CarterProjectiveReducedBasisR24
import Feit.CarterConstructedOriginalDataR16

/-! The prescribed original field operator centralizes the whole original
commutant when the actual pair stabilizer is the reflection subgroup.
The simple operators and their spanning words are derived without a square root. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalFieldCommutantR25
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
  (Xi : Representation ℂ (CyclicLiftQuotientR14.carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "CP" => standardInducedSpace C (geo) J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) Z
local notation "Q" => Units.val (CarterOriginalFieldOperatorR25.fieldUnit
  C (geo) F J hJ rho Xi hext)

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp in
theorem commutes
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
        C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho)
    (a : IntertwiningMap R R) (x : CP) : Q (a x) = a (Q x) := by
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
  have hne (q : X ⧸ C.rootSpan J)
      (hq : q ∈ relativeGamma C (hg) (allBaseChoices C) J rho) :
      chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
        (allBaseChoices C) J rho q hq ≠ 1 := by
    obtain ⟨alpha, ha, hqa⟩ := hq
    subst q
    obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
    have hw := CarterActualWallWeylR17.chosenWeyl_eq_wall
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J hJ rho
      base alpha ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
    rw [hw]
    exact CarterAdmissibleOutsideParabolicR16.wall_ne_one
      C (allBaseChoices C) base J alpha hbase haJ
  apply commutes_of_word_basis R Q A B words hB _ a x
  intro i f
  have hp := chosen_pair C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho i (hTall i i.property)
  have hv : s i ≠ 1 := hne i (hTall i i.property)
  exact CarterFieldSupportedFixedR24.normalized_supported_fixed
    C (geo) F J hJ rho Xi hext hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct)
    (s i) hp hv (A i) (hA i).1 (param i) (hA i).2.2.1 (hA i).2.2.2.1 f

end Feit.CarterOriginalFieldCommutantR25
