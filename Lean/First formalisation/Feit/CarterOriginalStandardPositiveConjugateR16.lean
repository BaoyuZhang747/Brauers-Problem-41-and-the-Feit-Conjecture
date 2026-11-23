import Feit.CarterOriginalPositiveConjugateR16
import Feit.CarterLocalPositiveQuadraticR16
import Feit.CarterLocalQuadraticTransferR16
import Feit.CarterWallLeviMembershipR16

/-! A genuine standard-source rank-one quadratic supplies the original D
conjugation theorem. The source and target use the same supplied and derived
coefficient units throughout; no quadratic or target-wall premise is added.
The full Gamma-simple generator family is a separate identification. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalStandardPositiveConjugateR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CarterCoefficientIntertwinerR15 CarterThetaCoefficientReturnR14
open CarterOriginalPositiveConjugateR16
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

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
  (i : I) (hi : i ∈ b.support) (hiJ : i ∉ J)
  (u v0 : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "longest" => standardLongest C (allBaseChoices C)
local notation "v" => standardWall C (longest) J i
local notation "hK" => Finset.insert_subset hi hJ
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

variable (hwall : v0 = standardWall C (standardLongest C (allBaseChoices C)) J i)
  (hpair : pairStabilizes C J rho v0)
  (hunequal : unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi)
    b J i (Finset.insert_subset hi hJ) rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))
  (S0 : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS0 : ∀ (l : C.levi J) (x : Fin d → ℂ),
    S0.val (rho (inverseLeviAction (C.levi J) (C.representative v0)
      (CarterPairCoefficientR15.representative_mem_normalizer
        C hstruct.2.2.2.2.1 (hroot hstruct) J rho v0 hpair) l) x) = rho l (S0.val x))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hiJ hunequal hpositive hwall in
theorem exists_standard_positive_conjugate
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let E := CarterLocalQuadraticTransferR16.ambient C (hg) J i (hK) rho
      hstruct.2.2.2.2.1 (hroot hstruct) v0 hpair S0 hS0
    let w := u * v0 * u⁻¹
    let hw := CarterSourceConjugatePairR16.pairStabilizes_conjugate
      C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v0 hpair
    ∃ χ ψ : Irr (C.levi (insert i J)), χ.degree < ψ.degree ∧
      (CarterLocalCoefficientR16.representation C (hg) J i (hK) rho).character =
        (fun g => χ g + ψ g) ∧
      let q : ℚ := (ψ.degree : ℚ) / (χ.degree : ℚ)
      ∃ a : ℂ, PositiveNormalization (E.toLinearMap : Module.End ℂ CP) (a, q) ∧
      ∃ Q : (Module.End ℂ CP)ˣ,
        Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
          (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
      ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      ∃ hS : ∀ (l : C.levi J) (x : Fin d → ℂ),
        S.val (rho (inverseLeviAction (C.levi J) (C.representative w)
          (CarterPairCoefficientR15.representative_mem_normalizer
            C hstruct.2.2.2.2.1 (hroot hstruct) J rho w hw) l) x) = rho l (S.val x),
        S ^ orderOf w = rho.asGroupHom
          ⟨C.representative w ^ orderOf w,
            CarterRepresentativeDefectR15.power_mem_levi C J w (orderOf w)
              (pow_orderOf_eq_one w)⟩ ∧
      let E' := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
        rho (C.representative w)
        (CarterPairCoefficientR15.representative_mem_normalizer
          C hstruct.2.2.2.2.1 (hroot hstruct) J rho w hw) S.val hS
      E' ≠ 0 ∧ ∃ beta : ℂ,
        PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) (beta, q) ∧
        Q.val.comp ((a • (E.toLinearMap : Module.End ℂ CP)).comp Q.inv) =
          beta • (E'.toLinearMap : Module.End ℂ CP) ∧
        ∀ t : ℂ × ℚ, PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) t →
          t = (beta, q) := by
  subst v0
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  have hnH := CarterWallLeviMembershipR16.representative_wall_mem_levi
    C hstruct.2.2.2.2.1 (hroot hstruct) pin (hproduct hstruct)
    (standardGeometry C (hg)) (longest) J hJ i hi
  have htwo' := (original_fixed_facts C hstruct htwo hunramified hequal (hg)).1
  obtain ⟨χ, ψ, hdeg, hchar, a, ha, hq, hlocal⟩ :=
    CarterLocalPositiveQuadraticR16.exists_positive_rescaling
      C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct) (hg) pin (longest)
      htwo' J i (hK) hi hiJ rho hcusp hpair hunequal hnH S0 hS0
  let q : ℚ := (ψ.degree : ℚ) / (χ.degree : ℚ)
  have hlocal' := hlocal
  rw [pow_two] at hlocal'
  have hamb := CarterLocalQuadraticTransferR16.quadratic_transfer
    C (hg) J i (hK) rho hstruct.2.2.2.2.1 (hroot hstruct)
    (v) hpair hnH S0 hS0 a ((ψ.degree : ℂ) / (χ.degree : ℂ)) hlocal'
  let E : Module.End ℂ CP :=
    (CarterLocalQuadraticTransferR16.ambient C (hg) J i (hK) rho
      hstruct.2.2.2.2.1 (hroot hstruct) (v) hpair S0 hS0).toLinearMap
  have hsource : PositiveNormalization E (a, q) := by
    refine ⟨ha, hq, ?_⟩
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hvalue := congrArg (fun A => (A f).val x) hamb
    change a • (E (a • E f)).val x =
      (((ψ.degree : ℂ) / (χ.degree : ℂ)) - 1) • (a • (E f).val x) +
        ((ψ.degree : ℂ) / (χ.degree : ℂ)) • f.val x at hvalue
    change a • (E (a • E f)).val x =
      ((q : ℂ) - 1) • (a • (E f).val x) + (q : ℂ) • f.val x
    simpa only [q, Rat.cast_div, Rat.cast_natCast] using hvalue
  have hv := CarterStableWallOutsideParabolicR16.standardWall_ne_one
    C (longest) J hJ i hi hiJ
  have hresult := CarterOriginalPositiveConjugateR16.exists_positive_normalization
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u (v) hu rho hirr hcusp hpair Xi hext hpositive S0.val hS0 r horder hweyl z hz hv
  obtain ⟨Q, hQ, hp, S, hS, hSp, hne, hnorm⟩ := hresult
  obtain ⟨beta, hbeta, heq, huniq⟩ := hnorm a ha q hq hsource.2.2
  exact ⟨χ, ψ, hdeg, hchar, a, hsource, Q, hQ, hp, S, hS, hSp, hne,
    beta, hbeta, heq, huniq⟩

end Feit.CarterOriginalStandardPositiveConjugateR16
