import Feit.OddDOriginalY1GivenPositivePairR66
import Feit.OddDOriginalCentralScalarR58
import Feit.TwoConstituentDecompositionR16

/-! The actual Case-B rho projector at one Taylor-supported class.
The class and its nonzero projector are constructed once from the SAME
original Taylor family. Raw Case-B geometry is evaluated at that class;
it does not assert that every class is B. The canonical central scalar
and prescribed-theta invariance are derived; two actually occurring
constituents force the full Taylor dimension. The constructed class is
retained for a later SAME GIVEN-chi/conjugator attachment.

No all-GIVEN Case-B classification, orbit/field/actor/cover conclusion or
arbitrary model inhabitant is claimed. Original distinct-block Taylor,
raw Clifford/regular quotient, centralizer, Lang and centre-index inputs
retain their precise established applicability domains. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1CaseBSaturationR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalCentralScalarR58 CentralQuotientFixedObstruction
open OddDOriginalDiagonalQuotientR57 OddDOriginalSpinRadicalThetaR58
open OddDOriginalSpinFamilyR58 OddDOriginalOrthogonalOddChainsR58

section Scalar
variable {C G H T : Type} [Group C] [Group G] [Group H] [CommGroup T]

variable {F : C →* C} {Z : Subgroup C}
  {B0 : Subgroup (F.eqLocus (MonoidHom.id C))}
  {phi : F.eqLocus (MonoidHom.id C) →* G}
  {jReg : Subgroup.center H →* T} {FH : H →* H} {FT : T →* T}
  {hf : ∀ x ∈ OddDOriginalDiagonalQuotientR57.diagonalKernel jReg,
    (FH.prodMap FT) x = x}
  (model : G ≃* CentralQuotientFixedObstruction.targetFixed
    (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FH.prodMap FT) hf)
  (iC : C →* (H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
  (hmodel : ∀ c : F.eqLocus (MonoidHom.id C), (model (phi c)).val = iC c)
  (hTorus : ∀ c ∈ Z, ∃ t : T,
    iC c = QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (1,t))

include hmodel hTorus in
private theorem original_central_image (c : centralPart F Z B0) :
    phi (c.val : F.eqLocus (MonoidHom.id C)) ∈ Subgroup.center G := by
  obtain ⟨t, ht⟩ := hTorus (c.val.val : C) c.property
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply model.injective
  rw [map_mul, map_mul]
  apply Subtype.ext
  change (model g).val * (model (phi c.val.val)).val =
    (model (phi c.val.val)).val * (model g).val
  rw [hmodel, ht]
  obtain ⟨⟨a,b⟩, hab⟩ := QuotientGroup.mk'_surjective
    (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (model g).val
  rw [← hab, ← map_mul, ← map_mul]
  congr 1
  apply Prod.ext
  · change a * 1 = 1 * a
    simp only [mul_one, one_mul]
  · exact mul_comm b t


include hmodel hTorus in
private theorem original_scalar_action [Finite G]
    (N : Subgroup G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
    (a : F.eqLocus (MonoidHom.id C) →* MulAut U)
    (hlabel : ∀ k u, theta (a k u) = theta u)
    (hconj : ∀ k (u : U),
      phi k * ((u : N) : G) * (phi k)⁻¹ = (((a k u : U) : N) : G))
    (hZ : Z ≤ Subgroup.center C) :
    ∀ z : centralPart F Z B0,
      ((OddDOriginalLiteralMultiplicityR55.originalAction N rho U theta phi a
        hlabel hconj).comp B0.subtype) (centralPartInclusion F Z hZ B0 z : B0) =
      (centralCharacter model iC hmodel hTorus rho z : ℂ) •
        (1 : Module.End ℂ (space (rho.realization.representation.comp N.subtype) U theta)) := by
  intro z
  let zG : Subgroup.center G :=
    ⟨phi z.val.val, original_central_image model iC hmodel hTorus z⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change rho.realization.representation (zG : G)
      (v : Fin rho.realization.dimension → ℂ) =
    (centralCharacter model iC hmodel hTorus rho z : ℂ) •
      (v : Fin rho.realization.dimension → ℂ)
  rw [rho.realization.representation_center]
  rfl

end Scalar

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

variable (hs : 2 ≤ s)
  {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
  (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
  (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
  (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
  (hJordan : Drho * OH = OG * Dcusp * DA)

/-- Choose one supported class from the actual Taylor family. The positive
rho-projector witness is retained in the value; it is not a new input. -/
def supportedClass : {c : O //
    0 < Module.finrank ℂ (space rho.realization.representation (U c) (theta c))} :=
  Classical.choice (show Nonempty {c : O //
    0 < Module.finrank ℂ (space rho.realization.representation (U c) (theta c))} from by
    have htotal := OddDOriginalDistinctTaylorProjectorR59.y1_global_projector_total
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp hHook hg hh hOG hOH hJordan
    have hsumpos : 0 < ∑ c : O,
        Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) := by
      rw [htotal]
      exact pow_pos (by decide) _
    obtain ⟨c, _, hpos⟩ := Finset.sum_pos_iff.mp hsumpos
    exact ⟨⟨c, hpos⟩⟩)

variable (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)

/-- Case B at the one constructed supported class. The outer lets retain
the selector and literal projector before introducing its raw geometric data.
Theta invariance, scalar action, nontriviality and saturation are derived.
No positive class, htotal, dimension or multiplicity outcome is supplied. -/
theorem original_selected_case_b_saturation :
  let selected := supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : O → Subgroup N := fun c => (U c).subgroupOf N;
  let thetaN := thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val);
  let Wc := space (rho.realization.representation.comp N.subtype) (Uin selected.val) thetaN;
  ∀ {C H T : Type} [Group C] [Group H] [CommGroup T]
  (F : C →* C) (phi : F.eqLocus (MonoidHom.id C) →* G)
  (action : F.eqLocus (MonoidHom.id C) →* MulAut (Uin selected.val))
  (hconj : ∀ k (u : Uin selected.val),
    phi k * ((u : N) : G) * (phi k)⁻¹ = (((action k u : Uin selected.val) : N) : G))
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (hf : ∀ z ∈ diagonalKernel j, (FH.prodMap FT) z = z)
  (model : G ≃* targetFixed (diagonalKernel j) (FH.prodMap FT) hf)
  (hN : N = (spinImage j FH FT hf).comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hUbase : Uin selected.val =
    (originalU FH Ubar).map (spinIntoN j FH FT hf N model hN))
  (iC : C →* (H × T) ⧸ diagonalKernel j)
  (hmodelC : ∀ k : F.eqLocus (MonoidHom.id C), (model (phi k)).val = iC k)
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (Pbar : Subgroup H)
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ) (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : OddDOriginalCentralizerThetaR58.OriginalCentralizerMatrixInput
    (j := j) (iC := iC) (lengths := lengths) (piK := piK) Xmatrix)
  (hformula : ∀ u : originalU FH Ubar,
    thetaN (baseRadicalMap j FH FT hf N model hN Uin selected.val Ubar hUbase u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C) (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0) (hdelta : ¬ ∀ i k, delta i = delta k)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (hTorus : ∀ k ∈ Z, ∃ t : T,
    iC k = QuotientGroup.mk' (diagonalKernel j) (1,t)),
  let zB := centralPartInclusion F Z hZ B0;
  let lambdaB := centralCharacter
    (F := F) (Z := Z) (B0 := B0) (phi := phi) model iC hmodelC hTorus rho;
  ∀
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ z : centralPart F Z B0, (zB z : B0) = ⁅u, v⁆ ∧ lambdaB z ≠ 1)
  (hindex : (Subgroup.center B0).index = (2^(s-2))^2)
  (centralPoint : centralPart F Z B0)
  (hnegative : (lambdaB centralPoint : ℂ) = -1)
  (volumePoint : Subgroup.center B0)
  (hbase : (((zB centralPoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((volumePoint : B0) : F.eqLocus (MonoidHom.id C)) : C) = volume delta),
  Module.finrank ℂ Wc = 2 * 2^(s-2) := by
  intro selected Uin thetaN Wc
  intro C H T instC instH instT F phi action hconj j FH FT hf model hN Ubar hUbase
    iC hmodelC S Fq K instS instDecS instFq instFiniteFq instK instAlg instAlgebraic
    lengths coeff hcoeff hodd Pbar piK piF rootCount x y scale hroot hj
    p instPrime instChar instPrimeAlg psi htwo Xmatrix hcentral hformula
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 instNormalB instFiniteB hTorus zB lambdaB hcomm hpair hindex
    centralPoint hnegative volumePoint hbase hvolume
  classical
  have hposN : 0 < Module.finrank ℂ Wc := by
    rw [finrank_space_eq rho.realization.representation N
      (U selected.val) (hUN selected.val) (theta selected.val)]
    exact selected.property
  letI : Nontrivial Wc := Module.nontrivial_of_finrank_pos hposN
  have hlabel := OddDOriginalCentralizerThetaR58.original_theta_invariant
    (j := j) (FH := FH) (FT := FT) (hf := hf)
    (N := N) (model := model) (hN := hN) (U := Uin) (p0 := selected.val)
    (Ubar := Ubar) (hUbase := hUbase) (FC := F) (phi := phi)
    (action := action) (hconj := hconj) (iC := iC) (hmodelC := hmodelC)
    (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
    (Pbar := Pbar) (piK := piK) (piF := piF) (r := rootCount)
    (x := x) (y := y) (scale := scale) (hroot := hroot)
    (hj := hj) (p := p) (psi := psi) (htwo := htwo)
    (theta := thetaN) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
  let R := OddDOriginalLiteralMultiplicityR55.originalAction
    N rho (Uin selected.val) thetaN phi action hlabel hconj
  have hscalar := original_scalar_action
    (F := F) (Z := Z) (B0 := B0) (phi := phi)
    model iC hmodelC hTorus N rho (Uin selected.val) thetaN action hlabel hconj hZ
  obtain ⟨k, chiB, psiB, hdchi, hdpsi, hne, hocc, hmult, _htransport⟩ :=
    OddDOriginalRationalConstituentsR54.exists_original_rational_constituents
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B0 R zB lambdaB hscalar hcomm hpair (2^(s-2)) hindex
      centralPoint hnegative volumePoint hbase hvolume
  letI : Fintype B0 := Fintype.ofFinite B0
  let RB := R.comp B0.subtype
  letI : Representation.IsIrreducible chiB.representation := chiB.irreducible
  letI : Representation.IsIrreducible psiB.representation := psiB.irreducible
  obtain ⟨f, hf⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner chiB.representation RB).mp hocc
  have hoccPsi : characterInnerProduct psiB.character (Representation.character RB) ≠ 0 := by
    rw [hmult]
    exact hocc
  obtain ⟨g, hg'⟩ :=
    (characterInnerProduct_ne_zero_iff_nonzero_intertwiner psiB.representation RB).mp hoccPsi
  have hinj := TwoConstituentDecompositionR16.sumEmbedding_injective
    RB chiB.representation psiB.representation hne f hf g hg'
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := (TwoConstituentDecompositionR16.sumEmbedding
      RB chiB.representation psiB.representation f g).toLinearMap) hinj
  have hcDim : Module.finrank ℂ (Fin chiB.dimension → ℂ) = 2^(s-2) := by
    simpa using hdchi
  have hpDim : Module.finrank ℂ (Fin psiB.dimension → ℂ) = 2^(s-2) := by
    simpa using hdpsi
  have hlower : 2 * 2^(s-2) ≤ Module.finrank ℂ Wc := by
    simpa only [Module.finrank_prod, hcDim, hpDim, two_mul] using hdim
  have htotal := OddDOriginalDistinctTaylorProjectorR59.y1_global_projector_total
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp hHook hg hh hOG hOH hJordan
  have hupper : Module.finrank ℂ Wc ≤ 2^(s-1) := by
    rw [finrank_space_eq rho.realization.representation N
      (U selected.val) (hUN selected.val) (theta selected.val), ← htotal]
    exact Finset.single_le_sum
      (f := fun c : O => Module.finrank ℂ (space rho.realization.representation (U c) (theta c)))
      (fun c _ => Nat.zero_le _) (Finset.mem_univ selected.val)
  have hpower : 2 * 2^(s-2) = 2^(s-1) := by
    have he : s-1 = (s-2)+1 := by omega
    rw [he, pow_succ, mul_comm]
  exact Nat.le_antisymm (by simpa only [hpower] using hupper) hlower

end Feit.OddDOriginalY1CaseBSaturationR66
