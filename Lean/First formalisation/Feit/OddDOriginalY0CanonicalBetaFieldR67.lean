import Feit.OddDOriginalY0NaturalCoverPairingR67
import Feit.OddDOriginalY0CommonClassR66
import Feit.OddDOriginalSpinRadicalGroupR67
import Feit.GradedSelectorCharacterR2
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! The canonical beta on the SAME prescribed y0 constituent's actual
projector line. The one supported Taylor class is derived; its rational
odd-chain chart attaches to the existing primal natural cover and trace.
No theta field, properness, projector, beta or field conclusion is an input.
Actual original root/cocharacter/Gram and finite-centre applicability remain
explicit. No full automorphism/matched relation is claimed. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Polynomial Module
namespace Feit.OddDOriginalY0CanonicalBetaFieldR67
open OddDOriginalY0NaturalCoverPairingR67
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open SelectorStabilizerGeometryR2 OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalGroupR67
open OddDOriginalOrthogonalOddChainsR58 CenteredJordanSumR2 CenteredStringHermitianR2

private def fixedEquiv {N H : Type*} [Group N] [Group H]
    (i : N →* H) (hi : Function.Injective i) (F : H →* H)
    (hF : ∀ h, F h = h ↔ ∃ n, i n = h) :
    N ≃* fixedSpin F :=
  MulEquiv.ofBijective
    (i.codRestrict (fixedSpin F) (fun n => (hF (i n)).mpr ⟨n, rfl⟩))
    ⟨fun _ _ he => hi (congrArg Subtype.val he), by
      intro h
      obtain ⟨n, hn⟩ := (hF h.val).mp h.property
      exact ⟨n, Subtype.ext hn⟩⟩

private def radicalEquiv {N H : Type*} [Group N] [Group H]
    (i : N →* H) (hi : Function.Injective i) (F : H →* H)
    (hF : ∀ h, F h = h ↔ ∃ n, i n = h)
    (U : Subgroup N) (Ubar : Subgroup H) (hU : U = Ubar.comap i) :
    originalU F Ubar ≃* U := by
  let e := fixedEquiv i hi F hF
  have he (h : fixedSpin F) : i (e.symm h) = h.val :=
    congrArg Subtype.val (e.apply_symm_apply h)
  let f : originalU F Ubar →* U := {
    toFun := fun u => ⟨e.symm u.val, by
      rw [hU]
      change i (e.symm u.val) ∈ Ubar
      rw [he]
      exact u.property⟩
    map_one' := Subtype.ext (map_one e.symm)
    map_mul' := fun u v => Subtype.ext (map_mul e.symm u.val v.val) }
  exact MulEquiv.ofBijective f ⟨by
    intro u v h
    apply Subtype.ext
    apply e.symm.injective
    exact congrArg Subtype.val h, by
    intro u
    have hu : i u.val ∈ Ubar := by
      change u.val ∈ Ubar.comap i
      rw [← hU]
      exact u.property
    refine ⟨⟨e u.val, hu⟩, ?_⟩
    apply Subtype.ext
    exact e.symm_apply_apply u.val⟩

private def rationalChart {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J) :
    Matrix I I F ≃ₐ[F] Matrix J J F :=
  (MulSemiringAction.toAlgEquiv F (Matrix I I F)
    (ConjAct.toConjAct C⁻¹)).trans (Matrix.reindexAlgEquiv F F e)

private theorem rationalChart_apply {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J) (A : Matrix I I F) :
    rationalChart C e A = Matrix.reindex e e ((C⁻¹).val * A * C.val) := by
  change Matrix.reindex e e ((C⁻¹).val * A * ((C⁻¹)⁻¹).val) = _
  rw [inv_inv]

private theorem chart_inverse {F A B : Type*} [Field F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (a : A) : e (Ring.inverse a) = Ring.inverse (e a) := by
  by_cases h : IsUnit a
  · obtain ⟨u, rfl⟩ := h
    calc
      e (Ring.inverse (u : A)) = e ((u⁻¹ : Aˣ) : A) :=
        congrArg e (Ring.inverse_unit u)
      _ = (((Units.map e.toMonoidHom u)⁻¹ : Bˣ) : B) := rfl
      _ = Ring.inverse (e (u : A)) :=
        (Ring.inverse_unit (Units.map e.toMonoidHom u)).symm
  · have he : ¬ IsUnit (e a) := fun he => h ((MulEquiv.isUnit_map e).mp he)
    rw [Ring.inverse_non_unit a h, map_zero, Ring.inverse_non_unit (e a) he]

private theorem chart_cayley {F A B : Type*} [Field F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (e : A ≃ₐ[F] B) (d t : F) (a : A) :
    e (AllCharacteristicCayleyR2.cayley d t a) =
      AllCharacteristicCayleyR2.cayley d t (e a) := by
  simp only [AllCharacteristicCayleyR2.cayley, map_mul, chart_inverse,
    map_sub, map_one, map_add, map_smul]

private theorem chart_trace {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J) (A : Matrix I I F) :
    Matrix.trace (rationalChart C e A) = Matrix.trace A := by
  rw [rationalChart_apply]
  have hreindex (B : Matrix I I F) :
      Matrix.trace (Matrix.reindex e e B) = Matrix.trace B := by
    change (∑ j : J, B (e.symm j) (e.symm j)) = ∑ i : I, B i i
    exact e.symm.sum_comp (fun i => B i i)
  rw [hreindex]
  exact Matrix.trace_units_conj' C A

private theorem chart_trace_cayley {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J) (X A : Matrix I I F) :
    Matrix.trace (rationalChart C e X *
      AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹ (rationalChart C e A)) =
    Matrix.trace (X * AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹ A) := by
  rw [← chart_cayley, ← map_mul]
  exact chart_trace C e _

private theorem two_ne_zero_of_primitive_eight {F K : Type*} [Field F] [Field K]
    (i : F →+* K) (zeta : K) (hzeta : IsPrimitiveRoot zeta 8) : (2 : F) ≠ 0 := by
  have hz4 : zeta ^ 4 = -1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right
      (IsPrimitiveRoot.pow (by decide : 0 < 8) hzeta (by decide : 8 = 4 * 2))
  have hn : (-1 : K) ≠ 1 := by
    intro h
    exact hzeta.pow_ne_one_of_pos_of_lt (by decide : (4 : ℕ) ≠ 0)
      (by decide : (4 : ℕ) < 8) (hz4.trans h)
  intro htwo
  have hk : (2 : K) = 0 := by simpa only [map_ofNat, map_zero] using congrArg i htwo
  apply hn
  linear_combination -hk

private theorem conjugated_pair_properties
    {N : Type} [Group N] [Finite N]
    [Group.IsPerfect N] [IsSimpleGroup (N ⧸ Subgroup.center N)]
    (U : Subgroup N) (theta : Irr U) (a : MulAut N)
    (p : ℕ) [Fact p.Prime]
    (hdegree : theta.degree = 1) (hfield : theta.field = cyclotomicField p)
    (hp : IsPGroup p U) (hnc : ¬ U ≤ Subgroup.center N) :
    (conjugatedTheta a U theta).degree = 1 ∧
      (conjugatedTheta a U theta).field = cyclotomicField p ∧
      originalLower (U.map a.toMonoidHom) (conjugatedTheta a U theta) < ⊤ := by
  let e : U ≃* U.map a.toMonoidHom := a.subgroupMap U
  have hd : (conjugatedTheta a U theta).degree = 1 :=
    (VirtualFiberProduct.pullbackIrr_degree e.symm theta).trans hdegree
  have hf : (conjugatedTheta a U theta).field = cyclotomicField p := by
    have heval : (VirtualFiberProduct.pullbackIrr e.symm theta :
        U.map a.toMonoidHom → ℂ) = (theta : U → ℂ) ∘ e.symm :=
      funext (VirtualFiberProduct.pullbackIrr_apply e.symm theta)
    exact (congrArg characterField heval).trans
      ((characterField_comp_eq_of_surjective (theta : U → ℂ)
        e.symm e.symm.surjective).trans hfield)
  have hpg : IsPGroup p (U.map a.toMonoidHom) :=
    hp.of_surjective e.toMonoidHom e.surjective
  have hng : ¬ U.map a.toMonoidHom ≤ Subgroup.center N := by
    intro hc
    apply hnc
    intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply a.injective
    have hc' := Subgroup.mem_center_iff.mp (hc ⟨u, hu, rfl⟩) (a v)
    change a v * a u = a u * a v at hc'
    simpa only [map_mul] using hc'
  exact ⟨hd, hf, CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top
    (U.map a.toMonoidHom) (conjugatedTheta a U theta) p hpg hng⟩

private theorem irreducible_of_line
    {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ H V) (hdim : Module.finrank ℂ V = 1) :
    Representation.IsIrreducible R := by
  have hdimR : Module.finrank ℂ R.asModule = 1 :=
    R.asModuleEquiv.finrank_eq.trans hdim
  exact (Representation.irreducible_iff_isSimpleModule_asModule R).mpr
    ((isSimpleModule_iff (MonoidAlgebra ℂ H) R.asModule).mpr
      (is_simple_module_of_finrank_eq_one (K := ℂ) (A := MonoidAlgebra ℂ H) hdimR))

private theorem canonical_beta_line_field
    {N : Type} [Group N] [Finite N] (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (p : ℕ) (hdegree : theta.degree = 1) (hfield : theta.field = cyclotomicField p)
    (hproper : originalLower U theta < ⊤)
    (hdim : Module.finrank ℂ (space chi.realization.representation U theta) = 1)
    (hchiField : chi.field ≤ cyclotomicField p) :
    Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta) ∧
    ∃ beta : Irr (originalLower U theta),
      originalLower U theta < ⊤ ∧ theta.degree = 1 ∧ theta.field = cyclotomicField p ∧
      (∀ m, beta m =
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta).character m) ∧
      beta.degree = 1 ∧
      characterInnerProduct (beta : originalLower U theta → ℂ) (fun m => chi m.val) = 1 ∧
      chi.field ≤ cyclotomicField p ∧ beta.field = chi.field ⊔ cyclotomicField p ∧
      beta.field = cyclotomicField p := by
  have hirr : Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta) :=
    irreducible_of_line
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta) hdim
  letI := hirr
  let beta := GradedSelectorCharacterR2.beta chi.realization.representation U theta
  have htrace (m : originalLower U theta) : beta m =
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta).character m :=
    GradedSelectorCharacterR2.beta_apply chi.realization.representation U theta m
  have hb1 : beta 1 = 1 := by rw [htrace, Representation.char_one, hdim, Nat.cast_one]
  have hbdegree : beta.degree = 1 := by
    exact_mod_cast (Irr.apply_one beta).symm.trans hb1
  have hchar : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  have hmult : characterInnerProduct (beta : originalLower U theta → ℂ)
      (fun m => chi m.val) = 1 := by
    change characterInnerProduct
      (GradedSelectorCharacterR2.beta chi.realization.representation U theta : originalLower U theta → ℂ)
      ((chi : N → ℂ) ∘ (originalLower U theta).subtype) = 1
    rw [← hchar]
    exact GradedSelectorCharacterR2.multiplicity_one chi.realization.representation U theta
  have hbounds := GradedSelectorCharacterR2.beta_field_bounds
    chi.realization.representation U theta hdegree
  have hcharField : characterField chi.realization.representation.character = chi.field :=
    congrArg characterField hchar
  rw [hfield, hcharField, sup_eq_right.mpr hchiField] at hbounds
  have hbfield : beta.field = cyclotomicField p := le_antisymm hbounds.2 hbounds.1
  refine ⟨hirr, beta, hproper, hdegree, hfield, htrace, hbdegree, hmult, hchiField, ?_, hbfield⟩
  rw [sup_eq_right.mpr hchiField, hbfield]


variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- The actual y0 beta, on one SAME class and the prescribed chi's conjugate
pair. All original field-engine arguments are retained unchanged. -/
theorem original_y0_same_selected_canonical_beta_field
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (reflection : D) (cParam : ℕ)
    (hk2 : k ^ 2 = 1)
    (hs4 : sDual ^ 4 = 1) (hs2 : cParam = 0 → sDual ^ 2 = 1)
    (hCentreWords : ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b)
    (p : ℕ) [Fact p.Prime] (rankS : ℕ)
    {KCharge : Type*} [Field KCharge] [ExpChar KCharge p]
    (fCharge : ℕ) (zetaCharge : KCharge)
    (hPrimitiveCharge : IsPrimitiveRoot zetaCharge 8) (hOddCharge : Odd (p ^ fCharge))
    {ACharge : Type*} [Ring ACharge] [Algebra KCharge ACharge]
    {HCharge : Type} [Group HCharge]
    (cliffCharge : HCharge →* ACharge) (hFaithfulCharge : Function.Injective cliffCharge)
    (zDualCharge : Subgroup.center HCharge) (hzDualCharge : zDualCharge ^ 2 = 1)
    (hScalarCharge : cliffCharge (zDualCharge : HCharge) = -1)
    (bCharge : HCharge) (uPlusCharge uZeroCharge : ACharge)
    (hLiftCharge : cliffCharge bCharge = uPlusCharge * uZeroCharge)
    (hPlusSquareCharge : uPlusCharge * uPlusCharge = 1)
    (hZeroSquareCharge : uZeroCharge * uZeroCharge = 1)
    (hPlusZeroCharge : uPlusCharge * uZeroCharge = -(uZeroCharge * uPlusCharge))
    (scalarFCharge : HCharge →* HCharge) (PhiCharge : ACharge →+* ACharge)
    (hIntertwineCharge : ∀ h : HCharge, cliffCharge (scalarFCharge h) = PhiCharge (cliffCharge h))
    (hCoefficientsCharge : ∀ t : KCharge,
      PhiCharge (algebraMap KCharge ACharge t) =
        algebraMap KCharge ACharge (iterateFrobenius KCharge p fCharge t))
    (hFPlusCharge : PhiCharge uPlusCharge = uPlusCharge)
    (hFZeroCharge : PhiCharge uZeroCharge = uZeroCharge)
    (TCharge : HCharge) (tailCharge : List ACharge)
    (hLiteralTCharge : cliffCharge TCharge = uZeroCharge * tailCharge.prod)
    (hPlusTailCharge : ∀ v ∈ tailCharge, uPlusCharge * v = -(v * uPlusCharge))
    (hZeroTailCharge : ∀ v ∈ tailCharge, uZeroCharge * v = -(v * uZeroCharge))
    (hFTailCharge : ∀ v ∈ tailCharge, PhiCharge v = v)
    (ECharge JCharge : Fin cParam → ACharge) (planeFactorsCharge : Fin cParam → HCharge)
    (hLiteralFactorsCharge : ∀ j : Fin cParam,
      cliffCharge (planeFactorsCharge j) = algebraMap KCharge ACharge
        ((zetaCharge + zetaCharge⁻¹)⁻¹) * (1 + ECharge j * JCharge j))
    (hPlusECharge : ∀ j : Fin cParam, uPlusCharge * ECharge j = -(ECharge j * uPlusCharge))
    (hZeroECharge : ∀ j : Fin cParam, uZeroCharge * ECharge j = -(ECharge j * uZeroCharge))
    (hPlusJCharge : ∀ j : Fin cParam, uPlusCharge * JCharge j = -(JCharge j * uPlusCharge))
    (hZeroJCharge : ∀ j : Fin cParam, uZeroCharge * JCharge j = -(JCharge j * uZeroCharge))
    (hFECharge : ∀ j : Fin cParam, PhiCharge (ECharge j) = ECharge j)
    (hFJCharge : ∀ j : Fin cParam, PhiCharge (JCharge j) = JCharge j)
    (xCharge : ℕ)
    (piSCCharge : HCharge →* D)
    (hPiScalarCharge : piSCCharge (zDualCharge : HCharge) = 1)
    (FqBarCharge : D →* D)
    (hCoverSquareCharge : ∀ h : HCharge,
      piSCCharge (scalarFCharge h) = FqBarCharge (piSCCharge h))
    (hProjectionCharge : piSCCharge (TCharge * (List.ofFn planeFactorsCharge).prod) = sDual)
    (hActualFCharge : F =
      ((MulAut.conj (piSCCharge bCharge)) ^ xCharge).toMonoidHom.comp
        (((MulAut.conj (piSCCharge bCharge)) ^
          ((rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp FqBarCharge))
    (MCharge : Fin (2 * rankS ^ 2) → ACharge)
    (firstCharge : Fin (2 * rankS ^ 2))
    (hZeroMCharge : uZeroCharge = MCharge firstCharge)
    (hMWordCharge : (List.ofFn MCharge).prod = uZeroCharge * tailCharge.prod)
    (hMSquareCharge : ∀ i, MCharge i * MCharge i = 1)
    (hESquareCharge : ∀ i, ECharge i * ECharge i = 1)
    (hJSquareCharge : ∀ i, JCharge i * JCharge i = 1)
    (hMMCharge : ∀ i j, i ≠ j → MCharge i * MCharge j = -(MCharge j * MCharge i))
    (hEECharge : ∀ i j, i ≠ j → ECharge i * ECharge j = -(ECharge j * ECharge i))
    (hJJCharge : ∀ i j, i ≠ j → JCharge i * JCharge j = -(JCharge j * JCharge i))
    (hEJCharge : ∀ i j, ECharge i * JCharge j = -(JCharge j * ECharge i))
    (hMECharge : ∀ i j, MCharge i * ECharge j = -(ECharge j * MCharge i))
    (hMJCharge : ∀ i j, MCharge i * JCharge j = -(JCharge j * MCharge i))
    (hPlusMCharge : ∀ i, uPlusCharge * MCharge i = -(MCharge i * uPlusCharge))
    (bPrimeCharge : HCharge)
    (hPrimeCharge : cliffCharge bPrimeCharge =
      uPlusCharge ^ (cParam % 2) * (List.ofFn JCharge).prod)
    (hReflectionCharge : reflection = piSCCharge bPrimeCharge)
    (pairCharge : Subgroup.center HCharge →* (Subgroup.center N →* ℂˣ))
    (hDualityCharge : ∀ z : Subgroup.center HCharge,
      (z : HCharge) =
        (((MulAut.conj bCharge) ^ (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp scalarFCharge)
          (TCharge * (List.ofFn planeFactorsCharge).prod) * (TCharge * (List.ofFn planeFactorsCharge).prod)⁻¹ →
      chi.realization.centralCharacter = pairCharge z)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {LabelO LabelJ HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : LabelO → Irr HO) (typeA : LabelJ → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : LabelO → LabelO) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : LabelJ → LabelJ) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : LabelO) (staircase : LabelJ)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → LabelO → LabelO)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → LabelJ → LabelJ)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : LabelO) (j : LabelJ),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : LabelO × LabelO × LabelJ,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → LabelO × LabelO × LabelJ → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (rClass : Classes → G) (hr : ∀ cl, ConjClasses.mk (rClass cl) = cl.val)
    (Ac : Classes → Type) [∀ cl, Group (Ac cl)]
    (pc : ∀ cl, Multiplicative (evenSigns rankS) →* Ac cl)
    (Fc : ∀ cl, Ac cl →* Ac cl)
    (hc : ∀ cl, OriginalComponentInput (pc cl) (Fc cl))
    (c0 : Classes) (Drho : ℚ[X]) (Gamma : Classes → G → ℂ) (Y : Classes → ℂ)
    (hTaylor : characterInnerProduct
      (fun x => ∑ cl : Classes, (((Fc cl).eqLocus (MonoidHom.id (Ac cl))).index : ℂ) *
        star (Y cl) * Gamma cl x) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
    (hY : ∀ cl, Y cl = 1)
    (U : Classes → Subgroup G) (theta : ∀ cl, Irr (U cl))
    (ell : ∀ cl, U cl →* ℂˣ) (hTheta : ∀ cl x, theta cl x = (ell cl x : ℂ))
    (opp : Classes ≃ Classes)
    (hGGGR : ∀ cl, Gamma (opp cl) = inducedCharacterFunction (U cl) (theta cl))
    (hs : 2 ≤ rankS)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {factorsG factorsH c1 c2 num den : List (ℕ × ℚ)} {hookA : ℕ}
    (hCusp1 : OriginalCuspInput rankS 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput rankS 1 D2 O2 c2)
    (hHook : OriginalHookInput DA hookA num den)
    (hg : ValidFactors factorsG) (hh : ValidFactors factorsH)
    (hOG : OG = unitProduct factorsG) (hOH : OH = unitProduct factorsH)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (hUN : ∀ cl, U cl ≤ N) (hchi : Irr.LiesAbove N.subtype chi rho)
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X : Classes → Matrix (Fin dim) (Fin dim) Fq)
    (hTrace : ∀ cl (x : U cl), (ell cl x : ℂ) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val)))))
    {VDual VPrimal : Type*}
    [AddCommGroup VDual] [Module KCharge VDual] [FiniteDimensional KCharge VDual]
    [AddCommGroup VPrimal] [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    (QDual : QuadraticForm KCharge VDual) (QPrimal : QuadraticForm KCharge VPrimal)
    (BDual : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VDual)
    (BPrimal : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SODual : Subgroup (VDual ≃ₗ[KCharge] VDual))
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (dualCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QDual BDual SODual cliffCharge)
    (toOriginalDual : SODual →* D)
    (hNaturalDualSquare : toOriginalDual.comp dualCover.natural = piSCCharge)
    {HPrimal APrimal : Type*} [Group HPrimal] [Ring APrimal] [Algebra KCharge APrimal]
    (cliffPrimal : HPrimal →* APrimal) (hCliffPrimal : Function.Injective cliffPrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (scalarInclusion : Fq →+* KCharge)
    (BTrace : Basis (Fin dim) KCharge VPrimal)
    (hNaturalTrace : ∀ (n : N) (j : Fin dim), (primalCover.natural (iN n)).val (BTrace j) =
      ∑ i : Fin dim, scalarInclusion ((pi n).val i j) • BTrace i)
    (FZCharge : Subgroup.center HCharge →* Subgroup.center HCharge)
    (hCentralFrobenius : ∀ z : Subgroup.center HCharge, (FZCharge z : HCharge) =
      (((MulAut.conj bCharge) ^
        (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp
          scalarFCharge) (z : HCharge))
    (rootFDual rootFPrimal : doubledWeights (2 * rankS ^ 2 + cParam) →+
      doubledWeights (2 * rankS ^ 2 + cParam))
    (hRootFDual : ∀ a : doubledWeights (2 * rankS ^ 2 + cParam),
      FZCharge (dualCover.centreEval (Multiplicative.ofAdd a)) =
        dualCover.centreEval (Multiplicative.ofAdd (rootFDual a)))
    (hRootFPrimal : ∀ b : doubledWeights (2 * rankS ^ 2 + cParam),
      FPrimal (primalCover.centreEval (Multiplicative.ofAdd b) : HPrimal) =
        (primalCover.centreEval (Multiplicative.ofAdd (rootFPrimal b)) : HPrimal))
    (hRootFAdjoint : ∀ a b : doubledWeights (2 * rankS ^ 2 + cParam),
      (∑ i, (rootFDual a).val i * b.val i) = ∑ i, a.val i * (rootFPrimal b).val i)
    (finitePair : chargeQuotient FZCharge →* (Subgroup.center N →* ℂˣ))
    (hPairDescent : pairCharge = finitePair.comp (chargeMap FZCharge))
    (hCanonicalPairing : ∀ (a b : doubledWeights (2 * rankS ^ 2 + cParam))
      (z : Subgroup.center N),
      iNZ z = primalCover.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZCharge
          (dualCover.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4))) :
    let hClass := OddDOriginalY0CommonClassR66.original_y0_common_supported_class
      (G := G) (rho := rho) (O := Classes) (r := rClass) (hr := hr)
      (s := rankS) (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc)
      (c0 := c0) (Drho := Drho) (Gamma := Gamma) (Y := Y)
      (hTaylor := hTaylor) (hY := hY) (U := U) (theta := theta)
      (ell := ell) (hTheta := hTheta) (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
    let chosen : Classes := Classical.choose hClass
    let U0 : Subgroup N := (U chosen).subgroupOf N
    let theta0 : Irr U0 := thetaInSubgroup N (U chosen) (hUN chosen) (theta chosen)
    let eN : N ≃* fixedSpin FPrimal := fixedEquiv iN hInjectiveN FPrimal hFixedPointsN
    ∀ [Algebra Fq KCharge] [Algebra.IsAlgebraic Fq KCharge]
      (hScalarAlgebra : algebraMap Fq KCharge = scalarInclusion)
      [Group.IsPerfect N] [IsSimpleGroup (N ⧸ Subgroup.center N)]
      {JChain : Type*} [Fintype JChain] [DecidableEq JChain]
      (lengths : JChain → ℕ) (coeff : JChain → Fq)
      (hcoeff : ∀ j, coeff j ≠ 0) (hodd : ∀ j, Odd (lengths j))
      (hchainDim : ∑ j, lengths j = 2 * (2 * rankS ^ 2 + cParam))
      (hchainMult : ∀ d, (Finset.univ.filter (fun j => lengths j = d)).card ≤ 2)
      (C : (Matrix (Fin dim) (Fin dim) Fq)ˣ)
      (indexChart : Fin dim ≃ Index lengths),
    let chart := rationalChart C indexChart
    let piF : fixedSpin FPrimal →* (ChainMatrix (F := Fq) lengths)ˣ :=
      (Units.map chart.toMonoidHom).comp (pi.comp eN.symm.toMonoidHom)
    let BChain : Index lengths → VPrimal := fun j =>
      ∑ i : Fin dim, scalarInclusion (C.val i (indexChart.symm j)) • BTrace i
    ∀ (Pbar Ubar : Subgroup HPrimal)
      (piK : HPrimal →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (hNaturalChain : ∀ h j, (primalCover.natural h).val (BChain j) =
        ∑ i : Index lengths, (piK h).val i j • BChain i)
      (hChainGram : ∀ v : Index lengths → KCharge,
        QPrimal (∑ i, v i • BChain i) =
          ∑ i, ∑ j, v i *
            gram lengths (fun k => scalarInclusion (coeff k)) i j * v j)
      (rootCount : ℕ) (xRoot : Fin rootCount → KCharge → HPrimal)
      (yRoot : Fin rootCount → KCharge → (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootScale : Fin rootCount → KCharge)
      (hroot : OriginalRootInput lengths coeff hcoeff hodd FPrimal Pbar Ubar
        piK piF rootCount xRoot yRoot rootScale)
      (hRadical : U0 = Ubar.comap iN)
      (hShift : chart (X chosen) = shiftOperator lengths Fq)
      (hcentre : OriginalFiniteCentreInput p FPrimal),
    Module.finrank ℂ (space rho.realization.representation (U chosen) (theta chosen)) = 1 ∧
    (∀ d : Classes, 0 < Module.finrank ℂ
      (space rho.realization.representation (U d) (theta d)) ↔ d = chosen) ∧
    ∃ g : G,
      let Ug := U0.map (MulAut.conjNormal g).toMonoidHom
      let thetag := conjugatedTheta (MulAut.conjNormal g) U0 theta0
      Module.finrank ℂ (space chi.realization.representation Ug thetag) = 1 ∧
      Representation.IsIrreducible
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag) ∧
      ∃ beta : Irr (originalLower Ug thetag),
        originalLower Ug thetag < ⊤ ∧ thetag.degree = 1 ∧
        thetag.field = cyclotomicField p ∧
        (∀ m, beta m =
          (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag).character m) ∧
        beta.degree = 1 ∧
        characterInnerProduct (beta : originalLower Ug thetag → ℂ) (fun m => chi m.val) = 1 ∧
        chi.field ≤ cyclotomicField p ∧ beta.field = chi.field ⊔ cyclotomicField p ∧
        beta.field = cyclotomicField p := by
  intro hClass chosen U0 theta0 eN algFK algicFK hScalarAlgebra perfectN simpleN
    JChain fintypeChain decChain lengths coeff hcoeff hodd hchainDim hchainMult C indexChart
    chart piF BChain Pbar Ubar piK hNaturalChain hChainGram rootCount xRoot yRoot rootScale
    hroot hRadical hShift hcentre
  have htwo : (2 : Fq) ≠ 0 :=
    two_ne_zero_of_primitive_eight scalarInclusion zetaCharge hPrimitiveCharge
  have hn : 5 ≤ 2 * rankS ^ 2 + cParam := by
    have hmul := Nat.mul_le_mul hs hs
    nlinarith
  let f : originalU FPrimal Ubar ≃* U0 :=
    radicalEquiv iN hInjectiveN FPrimal hFixedPointsN U0 Ubar hRadical
  have htrace0 (u : originalU FPrimal Ubar) : theta0 (f u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X chosen * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          (pi (f u).val).val))) := by
    let v := (Subgroup.subgroupOfEquivOfLe (hUN chosen)) (f u)
    exact (VirtualFiberProduct.pullbackIrr_apply
      (Subgroup.subgroupOfEquivOfLe (hUN chosen)) (theta chosen) (f u)).trans
      ((hTheta chosen v).trans (hTrace chosen v))
  have hvalue (u : originalU FPrimal Ubar) : theta0 (f u) =
      (OddDOriginalSpinRadicalThetaR58.theta lengths coeff hcoeff hodd FPrimal Pbar Ubar
        piK piF rootCount xRoot yRoot rootScale hroot p psi u : ℂ) := by
    calc
      theta0 (f u) = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X chosen * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          (pi (f u).val).val))) := htrace0 u
      _ = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (shiftOperator lengths Fq *
          AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))) := by
        apply congrArg (fun t : Fq => psi (Algebra.trace (ZMod p) Fq t))
        change Matrix.trace (X chosen *
          AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (pi (f u).val).val) =
          Matrix.trace (shiftOperator lengths Fq *
            AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
              (chart (pi (f u).val).val))
        rw [← hShift]
        exact (chart_trace_cayley C indexChart (X chosen) (pi (f u).val).val).symm
      _ = _ := (OddDOriginalSpinRadicalThetaR58.theta_apply lengths coeff hcoeff hodd
        FPrimal Pbar Ubar piK piF rootCount xRoot yRoot rootScale hroot p psi htwo
          (shiftOperator lengths Fq) rfl u).symm
  have hone : theta0 1 = 1 := by
    simpa only [map_one, Units.val_one] using hvalue 1
  have hdegree : theta0.degree = 1 := by
    exact_mod_cast (Irr.apply_one theta0).symm.trans hone
  have hfield : theta0.field = cyclotomicField p := by
    change characterField (theta0 : U0 → ℂ) = _
    rw [← characterField_comp_eq_of_surjective (theta0 : U0 → ℂ) f f.surjective]
    have heq : (theta0 : U0 → ℂ) ∘ f = fun u =>
        (OddDOriginalSpinRadicalThetaR58.theta lengths coeff hcoeff hodd FPrimal Pbar Ubar
          piK piF rootCount xRoot yRoot rootScale hroot p psi u : ℂ) := funext hvalue
    rw [heq]
    exact OddDOriginalSpinRadicalThetaR58.theta_field lengths coeff hcoeff hodd
      FPrimal Pbar Ubar piK piF rootCount xRoot yRoot rootScale hroot p psi hpsi htwo
        (2 * rankS ^ 2 + cParam) hn hchainDim hchainMult
  letI : CharP Fq p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) Fq).injective p
  have hp : IsPGroup p U0 :=
    (originalU_isPGroup lengths coeff hcoeff hodd FPrimal Pbar Ubar piK piF
      rootCount xRoot yRoot rootScale hroot p).of_surjective f f.surjective
  have hnc : ¬ U0 ≤ Subgroup.center N := by
    intro hc0
    apply originalU_noncentral lengths coeff hcoeff hodd FPrimal Pbar Ubar piK piF
      rootCount xRoot yRoot rootScale hroot p hcentre htwo
        (2 * rankS ^ 2 + cParam) hn hchainDim hchainMult
    intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply eN.symm.injective
    have he := Subgroup.mem_center_iff.mp (hc0 (f ⟨u, hu⟩).property) (eN.symm v)
    change eN.symm v * eN.symm u = eN.symm u * eN.symm v at he
    simpa only [map_mul] using he
  have hspec := Classical.choose_spec hClass
  obtain ⟨g, hline⟩ := hspec.2.2 chi hchi
  have hpair := conjugated_pair_properties U0 theta0 (MulAut.conjNormal g)
    p hdegree hfield hp hnc
  have hchiField : chi.field ≤ cyclotomicField p :=
    OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le
      (G := G)
      (Classes := Classes)
      (D := D)
      (A := A)
      (N := N)
      (chi := chi)
      (z0 := z0)
      (omega := omega)
      (hz02 := hz02)
      (hz0ne := hz0ne)
      (F := F)
      (sDual := sDual)
      (pDual := pDual)
      (hLang := hLang)
      (k := k)
      (reflection := reflection)
      (cParam := cParam)
      (hk2 := hk2)
      (hs4 := hs4)
      (hs2 := hs2)
      (hCentreWords := hCentreWords)
      (p := p)
      (rankS := rankS)
      (KCharge := KCharge)
      (fCharge := fCharge)
      (zetaCharge := zetaCharge)
      (hPrimitiveCharge := hPrimitiveCharge)
      (hOddCharge := hOddCharge)
      (ACharge := ACharge)
      (HCharge := HCharge)
      (cliffCharge := cliffCharge)
      (hFaithfulCharge := hFaithfulCharge)
      (zDualCharge := zDualCharge)
      (hzDualCharge := hzDualCharge)
      (hScalarCharge := hScalarCharge)
      (bCharge := bCharge)
      (uPlusCharge := uPlusCharge)
      (uZeroCharge := uZeroCharge)
      (hLiftCharge := hLiftCharge)
      (hPlusSquareCharge := hPlusSquareCharge)
      (hZeroSquareCharge := hZeroSquareCharge)
      (hPlusZeroCharge := hPlusZeroCharge)
      (scalarFCharge := scalarFCharge)
      (PhiCharge := PhiCharge)
      (hIntertwineCharge := hIntertwineCharge)
      (hCoefficientsCharge := hCoefficientsCharge)
      (hFPlusCharge := hFPlusCharge)
      (hFZeroCharge := hFZeroCharge)
      (TCharge := TCharge)
      (tailCharge := tailCharge)
      (hLiteralTCharge := hLiteralTCharge)
      (hPlusTailCharge := hPlusTailCharge)
      (hZeroTailCharge := hZeroTailCharge)
      (hFTailCharge := hFTailCharge)
      (ECharge := ECharge)
      (JCharge := JCharge)
      (planeFactorsCharge := planeFactorsCharge)
      (hLiteralFactorsCharge := hLiteralFactorsCharge)
      (hPlusECharge := hPlusECharge)
      (hZeroECharge := hZeroECharge)
      (hPlusJCharge := hPlusJCharge)
      (hZeroJCharge := hZeroJCharge)
      (hFECharge := hFECharge)
      (hFJCharge := hFJCharge)
      (xCharge := xCharge)
      (piSCCharge := piSCCharge)
      (hPiScalarCharge := hPiScalarCharge)
      (FqBarCharge := FqBarCharge)
      (hCoverSquareCharge := hCoverSquareCharge)
      (hProjectionCharge := hProjectionCharge)
      (hActualFCharge := hActualFCharge)
      (MCharge := MCharge)
      (firstCharge := firstCharge)
      (hZeroMCharge := hZeroMCharge)
      (hMWordCharge := hMWordCharge)
      (hMSquareCharge := hMSquareCharge)
      (hESquareCharge := hESquareCharge)
      (hJSquareCharge := hJSquareCharge)
      (hMMCharge := hMMCharge)
      (hEECharge := hEECharge)
      (hJJCharge := hJJCharge)
      (hEJCharge := hEJCharge)
      (hMECharge := hMECharge)
      (hMJCharge := hMJCharge)
      (hPlusMCharge := hPlusMCharge)
      (bPrimeCharge := bPrimeCharge)
      (hPrimeCharge := hPrimeCharge)
      (hReflectionCharge := hReflectionCharge)
      (pairCharge := pairCharge)
      (hDualityCharge := hDualityCharge)
      (Dtilde := Dtilde)
      (Ftilde := Ftilde)
      (q := q)
      (hfixedLift := hfixedLift)
      (hkernelCentral := hkernelCentral)
      (sTilde := sTilde)
      (hqs := hqs)
      (hFsTilde := hFsTilde)
      (R := R)
      (hR := hR)
      (hcommon := hcommon)
      (T := T)
      (hsT := hsT)
      (hkernelT := hkernelT)
      (isMaxSplit := isMaxSplit)
      (hT := hT)
      (hTtransport := hTtransport)
      (hGM := hGM)
      (LabelO := LabelO)
      (LabelJ := LabelJ)
      (HO := HO)
      (HJ := HJ)
      (orthogonal := orthogonal)
      (typeA := typeA)
      (hOrthogonal := hOrthogonal)
      (hTypeA := hTypeA)
      (graph := graph)
      (graphGroup := graphGroup)
      (hGraph := hGraph)
      (dual := dual)
      (hDual := hDual)
      (cusp := cusp)
      (staircase := staircase)
      (hCuspGraph := hCuspGraph)
      (hCuspRat := hCuspRat)
      (hStaircaseRat := hStaircaseRat)
      (coefficientO := coefficientO)
      (coefficientJ := coefficientJ)
      (coefficientTuple := coefficientTuple)
      (hCoefficientO := hCoefficientO)
      (hCoefficientJ := hCoefficientJ)
      (hCoefficientTuple := hCoefficientTuple)
      (transport := transport)
      (hTransport := hTransport)
      (lineEquiv := lineEquiv)
      (character := character)
      (hG := hG)
      (hN := hN)
      (hcomplex := hcomplex)
      (hSV := hSV)
      (hConjugation := hConjugation)
      (hCentral := hCentral)
      (rho := rho)
      (hrho := hrho)
      (rClass := rClass)
      (hr := hr)
      (Ac := Ac)
      (pc := pc)
      (Fc := Fc)
      (hc := hc)
      (c0 := c0)
      (Drho := Drho)
      (Gamma := Gamma)
      (Y := Y)
      (hTaylor := hTaylor)
      (hY := hY)
      (U := U)
      (theta := theta)
      (ell := ell)
      (hTheta := hTheta)
      (opp := opp)
      (hGGGR := hGGGR)
      (hs := hs)
      (D1 := D1)
      (D2 := D2)
      (DA := DA)
      (OG := OG)
      (OH := OH)
      (O1 := O1)
      (O2 := O2)
      (factorsG := factorsG)
      (factorsH := factorsH)
      (c1 := c1)
      (c2 := c2)
      (num := num)
      (den := den)
      (hookA := hookA)
      (hCusp1 := hCusp1)
      (hCusp2 := hCusp2)
      (hHook := hHook)
      (hg := hg)
      (hh := hh)
      (hOG := hOG)
      (hOH := hOH)
      (hJordan := hJordan)
      (hUN := hUN)
      (hchi := hchi)
      (Fq := Fq)
      (psi := psi)
      (hpsi := hpsi)
      (dim := dim)
      (pi := pi)
      (X := X)
      (hTrace := hTrace)
      (VDual := VDual)
      (VPrimal := VPrimal)
      (QDual := QDual)
      (QPrimal := QPrimal)
      (BDual := BDual)
      (BPrimal := BPrimal)
      (SODual := SODual)
      (SOPrimal := SOPrimal)
      (dualCover := dualCover)
      (toOriginalDual := toOriginalDual)
      (hNaturalDualSquare := hNaturalDualSquare)
      (HPrimal := HPrimal)
      (APrimal := APrimal)
      (cliffPrimal := cliffPrimal)
      (hCliffPrimal := hCliffPrimal)
      (primalCover := primalCover)
      (iN := iN)
      (hInjectiveN := hInjectiveN)
      (FPrimal := FPrimal)
      (hFixedPointsN := hFixedPointsN)
      (iNZ := iNZ)
      (hCentreInclusion := hCentreInclusion)
      (hPrimalScalar := hPrimalScalar)
      (EPrimal := EPrimal)
      (hPrimalUnit := hPrimalUnit)
      (hPrimalOrthogonal := hPrimalOrthogonal)
      (volumeCoeff := volumeCoeff)
      (hPrimalVolume := hPrimalVolume)
      (scalarInclusion := scalarInclusion)
      (BTrace := BTrace)
      (hNaturalTrace := hNaturalTrace)
      (FZCharge := FZCharge)
      (hCentralFrobenius := hCentralFrobenius)
      (rootFDual := rootFDual)
      (rootFPrimal := rootFPrimal)
      (hRootFDual := hRootFDual)
      (hRootFPrimal := hRootFPrimal)
      (hRootFAdjoint := hRootFAdjoint)
      (finitePair := finitePair)
      (hPairDescent := hPairDescent)
      (hCanonicalPairing := hCanonicalPairing)
  refine ⟨hspec.1, hspec.2.1, g, hline, ?_⟩
  exact canonical_beta_line_field chi
    (U0.map (MulAut.conjNormal g).toMonoidHom)
    (conjugatedTheta (MulAut.conjNormal g) U0 theta0) p
    hpair.1 hpair.2.1 hpair.2.2 hline hchiField

end Feit.OddDOriginalY0CanonicalBetaFieldR67
