import Feit.B3FaithfulOriginalJordanR44
import Feit.RationalSeriesInertiaUnramifiedR44
import Feit.E7RationalSeriesBasicSetR44

/-! The faithful B3 conclusion with the original B7 basic-set paragraph.
The SAME normal subgroup character lies in the displayed rational series.
SFT coefficient power covariance and exact CE independence derive its base
unramifiedness; ordinary series permutation and the already fixed character
derive stable block-basis records in one literal global residue convention.
Both feed the retained same-X faithful Jordan endpoint. Neither base
ramification nor a stable BlockBasisAt is supplied. Exact CE/SFT applicability,
original parameter/series identification, and other geometry/Jordan bindings
remain explicit. No E7 character or geometric data are imported. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3FaithfulOriginalBasicSetsR44
open NumberField
open scoped MatrixGroups
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
variable {N : Type} [Group N] [Fintype N] (phi : MulAut N)
variable {F K : Type*} [Field F] [Field K] [Finite K]
variable (rho : OrdinaryIrreducibleCharacter N)
local notation "theta" => Irr.ofOrdinary (rho.pullbackOfEquiv (MulEquiv.symm (normalEquiv phi)))

theorem original_realization
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2)
    {k C I : Type*} [Field k] [Ring C] [Algebra k C] [Fintype I]
    (b : Module.Basis (Finset I) k C) (hb : b ∅ = 1)
    (W V : Finset I) (hWV : Disjoint W V)
    (hmonomial : ∀ s t : Finset I, Disjoint s t →
      b s * b t = (-1 : C) ^ (s.card * t.card) * (b t * b s))
    (left : SL(2, K) →* N) (right : SL(2, F) →* N)
    (clifford : N →* Cˣ) (hclifford : Function.Injective clifford)
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hleftSupport : ∀ g s, b.repr (clifford (left g) : C) s ≠ 0 →
      s ⊆ W ∧ Even s.card)
    (hrightSupport : ∀ g s, b.repr (clifford (right g) : C) s ≠ 0 →
      s ⊆ V ∧ Even s.card)
    (hnorm : ∀ (g : N) (c : k), (clifford g : C) = algebraMap k C c → c ^ 2 = 1)
    (hleftSign : ∀ g : SL(2, K), (clifford (left g) : C) = -1 ↔
      (g : Matrix (Fin 2) (Fin 2) K) = -1)
    (hrightSign : ∀ g : SL(2, F), (clifford (right g) : C) = -1 ↔
      (g : Matrix (Fin 2) (Fin 2) F) = -1)
    (hnoncomm : ¬ IsMulCommutative N)
    (hZ : Subgroup.center N = Subgroup.zpowers (left (diagonalHom (-1))))
    {S : Type*} [Group S] [Fintype S] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (hpiKer : pi.ker = Subgroup.center N)
    (phiS : MulAut S) (hfieldSquare : ∀ n, pi (phi n) = phiS (pi n))
    (houterS : ∀ q : Subgroup.zpowers phiS,
      q.val ∈ (MulAut.conj : S →* MulAut S).range → q = 1)
    (a m : ℕ) (horderS : orderOf phiS = 2 ^ a * m)
    {L T : Type*} [Field L] [Algebra K L] [CommGroup T]
    (coordinate : T ≃* (Lˣ × Lˣ)) (psi : MulAut T)
    (hFrobenius : ∀ t, coordinate (psi t) =
      SwappedFiniteFieldNorm.action p (coordinate t))
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (2 ^ a * m)) b = t)
    (iota : fixedTorus psi (2 ^ a * m) →* N)
    (hTd : ∀ t, iota (B3OriginalTorusCoordinatesR44.finiteDiagonal p hK
      coordinate psi hFrobenius (2 ^ a * m) t) = left (diagonalHom t))
    (hF : ∀ t, phi (iota t) = iota (torusAutomorphism psi (2 ^ a * m) t))
    (hTSupport : ∀ t s, b.repr (clifford (iota t) : C) s ≠ 0 →
      s ⊆ W ∧ Even s.card)
    (hU : ∀ u : Multiplicative F,
      phi (right (SL2BruhatCoordinatesR19.upperHom u)) =
        right (SL2BruhatCoordinatesR19.upperHom u))
    (delta : MulAut N) (deltaS : MulAut S)
    (hdiagonalSquare : ∀ n, pi (delta n) = deltaS (pi n))
    (hformS : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiS deltaS)
    (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
    (hBrauer : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hB : BrauerRealisationInput
      (CyclicSemidirectDetectorGeometry.overgroup (normal phi) (generatorElement phi) (2 ^ a)))
    (hm : Odd m)
    (hinv : ∀ g : Ambient phi, ∀ n : normal phi,
      theta (MulAut.conjNormal g n) = theta n)
    (beta : MulAut N) (betaS : MulAut S)
    (hbetaSquare : ∀ n, pi (beta n) = betaS (pi n))
    (hbetaCommS : Commute betaS (phiS ^ (2 ^ a)))
    (hbetaCosetS : ∃ s : S, betaS = MulAut.conj s * deltaS)
    {H : Type*} [Group H] [Finite H] (M : Subgroup H) [M.Normal]
    (spin : N ≃* M) (Theta : Irr H)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n)))
    {Zdual Ddual Udual Wdual Labels : Type*} [CommGroup Zdual] [Group Ddual]
    [Group Udual] [Finite Udual] [Group Wdual]
    (iotaDual : Zdual →* Ddual) (sigmaDual : MulAut Zdual) (Fdual : MulAut Ddual)
    (hcentralDual : ∀ c d, Commute (iotaDual c) d)
    (tauDual deltaDual : Zdual) (hdeltaDual : deltaDual ^ 2 = 1)
    (htauDual : sigmaDual tauDual = deltaDual * tauDual) (y : Ddual)
    (hgeometry : (∃ eps : Zdual, sigmaDual eps = eps ∧ y ^ 2 = iotaDual eps) ∨
      (∃ r : Ddual, y ^ 4 = 1 ∧ r * y ^ 3 * r⁻¹ = y ∧ Fdual r = r))
    (J : B3OriginalJordanTwistR44.JordanSource (U := Udual) (W := Wdual)
      (I := Labels) iotaDual sigmaDual Fdual (iotaDual tauDual * y) M)
    (label : Labels) (hTheta : Theta = J.character (iotaDual tauDual * y) label)
    (hM : BrauerRealisationInput M)
    {Parameter : Type} [Group Parameter]
    (series : Parameter → Set (Irr (normal phi))) (s : Parameter)
    (d : ℕ) [NeZero d] (hd : d = 2 ∨ d = 4)
    (hparameterOrder : orderOf s = d) (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : theta ∈ series s)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hN gamma chi ∈ series (s ^ k))
    (hpartition : ∀ i j (chi : Irr (normal phi)), chi ∈ series i → chi ∈ series j → i = j)
    (perm : Ambient phi → Parameter → Parameter)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      E7RationalSeriesBasicSetR44.CEBasis (normal phi) (residue ell hell)
        Fbasis (series s))
    (hfaithful : rho.character (left (diagonalHom (-1))) = -rho.character 1)
    :
    ∃ X : CharacterExtensions (normal phi) theta,
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      Q.pair.lowerDimension = 1 := by
  have hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 (theta).field) = 1 := by
    intro ell hell htwo hnp
    letI : Fact ell.Prime := ⟨hell⟩
    have hc2 : ell.Coprime 2 := (Nat.coprime_primes hell Nat.prime_two).mpr htwo
    have hcd : ell.Coprime d := by
      rcases hd with rfl | rfl
      · exact hc2
      · simpa using hc2.pow_right 2
    have hlin : LinearIndependent ℤ (fun chi : series s =>
        fun g : PrimeRegularElement (G := normal phi) ell => chi.val g.val) :=
      (hCE ell hell htwo hnp).1.comp
        (fun chi : series s => (⟨chi⟩ : OrdinaryCharacterAction.Selected (series s)))
        (by intro x y he; exact congrArg ULift.down he)
    exact RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
      ell series s d hparameterOrder hparameterDiv zeta hzeta hcd hN hSFT hlin hocc
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (CyclicSemidirectDetectorGeometry.complement (generatorElement phi) m)
        theta ell (residue ell hell)) := by
    intro ell hell htwo hnp
    letI : Fact ell.Prime := ⟨hell⟩
    exact ⟨E7RationalSeriesBasicSetR44.blockBasisAt (normal phi)
      (series := series) (hpartition := hpartition) (perm := perm) (hperm := hperm)
      (s := s) (chi := theta) (hchi := hocc) (C := residue ell hell) (F := Fbasis)
      (H := CyclicSemidirectDetectorGeometry.complement (generatorElement phi) m)
      hinv (hpublished ell hell htwo hnp).1 (hCE ell hell htwo hnp)⟩
  exact B3FaithfulOriginalJordanR44.original_realization phi rho p hp hodd hK
    b hb W V hWV hmonomial left right clifford hclifford hleft hright
    hleftSupport hrightSupport hnorm hleftSign hrightSign hnoncomm hZ
    pi hpi hpiKer phiS hfieldSquare houterS a m horderS
    coordinate psi hFrobenius hLang iota hTd hF hTSupport hU
    delta deltaS hdiagonalSquare hformS hdiagonal hBrauer hN hB hm hinv
    beta betaS hbetaSquare hbetaCommS hbetaCosetS
    M spin Theta hrestriction iotaDual sigmaDual Fdual hcentralDual tauDual deltaDual
    hdeltaDual htauDual y hgeometry J label hTheta hM
    hbase residue hpublished hsets hfaithful

end Feit.B3FaithfulOriginalBasicSetsR44
