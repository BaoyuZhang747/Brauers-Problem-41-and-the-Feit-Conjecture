import Feit.B3FaithfulOriginalBasicSetsR44

/-! The retained original faithful B3 source theorem packaged for the
whole linear/unitary branch join. The record contains precisely the original
Spin/Clifford, torus, diagonal/field character, Jordan and published basic-set
inputs; it contains no extension, matched pair, ramification or field-bound
outcome. The resulting pair is on the SAME prescribed rho and full stabilizer.
This packaging does not itself certify the original source applicability. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3FaithfulOriginalSourceR49
open NumberField
open scoped MatrixGroups
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
variable {N : Type} [Group N] [Fintype N] (phi : MulAut N)
  (rho : OrdinaryIrreducibleCharacter N) (p : ℕ)
  {F K : Type*} [Field F] [Field K] [Finite K] [CharP F p]
  {k C I : Type*} [Field k] [Ring C] [Algebra k C] [Fintype I]
  {S : Type*} [Group S] [Fintype S] [Group.IsPerfect N]
  {L T : Type*} [Field L] [Algebra K L] [CommGroup T]
  {H : Type*} [Group H] [Finite H] (M : Subgroup H) [M.Normal]
  {Zdual Ddual Udual Wdual Labels : Type*} [CommGroup Zdual] [Group Ddual]
  [Group Udual] [Finite Udual] [Group Wdual]
  {Parameter : Type} [Group Parameter] (d : ℕ) [NeZero d]
  (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
local notation "theta" => Irr.ofOrdinary (rho.pullbackOfEquiv (MulEquiv.symm (normalEquiv phi)))

structure OriginalFaithfulSource where
  hp : p.Prime
  hodd : Odd p
  hK : Nat.card K = p ^ 2
  b : Module.Basis (Finset I) k C
  hb : b ∅ = 1
  W : Finset I
  V : Finset I
  hWV : Disjoint W V
  hmonomial : ∀ s t : Finset I, Disjoint s t →
      b s * b t = (-1 : C) ^ (s.card * t.card) * (b t * b s)
  left : SL(2, K) →* N
  right : SL(2, F) →* N
  clifford : N →* Cˣ
  hclifford : Function.Injective clifford
  hleft : Function.Injective left
  hright : Function.Injective right
  hleftSupport : ∀ g s, b.repr (clifford (left g) : C) s ≠ 0 →
      s ⊆ W ∧ Even s.card
  hrightSupport : ∀ g s, b.repr (clifford (right g) : C) s ≠ 0 →
      s ⊆ V ∧ Even s.card
  hnorm : ∀ (g : N) (c : k), (clifford g : C) = algebraMap k C c → c ^ 2 = 1
  hleftSign : ∀ g : SL(2, K), (clifford (left g) : C) = -1 ↔
      (g : Matrix (Fin 2) (Fin 2) K) = -1
  hrightSign : ∀ g : SL(2, F), (clifford (right g) : C) = -1 ↔
      (g : Matrix (Fin 2) (Fin 2) F) = -1
  hnoncomm : ¬ IsMulCommutative N
  hZ : Subgroup.center N = Subgroup.zpowers (left (diagonalHom (-1)))
  pi : N →* S
  hpi : Function.Surjective pi
  hpiKer : pi.ker = Subgroup.center N
  phiS : MulAut S
  hfieldSquare : ∀ n, pi (phi n) = phiS (pi n)
  houterS : ∀ q : Subgroup.zpowers phiS,
      q.val ∈ (MulAut.conj : S →* MulAut S).range → q = 1
  a : ℕ
  m : ℕ
  horderS : orderOf phiS = 2 ^ a * m
  coordinate : T ≃* (Lˣ × Lˣ)
  psi : MulAut T
  hFrobenius : ∀ t, coordinate (psi t) =
      SwappedFiniteFieldNorm.action p (coordinate t)
  hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (2 ^ a * m)) b = t
  iota : fixedTorus psi (2 ^ a * m) →* N
  hTd : ∀ t, iota (B3OriginalTorusCoordinatesR44.finiteDiagonal p hK
      coordinate psi hFrobenius (2 ^ a * m) t) = left (diagonalHom t)
  hF : ∀ t, phi (iota t) = iota (torusAutomorphism psi (2 ^ a * m) t)
  hTSupport : ∀ t s, b.repr (clifford (iota t) : C) s ≠ 0 →
      s ⊆ W ∧ Even s.card
  hU : ∀ u : Multiplicative F,
      phi (right (SL2BruhatCoordinatesR19.upperHom u)) =
        right (SL2BruhatCoordinatesR19.upperHom u)
  delta : MulAut N
  deltaS : MulAut S
  hdiagonalSquare : ∀ n, pi (delta n) = deltaS (pi n)
  hformS : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phiS deltaS
  hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x
  hBrauer : BrauerRealisationInput (Ambient phi)
  hN : BrauerRealisationInput (normal phi)
  hB : BrauerRealisationInput
      (CyclicSemidirectDetectorGeometry.overgroup (normal phi) (generatorElement phi) (2 ^ a))
  hm : Odd m
  hinv : ∀ g : Ambient phi, ∀ n : normal phi,
      theta (MulAut.conjNormal g n) = theta n
  beta : MulAut N
  betaS : MulAut S
  hbetaSquare : ∀ n, pi (beta n) = betaS (pi n)
  hbetaCommS : Commute betaS (phiS ^ (2 ^ a))
  hbetaCosetS : ∃ s : S, betaS = MulAut.conj s * deltaS
  spin : N ≃* M
  Theta : Irr H
  hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n))
  iotaDual : Zdual →* Ddual
  sigmaDual : MulAut Zdual
  Fdual : MulAut Ddual
  hcentralDual : ∀ c d, Commute (iotaDual c) d
  tauDual : Zdual
  deltaDual : Zdual
  hdeltaDual : deltaDual ^ 2 = 1
  htauDual : sigmaDual tauDual = deltaDual * tauDual
  y : Ddual
  hgeometry : (∃ eps : Zdual, sigmaDual eps = eps ∧ y ^ 2 = iotaDual eps) ∨
      (∃ r : Ddual, y ^ 4 = 1 ∧ r * y ^ 3 * r⁻¹ = y ∧ Fdual r = r)
  J : B3OriginalJordanTwistR44.JordanSource (U := Udual) (W := Wdual)
      (I := Labels) iotaDual sigmaDual Fdual (iotaDual tauDual * y) M
  label : Labels
  hTheta : Theta = J.character (iotaDual tauDual * y) label
  hM : BrauerRealisationInput M
  series : Parameter → Set (Irr (normal phi))
  s : Parameter
  hd : d = 2 ∨ d = 4
  hparameterOrder : orderOf s = d
  hparameterDiv : d ∣ Monoid.exponent (normal phi)
  zeta : cyclotomicClosure
  hzeta : IsPrimitiveRoot zeta d
  hocc : theta ∈ series s
  hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hN gamma chi ∈ series (s ^ k)
  hpartition : ∀ i j (chi : Irr (normal phi)), chi ∈ series i → chi ∈ series j → i = j
  perm : Ambient phi → Parameter → Parameter
  hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t)
  residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell
  hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi)
  hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      E7RationalSeriesBasicSetR44.CEBasis (normal phi) (residue ell hell)
        Fbasis (series s)
  hfaithful : rho.character (left (diagonalHom (-1))) = -rho.character 1

theorem original_faithful_matched (P : OriginalFaithfulSource (F:=F) (K:=K) (k:=k) (C:=C) (I:=I)
    (S:=S) (L:=L) (T:=T) (Zdual:=Zdual) (Ddual:=Ddual) (Udual:=Udual)
    (Wdual:=Wdual) (Labels:=Labels) (Parameter:=Parameter)
    (phi:=phi) (rho:=rho) (p:=p) (M:=M) (d:=d) (Fbasis:=Fbasis)) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field=cyclotomicField (8*p) ∧ Q.pair.lowerDimension=1 := by
  obtain ⟨X,Q,hfield,_hdimension,hlower⟩ :=
    B3FaithfulOriginalBasicSetsR44.original_realization phi rho
    p P.hp P.hodd P.hK P.b P.hb P.W
    P.V P.hWV P.hmonomial P.left P.right P.clifford P.hclifford
    P.hleft P.hright P.hleftSupport P.hrightSupport P.hnorm P.hleftSign P.hrightSign
    P.hnoncomm P.hZ P.pi P.hpi P.hpiKer P.phiS P.hfieldSquare
    P.houterS P.a P.m P.horderS P.coordinate P.psi P.hFrobenius
    P.hLang P.iota P.hTd P.hF P.hTSupport P.hU P.delta
    P.deltaS P.hdiagonalSquare P.hformS P.hdiagonal P.hBrauer P.hN P.hB
    P.hm P.hinv P.beta P.betaS P.hbetaSquare P.hbetaCommS P.hbetaCosetS
    M P.spin P.Theta P.hrestriction P.iotaDual P.sigmaDual P.Fdual
    P.hcentralDual P.tauDual P.deltaDual P.hdeltaDual P.htauDual P.y P.hgeometry
    P.J P.label P.hTheta P.hM P.series P.s d
    P.hd P.hparameterOrder P.hparameterDiv P.zeta P.hzeta P.hocc P.hSFT
    P.hpartition P.perm P.hperm Fbasis P.residue P.hpublished P.hCE
    P.hfaithful
  exact ⟨Q,hfield,hlower⟩

set_option pp.maxSteps 20000 in
#check OriginalFaithfulSource
set_option pp.maxSteps 20000 in
#check original_faithful_matched
end Feit.B3FaithfulOriginalSourceR49
