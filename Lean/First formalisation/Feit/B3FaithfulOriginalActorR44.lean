import Feit.B3FaithfulOriginalPairedR44
import Feit.B3OriginalPairedDualityR44

/-! The faithful B3 conclusion with the manuscript's actual quotient actor.
The nonsquare quotient actor and lift squares replace supplied cover
commutation and same-rho duality. The actual Theta pair chooses identity
or the lifted actor; the retained endpoint builds the same upper X and
lower Q(zeta_(8p)) relation on the full individual character stabilizer.
Actual Spin/torus and canonical Jordan/base-inertia/basic-set source
specializations remain explicit. No whole-family source binding is claimed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3FaithfulOriginalActorR44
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
    (htwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
        (sigma (Theta.closureValue x) : ℂ) =
          (nu (QuotientGroup.mk' M x) : ℂ) * Theta x)
    (hM : BrauerRealisationInput M)
    (hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 (theta).field) = 1)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ p →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (CyclicSemidirectDetectorGeometry.complement (generatorElement phi) m)
        theta ell (residue ell hell)))
    (hfaithful : rho.character (left (diagonalHom (-1))) = -rho.character 1)
    :
    ∃ X : CharacterExtensions (normal phi) theta,
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      Q.pair.lowerDimension = 1 := by
  obtain ⟨bDual, hbDual, hdualN⟩ := B3OriginalPairedDualityR44.exists_original_duality
    pi hpi hpiKer phi delta beta phiS deltaS betaS hfieldSquare hdiagonalSquare
    hbetaSquare (2 ^ a) hbetaCommS hbetaCosetS rho hdiagonal
    M spin Theta hrestriction htwist hM
  exact B3FaithfulOriginalPairedR44.original_realization phi rho p hp hodd hK
    b hb W V hWV hmonomial left right clifford hclifford hleft hright
    hleftSupport hrightSupport hnorm hleftSign hrightSign hnoncomm hZ
    pi hpi hpiKer phiS hfieldSquare houterS a m horderS
    coordinate psi hFrobenius hLang iota hTd hF hTSupport hU
    delta deltaS hdiagonalSquare hformS hdiagonal hBrauer hN hB hm hinv
    bDual hbDual hdualN M spin Theta hrestriction htwist hM
    hbase residue hpublished hsets hfaithful

end Feit.B3FaithfulOriginalActorR44
