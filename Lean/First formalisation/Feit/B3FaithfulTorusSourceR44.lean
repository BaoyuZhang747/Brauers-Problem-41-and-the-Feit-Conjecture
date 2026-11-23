import Feit.B3FaithfulCliffordQuotientR44
import Feit.B3OriginalTorusCoordinatesR44

/-! Faithful B3 conclusion with the original restriction-of-scalars torus
coordinates supplied. The prime-fixed diagonal and torus/root commutation
are derived on the literal fixed torus and actual Clifford images, alongside
the product/sign-kernel and quotient-automorphism deductions already proved.
The same original rho, X and Brauer model reach the full-stabilizer realization.
The explicit basis, low-rank embeddings, Frobenius coordinate square, torus
inclusion and paired upper-field statements are precise source dictionaries. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3FaithfulTorusSourceR44
open scoped MatrixGroups
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
variable {N : Type*} [Group N] [Fintype N] (phi : MulAut N)
variable {F K : Type*} [Field F] [Field K] [Finite K]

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
    (rho : OrdinaryIrreducibleCharacter N)
    (hdiagonal : ¬ ∀ x, rho.character (delta x) = rho.character x)
    (X : CharacterExtensions (normal phi)
      (Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm)))
    (hBrauer : BrauerRealisationInput (Ambient phi))
    (hfaithful : rho.character (left (diagonalHom (-1))) = -rho.character 1)
    (hX : X.val.field ≤ cyclotomicField (8 * 2 ^ a * p))
    (hvalues : ∀ b : (normal phi ⊔ Subgroup.zpowers (generatorElement phi ^ (2 ^ a)) :
      Subgroup (Ambient phi)), X (b : Ambient phi) ∈ cyclotomicField (8 * p)) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (8 * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      Q.pair.lowerDimension = 1 := by
  apply B3FaithfulCliffordQuotientR44.original_realization phi p hp hodd hK
    b hb W V hWV hmonomial left right clifford hclifford hleft hright
    hleftSupport hrightSupport hnorm hleftSign hrightSign hnoncomm hZ
    pi hpi hpiKer phiS hfieldSquare houterS a m horderS psi hLang iota
    (B3OriginalTorusCoordinatesR44.finiteDiagonal p hK coordinate psi hFrobenius
      (2 ^ a * m))
    hTd (B3OriginalTorusCoordinatesR44.finiteDiagonal_fixed p hK coordinate psi
      hFrobenius (2 ^ a * m)) hF
    (fun t u => B3OriginalTorusCoordinatesR44.torus_root_commute b W V hWV hmonomial
      clifford hclifford (iota t) (right (SL2BruhatCoordinatesR19.upperHom u))
      (hTSupport t) (hrightSupport (SL2BruhatCoordinatesR19.upperHom u)))
    hU delta deltaS hdiagonalSquare hformS rho hdiagonal X hBrauer hfaithful hX hvalues

end Feit.B3FaithfulTorusSourceR44
