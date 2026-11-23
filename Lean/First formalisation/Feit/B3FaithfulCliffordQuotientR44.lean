import Feit.B3FaithfulSemidirectR44
import Feit.B3CliffordFactorCommutationR44
import Feit.B3PerfectQuotientActionsR44

/-! The original faithful B3 conclusion from the actual two Clifford factors
and the precise simple-quotient automorphism data. The commuting product,
diagonal sign kernel, cover field order, outer-field condition and full cover
normal form are all derived. The same finite torus, positive Frobenius, upper
character and representation are passed to the retained matching proof.
Published Clifford/low-rank and simple-quotient source dictionaries remain
explicit; no universal-cover assumption or desired matching input is used. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3FaithfulCliffordQuotientR44
open scoped MatrixGroups
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open B3FaithfulProductLineR43 E6CyclicSubgroupR38
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
open B3CliffordFactorCommutationR44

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
    {T : Type*} [CommGroup T] (psi : MulAut T)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (2 ^ a * m)) b = t)
    (iota : fixedTorus psi (2 ^ a * m) →* N)
    (td : Kˣ → fixedTorus psi (2 ^ a * m))
    (hTd : ∀ t, iota (td t) = left (diagonalHom t))
    (hTdFixed : ∀ t, torusAutomorphism psi (2 ^ a * m) (td t) = td t)
    (hF : ∀ t, phi (iota t) = iota (torusAutomorphism psi (2 ^ a * m) t))
    (hTU : ∀ t (u : Multiplicative F),
      Commute (iota t) (right (SL2BruhatCoordinatesR19.upperHom u)))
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
  classical
  let j := productMap b W V hWV hmonomial left right clifford
    hclifford hleftSupport hrightSupport
  have hjleft (g : SL(2, K)) : j (g, 1) = left g :=
    productMap_left b W V hWV hmonomial left right clifford
      hclifford hleftSupport hrightSupport g
  have hjright (g : SL(2, F)) : j (1, g) = right g :=
    productMap_right b W V hWV hmonomial left right clifford
      hclifford hleftSupport hrightSupport g
  have hkernel : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1 := by
    apply B3CliffordFactorKernelR44.diagonal_sign_kernel b hb W V hWV j
      clifford hclifford
    · simpa only [hjleft] using hleft
    · simpa only [hjright] using hright
    · intro g s hs
      rw [hjleft]
      by_contra hn
      exact hs (hleftSupport g s hn).1
    · intro g s hs
      rw [hjright]
      by_contra hn
      exact hs (hrightSupport g s hn).1
    · exact hnorm
    · intro g
      simpa only [hjleft] using hleftSign g
    · intro g
      simpa only [hjright] using hrightSign g
  apply B3FaithfulSemidirectR44.original_realization phi p hp hodd hK j hkernel
    hnoncomm (by simpa only [hjleft] using hZ)
    (B3PerfectQuotientActionsR44.field_outer pi hpi hpiKer phi phiS hfieldSquare houterS)
    a m (B3PerfectQuotientActionsR44.field_order pi hpi hpiKer phi phiS hfieldSquare
      (2 ^ a * m) horderS)
    psi hLang iota td (fun t => by simpa only [hjleft] using hTd t)
    hTdFixed hF (fun t u => by simpa only [hjright] using hTU t u)
    (fun u => by simpa only [hjright] using hU u) delta
    (B3PerfectQuotientActionsR44.normal_form pi hpi hpiKer phi delta phiS deltaS
      hfieldSquare hdiagonalSquare hformS)
    rho hdiagonal X hBrauer (by simpa only [hjleft] using hfaithful) hX hvalues

end Feit.B3FaithfulCliffordQuotientR44
