import Feit.E6ZeroOddTwistedSeriesMatchedR56
import Feit.E6ZeroTwistedRhoExtensionR56

/-! Original odd twisted ZERO caller on the SAME preselected real rho.
The retained uniqueness theorem identifies this rho with the one constructed
from original chi, deriving its rationality and actual outer invariance.
Actual C2f gives ordinary extendibility. The passed series/geometry caller
then constructs one alpha/X and one lower line. No rational-rho, invariant-rho
or extendibility outcome is supplied. The real rho is the manuscript's unique
real extension, already constructible by the accepted original theorem.
Exact series occurrence, CE and all actual geometric/cover inputs remain. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOddTwistedOriginalRhoMatchedR56
open scoped MatrixGroups
open NumberField AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {Q D O P : Type} [Group Q] [Group D] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite D] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (action : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hkerQ : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  (rho : CharacterExtensions S (Irr.ofOrdinary (simpleCharacter S pi hpi hkerQ chi hcentral)))
  (hrealRho : ∀ d : D, star (rho d) = rho d)
  (hchiRational : chi.field = ⊥)
  [hcyclicD : IsCyclic (D ⧸ S)] (hoddD : Odd (Nat.card (D ⧸ S)))
  (hD : BrauerRealisationInput D)
  (hdiagonal : ∀ d : D, ∀ s : S,
    (simpleCharacter S pi hpi hkerQ chi hcentral).character (conjugationAction S d s) =
      (simpleCharacter S pi hpi hkerQ chi hcentral).character s)
  (hmap : ∀ x : O × P, S.map (action x).toMonoidHom = S)
  (chiLift : O × P → MulAut Q)
  (hchiLift : ∀ x q, pi (chiLift x q) = CharacterExtensions.subgroupAut S (action x) (hmap x) (pi q))
  (hchiFixed : ∀ x q, chi.character (chiLift x q) = chi.character q)

include S action pi hpi hkerQ chi hcentral rho hrealRho hchiRational hcyclicD hoddD hD
  hdiagonal hmap chiLift hchiLift hchiFixed in
/-- One original series-selected extension feeds the same geometric matched pair. -/
theorem from_original_series
    {K L Z : Type*} [Field K] [Field L] [Finite K] [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m p : ℕ) [NeZero f] [NeZero p] [CharP L p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2)
    (hf : f = m * 2 ^ e) (hk : Odd p) (hcop : Nat.Coprime 24 p)
    (coords : (O × P) ≃* Multiplicative (ZMod (2*f)))
    (hfieldCoord : coords field = Multiplicative.ofAdd 1)
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hm : Odd m)
    (hmiddle : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 * 2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (j : SL(2, K) × SL(2, L) →* D)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ x, i (j x) ∈ B)
    (hFj : ∀ x, F (i (j x)) = i (j x))
    (hgraphCoord : coords graph = Multiplicative.ofAdd (f : ZMod (2*f)))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    {G : Type*} [Group G] (Fsc tauSc : G →* G) (piG : G →* Z)
    (hpiF : ∀ x, piG (Fsc x) = F (piG x)) (Bsc Tsc : Subgroup G)
    (hB : Bsc.map piG = B) (hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc)
    (htBsc : ∀ x ∈ Bsc, tauSc x = x)
    (hkerG : ∀ x, piG x = 1 → x ∈ Tsc)
    (hcube : ∀ x, piG x = 1 → x ^ 3 = 1)
    (h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ n : ℕ, x ^ (2 ^ n) = 1)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.twistedFixed Fsc tauSc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ p)
    (hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹)
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e+1))
    {Label : Type} (series : Label → Set (Irr D)) (s0 : Label)
    (hocc : rho.val ∈ series s0)
    (hpartition : ∀ s t (psi : Irr D), psi ∈ series s → psi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ x t psi, psi ∈ series t →
      Irr.automorphism (action x) psi ∈ series (perm x t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).NavarroStableTraceInput (normalN action))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ (3*p) →
      letI : Fact ell.Prime := ⟨hell⟩
      E6ZeroRationalUpperR54.CEBasis (residue ell hell) Fbasis (series s0)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*p) ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨rho0,hreal0,hfield0,hbot0,hinv0,hunique⟩ :=
    E6ZeroDiagonalFixedRhoR56.exists_original_rho S pi hpi hkerQ chi hcentral
      hchiRational hoddD hD hdiagonal action hmap chiLift hchiLift hchiFixed
  have he : rho = rho0 := hunique rho hrealRho
  have hrational : rho.val.field = ⊥ := by rw [he]; exact hbot0
  have hinv : ∀ x : O × P, ∀ n : D, rho.val (action x n) = rho.val n := by
    rw [he]
    exact hinv0
  have hExtendible := E6ZeroTwistedRhoExtensionR56.twisted_extendible
    action f coords rho.val hinv
  exact E6ZeroOddTwistedSeriesMatchedR56.from_original_series
    S action pi hpi hkerQ chi hcentral rho hrational
    F tau i hi field graph hcompat hgraph houter f e m
    p hp hp5 hK hf hk hcop coords hfieldCoord hO hL hA
    hm hmiddle hfixed B hgraphB hLangB htF j hker hjB hFj hgraphCoord
    jAut hjAut hjAutSurj hconj lift hlift hSub hBB hBU Fsc tauSc piG
    hpiF Bsc Tsc hB hFBsc htBsc hkerG hcube h2primary hSmodel Delta hcentralB
    hinter boundary torus connecting hkerS hnaturality honto hcard threeSylow hDelta hnoncomm hfieldDelta
    hgraphDelta hExtendible hP hcardP hinv series s0 hocc hpartition perm hperm Fbasis
    residue hSerre hNavarro hCE

end Feit.E6ZeroOddTwistedOriginalRhoMatchedR56
