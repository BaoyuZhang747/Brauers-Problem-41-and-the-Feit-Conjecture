import Feit.E6ZeroNeutralCEApplicationR56
import Feit.E6ZeroTwoOriginalRhoMatchedR56

/-! Original neutral CE application to the SAME preselected rho and full series.
The exact neutral cocharacter/representative and published CE conditions replace
the manual applied basic-set hypothesis. One retained original caller then
constructs its SAME alpha/X and line; no geometric, trace or actor result is added.
Coefficient realizations, actual CE block identification and all original
series/cover/CS/Lang applicability remain explicit internal inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralTwoMatchedR57
open scoped MatrixGroups
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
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
/-- Derive the exact CE application, then retain the original same-character pair. -/
theorem two_split_from_original_series
    {At : Type} [Group At] [Finite At]
    (Nt : Subgroup At) [Nt.Normal]
    (quot : At →* Ambient action) (hquot : Function.Surjective quot)
    (quotN : Nt →* normalN action) (hquotN : Function.Surjective quotN)
    (hsquare : ∀ n : Nt, (quotN n : Ambient action) = quot (n : At))
    (hkernel : quot.ker ≤ Nt)
    (hCS : ∀ eta : Irr Nt,
      (∀ a : At, ∀ n : Nt, eta (MulAut.conjNormal a n) = eta n) →
        Nonempty (CharacterExtensions Nt eta))
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ (middleL action))
    (hfixed : ∀ x, F^[f] x = x → tau x = x → ∃ n, i n = x)
    (B : Subgroup Z) (hgraphB : ∀ x ∈ B, tau x = x)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * F^[f] b = c)
    (htF : ∀ x, tau (F x) = F (tau x))
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
    (hgraphCoord : coords graph = (1,Multiplicative.ofAdd 1))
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
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed Fsc f).map piG).comap i) = S)
    (Delta : Subgroup D) [IsMulCommutative Delta]
    (hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    {T C : Type*} [Group T] [Finite T] [Group C]
    (boundary : D →* C) (torus : T →* D) (connecting : T →* C)
    (hkerS : boundary.ker = S) (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (threeSylow : Sylow 3 T) (hDelta : (threeSylow : Subgroup T).map torus = Delta)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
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
    {U Gdual : Type} [Group U] [Group Gdual]
    (parameter : Label → Gdual) (Fdual : Gdual →* Gdual)
    (semisimple : Gdual → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* Gdual) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (neutralIndex : Fin 3)
    (neutralB neutralZ neutralS : Gdual)
    (hneutralZ : neutralZ ∈ Subgroup.center Gdual) (hneutralZ3 : neutralZ ^ 3 = 1)
    (hneutral : neutralS = (MulAut.conj neutralB)
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) * neutralZ)
    (hparameter : parameter s0 = neutralS)
    (hsemisimple : semisimple neutralS) (hdualFixed : Fdual neutralS = neutralS)
    (componentOrder : ℕ) (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr D, ∃ d : ℕ,
      ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field D))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := D) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift D) (CEblocks ell hell t) => psi.val.val)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  have hCE := E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
    series s0 parameter Fdual semisimple Good hgoodE6 evaluate zeta3 zeta6 h3 h6
    neutralIndex neutralB neutralZ neutralS hneutralZ hneutralZ3 hneutral
    hparameter hsemisimple hdualFixed 2 1 componentOrder (Or.inl rfl) hcomponent
    Fbasis residue hmodels CEblocks hblocks hCEpublished
  exact E6ZeroTwoOriginalRhoMatchedR56.two_split_from_original_series
    S action pi hpi hkerQ chi hcentral rho hrealRho hchiRational hoddD hD hdiagonal hmap chiLift
    hchiLift hchiFixed Nt quot hquot quotN hquotN hsquare hkernel hCS F tau i hi field graph hcompat
    hgraph houter f e m hf coords hfieldCoord hO hL hA hpower hfixed B hgraphB hLangB htF u t hu ht
    hcomm huB htB hFu hFt hgraphCoord jAut hjAut hjAutSurj hconj lift hlift hSub hBB hBU Fsc tauSc
    piG hpiF Bsc Tsc hB hFBsc htBsc hkerG hcube h2primary hSmodel Delta hcentralB hinter boundary
    torus connecting hkerS hnaturality honto hcard threeSylow hDelta hnoncomm hfieldDelta
    hgraphDelta hP hcardP series s0 hocc hpartition perm hperm Fbasis residue hSerre hNavarro hCE

include S action pi hpi hkerQ chi hcentral rho hrealRho hchiRational hcyclicD hoddD hD
  hdiagonal hmap chiLift hchiLift hchiFixed in
/-- Derive the exact CE application, then retain the original same-character pair. -/
theorem two_twisted_from_original_series
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : (O × P))
    (hcompat : ∀ n, i (action field n) = F (i n))
    (hgraph : ∀ n, i (action graph n) = tau (i n))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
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
    (u t : D) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hcomm : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hFu : F (i u) = i u) (hFt : F (i t) = i t)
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
    (hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2)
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
    {U Gdual : Type} [Group U] [Group Gdual]
    (parameter : Label → Gdual) (Fdual : Gdual →* Gdual)
    (semisimple : Gdual → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* Gdual) (zeta3 zeta6 : U)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (neutralIndex : Fin 3)
    (neutralB neutralZ neutralS : Gdual)
    (hneutralZ : neutralZ ∈ Subgroup.center Gdual) (hneutralZ3 : neutralZ ^ 3 = 1)
    (hneutral : neutralS = (MulAut.conj neutralB)
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) * neutralZ)
    (hparameter : parameter s0 = neutralS)
    (hsemisimple : semisimple neutralS) (hdualFixed : Fdual neutralS = neutralS)
    (componentOrder : ℕ) (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr D, ∃ d : ℕ,
      ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field D))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := D) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift D) (CEblocks ell hell t) => psi.val.val)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField (24*1) ∧ P.pair.alpha.degree = 1 := by
  have hCE := E6ZeroNeutralCEApplicationR56.basis_from_original_parameter
    series s0 parameter Fdual semisimple Good hgoodE6 evaluate zeta3 zeta6 h3 h6
    neutralIndex neutralB neutralZ neutralS hneutralZ hneutralZ3 hneutral
    hparameter hsemisimple hdualFixed 2 1 componentOrder (Or.inl rfl) hcomponent
    Fbasis residue hmodels CEblocks hblocks hCEpublished
  exact E6ZeroTwoOriginalRhoMatchedR56.two_twisted_from_original_series
    S action pi hpi hkerQ chi hcentral rho hrealRho hchiRational hoddD hD hdiagonal hmap chiLift
    hchiLift hchiFixed F tau i hi field graph hcompat hgraph houter f e m hf coords hfieldCoord hO
    hL hA hm hmiddle hfixed B hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt hgraphCoord jAut
    hjAut hjAutSurj hconj lift hlift hSub hBB hBU Fsc tauSc piG hpiF Bsc Tsc hB hFBsc htBsc hkerG
    hcube h2primary hSmodel Delta hcentralB hinter boundary torus connecting hkerS hnaturality honto
    hcard threeSylow hDelta hnoncomm hfieldDelta hgraphDelta hP hcardP series s0 hocc hpartition
    perm hperm Fbasis residue hSerre hNavarro hCE

end Feit.E6ZeroNeutralTwoMatchedR57
