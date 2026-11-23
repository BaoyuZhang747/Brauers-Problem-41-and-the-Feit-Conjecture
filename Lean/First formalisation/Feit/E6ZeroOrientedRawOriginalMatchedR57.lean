import Feit.E6ZeroOrientedOriginalMatchedR57
import Feit.E6ZeroNeutralCyclicR55

/-! Original oriented split full-cover callers with actual finite cyclic data.
The odd SL2-pair and characteristic-two 8-by-3 generators produce the one
standard line, then the original series, SAME phase/Lang/upper/lower and actual
fixed-image/connecting-map construction yield the prescribed matched pair.
No chosen generator/order/line outcome or X/Y is supplied. The original
even-f split applicability and all precise model/CE/cover boundaries remain;
the separate odd-f/twisted manuscript argument is not populated here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedRawOriginalMatchedR57
open scoped MatrixGroups
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

theorem odd_split_from_original_neutral_series
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : rho.field = cyclotomicField 3)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal phi))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series label)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (kappa : ℕ) [NeZero kappa] (hkappa : 0 < kappa)
    (hk : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * kappa →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal phi), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal phi)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal phi), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ kappa →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal phi) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal phi))
          (CEblocks ell hell t) => psi.val.val))
    {Z : Type} [Group Z] (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    {K L : Type} [Field K] [Field L] [Finite K] [CharP L kappa]
    (hp : kappa.Prime) (hp5 : 5 ≤ kappa) (hK : Nat.card K = kappa ^ 2)
    (j0 : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ y, j0 y = 1 ↔ y = 1 ∨
      (y.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (y.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ y, i (j0 y) ∈ B)
    (hEj : ∀ y, E (i (j0 y)) = i (j0 y))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ kappa ∨ phi d = (d ^ kappa)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* Z)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap i))
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient phi →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdualS : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ t : MulAut S, ∃ b : Ambient phi, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * kappa) ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨d0,hd0,a0,ha0,haB,hEa,_,horder0,lambda0,hvalue0,_⟩ :=
    E6ZeroNeutralCyclicR55.odd_generator_line kappa hp hk hp5 hK
      i E (MonoidHom.id Z) B (fun z hz => rfl) j0 hker hjB hEj
  exact
    E6ZeroOrientedOriginalMatchedR57.from_split_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa hk hcop residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 kappa componentOrder (Or.inr rfl)
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      a0 haB hEa horder0 lambda0 hvalue0 hEB Delta hcentral hinter hdiagonal
      Eup central hcentralE Bup Tup hBimage hEupB hcentralKernel hcentralCube hBtwo
      S hSfixed boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
      hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
      piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

theorem two_split_from_original_neutral_series
    {N : Type} [Group N] [Fintype N]
    (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hfield : rho.field = cyclotomicField 3)
    (hinvariant : ∀ n, rho.character (phi n) = rho.character n)
    (beta : MulAut N) (hbeta : Commute beta (phi ^ (2 ^ a)))
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {G U Label : Type} [Group G] [Group U]
    (series : Label → Set (Irr (normal phi))) (label : Label)
    (classOf : G → Label) (parameter : Label → G) (s : G)
    (hlabel : classOf s = label) (hparameter : parameter label = s)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series label)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series label, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (classOf (s ^ k)))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → Label → Label)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ 3 * 1 →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (Fdual : G →* G) (semisimple : G → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → U →* G) (zeta3 : U) (h3 : zeta3 ^ 3 = 1)
    (b z : G) (hz : z ∈ Subgroup.center G) (hz3 : z ^ 3 = 1)
    (hs : s = (MulAut.conj b) (neutralLift evaluate zeta3 1 0) * z)
    (hsemisimple : semisimple s) (hfixed_1 : Fdual s = s)
    (componentOrder : ℕ)
    (hcomponent : componentOrder ∣ 3)
    (hmodels : ∀ psi : Irr (normal phi), ∃ n : ℕ,
      ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
        ∀ x, (R.character x : ℂ) = psi x)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field (normal phi)))
    (hblocks : ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks
        (residue ell hell) Fbasis (series t))
    (hCEpublished :
      (∀ psi : Irr (normal phi), ∃ n : ℕ,
        ∃ R : Representation Fbasis (normal phi) (Fin n → Fbasis),
          ∀ x, (R.character x : ℂ) = psi x) →
      ∀ t : Label, semisimple (parameter t) → Fdual (parameter t) = parameter t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (parameter t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) =>
          fun n : PrimeRegularElement (G := normal phi) ell => selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift (normal phi))
          (CEblocks ell hell t) => psi.val.val))
    {Z : Type} [Group Z] (E : Z →* Z) (i : N →* Z) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = E (i n))
    (hfixed : ∀ x, E^[2 ^ a * m] x = x → ∃ n, i n = x)
    (B : Subgroup Z)
    (hLangB : ∀ c ∈ B, ∃ b ∈ B, b⁻¹ * E^[2 ^ a * m] b = c)
    (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : i u ∈ B) (htB : i t ∈ B)
    (hEu : E (i u) = i u) (hEt : E (i t) = i t)
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ 2 ∨ phi d = (d ^ 2)⁻¹)
    [IsMulCommutative Delta]
    {Up T C Q : Type} [Group Up] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (Eup : Up →* Up) (central : Up →* Z)
    (hcentralE : ∀ u, central (Eup u) = E (central u))
    (Bup Tup : Subgroup Up) (hBimage : Bup.map central = B)
    (hEupB : ∀ u ∈ Bup, Eup u ∈ Bup)
    (hcentralKernel : ∀ u, central u = 1 → u ∈ Tup)
    (hcentralCube : ∀ u, central u = 1 → u ^ 3 = 1)
    (hBtwo : ∀ u, u ∈ Bup → u ∈ Tup → ∃ n : ℕ, u ^ (2 ^ n) = 1)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (hSfixed : S = (((E6ZeroSameBSimpleLiftR55.splitFixed Eup (2 ^ a * m)).map central).comap i))
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient phi →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdualS : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ t : MulAut S, ∃ b : Ambient phi, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * 1) ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨haB,hEa,_,ho,lambda0,hv,_⟩ :=
    E6ZeroNeutralCyclicR55.two_generator_line i E (MonoidHom.id Z) B
      (fun z hz => rfl) u t hu ht hut huB htB hEu hEt
  have horder0 : orderOf (u * t) = 24 * 1 := by simpa only [Nat.mul_one] using ho
  have hvalue0 : lambda0 ⟨u * t,Subgroup.mem_zpowers (u * t)⟩ =
      CyclicComplexPairingR3.complexRoot (24 * 1) := by simpa only [Nat.mul_one] using hv
  exact
    E6ZeroOrientedOriginalMatchedR57.from_split_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis 1 (by decide : 0 < 1) (by decide : Odd 1) (by decide : Nat.Coprime 24 1) residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 2 componentOrder (Or.inl rfl)
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      (u * t) haB hEa horder0 lambda0 hvalue0 hEB Delta hcentral hinter hdiagonal
      Eup central hcentralE Bup Tup hBimage hEupB hcentralKernel hcentralCube hBtwo
      S hSfixed boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
      hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
      piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

end Feit.E6ZeroOrientedRawOriginalMatchedR57
