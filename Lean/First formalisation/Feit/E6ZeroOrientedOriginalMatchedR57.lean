import Feit.E6ZeroOrientedOriginalReturnsR57
import Feit.E6ZeroOrientedSameLineMatchedR57
import Feit.E6ZeroSameDiagonalCoverR55

/-! The original oriented split application with the SAME selected X, phase,
B-Lang witness, transported line and Y. The actual central map lifts that
same witness to the fixed points, and the actual torus connecting square
supplies the diagonal cover. Neither simple membership nor the cover nor
upper/lower return outcomes are supplied. Original group, series, fixed-model,
character and cover applicability remain explicit. For manuscript Step7's
even-f split branch E is phi or gamma*phi and E^f is the actual F; this does
not populate the separate odd-f/twisted argument. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedOriginalMatchedR57
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44
open E6ZeroNeutralParameterOrderR56 IntegralFunctionBasis ResidueBrauerCharacter OrdinaryCharacterAction
open E7DiagonalPairOriginalUpperR44 (embedded embedded_field)
open E6ZeroOrientedCanonicalPhaseR57 (cubic_base_bound)

/-- One original series selection and the actual fixed-image and torus data
produce the prescribed full-cover pair on the SAME character. -/
theorem from_split_original_neutral_series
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
    (p componentOrder : ℕ) (hchar : p = 2 ∨ p = kappa)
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
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ p →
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
    (a0 : N) (haB : i a0 ∈ B) (hEa : E (i a0) = i a0)
    (horder0 : orderOf a0 = 24 * kappa)
    (lambda0 : Subgroup.zpowers a0 →* ℂˣ)
    (hvalue0 : lambda0 ⟨a0, Subgroup.mem_zpowers a0⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa))
    (hEB : ∀ z ∈ B, E z ∈ B) (Delta : Subgroup N)
    (hcentral : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d))
    (hinter : B ⊓ Delta.map i = ⊥)
    (hdiagonal : ∀ d ∈ Delta, phi d = d ^ p ∨ phi d = (d ^ p)⁻¹)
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
  obtain ⟨X,hmiddle,hrestriction,hX,hvalues,hconductor,j,hj,
    bL,hbL,hLang,x,g,hx,hg,horderx,hgeom,lambda,hvalue,hfieldL,htpower,htransport,
    r,R,hR,hHD,betaL,hbetaL,hbetaD,hbetaField,Y,hYB,hYh,hreturns⟩ :=
    E6ZeroOrientedOriginalReturnsR57.from_original_neutral_series
      phi rho a m hm horder hfield hinvariant beta hbeta hdualN
      hA hNormal hMiddle series label classOf parameter s hlabel hparameter
      d hparameterOrder hparameterDiv zeta hzeta hocc hSFT hpartition perm hperm
      Fbasis kappa hkappa hk hcop residue hpublished Fdual semisimple Good hgoodE6
      evaluate zeta3 h3 b z hz hz3 hs hsemisimple hfixed_1 p componentOrder hchar
      hcomponent hmodels CEblocks hblocks hCEpublished E i hi hcompat hfixed B hLangB
      a0 haB hEa horder0 lambda0 hvalue0 hEB Delta hcentral hinter hdiagonal

  have hLfixed := (E6ZeroSimpleImageFromRawR55.from_same_raw_generator
    Eup (MonoidHom.id Up) E central hcentralE Bup Tup hEupB (fun _ _ => rfl)
    hcentralKernel hcentralCube hBtwo i a0
    (by simpa only [hBimage] using haB) hEa (kappa * (m * j.val)) (2 ^ a * m)
    bL (by simpa only [hBimage] using hbL) hLang x hx (Subgroup.zpowers phi).subtype).1
  have hLS : E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x ≤
      E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S := by
    simpa only [hSfixed] using hLfixed
  have hSDDelta : E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S ⊔
      Delta.map SemidirectProduct.inl = normal phi := by
    change S.map (SemidirectProduct.inl : N →* Ambient phi) ⊔
      Delta.map SemidirectProduct.inl = normal phi
    rw [hSkernel,hDeltaModel]
    have hcover := E6ZeroSameDiagonalCoverR55.same_ambient_diagonal_covers
      boundary torus connecting hnaturality honto hcard P
      (SemidirectProduct.inl : N →* Ambient phi)
    simpa only [SemidirectProduct.range_inl_eq_ker_rightHom,normal] using hcover
  have hDelta : (Delta.map SemidirectProduct.inl : Subgroup (Ambient phi)) ≤ normal phi := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Subgroup.mem_map.mp hz
    exact (normalEquiv phi n).property
  obtain ⟨hc,_hd,_hn⟩ := E6ZeroOrientedSameBDiagonalR57.same_B_diagonal_data
    phi E i hi B hEB Delta hcentral hinter a0 x g bL haB hbL hx hg p hdiagonal
  have hLambda := (E6ZeroAmbientCyclicLineR55.line_field
    (Subgroup.zpowers phi).subtype x lambda).trans hfieldL
  have hXE : X.val.field ≤ cyclotomicField (24 * 2 ^ a * kappa) := by
    have he : 8 * 2 ^ a * (3 * kappa) = 24 * 2 ^ a * kappa := by ring
    simpa only [he] using hX
  have htE : (E6ZeroNeutralPhaseCallersR55.standardPhase a j : ℂ) ∈
      cyclotomicField (24 * 2 ^ a * kappa) :=
    E6ZeroNeutralPhaseCallersR55.standardPhase_mem a j _
      (cyclotomicField_le_of_dvd (dvd_mul_right (24 * 2 ^ a) kappa))
  exact E6ZeroOrientedSameLineMatchedR57.from_same_line phi S rho chi hrestrict hchiField X
    (E6ZeroAmbientCyclicLineR55.lower (Subgroup.zpowers phi).subtype x)
    (Delta.map SemidirectProduct.inl) hLS hDelta hc hSDDelta hnoncomm g hHD
    (E6ZeroAmbientCyclicLineR55.line (Subgroup.zpowers phi).subtype x lambda)
    betaL Y hYB hbetaL (cyclotomicField (24 * kappa)) (cyclotomicField (24 * 2 ^ a * kappa))
    (CyclicNormGeneratorLift.base_le a) (CyclicNormGeneratorLift.ambient_le a)
    (cubic_base_bound phi rho hfield kappa) hLambda hbetaField hXE
    (E6ZeroNeutralPhaseCallersR55.standardPhase a j) htE hYh hA (hSub _)
    (CyclicNormGeneratorLift.generator a (by decide : 4 ∣ 24) hk hcop)
    (CyclicNormGeneratorLift.generator_generates a (by decide : 4 ∣ 24) hk hcop) hj
    jAut hjAut hconj gamma hdualS hform piQ hpiQ hkerQ chiQ hinflate lift hlift hBB hBU

end Feit.E6ZeroOrientedOriginalMatchedR57
