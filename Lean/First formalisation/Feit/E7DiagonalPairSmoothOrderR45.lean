import Feit.E7DiagonalPairOriginalUpperR44
import Feit.SourceE7InnerFieldCarrierR38
import Feit.E7RationalOriginalCoverR44

/-! Original exc:e7-diagonal-pair for its full {2,3}-supported parameter order.
This is the exact R44 construction with only its order-support specialization
widened to the manuscript hypothesis. One character and Frobenius are retained.
The upper character is derived from its rational pair, actual Lang witness,
precise CS factorization and same SFT/CE source. The retained original SL8
prime-field carrier then constructs its lower line using that SAME X.
The actual full character stabilizer is identified at the end. No extension,
field bound, lower character or matched-pair conclusion is a premise. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7DiagonalPairSmoothOrderR45
open Matrix NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44
open E7RationalOriginalCoverR44 E7OriginalProductLineR38 E7OriginalTorusLiftR38

private def frobeniusPower {G : Type*} [Group G] (Frob : G →* G) (k : ℕ) : G →* G where
  toFun := Frob^[k]
  map_one' := iterate_map_one Frob k
  map_mul' := iterate_map_mul Frob k

private theorem frobeniusPower_iterate {G : Type*} [Group G]
    (Frob : G →* G) (k m : ℕ) (y : G) :
    (frobeniusPower Frob k)^[m] y = Frob^[k * m] y := by
  change (Frob^[k])^[m] y = Frob^[k * m] y
  rw [Function.iterate_mul]

private theorem action_power {N G : Type*} [Group N] [Group G]
    (phi : MulAut N) (inc : N →* G) (Frob : G →* G)
    (hphi : ∀ n, inc (phi n) = Frob (inc n)) (k : ℕ) (n : N) :
    inc ((phi ^ k) n) = Frob^[k] (inc n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, hphi, ih, Function.iterate_succ_apply']

private theorem fixed_power {G : Type*} [Group G]
    (Frob : G →* G) (y : G) (hy : Frob y = y) (k : ℕ) : Frob^[k] y = y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hy]

variable {F L N : Type} [Field F] [Field L] [Algebra F L] [Group N] [Fintype N]
  (iota : SpecialLinearGroup MatrixSignQuotient.I F →* N)
  (basis : Module.Basis (Fin 2) F L)

/-- The actual full-actor matched pair for the original diagonal pair.
All geometric and cited inputs refer to the same N, phi, rho and Frobenius. -/
theorem original_matched
    [Finite F] [Finite L]
    {K G T0 QN : Type*} [Field K] [Group G] [CommGroup T0] [Group QN]
    (p a m : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2)
    (hker : iota.ker = MatrixSignQuotient.signs F)
    (hnoncomm : ¬ IsMulCommutative N) (hZ : Nat.card (Subgroup.center N) = 2)
    (phi : MulAut N) (inc : N →* G) (hinc : Function.Injective inc)
    (Frob : G →* G) (hphi : ∀ n, inc (phi n) = Frob (inc n))
    (hfixed : ∀ x : G, Frob^[2 ^ a * m] x = x → ∃ n : N, inc n = x)
    (k : F →+* K) (sigma : K →+* K) (hsigma : ∀ x, sigma x = x ^ p)
    (jK : SpecialLinearGroup MatrixSignQuotient.I K →* G)
    (hbase : ∀ A, inc (iota A) = jK (SpecialLinearGroup.map k A))
    (hFrob : ∀ A, Frob (jK A) = jK (SpecialLinearGroup.map sigma A))
    (reg : T0 →* Matrix.GeneralLinearGroup (Fin 2) K) (torusEmbed : Lˣ →* T0)
    (hTbase : ∀ c, torusImageMap jK reg (torusEmbed c) =
      inc (iota (FiniteFieldMatrixCarrier.torus basis c)))
    (hUbase : jK (MatrixNormCarrier.additive (ι := Fin 2) (Multiplicative.ofAdd (1 : K))) =
      inc (iota (FiniteFieldMatrixCarrier.unipotent basis)))
    (F0 : T0 →* T0)
    (hTFrob : ∀ t, Frob (torusImageMap jK reg t) = torusImageMap jK reg (F0 t))
    (hLang0 : ∀ t : T0, ∃ b : T0, b⁻¹ * F0^[2 ^ a * m] b = t)
    (pi : N →* QN) (hpi : Function.Surjective pi)
    (psi : Subgroup.zpowers phi →* MulAut QN)
    (hquotient : ∀ (q : Subgroup.zpowers phi) n, pi ((q : MulAut N) n) = psi q (pi n))
    (houter : ∀ q, psi q ∈ (MulAut.conj : QN →* MulAut QN).range → q = 1)
    (hquotientOrder : orderOf (psi (generatorAut phi)) = 2 ^ a * m)
    (rho : OrdinaryIrreducibleCharacter N)
    (delta : MulAut N) (hm : Odd m) (x : G) (z : N)
    (hdelta : ∀ n, inc (delta n) = x * inc n * x⁻¹)
    (hz : inc z ∈ Subgroup.center G) (hz2 : (inc z) ^ 2 = 1)
    (hFz : Frob (inc z) = inc z) (hLang : x⁻¹ * Frob^[2 ^ a * m] x = inc z)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (hfactor : E7DiagonalPairFieldActorR44.DiagonalFieldFactorization phi delta rho)
    (hsquare : ∃ n : N, delta * delta = MulAut.conj n)
    (hne : ¬ ∀ n, rho.character (delta n) = rho.character n)
    (hsum : ∀ n, ∃ r : ℚ, rho.character n + rho.character (delta n) = (r : ℂ))
    (hpair : ∀ n, rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n))
    (hA : BrauerRealisationInput (Ambient phi)) (hN : BrauerRealisationInput N)
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {D : Type} [Group D] (series : D → Set (Irr (normal phi))) (s : D)
    (d : ℕ) [NeZero d] (hd : ∀ ell : ℕ, ell.Prime → ell ∣ d → ell = 2 ∨ ell = 3) (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : embedded phi rho ∈ series s)
    (hSFT : ∀ gamma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, gamma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal gamma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → D → D)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ conductorRadius p →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) ∧
      Q.pair.upperDimension = X.val.realization.degree ∧
      HEq Q.pair.upper ((hA.realise X.val.realization).representation) ∧
      Q.pair.lowerDimension = 1 ∧
      X.val.field ≤ cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p) := by
  classical
  have hpsi : Function.Injective psi := by
    apply (injective_iff_map_eq_one psi).mpr
    intro q hq
    exact houter q ⟨1, (map_one (MulAut.conj : QN →* MulAut QN)).trans hq.symm⟩
  have horder : orderOf phi = 2 ^ a * m :=
    (orderOf_injective (Subgroup.zpowers phi).subtype Subtype.val_injective
      (generatorAut phi)).trans
        ((orderOf_injective psi hpsi (generatorAut phi)).symm.trans hquotientOrder)
  have hsupport : ∀ ell : ℕ, ell.Prime → ell ∣ d → ell = 2 ∨ ell ∣ conductorRadius p := by
    intro ell hell hdiv
    rcases hd ell hell hdiv with he | he
    · exact Or.inl he
    · subst ell
      right
      unfold conductorRadius
      split_ifs with hp3
      · simpa only [hp3] using dvd_refl 3
      · exact dvd_mul_right 3 p
  obtain ⟨X, hmiddle, hX, hvalues, hconductor, hactor⟩ :=
    exists_original_upper phi delta rho a m hm horder
      (frobeniusPower Frob (2 ^ a)) inc hinc x z
      (action_power phi inc Frob hphi (2 ^ a)) hdelta
      (fun y hy => hfixed y ((frobeniusPower_iterate Frob (2 ^ a) m y).symm.trans hy))
      hz hz2 (fixed_power Frob (inc z) hFz (2 ^ a))
      (by simpa only [frobeniusPower_iterate] using hLang)
      hform hfactor hsquare hne hsum hpair hA hN hNormal hMiddle
      series s d hparameterOrder hparameterDiv zeta hzeta hocc hSFT
      hpartition perm hperm Fbasis (conductorRadius p) (conductorRadius_pos p hp)
      hsupport residue hpublished hCE
  have hnumber : 8 * 2 ^ a * conductorRadius p =
      PrimeFieldMatrixCarrier.torusOrder p * 2 ^ a * p := by
    calc
      _ = (8 * conductorRadius p) * 2 ^ a := by ring
      _ = _ := by rw [conductorRadius_number]; ring
  rw [hnumber] at hX
  have hvalues' : ∀ b : (normal phi ⊔ Subgroup.zpowers (generatorElement phi ^ (2 ^ a)) :
      Subgroup (Ambient phi)), X (b : Ambient phi) ∈
        cyclotomicField (PrimeFieldMatrixCarrier.torusOrder p * p) := by
    intro b
    simpa only [conductorRadius_number] using hvalues b
  obtain ⟨c, hc, hM, beta, hbeta, htorus, hunipotent, hcenter,
      j, h, hright, hpower, Y, hY, hphase, P, hP, hdegree, hrep, hlower, hlowerRep, hinter⟩ :=
    SourceE7InnerFieldCarrierR38.original_inner_field iota basis p a m hp hodd hF hL
      hker hnoncomm hZ phi inc hinc Frob hphi hfixed k sigma hsigma jK hbase hFrob
      reg torusEmbed hTbase hUbase F0 hTFrob hLang0 pi hpi psi hquotient houter hquotientOrder
      rho X hA hX hvalues'
  let Q := B3PairedStabilizerR44.preserve_pair phi delta rho hform
    (E7DiagonalPairFieldActorR44.field_fixed phi delta rho hfactor hsquare hne hpair) hne P
  exact ⟨X, Q, hP, hdegree, hrep, hlower, hX⟩

end Feit.E7DiagonalPairSmoothOrderR45
