import Feit.E7DiagonalOriginalMiddleR44
import Feit.E7DiagonalPairFieldActorR44
import Feit.E7RationalSeriesBasicSetR44
import Feit.RationalSeriesInertiaUnramifiedR44

/-! The original upper extension in exc:e7-diagonal-pair.
The same rational pair and precise CS factorization derive field fixation;
the same torus Lang witness derives odd-middle duality. Actual SFT inertia
permutation and the same CE basis derive base unramifiedness and the stable
BlockBasisAt record. The retained paired-upper theorem then chooses ONE X
with both original field bounds. No X, duality actor, hbase or hsets is input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7DiagonalPairOriginalUpperR44
open NumberField CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicSemidirectDetectorGeometry E7RationalSeriesBasicSetR44

variable {N : Type} [Group N] [Fintype N] (phi delta : MulAut N)
    (rho : OrdinaryIrreducibleCharacter N)

def embedded : Irr (normal phi) :=
  Irr.ofOrdinary (rho.pullbackOfEquiv (normalEquiv phi).symm)

theorem embedded_field : (embedded phi rho).field = rho.field :=
  rho.pullback_field (normalEquiv phi).symm.toMonoidHom (normalEquiv phi).symm.surjective

theorem embedded_invariant (hfield : ∀ n, rho.character (phi n) = rho.character n)
    (g : Ambient phi) (n : normal phi) :
    embedded phi rho (MulAut.conjNormal g n) = embedded phi rho n := by
  have he : embedded phi rho = CyclicAutomorphismAmbient.normalCharacter phi (Irr.ofOrdinary rho) := by
    apply Irr.ext
    intro x
    rw [CyclicAutomorphismAmbient.normalCharacter_apply]
    rfl
  rw [he]
  exact normalCharacter_invariant phi (Irr.ofOrdinary rho) hfield g n

theorem exists_original_upper
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    {X : Type*} [Group X] (F : X →* X) (i : N →* X) (hi : Function.Injective i)
    (x : X) (z : N)
    (hb : ∀ n, i ((phi ^ (2 ^ a)) n) = F (i n))
    (hdelta : ∀ n, i (delta n) = x * i n * x⁻¹)
    (hfixed : ∀ y : X, F^[m] y = y → ∃ n : N, i n = y)
    (hz : i z ∈ Subgroup.center X) (hz2 : (i z) ^ 2 = 1)
    (hFz : F (i z) = i z) (hLang : x⁻¹ * F^[m] x = i z)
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
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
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
    (r : ℕ) (hr : 0 < r)
    (hsupport : ∀ ell : ℕ, ell.Prime → ell ∣ d → ell = 2 ∨ ell ∣ r)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s)) :
    ∃ chi : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a), chi (b : Ambient phi) ∈ rho.field) ∧
      chi.val.field ≤ cyclotomicField (8 * 2 ^ a * r) ∧
      (∀ b : B3OddMiddleDualityR44.middle phi (2 ^ a),
        chi (b : Ambient phi) ∈ cyclotomicField (8 * r)) ∧
      chi.val.conductor ∣ 8 * 2 ^ a * r ∧
      characterStabilizer (Irr.ofOrdinary rho) =
        (CyclicLiftSourceTransportR14.action phi).range := by
  have hf := E7DiagonalPairFieldActorR44.field_fixed phi delta rho hfactor hsquare hne hpair
  have hinv := embedded_invariant phi rho hf
  obtain ⟨j, hj, hdual, hquot⟩ :=
    E7DiagonalOriginalMiddleR44.exists_original_middle_duality phi rho a m hm horder
      F i hi x z delta hb hdelta hfixed hz hz2 hFz hLang hne hsum hN
  let psi : Irr N := Irr.ofOrdinary (rho.pullbackOfEquiv delta)
  have hne' : Irr.ofOrdinary rho ≠ psi := by
    intro he
    apply hne
    intro n
    exact (congrArg (fun c : Irr N => c n) he).symm
  have hquad : Module.finrank ℚ (embedded phi rho).field ≤ 2 := by
    rw [embedded_field]
    exact B3RationalPairQuadraticR44.finrank_le_two hN (Irr.ofOrdinary rho) psi hne' hsum
  have hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ r →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 (embedded phi rho).field) = 1 := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    have hcop : ell.Coprime d := (hell.coprime_iff_not_dvd).mpr (by
      intro hd
      exact (hsupport ell hell hd).elim htwo hnr)
    exact RationalSeriesInertiaUnramifiedR44.unramified_from_original_series
      ell series s d hparameterOrder hparameterDiv zeta hzeta hcop hNormal hSFT
      ((hCE ell hell htwo hnr).1.comp (fun c : series s => ULift.up c)
        (fun _ _ h => congrArg ULift.down h)) hocc
  have hsets : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      Nonempty (SourceCyclicConductorR2.BlockBasisAt (normal phi)
        (complement (generatorElement phi) m) (embedded phi rho) ell (residue ell hell)) := by
    intro ell hell htwo hnr
    letI : Fact ell.Prime := ⟨hell⟩
    exact ⟨blockBasisAt (normal phi) series hpartition perm hperm s (embedded phi rho) hocc
      (residue ell hell) Fbasis (complement (generatorElement phi) m) hinv
      (hpublished ell hell htwo hnr).1 (hCE ell hell htwo hnr)⟩
  obtain ⟨chi, hmiddle, _, hfield, hvalues, hconductor⟩ :=
    B3PairedUpperR44.exists_same_upper (normal phi) (generatorElement phi)
      (B3FaithfulSemidirectR44.complement phi) a m
      ((B3FaithfulSemidirectR44.generator_order phi).trans horder) hm
      (embedded phi rho) hA hNormal hMiddle hinv j hj hdual hquot hquad
      r hr hbase residue hpublished hsets
  rw [embedded_field] at hmiddle
  exact ⟨chi, hmiddle, hfield, hvalues, hconductor,
    B3PairedStabilizerR44.stabilizer_eq_action_range phi delta (Irr.ofOrdinary rho)
      hform hf hne⟩

end Feit.E7DiagonalPairOriginalUpperR44
