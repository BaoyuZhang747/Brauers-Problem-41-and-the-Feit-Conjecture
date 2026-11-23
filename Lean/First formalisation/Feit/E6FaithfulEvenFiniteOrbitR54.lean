import Feit.E6FaithfulEvenOrbitR54
import Feit.E6FaithfulFiniteTorusR54

/-! Original EF6 finite-generator callers for the same faithful even orbit.
These select the literal finite-torus generator from structural inputs and
feed that SAME generator to the passed same-character/same-b construction.
No supplied generator, generator order, central-disjointness, field, upper,
lower or matched conclusion remains. Actual geometric/series dictionaries
and the centralizing Lang input still require their original population. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulEvenFiniteOrbitR54
open scoped MatrixGroups
open CyclicAutomorphismAmbient E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44

variable {D T N : Type} [CommGroup D] [Finite D] [Torsor D T]
  [Group N] [Fintype N] [IsCyclic (Subgroup.center N)]

/-- Odd characteristic uses the SAME actual two-factor image. The numerical
coprimality needed for kappa=p is derived; centre separation is geometric. -/
theorem odd_characteristic_pairs
    (rho : T → OrdinaryIrreducibleCharacter N)
    (hcard : Nat.card D = 3) (hcenter : Nat.card (Subgroup.center N) = 3)
    (hfaithful : ∀ t, Function.Injective (rho t).centralCharacter)
    (hnonabelian : ¬ IsMulCommutative N)
    (hlabels : Function.Injective (fun t => (rho t).character))
    (dgen : D) (hdgen : orderOf dgen = 3) (phi delta gamma : MulAut N)
    (hdiagonal : ∀ (j : Fin 3) t n,
      (rho (dgen ^ (j : ℕ) • t)).character n = (rho t).character ((delta ^ (j : ℕ)) n))
    (hform : E6FaithfulFullActorR54.CenterKernelNormalForm phi delta)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (hduality : ∀ t n, (rho (iota t)).character (gamma n) = star ((rho t).character n))
    (domain : T → T) (hcommute_domain : Function.Commute iota domain)
    (hdomain_translate : ∀ (d : D) t, domain (d • t) = d • domain t)
    (hdomain_trace : ∀ t n, (rho (domain t)).character n = (rho t).character (phi n))
    (hB : BrauerRealisationInput N)
    (hK : cyclotomicField 3 ≤ cyclotomicClosure)
    (coefficient : (IntermediateField.restrict hK).fixingSubgroup → T → T)
    (hcommute : ∀ sigma, Function.Commute iota (coefficient sigma))
    (hcoefficient_translate : ∀ sigma (d : D) t,
      coefficient sigma (d • t) = d • coefficient sigma t)
    (hcoefficient_trace : ∀ sigma t,
      Irr.galoisConjugate hB sigma.val (Irr.ofOrdinary (rho t)) =
        Irr.ofOrdinary (rho (coefficient sigma t)))
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hgamma : Commute gamma (phi ^ 2 ^ a))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {J : Type} [Group J] (series : J → Set (Irr (normal phi))) (s : J)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi)) (hd6 : d ∣ 6)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : ∀ t, embedded phi (rho t) ∈ series s)
    (hSFT : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, sigma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal sigma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → J → J)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (r : ℕ) (hr : 0 < r) (h3r : 3 ∣ r)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s))
    {K F0 : Type} [Field K] [Finite K] [Field F0]
    (p : ℕ) [CharP F0 p] (hp : p.Prime) (hodd : Odd p) (hp5 : 5 ≤ p)
    (hcardK : Nat.card K = p ^ 2) (V : Subgroup N)
    (hfour : ∀ v : Subgroup.center V, v ^ 4 = 1)
    (j : SL(2, K) × SL(2, F0) →* N)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F0) = -1)
    (hV : ∀ x, j x ∈ V) (hfix : ∀ x, phi (j x) = j x)
    (hrvalue : r = 3 * p)
    {G : Type} [Group G]
    (F : G →* G) (i : N →* G) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hLang : ∀ (a0 : N), phi a0 = a0 → ∀ k : Fin (2 ^ a), ∃ b : G,
      b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (p * (m * (k : ℕ)))))⁻¹ ∧
      ∀ z : Subgroup.center N, Commute b (i z))
    (diagonal : D → MulAut N)
    (htransport : ∀ d t n,
      (rho (d • t)).character n = (rho t).character (diagonal d n)) :
    ∀ t, Nonempty (CyclotomicMatchedPairRealization N (rho t)
      (rho t).automorphismStabilizer) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d0, hd0, a0, ha, hphi, ha0, hdisjoint, lam, hlam, hfield⟩ :=
    E6FaithfulFiniteTorusR54.odd_generator p hp hodd hp5 hcardK V phi hcenter hfour
      j hker hV hfix
  have hFa : F (i a0) = i a0 := by rw [← hcompat, hphi]
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  have h3 : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega)
  have hcop : Nat.Coprime 24 p := by
    change Nat.Coprime (2 * 2 * 2 * 3) p
    simpa only [Nat.coprime_mul_iff_left] using
      And.intro (And.intro (And.intro h2 h2) h2) h3
  exact E6FaithfulEvenOrbitR54.exists_orbit_pairs
    rho hcard hcenter hfaithful hnonabelian hlabels dgen hdgen phi delta gamma
    hdiagonal hform iota hiota hduality domain hcommute_domain hdomain_translate
    hdomain_trace hB hK coefficient hcommute hcoefficient_translate hcoefficient_trace
    a m hm horder hgamma hA hNormal hMiddle series s d hparameterOrder hparameterDiv
    hd6 zeta hzeta hocc hSFT hpartition perm hperm Fbasis r hr h3r residue hpublished hCE
    p hodd hcop hrvalue F i hi hcompat hfixed a0 hFa ha0 hdisjoint houter
    (hLang a0 hphi) diagonal htransport

/-- Characteristic two uses the literal commuting order8/order3 product and
kappa=1, not kappa=2. The downstream same-b calculation receives that product. -/
theorem characteristic_two_pairs
    (rho : T → OrdinaryIrreducibleCharacter N)
    (hcard : Nat.card D = 3) (hcenter : Nat.card (Subgroup.center N) = 3)
    (hfaithful : ∀ t, Function.Injective (rho t).centralCharacter)
    (hnonabelian : ¬ IsMulCommutative N)
    (hlabels : Function.Injective (fun t => (rho t).character))
    (dgen : D) (hdgen : orderOf dgen = 3) (phi delta gamma : MulAut N)
    (hdiagonal : ∀ (j : Fin 3) t n,
      (rho (dgen ^ (j : ℕ) • t)).character n = (rho t).character ((delta ^ (j : ℕ)) n))
    (hform : E6FaithfulFullActorR54.CenterKernelNormalForm phi delta)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (hduality : ∀ t n, (rho (iota t)).character (gamma n) = star ((rho t).character n))
    (domain : T → T) (hcommute_domain : Function.Commute iota domain)
    (hdomain_translate : ∀ (d : D) t, domain (d • t) = d • domain t)
    (hdomain_trace : ∀ t n, (rho (domain t)).character n = (rho t).character (phi n))
    (hB : BrauerRealisationInput N)
    (hK : cyclotomicField 3 ≤ cyclotomicClosure)
    (coefficient : (IntermediateField.restrict hK).fixingSubgroup → T → T)
    (hcommute : ∀ sigma, Function.Commute iota (coefficient sigma))
    (hcoefficient_translate : ∀ sigma (d : D) t,
      coefficient sigma (d • t) = d • coefficient sigma t)
    (hcoefficient_trace : ∀ sigma t,
      Irr.galoisConjugate hB sigma.val (Irr.ofOrdinary (rho t)) =
        Irr.ofOrdinary (rho (coefficient sigma t)))
    (a m : ℕ) (hm : Odd m) (horder : orderOf phi = 2 ^ a * m)
    (hgamma : Commute gamma (phi ^ 2 ^ a))
    (hA : BrauerRealisationInput (Ambient phi))
    (hNormal : BrauerRealisationInput (normal phi))
    (hMiddle : BrauerRealisationInput (B3OddMiddleDualityR44.middle phi (2 ^ a)))
    {J : Type} [Group J] (series : J → Set (Irr (normal phi))) (s : J)
    (d : ℕ) [NeZero d] (hparameterOrder : orderOf s = d)
    (hparameterDiv : d ∣ Monoid.exponent (normal phi)) (hd6 : d ∣ 6)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta d)
    (hocc : ∀ t, embedded phi (rho t) ∈ series s)
    (hSFT : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ chi ∈ series s, ∃ k : ℕ, sigma zeta = zeta ^ k ∧
        Irr.galoisConjugate hNormal sigma chi ∈ series (s ^ k))
    (hpartition : ∀ s t (chi : Irr (normal phi)), chi ∈ series s → chi ∈ series t → s = t)
    (perm : Ambient phi → J → J)
    (hperm : ∀ g t chi, chi ∈ series t →
      Irr.automorphism (MulAut.conjNormal g) chi ∈ series (perm g t))
    (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis]
    (r : ℕ) (hr : 0 < r) (h3r : 3 ∣ r)
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hpublished : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput ∧
      (residue ell hell).NavarroStableTraceInput (normal phi))
    (hCE : ∀ (ell : ℕ) (hell : ell.Prime), ell ≠ 2 → ¬ ell ∣ r →
      letI : Fact ell.Prime := ⟨hell⟩
      CEBasis (normal phi) (residue ell hell) Fbasis (series s))
    (B Tplus : Subgroup N) (hZ : Subgroup.center N ≤ Tplus)
    (hdis : Disjoint Tplus B) (u t : N) (huB : u ∈ B) (htB : t ∈ B)
    (hu : orderOf u = 8) (ht : orderOf t = 3) (hcomm : Commute u t)
    (hfu : phi u = u) (hft : phi t = t) (hrvalue : r = 3)
    {G : Type} [Group G]
    (F : G →* G) (i : N →* G) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hLang : ∀ (a0 : N), phi a0 = a0 → ∀ k : Fin (2 ^ a), ∃ b : G,
      b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (m * (k : ℕ))))⁻¹ ∧
      ∀ z : Subgroup.center N, Commute b (i z))
    (diagonal : D → MulAut N)
    (htransport : ∀ d t n,
      (rho (d • t)).character n = (rho t).character (diagonal d n)) :
    ∀ t, Nonempty (CyclotomicMatchedPairRealization N (rho t)
      (rho t).automorphismStabilizer) := by
  obtain ⟨hphi, ha0, hdisjoint, lam, hlam, hfield⟩ :=
    E6FaithfulFiniteTorusR54.characteristic_two_generator B Tplus phi hZ hdis
      u t huB htB hu ht hcomm hfu hft
  have hFa : F (i (u * t)) = i (u * t) := by rw [← hcompat, hphi]
  exact E6FaithfulEvenOrbitR54.exists_orbit_pairs
    rho hcard hcenter hfaithful hnonabelian hlabels dgen hdgen phi delta gamma
    hdiagonal hform iota hiota hduality domain hcommute_domain hdomain_translate
    hdomain_trace hB hK coefficient hcommute hcoefficient_translate hcoefficient_trace
    a m hm horder hgamma hA hNormal hMiddle series s d hparameterOrder hparameterDiv
    hd6 zeta hzeta hocc hSFT hpartition perm hperm Fbasis r hr h3r residue hpublished hCE
    1 (by decide) (by decide) (by simpa only [mul_one] using hrvalue)
    F i hi hcompat hfixed (u * t) hFa (by simpa only [mul_one] using ha0)
    hdisjoint houter (by simpa only [one_mul] using hLang (u * t) hphi) diagonal htransport

end Feit.E6FaithfulEvenFiniteOrbitR54
