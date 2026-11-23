import Feit.E6FaithfulOddOrbitR54
import Feit.E6FaithfulEvenMatchedR54

/-! Original EF23/EF5/EF6 even-order faithful constituent orbit. The same
actual torsor selects the duality character and derives its exact field and
field-generator invariance. The already constructed SAME-X/SAME-b matching
is applied once, then its literal pair gets the full actor and is transported
to the remaining actual constituents. No chosen diagonal-lift group law,
matched conclusion, character field bound, or invariant character is an
input. Original E6 geometry/series/cover population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulEvenOrbitR54
open CyclicAutomorphismAmbient E7DiagonalPairOriginalUpperR44 E7RationalSeriesBasicSetR44

variable {D T N : Type} [CommGroup D] [Finite D] [Torsor D T]
  [Group N] [Fintype N] [IsCyclic (Subgroup.center N)]

theorem exists_orbit_pairs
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
    {G : Type} [Group G]
    (kappa : ℕ) [NeZero kappa] (hkappa : Odd kappa) (hcop : Nat.Coprime 24 kappa)
    (hrvalue : r = 3 * kappa)
    (F : G →* G) (i : N →* G) (hi : Function.Injective i)
    (hcompat : ∀ n, i (phi n) = F (i n))
    (hfixed : ∀ x, F^[2 ^ a * m] x = x → ∃ n, i n = x)
    (a0 : N) (hFa : F (i a0) = i a0)
    (ha0 : orderOf a0 = 24 * kappa)
    (hdisjoint : Disjoint (Subgroup.center N) (Subgroup.zpowers a0))
    (houter : ∀ q : Subgroup.zpowers phi,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hLang : ∀ j : Fin (2 ^ a), ∃ b : G,
      b⁻¹ * F^[2 ^ a * m] b = (i (a0 ^ (kappa * (m * (j : ℕ)))))⁻¹ ∧
      ∀ z : Subgroup.center N, Commute b (i z))
    (diagonal : D → MulAut N)
    (htransport : ∀ d t n,
      (rho (d • t)).character n = (rho t).character (diagonal d n)) :
    ∀ t, Nonempty (CyclotomicMatchedPairRealization N (rho t)
      (rho t).automorphismStabilizer) := by
  obtain ⟨t0,ht,_⟩ := E6FaithfulOrbitFieldsR54.exists_unique_duality rho hcard
    iota hiota gamma hduality
  have hinv := E6FaithfulOrbitFieldsR54.domain_values_fixed rho hcard iota hiota
    phi domain hcommute_domain hdomain_translate hdomain_trace t0
  have hfield := E6FaithfulOrbitFieldsR54.fields_eq_cubic rho hcard hcenter hfaithful
    iota hiota hB hK coefficient hcommute hcoefficient_translate hcoefficient_trace t0
  obtain ⟨X,H,P,_⟩ := E6FaithfulEvenMatchedR54.exists_original_pair
    phi (rho t0) a m hm horder hfield hinv gamma hgamma ht.2 hA hNormal hMiddle
    series s d hparameterOrder hparameterDiv hd6 zeta hzeta (hocc t0) hSFT hpartition
    perm hperm Fbasis r hr h3r residue hpublished hCE (hfaithful t0) hcenter hnonabelian
    kappa hkappa hcop hrvalue F i hi hcompat hfixed a0 hFa ha0 hdisjoint houter hLang
  let P0 := E6FaithfulFullActorR54.preserve_pair phi delta (rho t0) hform (hfaithful t0)
    (E6FaithfulOddOrbitR54.diagonal_nonfixed rho hlabels dgen hdgen delta hdiagonal t0) P
  intro t
  let e : N ≃* N := (diagonal (t /ₛ t0)).symm
  have htrace : ∀ n, (rho t0).character n = (rho t).character (e n) := by
    intro n
    have he := htransport (t /ₛ t0) t0 (e n)
    rw [sdiv_smul] at he
    change (rho t).character (e n) =
      (rho t0).character ((diagonal (t /ₛ t0)) ((diagonal (t /ₛ t0)).symm n)) at he
    rw [MulEquiv.apply_symm_apply] at he
    exact he.symm
  exact ⟨TypeASourceTransportR43.onEquiv P0 (rho t) e htrace (rho t).automorphismStabilizer
    (TypeASourceTransportR43.stabilizer_map_of_trace (rho t) e htrace)⟩

end Feit.E6FaithfulEvenOrbitR54
