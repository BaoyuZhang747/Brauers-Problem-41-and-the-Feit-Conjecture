import Feit.E8CubicOriginalLocalConductorR51
import Feit.E8CubicTernaryUnitKernelR51
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Nat.Squarefree

/-! Finite CRT assembly of the SAME residual character. The actual CRT
coordinates are supplied as an equivalence, not a selected support or a
factorization of the residual. Its nontrivial local factors determine the
squarefree support internally. The original finite Galois/CRT dictionary
and the actual unit-four lift must be bound in the manuscript application. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalConductorSupportR51
open E8CubicOriginalLocalConductorR51 E8CubicTernaryUnitKernelR51

/-- A character of the literal ternary principal kernel is killed by its
actual generator. This uses the existing kernel identity, not a new order
or principal-unit calculation. -/
theorem principal_character_eq_one (a : ℕ)
    (b : (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker →*
      cyclotomicClosureˣ)
    (hfour : b ⟨four a, four_reduces_to_one a⟩ = 1) : b = 1 := by
  apply MonoidHom.ext
  intro u
  have hu : u.val ∈ Subgroup.zpowers (four a) := by
    rw [← reduction_kernel_eq_zpowers_four]
    exact u.property
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu
  have he : u = (⟨four a, four_reduces_to_one a⟩ :
      (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker) ^ z :=
    Subtype.ext hz.symm
  rw [he, map_zpow, hfour, one_zpow] <;> rfl

/-- Local prime-modulus factors are extracted from the actual residual
on the product of prime-power units; their product is the original b. -/
theorem exists_prime_factorization
    {I : Type*} [Fintype I] (p a : I → ℕ)
    (hp : ∀ i, (p i).Prime) (hthree : ∀ i, p i ≠ 3)
    (b : ((i : I) → (ZMod (p i ^ (a i + 1)))ˣ) →* cyclotomicClosureˣ)
    (hcube : ∀ u, b u ^ 3 = 1) :
    ∃ bp : (i : I) → (ZMod (p i))ˣ →* cyclotomicClosureˣ,
      (∀ i u, bp i u ^ 3 = 1) ∧
      ∀ u, b u = ∏ i, bp i
        (ZMod.unitsMap (dvd_pow_self (p i) (Nat.succ_ne_zero (a i))) (u i)) := by
  classical
  let bi (i : I) := b.comp
    (MonoidHom.mulSingle (fun j => (ZMod (p j ^ (a j + 1)))ˣ) i)
  have hex (i : I) := exists_original_prime_residual (hp i) (hthree i) (a i)
    (bi i) (fun u => hcube (Pi.mulSingle i u))
  choose bp hbp hcubeP using hex
  refine ⟨bp, hcubeP, ?_⟩
  intro u
  calc
    b u = b (∏ i, Pi.mulSingle i (u i)) := by rw [Finset.univ_prod_mulSingle]
    _ = ∏ i, b (Pi.mulSingle i (u i)) := map_prod b _ _
    _ = ∏ i, bp i
        (ZMod.unitsMap (dvd_pow_self (p i) (Nat.succ_ne_zero (a i))) (u i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (DFunLike.congr_fun (hbp i) (u i)).symm

/-- The support is chosen from nontrivial local factors, and every support
prime and the squarefreeness of their product are deduced. -/
theorem exists_squarefree_support
    {I : Type*} [Fintype I] (p a : I → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hthree : ∀ i, p i ≠ 3)
    (b : ((i : I) → (ZMod (p i ^ (a i + 1)))ˣ) →* cyclotomicClosureˣ)
    (hcube : ∀ u, b u ^ 3 = 1) :
    ∃ (bp : (i : I) → (ZMod (p i))ˣ →* cyclotomicClosureˣ) (s : Finset I),
      (∀ i u, bp i u ^ 3 = 1) ∧
      (∀ i, i ∈ s ↔ bp i ≠ 1) ∧
      (∀ i ∈ s, 3 ∣ p i - 1) ∧
      Squarefree (∏ i ∈ s, p i) ∧
      ∀ u, b u = ∏ i ∈ s, bp i
        (ZMod.unitsMap (dvd_pow_self (p i) (Nat.succ_ne_zero (a i))) (u i)) := by
  classical
  obtain ⟨bp, hcubeP, hprod⟩ := exists_prime_factorization p a hp hthree b hcube
  let s : Finset I := Finset.univ.filter (fun i => bp i ≠ 1)
  have hs (i : I) : i ∈ s ↔ bp i ≠ 1 := by simp [s]
  refine ⟨bp, s, hcubeP, hs, ?_, ?_, ?_⟩
  · intro i hi
    apply original_nontrivial_prime_residual_support (hp i) (bp i) (hcubeP i)
    by_contra h
    have hone : bp i = 1 := MonoidHom.ext (fun u => by simpa using not_exists.mp h u)
    exact (hs i).mp hi hone
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      change IsRelPrime (p i) (p j)
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hinj h))
    · intro i hi
      exact (hp i).squarefree
  · intro u
    rw [hprod]
    symm
    apply Finset.prod_subset (Finset.subset_univ s)
    intro i hi his
    have hbi : bp i = 1 := by simpa only [hs, not_not] using his
    rw [hbi, MonoidHom.one_apply]

/-- Reindex the SAME finite residual through the actual relative CRT
coordinates, remove the actual ternary generator, and retain the original
character on the selected squarefree support. -/
theorem exists_original_squarefree_support
    {Gamma I : Type*} [Group Gamma] [Fintype I]
    (c : ℕ) (p a : I → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hthree : ∀ i, p i ≠ 3)
    (e : Gamma ≃* (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero c))).ker ×
      ((i : I) → (ZMod (p i ^ (a i + 1)))ˣ))
    (b : Gamma →* cyclotomicClosureˣ) (hcube : ∀ sigma, b sigma ^ 3 = 1)
    (hfour : b (e.symm (⟨four c, four_reduces_to_one c⟩, 1)) = 1) :
    ∃ (bp : (i : I) → (ZMod (p i))ˣ →* cyclotomicClosureˣ) (s : Finset I),
      (∀ i u, bp i u ^ 3 = 1) ∧
      (∀ i, i ∈ s ↔ bp i ≠ 1) ∧
      (∀ i ∈ s, 3 ∣ p i - 1) ∧
      Squarefree (∏ i ∈ s, p i) ∧
      ∀ sigma, b sigma = ∏ i ∈ s, bp i
        (ZMod.unitsMap (dvd_pow_self (p i) (Nat.succ_ne_zero (a i))) ((e sigma).2 i)) := by
  let br := b.comp e.symm.toMonoidHom
  let b0 := br.comp (MonoidHom.inl _ _)
  let b1 := br.comp (MonoidHom.inr _ _)
  have hb0 : b0 = 1 := principal_character_eq_one c b0 hfour
  obtain ⟨bp, s, hbp, hs, hmod, hsq, hprod⟩ :=
    exists_squarefree_support p a hinj hp hthree b1
      (fun u => hcube (e.symm (1, u)))
  refine ⟨bp, s, hbp, hs, hmod, hsq, ?_⟩
  intro sigma
  calc
    b sigma = br (e sigma) := by simp only [br, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    _ = b0 (e sigma).1 * b1 (e sigma).2 := by
      change br (e sigma) = br ((e sigma).1, 1) * br (1, (e sigma).2)
      rw [← map_mul]
      simp only [Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta]
    _ = b1 (e sigma).2 := by rw [hb0, MonoidHom.one_apply, one_mul]
    _ = _ := hprod _

end Feit.E8CubicOriginalConductorSupportR51
