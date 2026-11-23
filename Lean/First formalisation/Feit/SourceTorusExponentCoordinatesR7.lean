import Feit.SourceFiniteFieldConventionR5

/-! A common positive root and integer coordinates constructed from the
original whole-unit psi. Actual inverse-Frobenius fixedness gives the
integral lattice relation with common constant zero. No toral-duality
evaluation or character-series hypothesis is used here. -/

noncomputable section
namespace Feit.SourceTorusExponentCoordinatesR7

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)

def positiveRoot : rootsOfUnity h L :=
  (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ h hh hp).symm
    ⟨SignedComplexRootsR4.root (h : ℤ), by
      change SignedComplexRootsR4.root (h : ℤ) ^ h = 1
      simpa only [Int.natAbs_natCast] using
        SignedComplexRootsR4.root_pow_natAbs (h : ℤ) (by exact_mod_cast hh.ne')⟩

theorem positiveRoot_psi :
    (ψ (positiveRoot F L p ψ h hh hp).val).val =
      SignedComplexRootsR4.root (h : ℤ) := by
  rw [← SourceFiniteFieldConventionR5.rootsEquiv_val F L p ψ h hh hp]
  change ((SourceFiniteFieldConventionR5.rootsEquiv F L p ψ h hh hp)
    ((SourceFiniteFieldConventionR5.rootsEquiv F L p ψ h hh hp).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]

theorem positiveRoot_order :
    orderOf (positiveRoot F L p ψ h hh hp).val = h := by
  let χ : Lˣ →* ℂˣ :=
    (PrimeToRootConventionR4.primeToRoots p ℂˣ).subtype.comp ψ.toMonoidHom
  have hi : Function.Injective χ := fun _ _ he => ψ.injective (Subtype.ext he)
  rw [← orderOf_injective χ hi]
  change orderOf (ψ (positiveRoot F L p ψ h hh hp).val).val = h
  rw [positiveRoot_psi]
  simpa only [Int.natAbs_natCast] using
    SignedComplexRootsR4.order (h : ℤ) (by exact_mod_cast hh.ne')

theorem exists_exponent (x : rootsOfUnity h L) :
    ∃ a : ℤ, (positiveRoot F L p ψ h hh hp).val ^ a = x.val := by
  letI : NeZero (h : ℤ).natAbs := ⟨by simpa only [Int.natAbs_natCast] using hh.ne'⟩
  have hz : (ψ x.val).val ∈ Subgroup.zpowers (SignedComplexRootsR4.root (h : ℤ)) := by
    rw [(SignedComplexRootsR4.primitive (h : ℤ) (by exact_mod_cast hh.ne')).zpowers_eq]
    simpa only [Int.natAbs_natCast, SourceFiniteFieldConventionR5.rootsEquiv_val] using
      (SourceFiniteFieldConventionR5.rootsEquiv F L p ψ h hh hp x).property
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hz
  refine ⟨a, ψ.injective (Subtype.ext ?_)⟩
  simpa only [map_zpow, Subgroup.coe_zpow, positiveRoot_psi] using ha

def exponent (x : rootsOfUnity h L) : ℤ :=
  (exists_exponent F L p ψ h hh hp x).choose

theorem exponent_value (x : rootsOfUnity h L) :
    (positiveRoot F L p ψ h hh hp).val ^ exponent F L p ψ h hh hp x = x.val :=
  (exists_exponent F L p ψ h hh hp x).choose_spec

theorem exponent_psi (x : rootsOfUnity h L) :
    (ψ x.val).val = SignedComplexRootsR4.root (h : ℤ) ^
      exponent F L p ψ h hh hp x := by
  rw [← exponent_value F L p ψ h hh hp x]
  simp only [map_zpow, Subgroup.coe_zpow, positiveRoot_psi]

variable (I : Type*) (v : Equiv.Perm I) (Q : ℤ)
  (s : I → rootsOfUnity h L)

theorem difference_dvd (hs : ∀ i, (s (v i)).val ^ Q = (s i).val) (i : I) :
    (h : ℤ) ∣ Q * exponent F L p ψ h hh hp (s (v i)) -
      exponent F L p ψ h hh hp (s i) := by
  have hz : (positiveRoot F L p ψ h hh hp).val ^
      (Q * exponent F L p ψ h hh hp (s (v i)) -
        exponent F L p ψ h hh hp (s i)) = 1 := by
    rw [zpow_sub, mul_comm Q, zpow_mul, exponent_value, exponent_value, hs i,
      mul_inv_cancel]
  simpa only [positiveRoot_order] using orderOf_dvd_iff_zpow_eq_one.mpr hz

def latticeCoefficient (i : I) : ℤ :=
  (Q * exponent F L p ψ h hh hp (s (v i)) -
    exponent F L p ψ h hh hp (s i)) / (h : ℤ)

theorem lattice_relation (hs : ∀ i, (s (v i)).val ^ Q = (s i).val) (i : I) :
    Q * exponent F L p ψ h hh hp (s (v i)) -
      exponent F L p ψ h hh hp (s i) =
      (h : ℤ) * latticeCoefficient F L p ψ h hh hp I v Q s i :=
  (Int.mul_ediv_cancel' (difference_dvd F L p ψ h hh hp I v Q s hs i)).symm

include F hh hp in
theorem exists_coordinates (hs : ∀ i, (s (v i)).val ^ Q = (s i).val) :
    ∃ ξ : rootsOfUnity h L, ∃ a b : I → ℤ,
      (ψ ξ.val).val = SignedComplexRootsR4.root (h : ℤ) ∧
      (∀ i, ξ.val ^ a i = (s i).val) ∧
      (∀ i, Q * a (v i) - a i = (h : ℤ) * b i) := by
  exact ⟨positiveRoot F L p ψ h hh hp,
    fun i => exponent F L p ψ h hh hp (s i),
    latticeCoefficient F L p ψ h hh hp I v Q s,
    positiveRoot_psi F L p ψ h hh hp,
    fun i => exponent_value F L p ψ h hh hp (s i),
    lattice_relation F L p ψ h hh hp I v Q s hs⟩

end Feit.SourceTorusExponentCoordinatesR7
