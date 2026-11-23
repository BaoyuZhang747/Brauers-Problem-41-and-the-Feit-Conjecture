import Mathlib.RepresentationTheory.Irreducible
import Feit.CyclicQuotientActionExtension

/-! Schur scalar correction for a genuine cyclic quotient generator.
The scalar root is taken in an arbitrary algebraically closed field and
corrects the actual, possibly nonsplit, power relation. The characteristic
may divide the quotient order. No representation extension is an input.
This adapts the checked complex construction in CyclicIrreducibleExtensionScalar. -/

noncomputable section
namespace Feit.ModularCyclicExtension

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

/-- The scalar unit as an actual invertible endomorphism. -/
def scalarUnit : Kˣ →* (Module.End K V)ˣ :=
  Units.map (algebraMap K (Module.End K V)).toMonoidHom

omit [IsAlgClosed K] in
@[simp] theorem scalarUnit_coe (c : Kˣ) :
    (scalarUnit (V := V) c : Module.End K V) = (c : K) • 1 := rfl

omit [IsAlgClosed K] in
theorem scalarUnit_commute (c : Kˣ) (t : (Module.End K V)ˣ) :
    Commute (scalarUnit c) t := by
  apply Units.ext
  change ((c : K) • (1 : Module.End K V)) * (t : Module.End K V) =
    (t : Module.End K V) * ((c : K) • (1 : Module.End K V))
  simp

theorem exists_unit_root (c : Kˣ) {r : ℕ} (hr : 0 < r) :
    ∃ d : Kˣ, d ^ r = c := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) hr
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hd
    exact c.ne_zero hd.symm
  exact ⟨Units.mk0 d hd0, Units.ext hd⟩

variable [FiniteDimensional K V] [Nontrivial V]

omit [Nontrivial V] in
/-- Schur's scalar endomorphism theorem in arbitrary characteristic. -/
theorem scalar_linearMap_of_commutes {G : Type*} [Group G]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (A : Module.End K V) (hcomm : ∀ g, A.comp (ρ g) = (ρ g).comp A) :
    ∃ c : K, A = c • (1 : Module.End K V) := by
  let f : Representation.IntertwiningMap ρ ρ := ⟨A, hcomm⟩
  obtain ⟨c, hc⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ) |>.2 f
  exact ⟨c, congrArg Representation.IntertwiningMap.toLinearMap hc.symm⟩


theorem scalar_unit_of_commutes {G : Type*} [Group G]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (t : (Module.End K V)ˣ)
    (ht : ∀ g, Commute t (ρ.asGroupHom g)) :
    ∃ c : Kˣ, t = scalarUnit c := by
  obtain ⟨c, hc⟩ := scalar_linearMap_of_commutes ρ (t : Module.End K V)
    (fun g => congrArg Units.val (ht g).eq)
  have hc0 : c ≠ 0 := by
    intro h
    have hz : (t : Module.End K V) = 0 := by simpa only [h, zero_smul] using hc
    exact t.ne_zero hz
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
  (ρ : Representation K N V) [Representation.IsIrreducible ρ]
  (a : A) (t : (Module.End K V)ˣ)
  (ht : ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
    (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom)

include ht in
omit [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
  [Representation.IsIrreducible ρ] in
theorem power_defect_commutes (n : N) :
    Commute (t ^ orderOf (QuotientGroup.mk' N a) *
      (ρ.asGroupHom (CyclicQuotientActionExtension.powerElement N a))⁻¹)
      (ρ.asGroupHom n) := by
  let r := orderOf (QuotientGroup.mk' N a)
  let p := CyclicQuotientActionExtension.powerElement N a
  have hc := DFunLike.congr_fun
    (CyclicQuotientActionExtension.intertwines_integer N a ρ.asGroupHom t ht
      (Multiplicative.ofAdd (r : ℤ)))
    ((conjugationAction N (a ^ r))⁻¹ n)
  have hn : conjugationAction N (a ^ r) = MulAut.conj p := by
    ext x
    rfl
  change ρ.asGroupHom (conjugationAction N (a ^ (r : ℤ))
    ((conjugationAction N (a ^ r))⁻¹ n)) =
      t ^ (r : ℤ) * ρ.asGroupHom ((conjugationAction N (a ^ r))⁻¹ n) * (t ^ (r : ℤ))⁻¹ at hc
  simp only [zpow_natCast] at hc
  rw [hn] at hc
  simp only [MulAut.conj_apply, MulAut.conj_inv_apply, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel, mul_one] at hc
  simp only [map_mul, map_inv] at hc
  have he := congrArg (fun x => x * (t ^ r * (ρ.asGroupHom p)⁻¹)) hc
  simp only [mul_assoc, inv_mul_cancel_left] at he
  change (t ^ r * (ρ.asGroupHom p)⁻¹) * ρ.asGroupHom n =
    ρ.asGroupHom n * (t ^ r * (ρ.asGroupHom p)⁻¹)
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using he.symm

include ht in
/-- The generator intertwiner can be scaled to satisfy its exact power in N. -/
theorem exists_corrected_generator
    (hr : 0 < orderOf (QuotientGroup.mk' N a)) :
    ∃ s : (Module.End K V)ˣ,
      ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
        (MulAut.conj s).toMonoidHom.comp ρ.asGroupHom ∧
      s ^ orderOf (QuotientGroup.mk' N a) =
        ρ.asGroupHom (CyclicQuotientActionExtension.powerElement N a) := by
  let r := orderOf (QuotientGroup.mk' N a)
  let p := ρ.asGroupHom (CyclicQuotientActionExtension.powerElement N a)
  obtain ⟨c, hc⟩ := scalar_unit_of_commutes ρ (t ^ r * p⁻¹)
    (power_defect_commutes N ρ a t ht)
  obtain ⟨d, hd⟩ := exists_unit_root c⁻¹ hr
  refine ⟨scalarUnit d * t, ?_, ?_⟩
  · apply MonoidHom.ext
    intro n
    have he := DFunLike.congr_fun ht n
    change ρ.asGroupHom (conjugationAction N a n) = t * ρ.asGroupHom n * t⁻¹ at he
    change ρ.asGroupHom (conjugationAction N a n) =
      (scalarUnit d * t) * ρ.asGroupHom n * (scalarUnit d * t)⁻¹
    rw [he]
    change t * ρ.asGroupHom n * t⁻¹ =
      (scalarUnit d * t) * ρ.asGroupHom n * (scalarUnit d * t)⁻¹
    rw [mul_inv_rev]
    calc
      _ = (scalarUnit d) * (t * ρ.asGroupHom n * t⁻¹) * (scalarUnit d)⁻¹ := by
        rw [(scalarUnit_commute d (t * ρ.asGroupHom n * t⁻¹)).eq]
        simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  · change (scalarUnit d * t) ^ r = p
    rw [(scalarUnit_commute d t).mul_pow, ← map_pow, hd, map_inv]
    have hp : t ^ r = scalarUnit c * p := by
      have he := congrArg (fun x => x * p) hc
      simpa [mul_assoc] using he
    rw [hp, inv_mul_cancel_left]

end Feit.ModularCyclicExtension
