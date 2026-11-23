import Feit.SchurScalar
import Feit.CyclicQuotientActionExtension

/-! Schur scalar correction for a genuine cyclic quotient generator.
The scalar root is taken in ℂ and corrects the actual, possibly nonsplit,
power relation. No representation extension is an input. -/

noncomputable section
namespace Feit.CyclicIrreducibleExtension

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The scalar unit as an actual invertible endomorphism. -/
def scalarUnit : ℂˣ →* (Module.End ℂ V)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom

@[simp] theorem scalarUnit_coe (c : ℂˣ) :
    (scalarUnit (V := V) c : Module.End ℂ V) = (c : ℂ) • 1 := rfl

theorem scalarUnit_commute (c : ℂˣ) (t : (Module.End ℂ V)ˣ) :
    Commute (scalarUnit c) t := by
  apply Units.ext
  change ((c : ℂ) • (1 : Module.End ℂ V)) * (t : Module.End ℂ V) =
    (t : Module.End ℂ V) * ((c : ℂ) • (1 : Module.End ℂ V))
  simp

theorem exists_unit_root (c : ℂˣ) {r : ℕ} (hr : 0 < r) :
    ∃ d : ℂˣ, d ^ r = c := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) hr
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne'] at hd
    exact c.ne_zero hd.symm
  exact ⟨Units.mk0 d hd0, Units.ext hd⟩

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem scalar_unit_of_commutes {G : Type*} [Group G]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (t : (Module.End ℂ V)ˣ)
    (ht : ∀ g, Commute t (ρ.asGroupHom g)) :
    ∃ c : ℂˣ, t = scalarUnit c := by
  obtain ⟨c, hc⟩ := scalar_linearMap_of_commutes ρ (t : Module.End ℂ V)
    (fun g => congrArg Units.val (ht g).eq)
  have hc0 : c ≠ 0 := by
    intro h
    have hz : (t : Module.End ℂ V) = 0 := by simpa [h] using hc
    exact t.ne_zero hz
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
  (a : A) (t : (Module.End ℂ V)ˣ)
  (ht : ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
    (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom)

include ht in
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
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_one] at he
  change (t ^ r * (ρ.asGroupHom p)⁻¹) * ρ.asGroupHom n =
    ρ.asGroupHom n * (t ^ r * (ρ.asGroupHom p)⁻¹)
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using he.symm

include ht in
/-- The generator intertwiner can be scaled to satisfy its exact power in N. -/
theorem exists_corrected_generator
    (hr : 0 < orderOf (QuotientGroup.mk' N a)) :
    ∃ s : (Module.End ℂ V)ˣ,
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

end Feit.CyclicIrreducibleExtension
