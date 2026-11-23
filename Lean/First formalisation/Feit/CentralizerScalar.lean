import Feit.SchurScalar

/-!
# Actual scalar character on the full centralizer of a normal restriction

Irreducibility is required only on the specified subgroup. The elements
centralize that subgroup, not necessarily the entire ambient group.
-/

noncomputable section
namespace Feit.CentralizerScalar

variable {A V : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]
variable (N : Subgroup A) (R : Representation ℂ A V)
  [Representation.IsIrreducible (R.comp N.subtype)]

include N R in
theorem space_nontrivial : Nontrivial V := by
  let ρ : Representation ℂ N V := R.comp N.subtype
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) ρ.asModule
  exact ρ.asModuleEquiv.symm.toEquiv.nontrivial

include N R in
theorem scalar_end_injective :
    Function.Injective (fun z : ℂ => z • (1 : Module.End ℂ V)) := by
  let : Nontrivial V := space_nontrivial N R
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro z w h
  apply smul_left_injective ℂ hv
  simpa only [LinearMap.smul_apply, Module.End.one_apply] using
    congrArg (fun f : Module.End ℂ V => f v) h

theorem exists_scalar (c : Subgroup.centralizer (N : Set A)) :
    ∃ z : ℂ, R c.val = z • (1 : Module.End ℂ V) := by
  apply scalar_linearMap_of_commutes (R.comp N.subtype)
  intro n
  change R c.val * R n.val = R n.val * R c.val
  rw [← map_mul, ← map_mul]
  exact congrArg R (c.property n.val n.property).symm

def scalar (c : Subgroup.centralizer (N : Set A)) : ℂ :=
  Classical.choose (exists_scalar N R c)

theorem scalar_spec (c : Subgroup.centralizer (N : Set A)) :
    R c.val = scalar N R c • (1 : Module.End ℂ V) :=
  Classical.choose_spec (exists_scalar N R c)

def scalarHom : Subgroup.centralizer (N : Set A) →* ℂ where
  toFun := scalar N R
  map_one' := by
    apply scalar_end_injective N R
    dsimp only
    rw [← scalar_spec]
    simp
  map_mul' c d := by
    apply scalar_end_injective N R
    dsimp only
    rw [← scalar_spec]
    change R (c.val * d.val) = _
    rw [map_mul, scalar_spec N R c, scalar_spec N R d]
    simp [smul_smul, mul_comm]

/-- Inverses in the full centralizer make the scalar values units. -/
def character : Subgroup.centralizer (N : Set A) →* ℂˣ :=
  (scalarHom N R).toHomUnits

@[simp] theorem character_coe (c : Subgroup.centralizer (N : Set A)) :
    (character N R c : ℂ) = scalar N R c := rfl

theorem representation_eq_scalar (c : Subgroup.centralizer (N : Set A)) :
    R c.val = (character N R c : ℂ) • (1 : Module.End ℂ V) := scalar_spec N R c

theorem scalar_unique (c : Subgroup.centralizer (N : Set A)) (z : ℂˣ)
    (hz : R c.val = (z : ℂ) • (1 : Module.End ℂ V)) : character N R c = z := by
  apply Units.ext
  apply scalar_end_injective N R
  exact (representation_eq_scalar N R c).symm.trans hz

theorem trace_eq (c : Subgroup.centralizer (N : Set A)) :
    R.character c.val = (Module.finrank ℂ V : ℂ) * (character N R c : ℂ) := by
  change LinearMap.trace ℂ V (R c.val) = _
  rw [representation_eq_scalar]
  simp [mul_comm]

theorem normalized_trace (c : Subgroup.centralizer (N : Set A)) :
    R.character c.val / (Module.finrank ℂ V : ℂ) = (character N R c : ℂ) := by
  let : Nontrivial V := space_nontrivial N R
  have hn : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [trace_eq, mul_div_cancel_left₀ _ hn]

theorem dual_scalar (c : Subgroup.centralizer (N : Set A)) :
    R.dual c.val = (character N R c : ℂ)⁻¹ •
      (1 : Module.End ℂ (Module.Dual ℂ V)) := by
  ext f v
  change f (R c.val⁻¹ v) = (character N R c : ℂ)⁻¹ * f v
  have hc := representation_eq_scalar N R c⁻¹
  change R c.val⁻¹ = (character N R c⁻¹ : ℂ) • (1 : Module.End ℂ V) at hc
  rw [hc]
  simp

end Feit.CentralizerScalar
