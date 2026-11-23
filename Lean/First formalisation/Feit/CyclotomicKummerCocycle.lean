import Feit.CyclotomicClosure
import Feit.CyclicLineCoordinates
import Feit.ScalarCocycle

/-! The literal Kummer cocycle sigma(t)/t in the local-global extension
argument. Its root membership and crossed law are derived from t^m ∈ K.
Evaluation at an actual cyclic generator gives its unique quotient line. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicKummerCocycle

def ratio (t : cyclotomicClosureˣ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : cyclotomicClosureˣ :=
  Units.map σ.toMonoidHom t / t

@[simp] theorem ratio_val (t : cyclotomicClosureˣ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (ratio t σ : cyclotomicClosure) = σ (t : cyclotomicClosure) / t := by
  simp only [ratio, Units.val_div_eq_div_val, Units.coe_map]
  rfl

theorem ratio_pow_eq_one (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (t : cyclotomicClosureˣ) {m : ℕ} (ht : ((t : cyclotomicClosure) ^ m : ℂ) ∈ K)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) : ratio t σ.val ^ m = 1 := by
  have hfix : σ.val ((t : cyclotomicClosure) ^ m) = (t : cyclotomicClosure) ^ m :=
    (IntermediateField.mem_fixingSubgroup_iff (IntermediateField.restrict hK) σ.val).mp
      σ.property _ ((IntermediateField.mem_restrict hK _).mpr ht)
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, ratio_val, Units.val_one]
  rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ t.ne_zero)]

theorem ratio_mul (t : cyclotomicClosureˣ)
    (σ τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    ratio t (σ * τ) = ratio t σ * Units.map σ.toMonoidHom (ratio t τ) := by
  apply Units.ext
  simp only [ratio_val, Units.val_mul, Units.coe_map]
  change (σ * τ) (t : cyclotomicClosure) / t =
    (σ (t : cyclotomicClosure) / t) * σ (τ (t : cyclotomicClosure) / t)
  rw [AlgEquiv.mul_apply]
  calc
    σ (τ (t : cyclotomicClosure)) / t =
        (σ (t : cyclotomicClosure) / t) * (σ (τ (t : cyclotomicClosure)) / σ t) := by
      have hs : σ (t : cyclotomicClosure) ≠ 0 := (map_ne_zero σ).mpr t.ne_zero
      field_simp
    _ = (σ (t : cyclotomicClosure) / t) * σ (τ (t : cyclotomicClosure) / t) :=
      congrArg (fun z : cyclotomicClosure => (σ (t : cyclotomicClosure) / t) * z)
        (map_div₀ σ (τ (t : cyclotomicClosure)) (t : cyclotomicClosure)).symm

def root (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (t : cyclotomicClosureˣ) {m : ℕ} (ht : ((t : cyclotomicClosure) ^ m : ℂ) ∈ K)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) : rootsOfUnity m cyclotomicClosure :=
  ⟨ratio t σ.val, (mem_rootsOfUnity _ _).mpr (ratio_pow_eq_one K hK t ht σ)⟩

theorem root_mul (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (t : cyclotomicClosureˣ) {m : ℕ} (ht : ((t : cyclotomicClosure) ^ m : ℂ) ∈ K)
    (σ τ : (IntermediateField.restrict hK).fixingSubgroup) :
    root K hK t ht (σ * τ) = root K hK t ht σ *
      restrictRootsOfUnity σ.val m (root K hK t ht τ) := by
  apply Subtype.ext
  exact ratio_mul t σ.val τ.val

def complexRatio (t : cyclotomicClosureˣ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℂˣ :=
  Units.map cyclotomicClosure.subtype.toMonoidHom (ratio t σ)

variable {G : Type*} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card G : ℂ) ∈ K)

def line (σ : (IntermediateField.restrict hK).fixingSubgroup) : G →* ℂˣ :=
  monoidHomOfForallMemZpowers hg (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    apply orderOf_dvd_of_pow_eq_one
    exact (map_pow (Units.map cyclotomicClosure.subtype.toMonoidHom)
      (ratio t σ.val) (Nat.card G)).symm.trans
        (congrArg (Units.map cyclotomicClosure.subtype.toMonoidHom)
          (ratio_pow_eq_one K hK t ht σ) |>.trans (map_one _)))

omit [Finite G] in
@[simp] theorem line_generator (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    line hg K hK t ht σ g = complexRatio t σ.val :=
  monoidHomOfForallMemZpowers_apply_gen hg _

omit [Finite G] in
theorem line_unique (σ : (IntermediateField.restrict hK).fixingSubgroup)
    (ℓ : G →* ℂˣ) (hℓ : ℓ g = complexRatio t σ.val) : ℓ = line hg K hK t ht σ := by
  apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
  rw [line_generator]
  exact hℓ

theorem closure_line_generator (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    LinearCharacterGalois.closure (line hg K hK t ht σ) g = ratio t σ.val := by
  apply Units.ext
  apply Subtype.ext
  simp only [LinearCharacterGalois.closure_coe, line_generator]
  rfl

theorem line_mul (σ τ : (IntermediateField.restrict hK).fixingSubgroup) :
    line hg K hK t ht (σ * τ) = line hg K hK t ht σ *
      LinearCharacterGalois.coefficient σ.val (line hg K hK t ht τ) := by
  apply (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr
  apply Units.ext
  simp only [MonoidHom.mul_apply, Units.val_mul, LinearCharacterGalois.coefficient_coe,
    line_generator, closure_line_generator]
  exact congrArg (fun u : cyclotomicClosureˣ => ((u : cyclotomicClosure) : ℂ))
    (ratio_mul t σ.val τ.val)

end Feit.CyclotomicKummerCocycle
