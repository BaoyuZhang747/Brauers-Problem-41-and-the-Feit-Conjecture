import Feit.E6OriginalCoverSeriesCensusR46

/-! The missing explicit central-scalar inference in E6 involution Step1.
GM2.2.20 gives the actual DL constituent's central scalar, and torus
duality GM2.5.7/2.5.15 gives its square1. The covering centre has exponent
dividing3. Hence ALL characters of the involution series are centre-trivial,
so the source identification of the centre-trivial subset is the complete
series identification needed by the covering census. No centre-triviality
or whole-series image equality is supplied as an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6CoverInvolutionCentralScalarR46

variable {N : Type} [Group N]

/-- The character-theoretic meaning of triviality on the centre. -/
def CentreTrivial (chi : Irr N) : Prop :=
  ∀ z : Subgroup.center N, chi (z : N) = chi 1

/-- Actual torus central restriction: order2 meets centre exponent3. -/
theorem scalar_trivial (kappa : Subgroup.center N →* ℂˣ)
    (hquadratic : kappa ^ 2 = 1)
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1) :
    ∀ z : Subgroup.center N, kappa z = 1 := by
  intro z
  have htwo : kappa z ^ 2 = 1 := by
    have h := congrArg (fun f : Subgroup.center N →* ℂˣ => f z) hquadratic
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using h
  have hthree : kappa z ^ 3 = 1 := by rw [← map_pow, hcentre, map_one]
  calc
    kappa z = kappa z ^ 2 * kappa z := by rw [htwo, one_mul]
    _ = kappa z ^ 3 := (pow_succ (kappa z) 2).symm
    _ = 1 := hthree

/-- Each source witness is a torus scalar of order dividing2, with the
actual DL central-value equation, not a supplied triviality conclusion. -/
theorem original_series_centre_trivial (coveringSeries : Set (Irr N))
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
    (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
      kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
        chi (z : N) = (kappa z : ℂ) * chi 1) :
    ∀ chi ∈ coveringSeries, CentreTrivial chi := by
  intro chi hchi
  obtain ⟨kappa,hquadratic,htrace⟩ := hDL chi hchi
  intro z
  rw [htrace, scalar_trivial kappa hquadratic hcentre z]
  simp only [Units.val_one, one_mul]

/-- The manuscript's centre-trivial subset dictionary now gives the whole
covering series. All maps and characters remain the original ones. -/
theorem original_series_eq_range {Label : Type*}
    (coveringSeries : Set (Irr N)) (coverMap : Label → Irr N)
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
    (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
      kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
        chi (z : N) = (kappa z : ℂ) * chi 1)
    (hsource : Set.range coverMap = {chi | chi ∈ coveringSeries ∧ CentreTrivial chi}) :
    coveringSeries = Set.range coverMap := by
  rw [hsource]
  ext chi
  exact ⟨fun h => ⟨h, original_series_centre_trivial coveringSeries hcentre hDL chi h⟩,
    fun h => h.1⟩

/-- Count on the actual series from the checked restriction/pullback map;
no count for the covering series or whole-series identification is assumed. -/
theorem original_series_card_and_centre {Label : Type*}
    (coveringSeries : Set (Irr N)) (coverMap : Label → Irr N)
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
    (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
      kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
        chi (z : N) = (kappa z : ℂ) * chi 1)
    (hsource : Set.range coverMap = {chi | chi ∈ coveringSeries ∧ CentreTrivial chi})
    (hmap : Function.Injective coverMap) (hlabel : Nat.card Label = 22) :
    Nat.card coveringSeries = 22 ∧ ∀ chi ∈ coveringSeries, CentreTrivial chi := by
  refine ⟨?_, original_series_centre_trivial coveringSeries hcentre hDL⟩
  rw [original_series_eq_range coveringSeries coverMap hcentre hDL hsource]
  exact (Nat.card_congr (Equiv.ofInjective coverMap hmap)).symm.trans hlabel

end Feit.E6CoverInvolutionCentralScalarR46
