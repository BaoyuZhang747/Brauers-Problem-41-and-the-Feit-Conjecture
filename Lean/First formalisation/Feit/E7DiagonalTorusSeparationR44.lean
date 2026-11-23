import Feit.E7DiagonalPrimeLeviR44

/-! The original L0 cap T_delta=1 deduction in e7_field_diagonal.tex166--171.
The diagonal torus centralizes the full embedded prime Levi. Injectivity
then makes each coordinate central in its actual SL factor. The SL3/SL2
centre exponents and the concrete orders 8,3,p force all coordinates to 1.
No disjointness, constructed lower subgroup or central-intersection conclusion
is supplied as an input; no claim about a reduced centre scheme is needed. -/

noncomputable section
namespace Feit.E7DiagonalTorusSeparationR44
open Matrix E7DiagonalPrimeLeviR44

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]

private theorem central_power {n : ℕ} (g : SpecialLinearGroup (Fin n) F)
    (hg : g ∈ Subgroup.center (SpecialLinearGroup (Fin n) F)) : g ^ n = 1 := by
  obtain ⟨r, hr, he⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  have hr' : r ^ n = 1 := by simpa only [Fintype.card_fin] using hr
  apply Subtype.ext
  change (g : Matrix (Fin n) (Fin n) F) ^ n = 1
  rw [← he, ← map_pow, hr', map_one]

private theorem central_cyclic_eq_one {n : ℕ} (g x : SpecialLinearGroup (Fin n) F)
    (hx : x ∈ Subgroup.zpowers g)
    (hz : x ∈ Subgroup.center (SpecialLinearGroup (Fin n) F))
    (hc : (orderOf g).Coprime n) : x = 1 := by
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_mem_zpowers hx)
    (orderOf_dvd_of_pow_eq_one (central_power x hz))

theorem original_lower_disjoint (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) (hd : orderOf d = 8)
    (p : ℕ) [CharP F p] (hodd : Odd p) (T : Subgroup X)
    (hcentral : ∀ t : T, ∀ y : Levi F, Commute (t : X) (iota y)) :
    Disjoint (lower iota basis d) T := by
  apply Subgroup.disjoint_def.mpr
  intro z hz hzT
  obtain ⟨x, rfl⟩ := hz
  have hz' : factorsInclusion basis d x ∈ Subgroup.center (Levi F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hiota
    simpa only [map_mul, embedding, MonoidHom.comp_apply] using
      (hcentral ⟨embedding iota basis d x, hzT⟩ y).eq.symm
  have h1 : (x.1 : SpecialLinearGroup (Fin 3) F) ∈
      Subgroup.center (SpecialLinearGroup (Fin 3) F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact congrArg (fun v : Levi F => v.1)
      (Subgroup.mem_center_iff.mp hz' (y, 1, 1))
  have h2 : (x.2.1 : SpecialLinearGroup (Fin 2) F) ∈
      Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact congrArg (fun v : Levi F => v.2.1)
      (Subgroup.mem_center_iff.mp hz' (1, y, 1))
  have h3 : (x.2.2 : SpecialLinearGroup (Fin 2) F) ∈
      Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact congrArg (fun v : Levi F => v.2.2)
      (Subgroup.mem_center_iff.mp hz' (1, 1, y))
  have hx1 : x.1 = 1 := Subtype.ext (central_cyclic_eq_one _ _ x.1.property h1 (by
    rw [orderOf_injective (normCorrected basis) (normCorrected_injective basis), hd]
    decide))
  have hx2 : x.2.1 = 1 := Subtype.ext (central_cyclic_eq_one _ _ x.2.1.property h2 (by
    rw [FieldPrimeCyclicTwelveMatricesR32.third_order]
    decide))
  have hx3 : x.2.2 = 1 := Subtype.ext (central_cyclic_eq_one _ _ x.2.2.property h3 (by
    rw [rootUnipotent_order p]
    exact hodd.coprime_two_right))
  have hx : x = 1 := Prod.ext hx1 (Prod.ext hx2 hx3)
  rw [hx, map_one]

/-- The same L0 and diagonal torus commute before the Lang conjugation. -/
theorem original_lower_commutes (iota : Levi F →* X)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) (T : Subgroup X)
    (hcentral : ∀ t : T, ∀ y : Levi F, Commute (t : X) (iota y))
    (l : lower iota basis d) (t : T) : Commute (l : X) (t : X) := by
  obtain ⟨x, hx⟩ := l.property
  rw [← hx]
  exact (hcentral t (factorsInclusion basis d x)).symm

end Feit.E7DiagonalTorusSeparationR44
