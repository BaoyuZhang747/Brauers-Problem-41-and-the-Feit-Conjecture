import Feit.BKNTOrdinaryInertiaR51

/-! The original BKNT factor on the actual ordinary inertia quotient.
Normal equivariance forces trivial factors when either entry is normal;
the cocycle identity then proves coset constancy. The quotient factor is
constructed from representatives with its inflation equality proved.
Its values are unchanged original roots of unity. -/

noncomputable section
namespace Feit.BKNTQuotientFactorR51
open BKNT BKNTOrdinaryInertiaR51

section Descent
variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal] (f : NormalizedCentralCocycle A Z)
  (hl : ∀ n : N, ∀ g : A, f n.val g = 1)
  (hr : ∀ g : A, ∀ n : N, f g n.val = 1)

include hl in
theorem first_normal (n : N) (g h : A) : f (n.val * g) h = f g h := by
  have he := f.cocycle n.val g h
  rw [hl n g, hl n (g * h), one_mul, mul_one] at he
  exact he

include hl hr in
theorem second_normal (g : A) (n : N) (h : A) : f g (n.val * h) = f g h := by
  have he := f.cocycle g n.val h
  rw [hr g n, hl n h, one_mul, one_mul] at he
  let n' : N := ⟨g * n.val * g⁻¹, (inferInstance : N.Normal).conj_mem n.val n.property g⟩
  have hn : g * n.val = n'.val * g := by dsimp [n']; group
  rw [hn, first_normal N f hl n' g h] at he
  exact he.symm

include hl hr in
theorem value_eq_of_quotient_eq (g g' h h' : A)
    (hg : QuotientGroup.mk' N g = QuotientGroup.mk' N g')
    (hh : QuotientGroup.mk' N h = QuotientGroup.mk' N h') : f g h = f g' h' := by
  have hgn : g / g' ∈ N := QuotientGroup.eq_iff_div_mem.mp hg
  have hhn : h / h' ∈ N := QuotientGroup.eq_iff_div_mem.mp hh
  have eg : g = (⟨g / g', hgn⟩ : N).val * g' := by simp
  have eh : h = (⟨h / h', hhn⟩ : N).val * h' := by simp
  calc
    f g h = f ((⟨g / g', hgn⟩ : N).val * g')
        ((⟨h / h', hhn⟩ : N).val * h') := by rw [← eg, ← eh]
    _ = f g' h' := by rw [first_normal N f hl, second_normal N f hl hr]

def representative (q : A ⧸ N) : A := Classical.choose (QuotientGroup.mk'_surjective N q)

theorem representative_spec (q : A ⧸ N) : QuotientGroup.mk' N (representative N q) = q :=
  Classical.choose_spec (QuotientGroup.mk'_surjective N q)

def quotientValue (q r : A ⧸ N) : Z := f (representative N q) (representative N r)

include hl hr in
theorem quotientValue_apply (g h : A) :
    quotientValue N f (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) = f g h :=
  value_eq_of_quotient_eq N f hl hr _ _ _ _
    (representative_spec N (QuotientGroup.mk' N g))
    (representative_spec N (QuotientGroup.mk' N h))

def quotientFactor : NormalizedCentralCocycle (A ⧸ N) Z where
  toFun := quotientValue N f
  one_left q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_one (QuotientGroup.mk' N), quotientValue_apply N f hl hr]
    exact f.one_left g
  one_right q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [← map_one (QuotientGroup.mk' N), quotientValue_apply N f hl hr]
    exact f.one_right g
  cocycle q r s := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N r
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N s
    simp only [← map_mul, quotientValue_apply N f hl hr]
    exact f.cocycle g h k

end Descent

section Original
variable {G : Type*} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}
  (P : AssociatedProjective N θ)

abbrev normal : Subgroup (inertia N θ) := N.subgroupOf (inertia N θ)

theorem original_factor_normal_left (n : normal (N := N) (θ := θ))
    (g : inertia N θ) : normalizedFactor P n.val g = 1 := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  have he := P.multiplication n.val.val g.val
    ((mem_inertia_iff N θ n.val.val).mp n.val.property)
    ((mem_inertia_iff N θ g.val).mp g.property)
  rw [← Units.val_mul, ← P.normal_left g.val
    ((mem_inertia_iff N θ g.val).mp g.property) ⟨n.val.val, n.property⟩] at he
  apply Units.ext
  exact ProjectiveIntertwiners.scalar_eq_of_smul_unit_eq
    (P.matrix (n.val.val * g.val)) (by simpa only [normalizedFactor, factor, Units.val_one, one_smul] using he.symm)

theorem original_factor_normal_right (g : inertia N θ)
    (n : normal (N := N) (θ := θ)) : normalizedFactor P g n.val = 1 := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  have he := P.multiplication g.val n.val.val
    ((mem_inertia_iff N θ g.val).mp g.property)
    ((mem_inertia_iff N θ n.val.val).mp n.val.property)
  rw [← Units.val_mul, ← P.normal_right g.val
    ((mem_inertia_iff N θ g.val).mp g.property) ⟨n.val.val, n.property⟩] at he
  apply Units.ext
  exact ProjectiveIntertwiners.scalar_eq_of_smul_unit_eq
    (P.matrix (g.val * n.val.val)) (by simpa only [normalizedFactor, factor, Units.val_one, one_smul] using he.symm)

def originalQuotientFactor :
    NormalizedCentralCocycle ((inertia N θ) ⧸ normal (N := N) (θ := θ)) cyclotomicClosureˣ :=
  quotientFactor normal (normalizedFactor P)
    (original_factor_normal_left P) (original_factor_normal_right P)

theorem originalQuotientFactor_apply (g h : inertia N θ) :
    originalQuotientFactor P (QuotientGroup.mk' normal g) (QuotientGroup.mk' normal h) =
      P.factor g.val h.val :=
  quotientValue_apply normal (normalizedFactor P)
    (original_factor_normal_left P) (original_factor_normal_right P) g h

theorem originalQuotientFactor_root
    (q r : (inertia N θ) ⧸ normal (N := N) (θ := θ)) :
    ∃ n : ℕ, 0 < n ∧ originalQuotientFactor P q r ^ n = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective normal q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective normal r
  rw [originalQuotientFactor_apply]
  exact P.factor_root g.val h.val ((mem_inertia_iff N θ g.val).mp g.property)
    ((mem_inertia_iff N θ h.val).mp h.property)

end Original
end Feit.BKNTQuotientFactorR51

run_cmd do
  for n in [``Feit.BKNTQuotientFactorR51.first_normal,
      ``Feit.BKNTQuotientFactorR51.second_normal,
      ``Feit.BKNTQuotientFactorR51.value_eq_of_quotient_eq,
      ``Feit.BKNTQuotientFactorR51.representative_spec,
      ``Feit.BKNTQuotientFactorR51.quotientValue_apply,
      ``Feit.BKNTQuotientFactorR51.original_factor_normal_left,
      ``Feit.BKNTQuotientFactorR51.original_factor_normal_right,
      ``Feit.BKNTQuotientFactorR51.originalQuotientFactor_apply,
      ``Feit.BKNTQuotientFactorR51.originalQuotientFactor_root] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
