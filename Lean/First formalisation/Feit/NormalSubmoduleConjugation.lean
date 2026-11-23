import Mathlib.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Conjugating actual normal-subgroup submodules

Ambient representation operators transport the literal submodules of the
normal restriction. Normality makes each image a normal-group submodule.
The resulting order isomorphisms preserve simplicity and their orbit sum
is an actual ambient subrepresentation. No character functions are used.
-/

noncomputable section
namespace Feit.NormalSubmoduleConjugation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)

/-- The actual normal-restriction module. -/
abbrev NormalModule := Representation.asModule (σ.comp N.subtype)

set_option backward.isDefEq.respectTransparency false in
/-- The image of a normal-group submodule under an ambient group operator. -/
def conjugate (g : G) (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    Submodule (MonoidAlgebra K N) (NormalModule N σ) :=
  (show Subrepresentation (σ.comp N.subtype) from
    { toSubmodule := (Subrepresentation.ofSubmodule' S).toSubmodule.map (σ g)
      apply_mem_toSubmodule n := by
        rintro v ⟨w, hw, rfl⟩
        let n' : N := MulAut.conjNormal g⁻¹ n
        refine ⟨σ (n' : G) w,
          (Subrepresentation.ofSubmodule' S).apply_mem_toSubmodule n' hw, ?_⟩
        change σ g (σ (g⁻¹ * (n : G) * (g⁻¹)⁻¹) w) = σ (n : G) (σ g w)
        simp only [← Module.End.mul_apply, ← map_mul, inv_inv]
        congr 2
        group }).asSubmodule

theorem mem_conjugate (g : G) (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    (v : NormalModule N σ) :
    v ∈ conjugate N σ g S ↔ ∃ w ∈ S, σ g w = v := Iff.rfl

@[simp] theorem conjugate_one (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ 1 S = S := by
  ext v
  rw [mem_conjugate]
  simp only [map_one]
  change (∃ w ∈ S, w = v) ↔ v ∈ S
  simp only [exists_eq_right]

theorem conjugate_mul (g h : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ (g * h) S = conjugate N σ g (conjugate N σ h S) := by
  ext v
  simp only [mem_conjugate, map_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨σ h w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem conjugate_mono (g : G) : Monotone (conjugate N σ g) := by
  intro S T h v hv
  obtain ⟨w, hw, rfl⟩ := (mem_conjugate N σ g S v).mp hv
  exact ⟨w, h hw, rfl⟩

/-- Conjugation is an order isomorphism of the actual normal-submodule lattice. -/
def conjugateOrderIso (g : G) :
    Submodule (MonoidAlgebra K N) (NormalModule N σ) ≃o
      Submodule (MonoidAlgebra K N) (NormalModule N σ) where
  toFun := conjugate N σ g
  invFun := conjugate N σ g⁻¹
  left_inv S := by rw [← conjugate_mul, inv_mul_cancel, conjugate_one]
  right_inv S := by rw [← conjugate_mul, mul_inv_cancel, conjugate_one]
  map_rel_iff' := by
    intro S T
    change conjugate N σ g S ≤ conjugate N σ g T ↔ S ≤ T
    constructor
    · intro h
      have h' := conjugate_mono N σ g⁻¹ h
      simpa only [← conjugate_mul, inv_mul_cancel, conjugate_one] using h'
    · intro h
      exact conjugate_mono N σ g h

theorem conjugate_simple (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    [IsSimpleModule (MonoidAlgebra K N) S] :
    IsSimpleModule (MonoidAlgebra K N) (conjugate N σ g S) := by
  apply isSimpleModule_iff_isAtom.mpr
  exact ((conjugateOrderIso N σ g).isAtom_iff S).mpr
    (isSimpleModule_iff_isAtom.mp inferInstance)

/-- The actual sum of all ambient conjugates of one normal submodule. -/
def orbitSum (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    Submodule (MonoidAlgebra K N) (NormalModule N σ) := ⨆ g : G, conjugate N σ g S

theorem le_orbitSum (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    S ≤ orbitSum N σ S := by
  change S ≤ ⨆ g : G, conjugate N σ g S
  simpa only [conjugate_one] using
    (le_iSup (fun g : G => conjugate N σ g S) 1)

theorem conjugate_orbitSum_le (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ g (orbitSum N σ S) ≤ orbitSum N σ S := by
  change (conjugateOrderIso N σ g) (⨆ h : G, conjugate N σ h S) ≤ _
  rw [map_iSup]
  apply iSup_le
  intro h
  change conjugate N σ g (conjugate N σ h S) ≤ _
  rw [← conjugate_mul]
  exact le_iSup (fun a : G => conjugate N σ a S) (g * h)

set_option backward.isDefEq.respectTransparency false in
/-- The orbit sum is stable under the full ambient representation. -/
def orbitSumRepresentation (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    Subrepresentation σ where
  toSubmodule := (Subrepresentation.ofSubmodule' (orbitSum N σ S)).toSubmodule
  apply_mem_toSubmodule g v hv :=
    conjugate_orbitSum_le N σ g S ⟨v, hv, rfl⟩

/-- In a simple ambient module, any nonzero normal submodule's conjugates span. -/
theorem orbitSum_eq_top [Representation.IsIrreducible σ]
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) (hS : S ≠ ⊥) :
    orbitSum N σ S = ⊤ := by
  have hne : orbitSumRepresentation N σ S ≠ ⊥ := by
    intro heq
    apply hS
    apply bot_unique
    intro v hv
    have hm : v ∈ orbitSumRepresentation N σ S := le_orbitSum N σ S hv
    rw [heq] at hm
    exact hm
  have htop : orbitSumRepresentation N σ S = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left hne
  apply top_unique
  intro v _
  have hv : v ∈ orbitSumRepresentation N σ S := by rw [htop]; trivial
  exact hv

end Feit.NormalSubmoduleConjugation
