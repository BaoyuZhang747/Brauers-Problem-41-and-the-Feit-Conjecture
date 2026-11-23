import Feit.UniverseCharacterSumR31
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Maschke

/-! Finite trace sum for the same stable canonical components.
The component-label equivalence is an internal composition argument; this
module does not supply a character correspondence or a background inhabitant. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CanonicalIsotypicCharacterSumR31
open Representation

set_option Elab.async false

variable {A V ι : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Fintype ι]

private theorem exists_sum_equiv (T : Representation ℂ A V)
    (W : ι → Subrepresentation T)
    (hind : iSupIndep fun i => (W i).toSubmodule)
    (htop : (⨆ i, (W i).toSubmodule) = ⊤) :
    Nonempty (T.asModule ≃ₗ[MonoidAlgebra ℂ A]
      (∀ i, (W i).toRepresentation.asModule)) := by
  classical
  let inc (i : ι) : IntertwiningMap (W i).toRepresentation T :=
    { toLinearMap := (W i).toSubmodule.subtype
      isIntertwining' := by intro a; ext v; rfl }
  let f : (Π₀ i, (W i).toRepresentation.asModule) →ₗ[MonoidAlgebra ℂ A] T.asModule :=
    DFinsupp.lsum ℂ fun i =>
      IntertwiningMap.equivLinearMapAsModule (W i).toRepresentation T (inc i)
  have hf : Function.Bijective f := by
    change Function.Bijective (DFinsupp.lsum ℂ fun i => (W i).toSubmodule.subtype)
    exact (hind.linearEquiv htop).bijective
  exact ⟨(LinearEquiv.ofBijective f hf).symm.trans
    (DFinsupp.linearEquivFunOnFintype (R := MonoidAlgebra ℂ A))⟩

/-- A genuine label equivalence and the literal canonical membership of each
already stable component determine the total character of the upper action. -/
theorem character_sum_of_component_equiv {G : Type*} [Group G] [Finite G]
    (T : Representation ℂ A V) (j : G →* A)
    (e : ι ≃ isotypicComponents (MonoidAlgebra ℂ G) (Representation.asModule (T.comp j)))
    (W : ι → Subrepresentation T)
    (hW : ∀ i x, x ∈ (W i).toSubmodule ↔
      (Representation.asModuleEquiv (T.comp j)).symm x ∈ (e i).val) :
    T.character = fun a => ∑ i, (W i).toRepresentation.character a := by
  classical
  let rho : Representation ℂ G V := T.comp j
  let p (i : ι) : Submodule (MonoidAlgebra ℂ G) rho.asModule := (e i).val
  have hind0 : iSupIndep
      (fun c : isotypicComponents (MonoidAlgebra ℂ G) rho.asModule => c.val) :=
    (sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _)
  have hindp : iSupIndep p := hind0.comp e.injective
  have htop0 : (⨆ c : isotypicComponents (MonoidAlgebra ℂ G) rho.asModule, c.val) = ⊤ :=
    (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents _ _)
  have htopp : (⨆ i, p i) = ⊤ :=
    (e.surjective.iSup_comp
      (fun c : isotypicComponents (MonoidAlgebra ℂ G) rho.asModule => c.val)).trans htop0
  let q (i : ι) : Submodule ℂ rho.asModule := (p i).restrictScalars ℂ
  have hindq : iSupIndep q := by
    intro i
    simpa only [q, ← Submodule.restrictScalars_iSup,
      Submodule.disjoint_restrictScalars_iff] using hindp i
  have htopq : (⨆ i, q i) = ⊤ := by
    change (⨆ i, (p i).restrictScalars ℂ) = ⊤
    rw [← Submodule.restrictScalars_iSup, htopp]
    rfl
  let o : Submodule ℂ rho.asModule ≃o Submodule ℂ V :=
    Submodule.orderIsoMapComap rho.asModuleEquiv
  have hsub (i : ι) : (W i).toSubmodule = o (q i) := by
    ext x
    rw [Submodule.orderIsoMapComap_apply']
    exact hW i x
  have hfamily : (fun i => (W i).toSubmodule) = o ∘ q := funext hsub
  have hindW : iSupIndep fun i => (W i).toSubmodule := by
    rw [hfamily]
    exact iSupIndep.map_orderIso o hindq
  have htopW : (⨆ i, (W i).toSubmodule) = ⊤ := by
    simp_rw [hsub]
    rw [← o.map_iSup, htopq, o.map_top]
  obtain ⟨E⟩ := exists_sum_equiv T W hindW htopW
  exact UniverseCharacterSumR31.character_sum_of_moduleEquiv T
    (fun i => (W i).toRepresentation) E

end Feit.CanonicalIsotypicCharacterSumR31
