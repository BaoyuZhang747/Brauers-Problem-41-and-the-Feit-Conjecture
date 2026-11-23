import Feit.BKNTOrdinaryActorR51
import Feit.ProjectiveTensor
import Feit.CentralCocycleExtension

/-! Restrict the original BKNT projective functions to their actual ordinary
inertia subgroup. Normalized factor laws are derived from the original
matrices; no change of factor or new root-of-unity hypothesis is made. -/

noncomputable section
namespace Feit.BKNTOrdinaryInertiaR51
open BKNT

variable {G : Type*} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (θ : OrdinaryIrreducibleCharacter N)

def inertia : Subgroup G := θ.automorphismStabilizer.comap (conjugationAction N)

theorem mem_inertia_iff (g : G) : g ∈ inertia N θ ↔ Inertia N θ g :=
  (BKNTOrdinaryActorR51.autJointFix_one_iff θ (conjugationAction N g)).symm

theorem normal_le_inertia : N ≤ inertia N θ := by
  intro n hn x
  change θ.character (⟨n, hn⟩ * x * (⟨n, hn⟩ : N)⁻¹) = θ.character x
  exact θ.character_conj x ⟨n, hn⟩

theorem centralizer_le_inertia : Subgroup.centralizer (N : Set G) ≤ inertia N θ := by
  intro g hg
  have hk : conjugationAction N g = 1 := by
    have h : g ∈ (conjugationAction N).ker := by rwa [conjugationAction_ker]
    exact h
  change conjugationAction N g ∈ θ.automorphismStabilizer
  rw [hk]
  exact θ.automorphismStabilizer.one_mem

variable {N θ}

/-- The original N-H factorization restricts to ordinary inertia; membership
of the lower factor is proved from the same upper/lower stabilizer equality. -/
theorem original_product (H : Subgroup G)
    (φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)) (D : GaloisDominance N H θ φ)
    (g : inertia N θ) :
    ∃ n : N, ∃ h : H, Inertia (N.subgroupOf H) φ h ∧ g.val = n.val * h.val := by
  obtain ⟨n, h, he⟩ := D.product g.val
  have hh : h.val ∈ inertia N θ := by
    have hx := (inertia N θ).mul_mem
      ((inertia N θ).inv_mem (normal_le_inertia N θ n.property)) g.property
    have hv : n.val⁻¹ * g.val = h.val := by rw [he, inv_mul_cancel_left]
    rwa [hv] at hx
  exact ⟨n, h, (D.stabilizers h 1).mp ((mem_inertia_iff N θ h.val).mp hh), he⟩

def factor (P : AssociatedProjective N θ) (g h : inertia N θ) : cyclotomicClosureˣ :=
  P.factor g.val h.val

theorem hasMatrixFactor (P : AssociatedProjective N θ) :
    ProjectiveCochains.HasMatrixFactor (factor P)
      (fun g : inertia N θ => (P.matrix g.val : Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure)) := by
  intro g h
  exact P.multiplication g.val h.val ((mem_inertia_iff N θ g.val).mp g.property)
    ((mem_inertia_iff N θ h.val).mp h.property)

theorem factor_normalized (P : AssociatedProjective N θ) :
    ProjectiveCochains.IsNormalized (factor P) := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  exact ProjectiveTensor.isNormalized_of_matrix_factor (factor P)
    (fun g : inertia N θ => P.matrix g.val) (hasMatrixFactor P) P.one

theorem factor_cocycle (P : AssociatedProjective N θ) :
    ProjectiveCochains.IsTwoCocycle (factor P) := by
  letI : Nonempty (Fin P.degree) := ⟨⟨0, P.positive⟩⟩
  exact ProjectiveTensor.isTwoCocycle_of_matrix_factor (factor P)
    (fun g : inertia N θ => P.matrix g.val) (hasMatrixFactor P)

def normalizedFactor (P : AssociatedProjective N θ) :
    NormalizedCentralCocycle (inertia N θ) cyclotomicClosureˣ where
  toFun := factor P
  one_left := (factor_normalized P).1
  one_right := (factor_normalized P).2
  cocycle := factor_cocycle P

theorem normalizedFactor_root (P : AssociatedProjective N θ) (g h : inertia N θ) :
    ∃ n : ℕ, 0 < n ∧ normalizedFactor P g h ^ n = 1 :=
  P.factor_root g.val h.val ((mem_inertia_iff N θ g.val).mp g.property)
    ((mem_inertia_iff N θ h.val).mp h.property)

end Feit.BKNTOrdinaryInertiaR51

run_cmd do
  for n in [``Feit.BKNTOrdinaryInertiaR51.mem_inertia_iff,
      ``Feit.BKNTOrdinaryInertiaR51.normal_le_inertia,
      ``Feit.BKNTOrdinaryInertiaR51.centralizer_le_inertia,
      ``Feit.BKNTOrdinaryInertiaR51.original_product,
      ``Feit.BKNTOrdinaryInertiaR51.hasMatrixFactor,
      ``Feit.BKNTOrdinaryInertiaR51.factor_normalized,
      ``Feit.BKNTOrdinaryInertiaR51.factor_cocycle,
      ``Feit.BKNTOrdinaryInertiaR51.normalizedFactor_root] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
