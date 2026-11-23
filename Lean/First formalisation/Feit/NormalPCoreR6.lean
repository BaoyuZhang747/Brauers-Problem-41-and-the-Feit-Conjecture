import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! The actual largest normal p-subgroup, with transport for parabolic kernels.

The definition and first three proofs are reused from the local B/C companion,
work/benchmark/ModularRep-Lean/packages/ModularRep/ModularRep/PCore.lean:17--45,
SHA256 41a053c2dddae691d2e961a9d05495d16ed322b358a7de1b910284a10efec2b2.
The surjective transport proof is reused from NormalCoreTransport.lean:29--45,
SHA256 7f1b1a4eeb2eaf250366f30859a3c43fea2ec6d25e9b1f6e2e5dd4d463cdfab5.
These minimal proofs are checked locally in Feit, with no external-project
import or assumption. Characteristic and kernel consequences are added here. -/

noncomputable section
namespace Feit.NormalPCoreR6

variable {G H : Type*} [Group G] [Group H]

def pCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {P : Subgroup G | IsPGroup p P ∧ P.Normal}

theorem pCore_isPGroup (p : ℕ) (G : Type*) [Group G] : IsPGroup p (pCore p G) := by
  apply Sylow.sSup_of_normal
  · intro P hP
    exact hP.1
  · intro P hP
    exact hP.2

theorem pCore_normal (p : ℕ) (G : Type*) [Group G] : (pCore p G).Normal := by
  apply Subgroup.sSup_normal
  intro P hP
  exact hP.2

instance pCore_normal_instance (p : ℕ) (G : Type*) [Group G] : (pCore p G).Normal :=
  pCore_normal p G

theorem normal_pSubgroup_le_pCore (p : ℕ) (P : Subgroup G)
    (hP : IsPGroup p P) [P.Normal] : P ≤ pCore p G := by
  apply le_sSup
  exact ⟨hP, inferInstance⟩

theorem pCore_map_le (p : ℕ) (f : G →* H) (hf : Function.Surjective f) :
    (pCore p G).map f ≤ pCore p H := by
  letI : ((pCore p G).map f).Normal := (pCore_normal p G).map f hf
  exact normal_pSubgroup_le_pCore p _ ((pCore_isPGroup p G).map f)

instance pCore_characteristic (p : ℕ) (G : Type*) [Group G] : (pCore p G).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  exact pCore_map_le p e.toMonoidHom e.surjective

theorem pCore_map_surjective_of_ker_isPGroup (p : ℕ) (f : G →* H)
    (hf : Function.Surjective f) (hker : IsPGroup p f.ker) :
    (pCore p G).map f = pCore p H := by
  apply le_antisymm
  · exact pCore_map_le p f hf
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    let R : Subgroup G := (pCore p H).comap f
    letI : R.Normal := (pCore_normal p H).comap f
    have hR : IsPGroup p R := (pCore_isPGroup p H).comap_of_ker_isPGroup f hker
    have hRle : R ≤ pCore p G := normal_pSubgroup_le_pCore p R hR
    exact ⟨x, hRle hy, rfl⟩

theorem pCore_eq_bot_of_all_normal (p : ℕ)
    (h : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥) : pCore p G = ⊥ :=
  h _ (pCore_normal p G) (pCore_isPGroup p G)

theorem pCore_le_ker (p : ℕ) (f : G →* H) (hf : Function.Surjective f)
    (hH : pCore p H = ⊥) : pCore p G ≤ f.ker := by
  have hm := pCore_map_le p f hf
  rw [hH] at hm
  exact (Subgroup.map_le_iff_le_comap.mp hm)

theorem pCore_eq_ker (p : ℕ) (f : G →* H) (hf : Function.Surjective f)
    (hker : IsPGroup p f.ker) (hH : pCore p H = ⊥) : pCore p G = f.ker :=
  le_antisymm (pCore_le_ker p f hf hH) (normal_pSubgroup_le_pCore p f.ker hker)

theorem pCore_normal_subgroup_eq_bot (p : ℕ) (N : Subgroup G) [N.Normal]
    (hG : pCore p G = ⊥) : pCore p N = ⊥ := by
  have hm : (pCore p N).map N.subtype ≤ pCore p G :=
    normal_pSubgroup_le_pCore p _ ((pCore_isPGroup p N).map N.subtype)
  rw [hG] at hm
  exact ((pCore p N).map_eq_bot_iff_of_injective Subtype.val_injective).mp (le_bot_iff.mp hm)

theorem pCore_eq_bot_of_mulEquiv (p : ℕ) (e : G ≃* H) (hH : pCore p H = ⊥) :
    pCore p G = ⊥ := by
  have h := pCore_le_ker p e.toMonoidHom e.surjective hH
  rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective] at h
  exact le_bot_iff.mp h

theorem pCore_prod_eq_bot (p : ℕ) (hG : pCore p G = ⊥) (hH : pCore p H = ⊥) :
    pCore p (G × H) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have h1 := pCore_le_ker p (MonoidHom.fst G H) (fun g => ⟨(g, 1), rfl⟩) hG hx
  have h2 := pCore_le_ker p (MonoidHom.snd G H) (fun h => ⟨(1, h), rfl⟩) hH hx
  exact Prod.ext h1 h2

end Feit.NormalPCoreR6
