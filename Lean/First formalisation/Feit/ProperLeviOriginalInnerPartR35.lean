import Feit.CyclicAutomorphismAmbient
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-! The original pair stabilizer has its inner part in the actual rational Levi.
Only the precise dual relative-coset dictionary and rational-series conjugacy
are inputs. The containment is derived, using the same dual parameter and
the inverse-dual conjugation convention. No norm or return is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.ProperLeviOriginalInnerPartR35
open CyclicAutomorphismAmbient

/-- A representative preserving the Levi conjugacy class lies in that Levi. -/
theorem mem_of_inverse_conjugacy {D : Type*} [Group D]
    (M : Subgroup D) (s d : D)
    (hcentralizer : Subgroup.centralizer ({s} : Set D) ≤ M)
    (m : M) (hconj : d⁻¹ * s * d = (m : D)⁻¹ * s * (m : D)) : d ∈ M := by
  have hc : d * (m : D)⁻¹ ∈ Subgroup.centralizer ({s} : Set D) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    calc
      (d * (m : D)⁻¹) * s = d * ((m : D)⁻¹ * s * (m : D)) * (m : D)⁻¹ := by
        group
      _ = d * (d⁻¹ * s * d) * (m : D)⁻¹ := by rw [← hconj]
      _ = s * (d * (m : D)⁻¹) := by group
  have hm := M.mul_mem (hcentralizer hc) m.property
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm

/-- Exact original/dual relative-coset data discharges the inner-part premise. -/
theorem inner_part_contained
    {S D W Wd : Type*} [Group S] [Group D] [Group W] [Group Wd]
    (phi : MulAut S) (L N : Subgroup S) (P : Subgroup (Ambient phi))
    (M Nd : Subgroup D) (s : D)
    (q : N →* W) (qd : Nd →* Wd)
    (e : W → Wd) (he : Function.Injective e) (he_one : e 1 = 1)
    (hq : ∀ z : N, q z = 1 → (z : S) ∈ L)
    (hqd : ∀ d : Nd, (d : D) ∈ M → qd d = 1)
    (hcentralizer : Subgroup.centralizer ({s} : Set D) ≤ M)
    (hpair : ∀ z : S, (SemidirectProduct.inl z : Ambient phi) ∈ P →
      ∃ hz : z ∈ N, ∃ d : Nd, e (q ⟨z, hz⟩) = qd d ∧
        ∃ m : M, (d : D)⁻¹ * s * (d : D) = (m : D)⁻¹ * s * (m : D)) :
    ∀ z : S, (SemidirectProduct.inl z : Ambient phi) ∈ P → z ∈ L := by
  intro z hzP
  obtain ⟨hz, d, hcoset, m, hconj⟩ := hpair z hzP
  have hd : (d : D) ∈ M := mem_of_inverse_conjugacy M s d hcentralizer m hconj
  have htrivial : q ⟨z, hz⟩ = 1 :=
    he (hcoset.trans ((hqd d hd).trans he_one.symm))
  exact hq ⟨z, hz⟩ htrivial

end Feit.ProperLeviOriginalInnerPartR35
