import Feit.MatrixProductStableBlockR30
import Feit.MatrixAutomorphismInnerR30
import Feit.SplitCrossedMatrixNormalizationR30

/-! Select a genuine matrix factor of the split whole crossed algebra.
The fixed original block, its inner implementer and its normalized involution
are all derived; no split-corner or involution conclusion is an input. -/
noncomputable section
namespace Feit.SplitCrossedStableBlockR30
open Feit.StandardMatrixProductCornerR2 Feit.MatrixProductStableBlockR30

variable {K B ι κ : Type*} [Field K] [Ring B] [Algebra K B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (d : κ → Type*) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  [∀ a, Nonempty (d a)]

theorem exists_normalized_block
    (theta : MatrixProduct (K := K) n ≃ₐ[K] MatrixProduct (K := K) n)
    (eta : MatrixProduct (K := K) n →ₐ[K] B) (heta : Function.Injective eta)
    (j : Bˣ) (hj : j ^ 2 = 1)
    (hcross : ∀ x, (j : B) * eta x * j.inv = eta (theta x))
    (hspan : ∀ b : B, ∃ x y, b = eta x + eta y * (j : B))
    (Phi : B ≃ₐ[K] MatrixProduct (K := K) d)
    (i : ι) [Nonempty (n i)]
    (hfixed : theta (Pi.single i (1 : Matrix (n i) (n i) K)) = Pi.single i 1) :
    ∃ J : (Matrix (n i) (n i) K)ˣ, J ^ 2 = 1 ∧
      ∀ M, theta (Pi.single i M) = Pi.single i (J.val * M * J.inv) := by
  let e : MatrixProduct (K := K) n := Pi.single i 1
  have he0 : e ≠ 0 := by
    intro h
    have h1 := congrArg (fun X : MatrixProduct (K := K) n => X i) h
    have : (1 : Matrix (n i) (n i) K) = 0 := by simpa [e] using h1
    exact one_ne_zero this
  have he2 : e * e = e := by
    simpa [e] using single_one_mul n i e
  have hecomm (X : MatrixProduct (K := K) n) : Commute e X := by
    change e * X = X * e
    funext a
    by_cases h : a = i
    · subst a; simp [e]
    · simp [e, h, Ne.symm h]
  have hej : Commute (eta e) (j : B) := by
    have h := congrArg (fun b : B => b * (j : B)) (hcross e)
    have ht : theta e = e := hfixed
    have hm : (j : B) * eta e = eta e * j := by
      simpa only [ht, mul_assoc, Units.inv_val, mul_one] using h
    exact hm.symm
  have heB (b : B) : Commute (eta e) b := by
    obtain ⟨x, y, rfl⟩ := hspan b
    have hx : Commute (eta e) (eta x) := by
      simpa only [map_mul] using! congrArg eta (hecomm x).eq
    have hy : Commute (eta e) (eta y) := by
      simpa only [map_mul] using! congrArg eta (hecomm y).eq
    exact hx.add_right (hy.mul_right hej)
  have hPhi0 : Phi (eta e) ≠ 0 := by
    intro h
    apply he0
    apply heta
    apply Phi.injective
    simpa only [map_zero] using h
  obtain ⟨a, ha⟩ : ∃ a, Phi (eta e) a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hPhi0 (funext h)
  let pi : B →ₐ[K] Matrix (d a) (d a) K :=
    (Pi.evalAlgHom K (fun a => Matrix (d a) (d a) K) a).comp Phi.toAlgHom
  have hpi : Function.Surjective pi := by
    intro M
    refine ⟨Phi.symm (Pi.single a M), ?_⟩
    change Phi (Phi.symm (Pi.single a M)) a = M
    simp
  have hc : pi (eta e) ∈ Set.center (Matrix (d a) (d a) K) := by
    rw [Semigroup.mem_center_iff]
    intro M
    obtain ⟨b, rfl⟩ := hpi M
    simpa only [map_mul] using congrArg pi (heB b).eq.symm
  obtain ⟨u, hu0⟩ := (Matrix.center_eq_range (n := d a) K) ▸ hc
  have hu : pi (eta e) = algebraMap K (Matrix (d a) (d a) K) u := hu0.symm
  have hid : pi (eta e) ^ 2 = pi (eta e) := by
    rw [pow_two, ← map_mul, ← map_mul, he2]
  have hu2 : u ^ 2 = u := by
    apply (algebraMap K (Matrix (d a) (d a) K)).injective
    rw [map_pow, ← hu, hid]
  have hu1 : u = 1 := by
    rcases eq_zero_or_one_of_sq_eq_self hu2 with hz | ho
    · have : pi (eta e) = 0 := by rw [hu, hz, map_zero]
      exact False.elim (ha this)
    · exact ho
  have hpie : pi (eta e) = 1 := by rw [hu, hu1, map_one]
  let etaI : Matrix (n i) (n i) K →ₐ[K] Matrix (d a) (d a) K := {
    toFun := fun M => pi (eta (Pi.single i M))
    map_one' := hpie
    map_zero' := by simp
    map_mul' := fun M N => by rw [single_mul, map_mul, map_mul]
    map_add' := fun M N => by rw [single_add, map_add, map_add]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, single_smul, map_smul, map_smul]
      change r • pi (eta e) = algebraMap K (Matrix (d a) (d a) K) r
      rw [hpie, Algebra.algebraMap_eq_smul_one] }
  have hselected (X : MatrixProduct (K := K) n) : pi (eta X) = etaI (X i) := by
    calc
      pi (eta X) = pi (eta e) * pi (eta X) := by rw [hpie, one_mul]
      _ = pi (eta (e * X)) := by rw [map_mul, map_mul]
      _ = etaI (X i) := by rw [single_one_mul]; rfl
  let jI : (Matrix (d a) (d a) K)ˣ := Units.map pi.toMonoidHom j
  have hjI : jI ^ 2 = 1 := by
    change (Units.map pi.toMonoidHom j) ^ 2 = 1
    rw [← map_pow, hj, map_one]
  let thetaI := blockAutomorphism n i theta hfixed
  have hcrossI (M : Matrix (n i) (n i) K) :
      jI.val * etaI M * jI.inv = etaI (thetaI M) := by
    change pi (j : B) * pi (eta (Pi.single i M)) * pi j.inv =
      pi (eta (Pi.single i (thetaI M)))
    rw [← map_mul, ← map_mul, hcross, blockAutomorphism_single n i theta hfixed]
  have hspanI (M : Matrix (d a) (d a) K) :
      ∃ x y, M = etaI x + etaI y * jI.val := by
    obtain ⟨b, rfl⟩ := hpi M
    obtain ⟨x, y, rfl⟩ := hspan b
    refine ⟨x i, y i, ?_⟩
    rw [map_add, map_mul, hselected, hselected]
    rfl
  obtain ⟨J0, hJ0⟩ := MatrixAutomorphismInnerR30.exists_inner thetaI
  obtain ⟨J, hJ, hconj, _⟩ :=
    SplitCrossedMatrixNormalizationR30.exists_normalized_of_inner thetaI etaI jI hjI
      hcrossI hspanI (AlgHom.id K (Matrix (d a) (d a) K)) Function.surjective_id J0 hJ0
  refine ⟨J, hJ, fun M => ?_⟩
  rw [blockAutomorphism_single n i theta hfixed, hconj M]

end Feit.SplitCrossedStableBlockR30
