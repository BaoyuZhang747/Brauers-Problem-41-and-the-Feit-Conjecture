import Feit.CenteredLinearGraphFiltrationR3

/-! A determinant-one representative of the graph action that fixes the
literal centered datum and preserves every actual weighted unipotent
subgroup. For lengths a,a-1,...,1, all degree and determinant prerequisites
are derived from a>0. This is a linear matrix statement, not a unitary one. -/

noncomputable section
namespace Feit.CenteredSpecialLinearGraphR3
open CenteredJordanSumR2 GradedMatrixDatumActionR3 GradedMatrixDatumGraphR3
open CenteredUnitaryDatumCorrectionR3 CenteredLinearGraphDatumR3
open CenteredLinearGraphFiltrationR3 CenteredCentralizerDeterminantR3
open WeightedUnipotentSubgroupsR2

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ)

theorem stabilizer_conjugation_mem_iff (a : ℤ) (ha : 0 < a)
    (s : MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths))
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    s.val * u * s.val⁻¹ ∈ unitSubgroup K (weights lengths) a ha ↔
      u ∈ unitSubgroup K (weights lengths) a ha := by
  constructor
  · intro h
    have hi := stabilizer_conjugation_mem K lengths a ha s⁻¹ _ h
    have he : (s⁻¹).val * (s.val * u * s.val⁻¹) * (s⁻¹).val⁻¹ = u := by
      change s.val⁻¹ * (s.val * u * s.val⁻¹) * (s.val⁻¹)⁻¹ = u
      group
    rwa [he] at hi
  · exact stabilizer_conjugation_mem K lengths a ha s u

/-- A single actual determinant-one conjugator fixes the source graph
datum and transports all its positive weighted unipotent subgroups. -/
theorem exists_special_graph_conjugator (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (s₀ : S) (h₀ : lengths s₀ = 1) :
    ∃ g : (Matrix (Index lengths) (Index lengths) K)ˣ,
      g.val.det = 1 ∧ g • graph (sourceDatum K lengths) = sourceDatum K lengths ∧
      ∀ (a : ℤ) (ha : 0 < a) (u : (Matrix (Index lengths) (Index lengths) K)ˣ),
        g * MatrixGraphFrobeniusR3.inverseTranspose u * g⁻¹ ∈
            unitSubgroup K (weights lengths) a ha ↔
          u ∈ unitSubgroup K (weights lengths) a ha := by
  let r := CenteredGraphConjugacyR3.graphUnit (K := K) lengths
  obtain ⟨s, hd, hs⟩ := StabilizerDeterminantCorrectionR3.exists_correction_of_surjective
    (unitDet (K := K) lengths) (sourceDatum K lengths)
    (source_stabilizer_determinant_surjective K lengths hl hp s₀ h₀) r⁻¹
  let g := (r⁻¹ * s.val)⁻¹
  refine ⟨g, ?_, ?_, ?_⟩
  · have he : unitDet lengths g = 1 := by
      change unitDet lengths ((r⁻¹ * s.val)⁻¹) = 1
      rw [map_inv, hd, inv_one]
    exact congrArg (fun x : Kˣ => (x : K)) he
  · have ht : (r⁻¹ * s.val) • sourceDatum K lengths = graph (sourceDatum K lengths) :=
      hs.trans (graphUnit_inv_smul_sourceDatum K lengths)
    calc
      _ = g • ((r⁻¹ * s.val) • sourceDatum K lengths) := congrArg (g • ·) ht.symm
      _ = _ := inv_smul_smul _ _
  · intro a ha u
    have he : g * MatrixGraphFrobeniusR3.inverseTranspose u * g⁻¹ =
        s.val⁻¹ * graphAutomorphism K lengths u * s.val := by
      rw [graphAutomorphism_apply]
      change (r⁻¹ * s.val)⁻¹ * MatrixGraphFrobeniusR3.inverseTranspose u *
        ((r⁻¹ * s.val)⁻¹)⁻¹ = s.val⁻¹ * (r * MatrixGraphFrobeniusR3.inverseTranspose u * r⁻¹) * s.val
      group
    rw [he]
    have hh := stabilizer_conjugation_mem_iff K lengths a ha s⁻¹ (graphAutomorphism K lengths u)
    change s.val⁻¹ * graphAutomorphism K lengths u * (s.val⁻¹)⁻¹ ∈ _ ↔ _ at hh
    simpa only [inv_inv] using hh.trans (graphAutomorphism_mem_iff K lengths a ha u)

/-- The exact unipotent staircase a,a-1,...,1 supplies injectivity,
positive lengths and its length-one block, rather than assuming them. -/
theorem exists_unipotent_staircase_graph_conjugator (a : ℕ) (ha : 0 < a) :
    ∃ g : (Matrix (Index (fun i : Fin a => a - i.val))
        (Index (fun i : Fin a => a - i.val)) K)ˣ,
      g.val.det = 1 ∧
      g • graph (sourceDatum K (fun i : Fin a => a - i.val)) =
        sourceDatum K (fun i : Fin a => a - i.val) ∧
      ∀ (b : ℤ) (hb : 0 < b)
        (u : (Matrix (Index (fun i : Fin a => a - i.val))
          (Index (fun i : Fin a => a - i.val)) K)ˣ),
        g * MatrixGraphFrobeniusR3.inverseTranspose u * g⁻¹ ∈
            unitSubgroup K (weights (fun i : Fin a => a - i.val)) b hb ↔
          u ∈ unitSubgroup K (weights (fun i : Fin a => a - i.val)) b hb := by
  refine exists_special_graph_conjugator K (fun i : Fin a => a - i.val)
    ?_ ?_ ⟨a - 1, by omega⟩ ?_
  · intro i j h
    change a - i.val = a - j.val at h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i
    exact Nat.sub_pos_of_lt i.isLt
  · change a - (a - 1) = 1
    omega

end Feit.CenteredSpecialLinearGraphR3
