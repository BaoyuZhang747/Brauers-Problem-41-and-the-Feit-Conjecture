import Feit.WeightedStaircaseColourR6

/-! Recover the original uniform/unequal staircase families from literal
weighted support and graph-fixed cosets. This is the finite combinatorial
part of typea_assembly.tex26--61, without the geometric quasi-isolation join. -/

noncomputable section
open scoped Classical
namespace Feit.WeightedStaircaseFamiliesR6
open WeightedScalarStabilizerR6 WeightedGraphSupportClassificationR6
open ScalarGraphFixedCosetsR6 WeightedStaircaseSupportR6 WeightedStaircaseColourR6
open StaircaseYoungDiagramsR2

variable {L : Type*} [Field L]

theorem height_pos {A : YoungDiagram} {a : ℕ} (hA : A.card ≠ 0)
    (ha : A=staircase a) : 0<a := by
  by_contra hn
  have hz : a=0 := by omega
  apply hA
  rw [ha,hz,StaircaseInductionRestrictionR3.staircase_card]
  exact StaircaseDimensionR3.dimension_zero

theorem uniform_family (label : Lˣ → YoungDiagram) (k : ℕ)
    (hH : stabilizer (fun x => (label x).card)=rootsOfUnity k L)
    (lam : Lˣ) (hlam : lam ∈ support (fun x => (label x).card))
    (hstairs : ∀ x ∈ support (fun x => (label x).card), ∃ a, label x=staircase a)
    (horbit : ∀ x ∈ support (fun x => (label x).card),
      lam⁻¹*x ∈ stabilizer (fun y => (label y).card))
    (phi : MulAut Lˣ) (hphi : ∀ x, (label (phi x)).card=(label x).card) :
    ∃ a, 0<a ∧
      label=(fun x => if x ∈ OrdinaryUniformRootCosetR6.coset k lam then staircase a else ⊥) ∧
      OrdinaryUniformRootCosetR6.Stable phi k lam := by
  obtain ⟨a,ha⟩ := hstairs lam hlam
  refine ⟨a,height_pos hlam ha,uniform_label_function label k hH lam hlam hstairs horbit a ha,?_⟩
  have hs := support_eq_coset_of_one_orbit (fun x => (label x).card) hlam horbit
  rw [hH] at hs
  intro x hx
  have hxs : x ∈ support (fun x => (label x).card) := by rw [hs]; exact hx
  have hps : phi x ∈ support (fun x => (label x).card) := by
    change (label (phi x)).card ≠ 0
    rw [hphi]
    exact hxs
  rw [hs] at hps
  exact hps

theorem unequal_family (label : Lˣ → YoungDiagram) (k : ℕ)
    (hH : stabilizer (fun x => (label x).card)=rootsOfUnity k L)
    (z lam mu : Lˣ)
    (hlam : lam ∈ support (fun x => (label x).card))
    (hmu : mu ∈ support (fun x => (label x).card))
    (hnot : mu ∉ OrdinaryUniformRootCosetR6.coset k lam)
    (hgraph : ∀ x ∈ support (fun x => (label x).card),
      graphFixed (stabilizer (fun y => (label y).card)) z x)
    (hstairs : ∀ x ∈ support (fun x => (label x).card), ∃ a, label x=staircase a)
    (phi : MulAut Lˣ) (hphi : ∀ x, (label (phi x)).card=(label x).card) :
    ∃ c : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
      label=FiniteSourceTwoColourTorusR6.scalarColour k c a b ∧
      OrdinaryUniformRootCosetR6.Stable phi k c := by
  let w : Lˣ → ℕ := fun x => (label x).card
  obtain ⟨a,ha⟩ := hstairs lam hlam
  obtain ⟨b,hb⟩ := hstairs mu hmu
  have hne := two_coset_weights_unequal w k hH z lam mu hlam hmu hnot hgraph
  have hab : a ≠ b := by
    intro he
    apply hne
    change (label lam).card=(label mu).card
    rw [ha,hb,he]
  by_cases hba : b<a
  · refine ⟨lam,a,b,height_pos hmu hb,hba,?_,?_⟩
    · exact unequal_label_function label k hH z lam mu hlam hmu hnot hgraph hstairs a b ha hb
    · exact larger_coset_stable w k hH z lam mu hlam hmu hnot hgraph phi hphi
  · have hab' : a<b := by omega
    have hnot' : lam ∉ OrdinaryUniformRootCosetR6.coset k mu := by
      intro hx
      apply hnot
      have hi := (rootsOfUnity k L).inv_mem hx
      simpa [mul_comm] using hi
    refine ⟨mu,b,a,height_pos hlam ha,hab',?_,?_⟩
    · exact unequal_label_function label k hH z mu lam hmu hlam hnot' hgraph hstairs b a hb ha
    · exact larger_coset_stable w k hH z mu lam hmu hlam hnot' hgraph phi hphi

end Feit.WeightedStaircaseFamiliesR6
