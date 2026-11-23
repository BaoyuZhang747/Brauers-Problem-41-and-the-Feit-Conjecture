import Feit.EvenDOriginalDiagonalLeviR49
import Mathlib.Tactic.Push

/-! D1(i) on the SAME original semisimple element in its containing torus.
Faithful literal torus coordinates derive the nonidentity diagonal entry;
all eigenlabels, weights and the proper cocharacter Levi are then built
internally. The coordinates are a point-group equivalence, not an asserted
algebraic inverse to a characteristic-two central isogeny. The specified
lattice still records which coordinates are actual algebraic cocharacters.
Standard maximal-torus/root dictionaries and finite rational properness are
separate source applications; D1(ii),(iii) are not promoted here. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalTorusLeviR49
open EvenDOriginalCocharacterLeviR49

theorem original_nonidentity_centralizer_is_proper_Levi
    {K I G : Type*} [Field K] [CharP K 2] [Fintype I] [Nontrivial I] [Group G]
    (s : G) (T : Subgroup G) (hs : s∈T) (hne : s≠1)
    (coordinates : T ≃* (I → Kˣ))
    (lattice : AddSubgroup (I → ℤ))
    (hrealize : ∀ w : I → ℤ, ∃ d : ℤ, 0<d ∧ (fun i => d*w i)∈lattice)
    (U : RootPair I → Subgroup G) (cocharacterLevi : lattice → Subgroup G)
    (hcentralizer : Subgroup.centralizer ({s} : Set G)=
      generated T U {a | rootValue (coordinates ⟨s,hs⟩) a=1})
    (hLeviRoots : ∀ mu : lattice, cocharacterLevi mu=
      generated T U {a | pairing mu.val a=0})
    (hRootMembership : ∀ (mu : lattice) (a : RootPair I),
      U a≤cocharacterLevi mu ↔ pairing mu.val a=0) :
    ∃ mu : lattice,
      Subgroup.centralizer ({s} : Set G)=cocharacterLevi mu ∧
      cocharacterLevi mu≠⊤ := by
  classical
  have hnontrivial : ∃ i, coordinates ⟨s,hs⟩ i≠1 := by
    by_contra h
    push_neg at h
    have hc : coordinates ⟨s,hs⟩=1 := funext h
    have ht : (⟨s,hs⟩ : T)=1 := coordinates.injective (hc.trans coordinates.map_one.symm)
    exact hne (congrArg Subtype.val ht)
  exact EvenDOriginalDiagonalLeviR49.original_diagonal_centralizer_is_proper_Levi
    (coordinates ⟨s,hs⟩) hnontrivial lattice hrealize s T U cocharacterLevi
    hcentralizer hLeviRoots hRootMembership

#check original_nonidentity_centralizer_is_proper_Levi
end Feit.EvenDOriginalTorusLeviR49
