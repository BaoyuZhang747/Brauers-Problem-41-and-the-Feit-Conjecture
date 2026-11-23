import Feit.EvenDOriginalFiniteLeviProperR49
import Feit.EvenDOriginalTorusLeviR49

/-! Original D1(i)/D8 join: the SAME original nonidentity semisimple s
constructs a proper cocharacter Levi, and its intersection with the actual
finite fixed-point subgroup S is proper as well. Literal subgroupOf keeps
the algebraic and finite Levi together. The exact root/order dictionaries
and the identification of S with original rational points remain precise
background inputs; no rational lift or graph construction is asserted. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalRationalLeviProperR49
open EvenDOriginalCocharacterLeviR49 EvenDOriginalDiagonalLeviR49

theorem original_same_algebraic_and_finite_Levi_proper
    {K I G : Type*} [Field K] [CharP K 2] [Fintype I] [LinearOrder I]
    [Nontrivial I] [Group G]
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
      U a≤cocharacterLevi mu ↔ pairing mu.val a=0)
    (S : Subgroup G) [Finite S] (q : ℕ) (hq : 1<q)
    (hambient : EvenDOriginalFiniteLeviProperR49.twoPart (Nat.card S)=
      q^Nat.card (EvenDOriginalFiniteLeviProperR49.PositiveRoot I))
    (hfiniteLevi : EvenDOriginalFiniteLeviProperR49.twoPart
      (Nat.card ((Subgroup.centralizer ({s} : Set G)).subgroupOf S))=
      q^Nat.card {a : EvenDOriginalFiniteLeviProperR49.PositiveRoot I //
        EvenDOriginalFiniteLeviProperR49.rootValue (coordinates ⟨s,hs⟩) a=1}) :
    ∃ mu : lattice,
      Subgroup.centralizer ({s} : Set G)=cocharacterLevi mu ∧
      cocharacterLevi mu≠⊤ ∧ (cocharacterLevi mu).subgroupOf S≠⊤ := by
  classical
  obtain ⟨mu,hmu,hproper⟩ :=
    EvenDOriginalTorusLeviR49.original_nonidentity_centralizer_is_proper_Levi
      s T hs hne coordinates lattice hrealize U cocharacterLevi
      hcentralizer hLeviRoots hRootMembership
  let value : I → Kˣ := coordinates ⟨s,hs⟩
  have hnontrivial : ∃ i, value i≠1 := by
    by_contra h
    push_neg at h
    have hc : coordinates ⟨s,hs⟩=1 := funext h
    have ht : (⟨s,hs⟩ : T)=1 := coordinates.injective (hc.trans coordinates.map_one.symm)
    exact hne (congrArg Subtype.val ht)
  obtain ⟨i,hi⟩ := hnontrivial
  have hfinite := (EvenDOriginalFiniteLeviProperR49.original_finite_rational_Levi_proper
    (fun y : Label value => y.val) Subtype.val_injective (inversion value)
    (fun _ => rfl) ⟨coordinate value i,hi⟩ (coordinate value)
    (original_label_support value) ((Subgroup.centralizer ({s} : Set G)).subgroupOf S)
    q hq hambient hfiniteLevi).2
  refine ⟨mu,hmu,hproper,?_⟩
  simpa only [hmu] using hfinite

#check original_same_algebraic_and_finite_Levi_proper
end Feit.EvenDOriginalRationalLeviProperR49
