import Feit.EvenDOriginalCocharacterLeviR49

/-! Construct the original inverse-paired labels from the actual diagonal
torus entries. This removes the label permutation/injectivity/support inputs
from D1(i). Only the standard literal type-D torus/root dictionaries and
finite-index cocharacter realization remain; no spectral block decomposition
or desired proper-Levi conclusion is assumed. Fixed-point properness and the
other clauses of the centralizer lemma are separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalDiagonalLeviR49
open EvenDOriginalCocharacterLeviR49

variable {K I : Type*} [Field K] [Fintype I]

def labels (value : I → Kˣ) : Finset Kˣ := by
  classical
  exact Finset.univ.image value ∪ Finset.univ.image (fun i => (value i)⁻¹)

def Label (value : I → Kˣ) := {x : Kˣ // x∈labels value}

instance (value : I → Kˣ) : Fintype (Label value) := by
  classical
  unfold Label
  infer_instance

theorem inverse_mem (value : I → Kˣ) (x : Kˣ) (hx : x∈labels value) :
    x⁻¹∈labels value := by
  classical
  simp only [labels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx ⊢
  rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inr ⟨i,rfl⟩
  · exact Or.inl ⟨i,(inv_inv _).symm⟩

def inversion (value : I → Kˣ) : Equiv.Perm (Label value) where
  toFun x := ⟨x.val⁻¹,inverse_mem value x.val x.property⟩
  invFun x := ⟨x.val⁻¹,inverse_mem value x.val x.property⟩
  left_inv x := Subtype.ext (inv_inv x.val)
  right_inv x := Subtype.ext (inv_inv x.val)

def coordinate (value : I → Kˣ) (i : I) : Label value := by
  classical
  exact ⟨value i,by simp only [labels,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and];exact Or.inl ⟨i,rfl⟩⟩

theorem original_label_support (value : I → Kˣ) (y : Label value) :
    ∃ i, coordinate value i=y ∨ coordinate value i=inversion value y := by
  classical
  have hy := y.property
  simp only [labels,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hy
  rcases hy with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨i,Or.inl (Subtype.ext hi)⟩
  · refine ⟨i,Or.inr (Subtype.ext ?_)⟩
    change value i=y.val⁻¹
    simpa only [inv_inv] using congrArg (fun x : Kˣ => x⁻¹) hi

theorem original_diagonal_centralizer_is_proper_Levi
    [CharP K 2] [Nontrivial I]
    {G : Type*} [Group G]
    (value : I → Kˣ) (hnontrivial : ∃ i, value i≠1)
    (lattice : AddSubgroup (I → ℤ))
    (hrealize : ∀ w : I → ℤ, ∃ d : ℤ, 0<d ∧ (fun i => d*w i)∈lattice)
    (s : G) (T : Subgroup G) (U : RootPair I → Subgroup G)
    (cocharacterLevi : lattice → Subgroup G)
    (hcentralizer : Subgroup.centralizer ({s} : Set G)=
      generated T U {a | rootValue value a=1})
    (hLeviRoots : ∀ mu : lattice, cocharacterLevi mu=
      generated T U {a | pairing mu.val a=0})
    (hRootMembership : ∀ (mu : lattice) (a : RootPair I),
      U a≤cocharacterLevi mu ↔ pairing mu.val a=0) :
    ∃ mu : lattice,
      Subgroup.centralizer ({s} : Set G)=cocharacterLevi mu ∧
      cocharacterLevi mu≠⊤ := by
  classical
  obtain ⟨i,hi⟩ := hnontrivial
  exact original_centralizer_is_proper_cocharacter_Levi
    (fun y : Label value => y.val) Subtype.val_injective (inversion value)
    (fun _ => rfl) ⟨coordinate value i,hi⟩ (coordinate value)
    (original_label_support value) lattice hrealize s T U cocharacterLevi
    hcentralizer hLeviRoots hRootMembership

#check original_label_support
#check original_diagonal_centralizer_is_proper_Levi
end Feit.EvenDOriginalDiagonalLeviR49
