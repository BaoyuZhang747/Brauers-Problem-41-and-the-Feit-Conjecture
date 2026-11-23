import Feit.EvenDOriginalGraphCocharacterR49

/-! Original graph branch: the SAME constructed cocharacter has the original
semisimple centralizer as its proper Levi and a graph-stable parabolic.
Reuse the actual zero-root/properness producer and the actual graph-fixed
cocharacter. Only universal cocharacter root dictionaries and parabolic
functoriality are background inputs. Actual rational torus/graph realization,
scheme interpretation and finite-point properness remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalGraphStableLeviR49
open EvenDOriginalCocharacterLeviR49 EvenDOriginalGraphCocharacterR49

theorem original_graph_stable_same_Levi
    {K Y I G : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [DecidableEq I] [Nontrivial I] [Group G]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y)
    (lattice : AddSubgroup (I → ℤ))
    (hrealize : ∀ w : I → ℤ, ∃ d : ℤ, 0<d ∧ (fun i => d*w i)∈lattice)
    (i0 : I) (hi0 : eigenvalue (coordinate i0)=1)
    (s : G) (T : Subgroup G) (U : RootPair I → Subgroup G)
    (cocharacterLevi parabolic : lattice → Subgroup G)
    (hcentralizer : Subgroup.centralizer ({s} : Set G)=
      generated T U {a | rootValue (eigenvalue ∘ coordinate) a=1})
    (hLeviRoots : ∀ mu : lattice, cocharacterLevi mu=
      generated T U {a | pairing mu.val a=0})
    (hRootMembership : ∀ (mu : lattice) (a : RootPair I),
      U a≤cocharacterLevi mu ↔ pairing mu.val a=0)
    (graph : MulAut G) (graphCocharacter : lattice ≃+ lattice)
    (hgraphCoordinates : ∀ mu : lattice,
      (graphCocharacter mu).val=signChange i0 mu.val)
    (hparabolicCovariance : ∀ mu : lattice,
      (parabolic mu).map graph.toMonoidHom=parabolic (graphCocharacter mu)) :
    ∃ mu : lattice, mu.val≠0 ∧
      (∀ i, mu.val i=0 ↔ eigenvalue (coordinate i)=1) ∧
      Subgroup.centralizer ({s} : Set G)=cocharacterLevi mu ∧
      cocharacterLevi mu≠⊤ ∧
      graphCocharacter mu=mu ∧
      (parabolic mu).map graph.toMonoidHom=parabolic mu := by
  obtain ⟨mu,hne,hzero,hroots,hfixed⟩ := original_graph_fixed_cocharacter
    eigenvalue hinj pi hinverse hnontrivial coordinate hsupport lattice hrealize i0 hi0
  have hC : Subgroup.centralizer ({s} : Set G)=cocharacterLevi mu := by
    rw [hcentralizer,hLeviRoots]
    congr 1
    exact Set.ext (fun a => (hroots a).symm)
  have hproper : cocharacterLevi mu≠⊤ := by
    obtain ⟨nu,hnu,hproperNu⟩ := original_centralizer_is_proper_cocharacter_Levi
      eigenvalue hinj pi hinverse hnontrivial coordinate hsupport lattice hrealize
      s T U cocharacterLevi hcentralizer hLeviRoots hRootMembership
    intro htop
    exact hproperNu (hnu.symm.trans (hC.trans htop))
  have hmu : graphCocharacter mu=mu := by
    apply Subtype.ext
    exact (hgraphCoordinates mu).trans hfixed
  refine ⟨mu,hne,hzero,hC,hproper,hmu,?_⟩
  rw [hparabolicCovariance,hmu]

#check original_graph_stable_same_Levi
end Feit.EvenDOriginalGraphStableLeviR49
