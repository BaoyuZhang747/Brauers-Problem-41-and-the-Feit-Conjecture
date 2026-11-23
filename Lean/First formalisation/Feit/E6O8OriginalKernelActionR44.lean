import Feit.E6O8OriginalKernelCoordinatesR44

/-! Original E6 O8 application of the kernel-action constructor.
The kernel is the actual H -> E/Gamma kernel. Its regular-Levi and graph
coordinates are derived from the same pair stabilizer P, and the scheme
action, radical restriction, graph covariance and scalar identity all use
these coordinates. Pure graph words need not fix the original chi.
The original choice of Levi/graph-stable parabolic and its two scheme
restriction squares remain explicit; no full kernel action is assumed. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O8OriginalKernelActionR44
open E6O8OriginalKernelCoordinatesR44

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))
  (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)

/-- Scheme action of the literal original kernel. -/
def action : kernel rho Gamma H →* Aut G :=
  E6ProperLeviO8KernelActionR43.kernelAction rho Gamma (coordinates rho Gamma H)
    (right_mem rho Gamma H) k G I graph hcompat

theorem original_dictionary (b : kernel rho Gamma H) :
    (action rho Gamma H k G I graph hcompat b).hom =
      ((Aut.toEnd G).comp I) b.val.val.left *
        E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph b.val.val.right :=
  E6ProperLeviO8KernelActionR43.kernel_dictionary rho Gamma (coordinates rho Gamma H)
    (right_mem rho Gamma H) k G I graph hcompat b

include hcompat in
theorem original_graph_naturality (b : kernel rho Gamma H) (v : V) :
    E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph b.val.val.right *
        ((Aut.toEnd G).comp I) v =
      ((Aut.toEnd G).comp I) (rho b.val.val.right v) *
        E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph b.val.val.right :=
  E6ProperLeviO8KernelActionR43.graph_naturality rho Gamma k G I graph hcompat
    ⟨b.val.val.right, right_mem rho Gamma H b⟩ v

theorem original_field_graph_commutation (F0 : End G)
    (hcomm : ∀ g : Gamma, F0 * (Aut.toEnd G) (graph g) = (Aut.toEnd G) (graph g) * F0)
    (b : kernel rho Gamma H) :
    F0 * E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph b.val.val.right =
      E6ProperLeviO8KernelActionR43.graphEnd Gamma k G graph b.val.val.right * F0 := by
  have hb : b.val.val.right ∈ Gamma := right_mem rho Gamma H b
  rw [E6ProperLeviO8KernelActionR43.graphEnd_of_mem Gamma k G graph b.val.val.right hb]
  exact hcomm ⟨_, right_mem rho Gamma H b⟩

variable (P : Subgroup (V ⋊[rho] E)) (L : Subgroup V) (hHP : H ≤ P)
  (hgraph : ∀ e ∈ Gamma, (SemidirectProduct.inr e : V ⋊[rho] E) ∈ P)
  (hinner : ∀ v : V, (SemidirectProduct.inl v : V ⋊[rho] E) ∈ P → v ∈ L)
  {U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)

/-- The original chosen radical carries an action of the entire kernel. -/
def radicalAction : kernel rho Gamma H →* Aut U :=
  E6ProperLeviO8KernelActionR43.radicalAction rho Gamma (coordinates rho Gamma H)
    (right_mem rho Gamma H) k G I graph hcompat i L
    (left_mem rho Gamma H P L hHP hgraph hinner) leviRadical graphRadical hLevi hGraph

theorem original_radical_square (b : kernel rho Gamma H) :
    i ≫ (action rho Gamma H k G I graph hcompat b).hom =
      (radicalAction rho Gamma H k G I graph hcompat P L hHP hgraph hinner
        i leviRadical graphRadical hLevi hGraph b).hom ≫ i :=
  E6ProperLeviO8KernelActionR43.radical_square rho Gamma (coordinates rho Gamma H)
    (right_mem rho Gamma H) k G I graph hcompat i L
    (left_mem rho Gamma H P L hHP hgraph hinner) leviRadical graphRadical hLevi hGraph b

/-- The same original scalar group lies in the actual kernel and acts trivially. -/
theorem original_scalar_identity (C : Subgroup V)
    (hCH : ∀ c : C, (SemidirectProduct.inl c.val : V ⋊[rho] E) ∈ H)
    (hscalar : ∀ c : C, I c.val = 1) (c : C) :
    action rho Gamma H k G I graph hcompat (scalarInclusion rho Gamma H C hCH c) = 1 :=
  E6ProperLeviO8KernelActionR43.scalar_action rho Gamma (coordinates rho Gamma H)
    (right_mem rho Gamma H) k G I graph hcompat
    (scalarInclusion rho Gamma H C hCH c) rfl (hscalar c)

end Feit.E6O8OriginalKernelActionR44
