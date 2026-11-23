import Feit.E6ProperLeviActualKernelMatchedR43

/-! E6 O8, e6_proper_levi.tex:417--438. The actual kernel has regular
Levi coordinates and graph coordinates. Construct its scheme action from
these two actions, restrict it to the same parabolic radical, and derive
triviality on the original scalar subgroup. There is no prescribed action
of the whole field quotient on the algebraic group. Graph maps are used
only on the actual graph subgroup; no new lower character is chosen. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6ProperLeviO8KernelActionR43

variable {V E H : Type*} [Group V] [Group E] [Group H]
  (rho : E →* MulAut V) (Gamma : Subgroup E)
  (coord : H →* V ⋊[rho] E) (hright : ∀ h : H, (coord h).right ∈ Gamma)

/-- The actual kernel's right coordinate lands in the graph subgroup. -/
def kernelCoordinates : H →* V ⋊[rho.comp Gamma.subtype] Gamma where
  toFun h := ⟨(coord h).left, ⟨(coord h).right, hright h⟩⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change (coord 1).left = 1
      rw [map_one]
      rfl
    · apply Subtype.ext
      change (coord 1).right = 1
      rw [map_one]
      rfl
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change (coord (a * b)).left = (coord a).left * rho (coord a).right (coord b).left
      rw [map_mul]
      rfl
    · apply Subtype.ext
      change (coord (a * b)).right = (coord a).right * (coord b).right
      rw [map_mul]
      rfl

variable (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (I : V →* Aut G) (graph : Gamma →* Aut G)
  (hcompat : ∀ g : Gamma, I.comp (rho g.val).toMonoidHom =
    (MulAut.conj (graph g)).toMonoidHom.comp I)

/-- The original kernel action, constructed by the semidirect universal property. -/
def kernelAction : H →* Aut G :=
  (SemidirectProduct.lift I graph hcompat).comp (kernelCoordinates rho Gamma coord hright)

@[simp] theorem kernelAction_apply (h : H) :
    kernelAction rho Gamma coord hright k G I graph hcompat h =
      I (coord h).left * graph ⟨(coord h).right, hright h⟩ := rfl

/-- Extend graph endomorphisms as a function for the skew interface.
Only graph-subgroup values are used by the kernel action. -/
def graphEnd (e : E) : End G := by
  classical
  exact if he : e ∈ Gamma then (graph ⟨e, he⟩).hom else 1

@[simp] theorem graphEnd_of_mem (e : E) (he : e ∈ Gamma) :
    graphEnd Gamma k G graph e = (graph ⟨e, he⟩).hom := by
  simp only [graphEnd, dif_pos he]

theorem kernel_dictionary (h : H) :
    (kernelAction rho Gamma coord hright k G I graph hcompat h).hom =
      ((Aut.toEnd G).comp I) (coord h).left * graphEnd Gamma k G graph (coord h).right := by
  rw [graphEnd_of_mem _ _ _ _ _ (hright h)]
  rfl

include hcompat in
/-- The actual graph conjugation identity supplies the hgraph of O8. -/
theorem graph_naturality (g : Gamma) (v : V) :
    (graphEnd Gamma k G graph g.val) * ((Aut.toEnd G).comp I) v =
      ((Aut.toEnd G).comp I) (rho g.val v) * graphEnd Gamma k G graph g.val := by
  have h := congrArg (fun f : V →* Aut G => f v) (hcompat g)
  change I (rho g.val v) = graph g * I v * (graph g)⁻¹ at h
  have he : graph g * I v = I (rho g.val v) * graph g := by
    rw [h]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hm := congrArg (Aut.toEnd G) he
  rw [graphEnd_of_mem _ _ _ _ _ g.property]
  change (Aut.toEnd G) (graph g) * (Aut.toEnd G) (I v) = (Aut.toEnd G) (I (rho g.val v)) * (Aut.toEnd G) (graph g)
  simpa only [map_mul] using hm

variable {U : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) [Mono i]
  (L : Subgroup V) (hleft : ∀ h : H, (coord h).left ∈ L)
  (leviRadical : L → Aut U) (graphRadical : Gamma → Aut U)
  (hLevi : ∀ l : L, i ≫ (I l.val).hom = (leviRadical l).hom ≫ i)
  (hGraph : ∀ g : Gamma, i ≫ (graph g).hom = (graphRadical g).hom ≫ i)

include hleft hLevi hGraph in
/-- Inner Levi and graph preservation of the chosen radical imply
preservation by every element of the ACTUAL kernel. -/
theorem kernel_preserves_radical (h : H) :
    kernelAction rho Gamma coord hright k G I graph hcompat h ∈
      SchemeAutomorphismNormalizerR8.normalizer i := by
  rw [kernelAction_apply]
  change ∃ b : Aut U, i ≫ (I (coord h).left * graph ⟨(coord h).right, hright h⟩).hom = b.hom ≫ i
  refine ⟨leviRadical ⟨(coord h).left, hleft h⟩ * graphRadical ⟨(coord h).right, hright h⟩, ?_⟩
  change i ≫ ((graph ⟨(coord h).right, hright h⟩).hom ≫ (I (coord h).left).hom) =
    ((graphRadical ⟨(coord h).right, hright h⟩).hom ≫ (leviRadical ⟨(coord h).left, hleft h⟩).hom) ≫ i
  rw [← Category.assoc, hGraph, Category.assoc, hLevi ⟨(coord h).left, hleft h⟩, ← Category.assoc]

/-- Radical restrictions are coherent by monic uniqueness, not by a new
compatibility premise on chosen restrictions. -/
def radicalAction : H →* Aut U :=
  SchemeAutomorphismRestrictionR8.action i
    (kernelAction rho Gamma coord hright k G I graph hcompat)
    (kernel_preserves_radical rho Gamma coord hright k G I graph hcompat
      i L hleft leviRadical graphRadical hLevi hGraph)

theorem radical_square (h : H) :
    i ≫ (kernelAction rho Gamma coord hright k G I graph hcompat h).hom =
      (radicalAction rho Gamma coord hright k G I graph hcompat
        i L hleft leviRadical graphRadical hLevi hGraph h).hom ≫ i :=
  SchemeAutomorphismRestrictionR8.action_square i
    (kernelAction rho Gamma coord hright k G I graph hcompat)
    (kernel_preserves_radical rho Gamma coord hright k G I graph hcompat
      i L hleft leviRadical graphRadical hLevi hGraph) h

/-- Original scalar elements have trivial graph coordinate and trivial
regular conjugation. Their full scheme action is therefore the identity. -/
theorem scalar_action (h : H) (hgraph : (coord h).right = 1)
    (hscalar : I (coord h).left = 1) :
    kernelAction rho Gamma coord hright k G I graph hcompat h = 1 := by
  have he : (⟨(coord h).right, hright h⟩ : Gamma) = 1 := Subtype.ext hgraph
  rw [kernelAction_apply, hscalar, he, map_one, one_mul]

end Feit.E6ProperLeviO8KernelActionR43
