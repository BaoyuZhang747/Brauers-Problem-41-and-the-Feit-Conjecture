import Feit.EvenDOriginalLeviKernelR45

/-! The positive corrected field map acts on the SAME original lower
kernel. Inner naturality and the actual graph-kernel covariance derive
the full kernel covariance needed by the quotient-skew construction.
The distinguished lower actor is the literal (1,sigma), not an arbitrary
lift. Its actual finite period kills the kernel power; the original
positive scheme root then gives the exact R41 power equation. This uses
no inverse Frobenius and does not assume full-kernel covariance or a
trivial kernel action in advance. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalLeviKernelFieldR45
open AlgebraicSchemeActionR8 GroupSchemeInnerEndR12
open EvenDOriginalLeviKernelR45 E6O8OriginalKernelCoordinatesR44

variable {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (Gamma : Subgroup B) [Gamma.Normal]
  (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
  (e : S →* (base k ⟶ G.X)) (graph : Gamma →* Aut G)
  (hpoint : ∀ (g : Gamma) (s : S), e s ≫ (graph g).hom.hom.hom=e (a g.val s))

local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "K0" => kernel a Gamma L
local notation "Kact" => EvenDOriginalLeviKernelR45.action a M b hab Gamma k G e graph hpoint

def fieldLift (sigma : B) : L := ⟨SemidirectProduct.inr sigma,M.one_mem⟩

private theorem action_hom (z : K0) :
    End.of (Kact z).hom=innerEnd k G (e z.val.val.left) *
      End.of (graph ⟨z.val.val.right,right_mem a Gamma L z⟩).hom := by
  have h := E6O8OriginalKernelActionR44.original_dictionary a Gamma L k G
    (innerAction k G e) graph (graph_inner_compatibility a Gamma k G e graph hpoint) z
  rw [E6ProperLeviO8KernelActionR43.graphEnd_of_mem Gamma k G graph z.val.val.right (right_mem a Gamma L z)] at h
  exact h

/-- Derive the full original kernel covariance from the graph covariance
and the corrected field map on the original normal points. -/
theorem original_field_covariance (sigma : B) (psi : End G)
    (hfield : ∀ s, e s ≫ psi.hom.hom=e (a sigma s))
    (hgraphField : ∀ g : Gamma,
      (graph g).hom ≫ psi=psi ≫ (graph (conjugationAction Gamma sigma g)).hom)
    (z : K0) :
    (Kact z).hom ≫ psi=
      psi ≫ (Kact (conjugationAction K0 (fieldLift a M b hab sigma) z)).hom := by
  let z' : K0 := conjugationAction K0 (fieldLift a M b hab sigma) z
  let g : Gamma := ⟨z.val.val.right,right_mem a Gamma L z⟩
  let g' : Gamma := ⟨z'.val.val.right,right_mem a Gamma L z'⟩
  have hl : z'.val.val.left=a sigma z.val.val.left := by
    change ((SemidirectProduct.inr sigma)*z.val.val*(SemidirectProduct.inr sigma)⁻¹).left=_
    simp only [SemidirectProduct.mul_left,SemidirectProduct.mul_right,
      SemidirectProduct.left_inr,SemidirectProduct.right_inr,
      SemidirectProduct.inv_left,inv_one,map_one,mul_one,one_mul]
  have hg : g'=conjugationAction Gamma sigma g := by
    apply Subtype.ext
    rfl
  have hi : psi*innerEnd k G (e z.val.val.left)=
      innerEnd k G (e (a sigma z.val.val.left))*psi := by
    have h := innerEnd_natural k G psi (e z.val.val.left)
    change psi*innerEnd k G (e z.val.val.left)=
      innerEnd k G (e z.val.val.left ≫ psi.hom.hom)*psi at h
    rwa [hfield] at h
  have hgf : psi*End.of (graph g).hom=End.of (graph g').hom*psi := by
    rw [hg]
    exact hgraphField g
  change psi*End.of (Kact z).hom=End.of (Kact z').hom*psi
  rw [action_hom,action_hom,hl]
  change psi*(innerEnd k G (e z.val.val.left)*End.of (graph g).hom)=
    (innerEnd k G (e (a sigma z.val.val.left))*End.of (graph g').hom)*psi
  rw [← mul_assoc,hi,mul_assoc,hgf,← mul_assoc]

theorem original_kernel_power (sigma : B) (m : ℕ) (hsigma : sigma^m=1)
    (horder : orderOf (QuotientGroup.mk' K0 (fieldLift a M b hab sigma))=m) :
    CyclicQuotientActionExtension.powerElement K0 (fieldLift a M b hab sigma)=1 := by
  have hp : (fieldLift a M b hab sigma)^m=1 := by
    apply Subtype.ext
    change (SemidirectProduct.inr sigma : S ⋊[a] B)^m=1
    rw [← map_pow,hsigma,map_one]
  apply Subtype.ext
  change (fieldLift a M b hab sigma)^
    orderOf (QuotientGroup.mk' K0 (fieldLift a M b hab sigma))=1
  rw [horder,hp]

theorem original_scheme_power (sigma : B) (m : ℕ) (hsigma : sigma^m=1)
    (horder : orderOf (QuotientGroup.mk' K0 (fieldLift a M b hab sigma))=m)
    (psi F : End G) (hroot : psi^m=F) :
    psi^m=F ≫ (Kact (CyclicQuotientActionExtension.powerElement K0
      (fieldLift a M b hab sigma))).hom := by
  rw [original_kernel_power a M b hab Gamma sigma m hsigma horder,map_one]
  change psi^m=F ≫ 𝟙 G
  simpa only [Category.comp_id] using hroot

end Feit.EvenDOriginalLeviKernelFieldR45
