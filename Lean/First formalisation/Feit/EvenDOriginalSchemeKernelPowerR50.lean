import Feit.EvenDOriginalSchemeRootR50
import Feit.EvenDOriginalQuotientMatchedR46

/-! Feed the SAME selected correction into the retained original kernel
geometry. The original point square gives the finite actor period; its
literal field lift has trivial kernel power. The retained R45 action then
has exactly the scheme-power and normal-point equations required by the
raw skew source. The selected actor coordinate is internal native data;
the original point model, graph action and radical/image data remain
separate. No geometric factory inhabitant or whole conclusion is claimed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalSchemeKernelPowerR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open EvenDOriginalLeviKernelFieldR45 EvenDOriginalLeviKernelIdentitiesR45
open E6O8OriginalKernelCoordinatesR44

theorem original_corrected_kernel_power
    (k : Type) [Field k] [IsAlgClosed k] (G : Grp (Over (Spec (CommRingCat.of k))))
    {S B X : Type} [Group S] [Finite S] [Group B] [Finite B] [Group X]
    (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
    (hab : ∀ z m, (b z m : S) = a z m)
    (Gamma : Subgroup B) [Gamma.Normal] (chosen : B) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' Gamma chosen) = r + 1)
    (l : M) (y : S) (e : S →* X) (he : Function.Injective e)
    (phi : MulAut S) (f : MulAut X)
    (hphi : ∀ v : S, e (phi v) = f (e v))
    (hnorm : CorrectedAutomorphismNormR6.orderedNorm f (e (l : S) * e y) (r + 1) = 1)
    (sigma F : End G) (eta : X →* (base k ⟶ G.X))
    (heta : ∀ x : X, eta (f x) = pointEnd k sigma (eta x))
    (hetaInjective : Function.Injective eta)
    (hbase : sigma ^ (r + 1) = F)
    (hfixed : ∀ v : S, pointEnd k F (eta (e v)) = eta (e v))
    (hactor : a chosen = MulAut.conj ((l : S) * y) * phi)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (graph : Gamma →* Aut G)
    (hpoint : ∀ (g : Gamma) (s : S),
      eta (e s) ≫ (graph g).hom.hom.hom = eta (e (a g.val s))) :
    let points := eta.comp e
    let psi := innerEnd k G (eta (e (l : S) * e y)) * sigma
    let lower := EvenDOriginalAmbientFibreR44.lower a M b hab
    let ker := kernel a Gamma lower
    let lift := fieldLift a M b hab chosen
    chosen ^ (r + 1) = 1 ∧
    CyclicQuotientActionExtension.powerElement ker lift = 1 ∧
    psi ^ (r + 1) = F ≫
      (EvenDOriginalLeviKernelR45.action a M b hab Gamma k G points graph hpoint
        (CyclicQuotientActionExtension.powerElement ker lift)).hom ∧
    ∀ n : EvenDOriginalAmbientFibreR44.normal a,
      normalPoints a k G points n ≫ psi.hom.hom =
        normalPoints a k G points
          (SkewLeviFiberProduct.action (EvenDOriginalAmbientFibreR44.normal a)
            lower lift n) := by
  let points := eta.comp e
  let psi := innerEnd k G (eta (e (l : S) * e y)) * sigma
  obtain ⟨hroot, _, hfinite⟩ :=
    EvenDOriginalSchemeRootR50.original_corrected_scheme_root k G M l y e
      phi f (r + 1) hphi hnorm sigma F eta heta hbase
  have hfield : ∀ s : S, points s ≫ psi.hom.hom = points (a chosen s) := by
    intro s
    change pointEnd k psi (eta (e s)) = eta (e (a chosen s))
    rw [hactor]
    exact hfinite s
  have hp : chosen ^ (r + 1) = 1 :=
    EvenDOriginalQuotientMatchedR46.original_field_period a chosen r k points
      (hetaInjective.comp he) psi F hfield hfixed hroot houter
  have ho := (EvenDOriginalFieldQuotientR46.original_field_order
    a M b hab Gamma chosen).trans horder
  exact ⟨hp, original_kernel_power a M b hab Gamma chosen (r + 1) hp ho,
    original_scheme_power a M b hab Gamma k G points graph hpoint chosen
      (r + 1) hp ho psi F hroot,
    EvenDOriginalQuotientMatchedR46.original_normal_field
      a M b hab chosen k points psi hfield⟩

set_option pp.maxSteps 20000 in
#check original_corrected_kernel_power
end Feit.EvenDOriginalSchemeKernelPowerR50
