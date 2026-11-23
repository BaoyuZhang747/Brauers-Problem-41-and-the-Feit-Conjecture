import Feit.G2IsolatedRationalInversionR30
import Feit.E8SplitPrimeCuspidalTypesR48

/-! Initial original E8 inverted-split reductions. Rational conjugacy uses
only the retained transporter theorem on the SAME connected centralizer.
The finite case split reuses the already checked affine-node component list;
the only new numerical data are the printed highest-root coefficients.
Actual E8 root datum, isolated-class interpretation and connected-centralizer
Lang surjectivity are precise published inputs, not outcomes of this file. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalInitialReductionR50
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open E8SplitPrimeCuspidalTypesR48

local instance conjugationMulAction {D : Type*} [Group D] :
    MulAction (ConjAct D) D :=
  (ConjAct.instMulDistribMulAction : MulDistribMulAction (ConjAct D) D).toMulAction

/-- Geometric conjugacy of the SAME two rational parameters descends by
Lang on the original centralizer. No finite conjugator is an input. -/
theorem original_rational_conjugacy {D : Type*} [Group D]
    (F : MulAut D) (s t : fixedSubgroup F)
    (x : D) (hx : x * (s : D) * x⁻¹ = (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius F s))) :
    ∃ u : fixedSubgroup F, u * s * u⁻¹ = t := by
  have hx' : ConjAct.toConjAct x • (s : D) = (t : D) := by
    simpa only [ConjAct.toConjAct_smul] using hx
  obtain ⟨u,hu⟩ := @exists_fixed_transporter
    (ConjAct D) _ D (conjugationMulAction (D := D))
    (conjugationAut F) F.toEquiv (conjugation_compatible F)
    (s : D) s.property (t : D) t.property (ConjAct.toConjAct x) hx' hLang
  have hfixed : F (ConjAct.ofConjAct (u : ConjAct D)) =
      ConjAct.ofConjAct (u : ConjAct D) :=
    congrArg ConjAct.ofConjAct u.property
  refine ⟨⟨ConjAct.ofConjAct (u : ConjAct D),hfixed⟩,Subtype.ext ?_⟩
  change ConjAct.ofConjAct (u : ConjAct D) * (s : D) *
    (ConjAct.ofConjAct (u : ConjAct D))⁻¹ = (t : D)
  simpa only [ConjAct.smul_def] using hu

/-- The order labels are the eight printed highest-root coefficients. -/
def nodeOrder : NonidentityNode → ℕ
  | .one => 2 | .two => 3 | .three => 4 | .four => 6
  | .five => 5 | .six => 4 | .seven => 3 | .eight => 2

def AllA (cs : List Component) : Prop :=
  cs = [.a8] ∨ cs = [.a7,.a1] ∨ cs = [.a5,.a2,.a1] ∨ cs = [.a4,.a4]

/-- Filter the SAME actual isolated class by its original order. -/
theorem original_six_types (n : NonidentityNode) (m : ℕ)
    (horder : nodeOrder n = m) (hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) :
    AllA (nonidentityComponents n) ∨
      nonidentityComponents n = [.e6,.a2] ∨
      nonidentityComponents n = [.d5,.a3] := by
  cases n <;> simp_all [nodeOrder,nonidentityComponents,AllA] <;> omega

set_option pp.maxSteps 20000 in
#check original_rational_conjugacy
#check nodeOrder
#check AllA
#check original_six_types
end Feit.E8InvertedOriginalInitialReductionR50
