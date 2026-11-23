import Feit.E7MixedOriginalNormalRestrictionR49
import Feit.E7MixedOriginalClosureRootsR49

/-! The exact normal character field for the coefficient-valued original
construction. Transport the SAME Q and genuine cover line to complex values,
then apply the already checked normal-restriction theorem with the literal
canonical roots. No new lower character or field bound is assumed. -/
noncomputable section
namespace Feit.E7MixedOriginalNormalCoefficientFieldR49
open CentralCocycleExtension E7MixedOriginalClosureRootsR49 CyclicComplexPairingR3

theorem original_coefficient_normal_field
    {A Z : Type*} [Group A] [CommGroup Z]
    (N : Subgroup A) [N.Normal] (alpha : NormalizedCentralCocycle (A⧸N) Z)
    (iota : Z→*cyclotomicClosureˣ) (Q : A→cyclotomicClosureˣ)
    (Y : Extension N alpha→*cyclotomicClosureˣ)
    (hY : ∀ x, Y x=iota x.scalar*Q x.base)
    (c u d2 : N)
    (hgen : (Subgroup.zpowers c⊔Subgroup.zpowers u)⊔Subgroup.zpowers d2=⊤)
    (B p : ℕ) [NeZero B] [NeZero p] [NeZero (2*(p-1))]
    (hp : 1<p) (hcoprime : B.Coprime p) (heta : 2*(p-1)∣B)
    (hQc : Q c.val=root B) (hQu : Q u.val=root p)
    (hQd : Q d2.val=root (2*(p-1))^2) :
    ∃ line : N→*ℂˣ,
      (∀ n : N, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ)) ∧
      characterField (fun n => (line n : ℂ))=cyclotomicField (B*p) := by
  let toComplex := Units.map cyclotomicClosure.subtype.toMonoidHom
  let QC : A→ℂˣ := fun x => toComplex (Q x)
  let YC := toComplex.comp Y
  have hYC (x : Extension N alpha) :
      YC x=(toComplex.comp iota) x.scalar*QC x.base := by
    change toComplex (Y x)=toComplex (iota x.scalar)*toComplex (Q x.base)
    rw [hY,map_mul]
  have hc : QC c.val=complexRoot B := by
    change toComplex (Q c.val)=complexRoot B
    rw [hQc]
    exact complex_image B
  have hu : QC u.val=complexRoot p := by
    change toComplex (Q u.val)=complexRoot p
    rw [hQu]
    exact complex_image p
  have hd : QC d2.val=complexRoot (2*(p-1))^2 := by
    change toComplex (Q d2.val)=complexRoot (2*(p-1))^2
    rw [hQd,map_pow]
    rw [show toComplex (root (2*(p-1)))=complexRoot (2*(p-1)) from complex_image _]
  have he : (complexRoot (2*(p-1)) : ℂ)^B=1 := by
    exact congrArg (fun z : ℂˣ => z.val) (E7MixedOriginalRootPeriodsR49.eta_period p hp B heta)
  obtain ⟨line,hline,_,_,_,hfield⟩ :=
    E7MixedOriginalNormalRestrictionR49.original_normal_restriction
      N alpha (toComplex.comp iota) QC YC hYC c u d2 hgen B p (NeZero.pos B) (NeZero.pos p)
      hcoprime (complexRoot B) (complexRoot p) (complexRoot (2*(p-1)))
      (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive B (NeZero.ne B)))
      (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p (NeZero.ne p))) he hc hu hd
  refine ⟨line,?_,hfield⟩
  intro n
  exact congrArg (fun z : ℂˣ => z.val) (hline n)

#check original_coefficient_normal_field
end Feit.E7MixedOriginalNormalCoefficientFieldR49
