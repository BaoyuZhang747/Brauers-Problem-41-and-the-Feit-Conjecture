import Feit.CommutantRangeExtensionR18

/-! Every map from the range of the same idempotent into the ambient
representation respects a unit commuting with the full commutant. The
idempotent supplies the retraction; no extra covariance of the map is assumed. -/

noncomputable section
namespace Feit.CommutantRangeIntertwiningR24
open Representation CommutantRangeExtensionR18

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V) (C : (Module.End K V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)

theorem intertwines_rangeOperator (e : IntertwiningMap rho rho)
    (he : IsIdempotentElem e)
    (f : IntertwiningMap e.range.toRepresentation rho)
    (x : LinearMap.range e.toLinearMap) :
    C.val (f x) = f ((rangeOperator rho C hcomm e).val x) := by
  let p : IntertwiningMap rho e.range.toRepresentation :=
    { toLinearMap := e.toLinearMap.rangeRestrict
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change e (rho g v) = rho g (e v)
        exact IntertwiningMap.isIntertwining rho rho e g v }
  have hp (y : LinearMap.range e.toLinearMap) : p (y : V) = y := by
    apply Subtype.ext
    change e (y : V) = (y : V)
    obtain ⟨v, hv⟩ := y.property
    change e v = (y : V) at hv
    calc
      e (y : V) = e (e v) := congrArg e hv.symm
      _ = e v := congrArg (fun a : IntertwiningMap rho rho => a v) he
      _ = (y : V) := hv
  have hpc : p (C.val (x : V)) = (rangeOperator rho C hcomm e).val x := by
    have hv : ((rangeOperator rho C hcomm e).val x : V) = C.val (x : V) :=
      rangeOperator_apply rho C hcomm e x
    exact (congrArg p hv).symm.trans (hp ((rangeOperator rho C hcomm e).val x))
  have hc := LinearMap.congr_fun (hcomm (f.comp p)).eq (x : V)
  change C.val (f (p (x : V))) = f (p (C.val (x : V))) at hc
  simpa only [hp x, hpc] using hc

end Feit.CommutantRangeIntertwiningR24
