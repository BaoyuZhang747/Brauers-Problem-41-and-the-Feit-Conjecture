import Feit.E7MixedOriginalNormalFieldR49
import Feit.E7MixedOriginalLowerConstructionR49

/-! The same constructed cover line restricts to a genuine line on M.
Its field is exactly Q(zeta_(Bp)) using the original c,u,delta^2 values.
The Q values below are the outputs of the original monomial construction,
not a background-source assumption or an independently chosen lower line. -/
noncomputable section
namespace Feit.E7MixedOriginalNormalRestrictionR49
open CentralCocycleExtension

theorem original_normal_restriction
    {A Z : Type*} [Group A] [CommGroup Z]
    (N : Subgroup A) [N.Normal] (alpha : NormalizedCentralCocycle (A ⧸ N) Z)
    (iota : Z →* ℂˣ) (Q : A → ℂˣ) (Y : Extension N alpha →* ℂˣ)
    (hY : ∀ x, Y x=iota x.scalar*Q x.base)
    (c u d2 : N)
    (hgen : (Subgroup.zpowers c ⊔ Subgroup.zpowers u) ⊔ Subgroup.zpowers d2=⊤)
    (B p : ℕ) (hB : 0<B) (hp : 0<p) (hcoprime : B.Coprime p)
    (zeta xi eta : ℂˣ)
    (hzeta : IsPrimitiveRoot (zeta : ℂ) B)
    (hxi : IsPrimitiveRoot (xi : ℂ) p)
    (heta : (eta : ℂ)^B=1)
    (hQc : Q c.val=zeta) (hQu : Q u.val=xi) (hQd : Q d2.val=eta^2) :
    ∃ line : N →* ℂˣ,
      (∀ n : N, line n=Q n.val) ∧
      line c=zeta ∧ line u=xi ∧ line d2=eta^2 ∧
      characterField (fun n => (line n : ℂ))=cyclotomicField (B*p) := by
  let line : N →* ℂˣ := Y.comp (normalInclusion N alpha)
  have he (n : N) : line n=Q n.val := by
    have hv := hY (normalInclusion N alpha n)
    change line n=iota 1*Q n.val at hv
    simpa only [map_one,one_mul] using hv
  have hc : line c=zeta := (he c).trans hQc
  have hu : line u=xi := (he u).trans hQu
  have hd : line d2=eta^2 := (he d2).trans hQd
  have hcp : IsPrimitiveRoot (line c : ℂ) B := by rw [hc];exact hzeta
  have hup : IsPrimitiveRoot (line u : ℂ) p := by rw [hu];exact hxi
  have hdp : (line d2 : ℂ)^B=1 := by
    rw [hd,Units.val_pow_eq_pow_val,pow_right_comm,heta,one_pow]
  exact ⟨line,he,hc,hu,hd,E7MixedOriginalNormalFieldR49.original_normal_field
    line c u d2 hgen B p hB hp hcoprime hcp hup hdp⟩

#check original_normal_restriction
end Feit.E7MixedOriginalNormalRestrictionR49
