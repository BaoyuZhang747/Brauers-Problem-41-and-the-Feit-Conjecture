import Feit.UniversalCentralCover
import Mathlib.GroupTheory.OrderOfElement

/-! The original Borel product inside the actual triple cover of G2(3).

The reference inputs are the actual quotient pi with central kernel of order3,
the published PSL2(13) embedding j, and the actual universal double cover
SL2(13) -> PSL2(13). The universal property is applied to the literal inverse
image of j.range. Its kernel dies by the original square-and-cube argument.
No section, complement, product equivalence or centre value is an input.

The actual Borel D is kept as a subgroup of that same PSL2(13). Its square
action, induced character and period values are subsequent original deductions;
this structural construction does not claim those or the whole hBorel input.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Feit.CoverThreeG23OriginalBorelProductR69

private theorem section_of_double_cover
    {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
    (pi : N →* A) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (hcardZ : Nat.card (Subgroup.center N) = 3)
    (j : Q →* A) (hj : Function.Injective j)
    (C : UniversalPerfectCentralCover T Q)
    (hcardC : Nat.card C.projection.ker = 2) :
    ∃ s : Q →* N, (∀ q, pi (s q) = j q) ∧ Function.Injective s := by
  classical
  let P : Subgroup N := j.range.comap pi
  let eJ : Q ≃* j.range := MulEquiv.ofBijective j.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hj, j.rangeRestrict_surjective⟩
  let r : P →* j.range := {
    toFun := fun x => ⟨pi x.val, x.property⟩
    map_one' := Subtype.ext pi.map_one
    map_mul' := fun x y => Subtype.ext (pi.map_mul x.val y.val) }
  let q : P →* Q := eJ.symm.toMonoidHom.comp r
  have hqval (x : P) : j (q x) = pi x.val := by
    exact congrArg (fun y : j.range => (y : A)) (eJ.apply_symm_apply (r x))
  have hq : Function.Surjective q := by
    intro u
    obtain ⟨n, hn⟩ := hpi (j u)
    let x : P := ⟨n, ⟨u, hn.symm⟩⟩
    refine ⟨x, hj ?_⟩
    exact (hqval x).trans hn
  have hqcentral : q.ker ≤ Subgroup.center P := by
    intro x hx
    change q x = 1 at hx
    have hxZ : x.val ∈ Subgroup.center N := by
      rw [← hker]
      change pi x.val = 1
      exact (hqval x).symm.trans (by rw [hx, map_one])
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hxZ y.val
  obtain ⟨f, hf, _⟩ := C.universal P q hq hqcentral
  let g : T →* N := P.subtype.comp f
  have hg (t : T) : pi (g t) = j (C.projection t) := by
    have ht : q (f t) = C.projection t :=
      congrArg (fun u : T →* Q => u t) hf
    exact (hqval (f t)).symm.trans (congrArg j ht)
  have hkill : C.projection.ker ≤ g.ker := by
    intro x hx
    have hk2 : (⟨x, hx⟩ : C.projection.ker) ^ 2 = 1 := by
      simpa only [hcardC] using
        (pow_card_eq_one' (x := (⟨x, hx⟩ : C.projection.ker)))
    have hx2 : x ^ 2 = 1 := congrArg Subtype.val hk2
    have h2 : (g x) ^ 2 = 1 := by
      calc
        (g x) ^ 2 = g (x ^ 2) := (map_pow g x 2).symm
        _ = 1 := by rw [hx2, map_one]
    have hz : g x ∈ Subgroup.center N := by
      rw [← hker]
      change pi (g x) = 1
      rw [hg, show C.projection x = 1 from hx, map_one]
    have hz3 : (⟨g x, hz⟩ : Subgroup.center N) ^ 3 = 1 := by
      simpa only [hcardZ] using
        (pow_card_eq_one' (x := (⟨g x, hz⟩ : Subgroup.center N)))
    have h3 : (g x) ^ 3 = 1 := congrArg Subtype.val hz3
    change g x = 1
    calc
      g x = (g x) ^ 2 * g x := by rw [h2, one_mul]
      _ = (g x) ^ 3 := (pow_succ (g x) 2).symm
      _ = 1 := h3
  let s : Q →* N := C.projection.liftOfSurjective C.surjective ⟨g, hkill⟩
  have hscomp : s.comp C.projection = g := by
    exact congrArg Subtype.val
      ((C.projection.liftOfSurjective C.surjective).symm_apply_apply ⟨g, hkill⟩)
  have hs (u : Q) : pi (s u) = j u := by
    obtain ⟨t, rfl⟩ := C.surjective u
    have ht : s (C.projection t) = g t :=
      congrArg (fun v : T →* N => v t) hscomp
    exact (congrArg pi ht).trans (hg t)
  refine ⟨s, hs, ?_⟩
  intro x y h
  apply hj
  exact (hs x).symm.trans ((congrArg pi h).trans (hs y))

/-- The original literal inverse-image Borel, with its actual central factor.
In the intended application N=3.G2(3), A=G2(3), Q=PSL2(13), T=SL2(13),
and pi,j,C,D are the same published maps and standard Borel throughout. -/
theorem original_borel_product
    {N A Q T : Type} [Group N] [Group A] [Group Q] [Group T]
    (pi : N →* A) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center N)
    (hcardZ : Nat.card (Subgroup.center N) = 3)
    (j : Q →* A) (hj : Function.Injective j)
    (C : UniversalPerfectCentralCover T Q)
    (hcardC : Nat.card C.projection.ker = 2) (D : Subgroup Q) :
    let H := (D.map j).comap pi
    ∃ (s : Q →* N) (hZ : Subgroup.center N ≤ H)
      (hD : ∀ b : D, s (b : Q) ∈ H) (e : H ≃* Subgroup.center N × D),
      (∀ u, pi (s u) = j u) ∧ Function.Injective s ∧
      (∀ z : Subgroup.center N, e ⟨z, hZ z.property⟩ = (z, 1)) ∧
      (∀ b : D, e ⟨s (b : Q), hD b⟩ = (1, b)) ∧
      (∀ (z : Subgroup.center N) (b : D),
        (e.symm (z, b) : N) = (z : N) * s (b : Q)) := by
  classical
  intro H
  obtain ⟨s, hs, hsi⟩ := section_of_double_cover pi hpi hker hcardZ j hj C hcardC
  have hzpi (z : Subgroup.center N) : pi (z : N) = 1 := by
    exact show (z : N) ∈ pi.ker from hker.symm ▸ z.property
  have hZ : Subgroup.center N ≤ H := by
    intro z hz
    change pi z ∈ D.map j
    have hz0 : pi z = 1 := show z ∈ pi.ker from hker.symm ▸ hz
    rw [hz0]
    exact (D.map j).one_mem
  have hD (b : D) : s (b : Q) ∈ H := by
    change pi (s (b : Q)) ∈ D.map j
    rw [hs]
    exact Subgroup.mem_map.mpr ⟨(b : Q), b.property, rfl⟩
  let product : Subgroup.center N × D →* H := {
    toFun := fun w => ⟨(w.1 : N) * s (w.2 : Q), H.mul_mem (hZ w.1.property) (hD w.2)⟩
    map_one' := by
      apply Subtype.ext
      change (1 : N) * s (1 : Q) = 1
      rw [map_one, one_mul]
    map_mul' := by
      intro w v
      apply Subtype.ext
      change ((w.1 : N) * (v.1 : N)) * s ((w.2 : Q) * (v.2 : Q)) =
        ((w.1 : N) * s (w.2 : Q)) * ((v.1 : N) * s (v.2 : Q))
      rw [map_mul]
      have hc : s (w.2 : Q) * (v.1 : N) = (v.1 : N) * s (w.2 : Q) :=
        Subgroup.mem_center_iff.mp v.1.property (s (w.2 : Q))
      calc
        ((w.1 : N) * (v.1 : N)) * (s (w.2 : Q) * s (v.2 : Q)) =
            (w.1 : N) * ((v.1 : N) * s (w.2 : Q)) * s (v.2 : Q) := by
          simp only [mul_assoc]
        _ = (w.1 : N) * (s (w.2 : Q) * (v.1 : N)) * s (v.2 : Q) := by
          rw [hc]
        _ = ((w.1 : N) * s (w.2 : Q)) * ((v.1 : N) * s (v.2 : Q)) := by
          simp only [mul_assoc] }
  have hproduct_inj : Function.Injective product := by
    intro w v h
    have hN : (w.1 : N) * s (w.2 : Q) = (v.1 : N) * s (v.2 : Q) :=
      congrArg (fun x : H => (x : N)) h
    have hp := congrArg pi hN
    simp only [map_mul, hzpi, hs, one_mul] at hp
    have hb : w.2 = v.2 := Subtype.ext (hj hp)
    have hz : (w.1 : N) = (v.1 : N) := by
      apply mul_right_cancel (b := s (w.2 : Q))
      simpa only [← hb] using hN
    exact Prod.ext (Subtype.ext hz) hb
  have hproduct_surj : Function.Surjective product := by
    intro h
    obtain ⟨b, hb, heq⟩ := Subgroup.mem_map.mp h.property
    let z : N := (h : N) * (s b)⁻¹
    have hz : z ∈ Subgroup.center N := by
      rw [← hker]
      change pi ((h : N) * (s b)⁻¹) = 1
      rw [map_mul, map_inv, hs, ← heq, mul_inv_cancel]
    refine ⟨(⟨z, hz⟩, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    change ((h : N) * (s b)⁻¹) * s b = (h : N)
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  let e : H ≃* Subgroup.center N × D :=
    (MulEquiv.ofBijective product ⟨hproduct_inj, hproduct_surj⟩).symm
  refine ⟨s, hZ, hD, e, hs, hsi, ?_, ?_, ?_⟩
  · intro z
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change (z : N) = (z : N) * s (1 : Q)
    rw [map_one, mul_one]
  · intro b
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change s (b : Q) = (1 : N) * s (b : Q)
    rw [one_mul]
  · intro z b
    rfl

end Feit.CoverThreeG23OriginalBorelProductR69
