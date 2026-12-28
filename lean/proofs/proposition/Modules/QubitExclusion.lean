import QubitBounds
import QubitFrame

/-
Translate the physical parameters to the scalar variables and rule out any universal five-output measurement.
-/


namespace Geometry
open Real
open scoped RealInnerProductSpace

theorem impossible : ¬ measurementBudget r0 5 := by
  intro m
  obtain ⟨P⟩ := make_parent m
  obtain ⟨B,ho⟩ := Pair.orient P
  obtain ⟨f,he,hn⟩ := B.pole_normal
  have hh := B.nonaxial ho he hn
  let H := ‖B.h‖
  let d := B.R.d
  let D := √(d^2 + H^2)
  let x := d/D
  let q := ‖B.Q f‖
  let z := ⟪B.R.p,f⟫
  let G := D*q/H
  let u := (2*z)/x^2 - B.A
  let F := √(x^2*G^2 + z^2)
  have hp : 0 < H := hh
  have hd : 0 < d := B.R.hd
  have hq : 0 < q := by
    unfold q
    nlinarith [B.Q_sq f,norm_nonneg (B.Q f),sq_nonneg (B.A-⟪B.R.p,f⟫)]
  have hD : 0 < D := by unfold D; positivity
  have hD2 : D^2=d^2+H^2 := Real.sq_sqrt (by positivity)
  have hD' : D^2 = 1-B.A^2 := by unfold d H at hD2; linarith only [hD2,B.length]
  have hx : 0 < x := div_pos hd hD
  have hx' : x < 1 := by
    unfold x
    rw [div_lt_iff₀ hD]
    nlinarith
  have hxd : x*D = B.R.d := div_mul_cancel₀ _ hD.ne'
  have hg : 0 < G := by unfold G; positivity
  have hf : 0 < F := by unfold F; positivity
  have hH : H^2=(1-x^2)*D^2 := by
    have e : x*D=d := hxd
    nlinarith only [hD2,congrArg (fun a => a^2) e]
  have hgH : G*H=D*q := div_mul_cancel₀ _ hp.ne'
  have hq' : q^2=(1-x^2)*G^2 := by
    apply (mul_right_inj' (sq_pos_of_pos hD).ne').mp
    have h := congrArg (fun v => v^2) hgH
    rw [mul_pow,mul_pow,hH] at h
    linarith only [h]
  have hL : G ≤ D*‖f‖ := by
    have h : q ≤ H*‖f‖ := by
      apply (sq_le_sq₀ hq.le (by positivity)).mp
      rw [mul_pow]
      exact B.Q_le he
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [hgH]
    linarith only [mul_le_mul_of_nonneg_left h hD.le]
  have hu : 2*z=x^2*(B.A+u) := by
    unfold u
    field_simp
    ring
  have hF : F^2=x^2*G^2+z^2 := Real.sq_sqrt (by positivity)
  have hF' : F ≤ ‖B.R.M f‖ := by
    apply (sq_le_sq₀ hf.le (norm_nonneg _)).mp
    rw [B.R.normM,hF,← hxd]
    have h := pow_le_pow_left₀ hg.le hL 2
    unfold z
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
  have ha : B.A < 1 := sub_pos.mp B.b_pos
  have cost := to_cone hx hx' ho ha hD hD' hH hg hf
    (show q^2 = H^2+(B.A-z)^2 from B.Q_sq f) hq' hF hu hL
    (by rw [hxd]; exact B.side he hn) (by rw [hxd]; exact B.side_neg he hn)
  obtain ⟨J,hJ,h1,h2⟩ := B.frame_data he hn hh hD hD2
  apply cost.no_budget
  apply to_budget hq' hF'
  intro k l hk
  have h := J.price hk
  rw [h1,h2,hJ] at h
  rw [hxd]
  exact h

end Geometry
