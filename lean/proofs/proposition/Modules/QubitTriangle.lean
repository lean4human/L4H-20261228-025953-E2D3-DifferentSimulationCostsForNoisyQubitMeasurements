import QubitPoles

/-
An inner disk in a triangle inside a disk satisfies the Euler bound. Prove this using a norm identity and the three dual coordinates. Project from both poles to obtain a pair of bounds.
-/


namespace Geometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

def reflectPoint (b L a : ℝ) (C Y : V3) :=
  (b^2*L^2-‖C‖^2) • Y + (2*⟪C,Y⟫) • C - (2*b*L^2*a) • C
def reflectScale (b L a : ℝ) (C Y : V3) :=
  (b^2*L^2+‖C‖^2)*a - 2*b*⟪C,Y⟫

lemma scale_ge {b L a : ℝ} {C Y : V3}
    (hb : 0 < b) (ha : 0 ≤ a) (hy : ‖Y‖ ≤ L*a) :
    0 ≤ reflectScale b L a C Y := by
  unfold reflectScale
  nlinarith only [mul_nonneg ha (sq_nonneg (b*L-‖C‖)),
    mul_le_mul_of_nonneg_left ((real_inner_le_norm C Y).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg C))) hb.le]

lemma reflect_norm {b L a : ℝ} {C Y : V3}
    (hb : 0 < b) (hl : 0 < L) (ha : 0 ≤ a) (hy : ‖Y‖ ≤ L*a) :
    ‖reflectPoint b L a C Y‖ ≤ L*reflectScale b L a C Y := by
  have hs := scale_ge (C:=C) hb ha hy
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl.le hs)).mp
  have h : (L*reflectScale b L a C Y)^2 - ‖reflectPoint b L a C Y‖^2 =
      (b^2*L^2-‖C‖^2)^2*((L*a)^2-‖Y‖^2) := by
    rw [← real_inner_self_eq_norm_sq (reflectPoint b L a C Y)]
    simp only [reflectPoint,reflectScale,inner_sub_left,inner_add_left,
      inner_sub_right,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm Y C]
    simp only [real_inner_self_eq_norm_sq]
    ring
  rw [← sub_nonneg,h]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg Y) hy 2))

theorem disk_bound {s : Finset Five} {a d : Five → ℝ} {Y k : Five → V3}
    {C : V3} {b L r : ℝ} (hb : 0 < b) (hl : 0 < L) (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hy : ∀ i ∈ s, ‖Y i‖ ≤ L*a i) (hs : ∀ i ∈ s, r*‖k i‖ ≤ d i)
    (hm : ∑ i ∈ s, d i*a i = b)
    (hC : ∑ i ∈ s, d i • Y i = C)
    (h0 : ∑ i ∈ s, a i • k i = 0)
    (h1 : ∑ i ∈ s, ⟪C,Y i⟫ • k i = C)
    (h2 : ∑ i ∈ s, ⟪k i,Y i⟫ = 2) :
    ‖C‖^2 + 2*r*b*L ≤ b^2*L^2 := by
  have z : ∑ i ∈ s, ⟪k i, reflectPoint b L (a i) C (Y i)⟫ = 2*b^2*L^2 := by
    have f := congrArg (fun v => ⟪v,C⟫) h0
    have g := congrArg (fun v => ⟪v,C⟫) h1
    simp only [sum_inner,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq] at f g
    simp only [reflectPoint,inner_sub_right,inner_add_right,real_inner_smul_right,
      sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum,h2,f,g]
    ring
  have B : ∑ i ∈ s, d i * reflectScale b L (a i) C (Y i) = b*(b^2*L^2-‖C‖^2) := by
    have f := congrArg (fun v => ⟪C,v⟫) hC
    simp only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq] at f
    simp only [reflectScale,mul_sub,sum_sub_distrib]
    simp_rw [mul_left_comm (d _) (b^2*L^2+‖C‖^2),mul_left_comm (d _) (2*b)]
    rw [← mul_sum,← mul_sum,hm,f]
    ring
  have h : r * (2*b^2*L^2) ≤ L * (b*(b^2*L^2-‖C‖^2)) := by
    rw [← z, ← B,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hu := reflect_norm (C:=C) hb hl (ha i hi) (hy i hi)
    have e := mul_le_mul_of_nonneg_left (real_inner_le_norm (k i) (reflectPoint b L (a i) C (Y i))) hr
    have g := mul_le_mul (hs i hi) hu (norm_nonneg _) (le_trans (by positivity) (hs i hi))
    linarith only [e,g]
  apply (mul_le_mul_iff_right₀ (mul_pos hb hl)).mp
  linarith only [h]
end
end Geometry

open Finset Module
open scoped RealInnerProductSpace
namespace Geometry
noncomputable section

lemma dual_reconstruct {s : Finset Five} (hs : s.card = 3) (W U : Five → V3)
    (h : ∀ i ∈ s, ∀ j ∈ s, ⟪W i,U j⟫ = if i = j then 1 else 0)
    (x : V3) : (∑ i ∈ s, ⟪W i,x⟫ • U i) = x := by
  let T : (s → ℝ) →ₗ[ℝ] V3 := {
    toFun d := ∑ i : s, d i • U i
    map_add' d e := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' a d := by simp [smul_sum,smul_smul] }
  have left (d : s → ℝ) (i : s) : ⟪W i,T d⟫ = d i := by
    change ⟪W i, ∑ j : s, d j • U j⟫ = _
    simp only [inner_sum,real_inner_smul_right]
    rw [sum_eq_single i]
    · simp [h i i.property i i.property]
    · intro j _ hne
      have hj : i.val ≠ j.val := fun hij => hne (Subtype.ext hij.symm)
      rw [h i i.property j j.property,ite_eq_right hj,mul_zero]
    · simp
  have hi : Function.Injective T := by
    intro d e hd
    funext i
    rw [← left d,hd,left]
  have hd : finrank ℝ (s → ℝ) = finrank ℝ V3 := by simp [V3,hs]
  obtain ⟨d,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi x
  rw [← sum_attach]
  change (∑ i : s, ⟪W i,T d⟫ • U i) = _
  simp_rw [left]
  rfl

lemma dual_split {s : Finset Five} (hs : s.card = 3) (a b : Five → ℝ) (Y k : Five → V3)
    (e : V3) (he : ‖e‖=1) (hy : ∀ i ∈ s, ⟪e,Y i⟫=0)
    (hk : ∀ i ∈ s, ⟪e,k i⟫=0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, b i*a j + ⟪k i,Y j⟫ = if i=j then 1 else 0)
    (t : ℝ) (C : V3) (hc : ⟪e,C⟫=0) :
    ∑ i ∈ s, (b i*t+⟪k i,C⟫)*a i=t ∧
    (∑ i ∈ s, (b i*t+⟪k i,C⟫) • Y i)=C := by
  let W := fun i => b i • e + k i
  let U := fun i => a i • e + Y i
  have h (i) (hi : i ∈ s) (j) (hj : j ∈ s) : ⟪W i,U j⟫ = if i=j then 1 else 0 := by
    rw [← hd i hi j hj]
    simp [W,U,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm e (k i),hy j hj,hk i hi,mul_comm,he]
  have h1 := dual_reconstruct hs W U h (t • e+C)
  have z : ∀ i ∈ s, ⟪W i,t • e+C⟫ • U i =
       ((b i*t+⟪k i,C⟫)*a i) • e + (b i*t+⟪k i,C⟫) • Y i := by
    intro i hi
    simp [W,U,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm e (k i),hc,hk i hi,mul_comm,he,smul_add,smul_smul]
  rw [sum_congr rfl z,sum_add_distrib,← sum_smul] at h1
  have h2 : ⟪e,∑ i ∈ s, (b i*t+⟪k i,C⟫) • Y i⟫ = 0 := by
    rw [inner_sum]
    exact sum_eq_zero (fun i hi => by rw [real_inner_smul_right,hy i hi,mul_zero])
  have h3 := congrArg (fun v => ⟪e,v⟫) h1
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,h2,hc,
    one_pow,mul_one,add_zero] at h3
  rw [h3] at h1
  exact ⟨h3,add_left_cancel h1⟩

lemma disk_from_dual {s : Finset Five} (hs : s.card = 3) (a β : Five → ℝ) (Y k : Five → V3)
    (e : V3) (he : ‖e‖=1) (hy : ∀ i ∈ s, ⟪e,Y i⟫=0)
    (hk : ∀ i ∈ s, ⟪e,k i⟫=0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, β i*a j + ⟪k i,Y j⟫ = if i=j then 1 else 0)
    {C : V3} {b L r : ℝ} (hc : ⟪e,C⟫=0) (hb : 0 < b) (hl : 0 < L) (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hn : ∀ i ∈ s, ‖Y i‖ ≤ L*a i) (hp : ∀ i ∈ s, r*‖k i‖ ≤ β i*b+⟪k i,C⟫) :
    ‖C‖^2+2*r*b*L ≤ b^2*L^2 := by
  obtain ⟨hm,hC⟩ := dual_split hs a β Y k e he hy hk hd b C hc
  have he' : ∀ i ∈ s, ∀ j ∈ s, a i*β j+⟪Y i,k j⟫ = if i=j then 1 else 0 := by
    intro i hi j hj
    rw [mul_comm,real_inner_comm,hd j hj i hi,eq_comm]
    simp [eq_comm]
  obtain ⟨hβ,hk0⟩ := dual_split hs a β Y k e he hy hk hd 1 0 (inner_zero_right _)
  have hu := (dual_split hs β a k Y e he hk hy he' 1 0 (inner_zero_right _)).2
  have hv := (dual_split hs β a k Y e he hk hy he' 0 C hc).2
  simp only [mul_one,inner_zero_right,add_zero] at hβ hu
  simp only [mul_zero,zero_add] at hv
  apply disk_bound hb hl hr ha hn hp hm hC hu
  · simpa only [real_inner_comm C] using hv
  have ht := sum_congr (s₁:=s) (s₂:=s) rfl (fun i hi => hd i hi i hi)
  simp [sum_add_distrib,hβ,hs] at ht
  linarith

end
end Geometry

namespace Geometry.Pair
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {P : Parent} (B : Pair P)

def A := ⟪B.R.p,B.e⟫
def b := 1-B.A
lemma b_pos : 0 < B.b := by
  have h := real_inner_le_norm B.R.p B.e
  rw [B.unit,mul_one] at h
  exact sub_pos.mpr (h.trans_lt B.R.strict)

def Y (t : V3) (i : Five) :=
  B.U i - ⟪B.e,B.U i⟫ • B.e - B.a i • t
def C (t : V3) := -(B.R.p-B.A • B.e)-B.b • t

lemma Y_ball (t : V3) (ht : ⟪B.e,t⟫=0)
    {i : Five} (hi : ⟪B.e+t,B.U i⟫=0) :
    ‖B.Y t i‖ ≤ ‖B.e+t‖*B.a i := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (B.a_nonneg _))).mp
  rw [inner_add_left] at hi
  unfold Y
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs,inner_sub_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,ht,
      real_inner_comm B.e (B.U i),real_inner_comm t (B.U i),mul_pow,norm_add_sq_real,B.unit,ht]
  unfold a
  rw [show ⟪t,B.U i⟫ = -⟪B.e,B.U i⟫ by linarith]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (B.radius i) 2]

lemma perspective (t : V3) (ht : ⟪B.e,t⟫=0)
    (hn : ∀ i ∈ B.base, ⟪B.e+t,B.U i⟫=0) :
    ‖B.C t‖^2+2*(2/5*B.R.d)*B.b*‖B.e+t‖ ≤ B.b^2*‖B.e+t‖^2 := by
  classical
  have hall (i : Five) : ∃ γ : ℝ, ∃ k : V3, ⟪B.e,k⟫=0 ∧
      (i ∈ B.base → (∀ j ∈ B.base, γ*B.a j+⟪k,B.U j⟫ = if i=j then 1 else 0) ∧
      2/5*B.R.d*‖k‖ ≤ B.b*γ-⟪B.R.p,k⟫) := by
    by_cases hi : i ∈ B.base
    · obtain ⟨γ,k,hk,hd,hp⟩ := B.facet i hi
      exact ⟨γ,k,hk,fun _ => ⟨hd,hp⟩⟩
    exact ⟨0,0,inner_zero_right _,fun h => (hi h).elim⟩
  choose γ k hk hf using hall
  let β := fun i => γ i + ⟪k i,t⟫
  have hd (i) (hi : i ∈ B.base) (j) (hj : j ∈ B.base) :
      β i*B.a j + ⟪k i,B.Y t j⟫ = if i=j then 1 else 0 := by
    rw [← (hf i hi).1 j hj]
    unfold β Y
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
       real_inner_comm B.e (k i),hk]
    ring
  have hc : ⟪B.e,B.C t⟫=0 := by
    unfold C
    rw [inner_sub_right,inner_neg_right,inner_sub_right,real_inner_smul_right,
        real_inner_smul_right,ht,real_inner_self_eq_norm_sq,B.unit,real_inner_comm B.R.p B.e]
    unfold A
    ring
  have hl : 0 < ‖B.e+t‖ := by
    have h : ⟪B.e,B.e+t⟫ = 1 := by
      rw [inner_add_right,real_inner_self_eq_norm_sq,B.unit,ht]; norm_num
    exact norm_pos_iff.mpr (by intro he; rw [he,inner_zero_right] at h; norm_num at h)
  have hy (i) (_ : i ∈ B.base) : ⟪B.e,B.Y t i⟫=0 := by
    unfold Y
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,B.unit,ht]; ring
  apply disk_from_dual B.base_card B.a β (B.Y t) k B.e B.unit hy (fun i _ => hk i)
    hd hc B.b_pos hl (by linarith [B.R.hd]) (fun i _ => B.a_nonneg i)
    (fun i hi => B.Y_ball t ht (hn i hi))
  intro i hi
  unfold β C
  rw [inner_sub_right,inner_neg_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm B.e (k i),hk,real_inner_comm B.R.p (k i)]
  linarith only [(hf i hi).2]
lemma side {f : V3} (he : ⟪f,B.e⟫=1) (hn : ∀ i ∈ B.base, ⟪f,B.U i⟫=0) :
    (4/5*B.R.d*‖f‖+2*⟪B.R.p,f⟫)*B.b ≤ B.R.d^2 := by
  have ht : ⟪B.e,f-B.e⟫=0 := by
    rw [inner_sub_right,real_inner_comm f B.e,he,real_inner_self_eq_norm_sq,B.unit]
    norm_num
  have hh := B.perspective (f-B.e) ht (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hh
  have hc : B.C (f-B.e) = B.e-B.R.p-B.b • f := by
    unfold C b
    module
  rw [hc,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_right,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,B.unit,real_inner_comm f B.e,he,
    real_inner_comm B.R.p B.e] at hh
  unfold b A at hh ⊢
  linarith only [hh,B.R.unit]

def swap : Pair P where
  K := B.K
  R := B.R
  count := B.count
  radial := B.radial
  e := -B.e
  unit := by rw [norm_neg,B.unit]
  axis i hi := by
    obtain ⟨a,ha⟩ := B.axis i hi
    exact ⟨-a,by rwa [neg_smul,smul_neg,neg_neg]⟩
  hit := B.hit

lemma side_neg {f : V3} (he : ⟪f,B.e⟫=1) (hn : ∀ i ∈ B.base, ⟪f,B.U i⟫=0) :
    (4/5*B.R.d*‖f‖-2*⟪B.R.p,f⟫)*(1+B.A) ≤ B.R.d^2 := by
  have hh := B.swap.side (f := -f)
    (by change ⟪-f,-B.e⟫=1; simpa using he)
    (fun i hi => by rw [inner_neg_left]; simp [show ⟪f,B.swap.U i⟫ = 0 from hn i hi])
  change (4/5*B.R.d*‖-f‖ + 2*⟪B.R.p,-f⟫)*(1-⟪B.R.p,-B.e⟫) ≤ B.R.d^2 at hh
  simpa [A,sub_eq_add_neg] using hh

end
end Geometry.Pair
