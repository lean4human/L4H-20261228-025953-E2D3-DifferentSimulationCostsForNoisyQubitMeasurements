import QubitBasis

/-
The five effects use the coordinates and weights of Zhang, Zhang and Chitambar, Quantum 9 (2025), 1902, Appendix G, Eq. (94). The free parameter W is chosen in the intersection of all five response intervals.
-/


namespace Geometry
theorem mixed_support {R a : ℝ}
    (h : R^2 + 2881/3025*a^2/4 ≤ r0^2) : |R| + 67/55*|a| ≤ 1 := by
  have ha : |R|^2 + 2881/3025*|a|^2/4 ≤ r0^2 := by simpa only [sq_abs] using h
  unfold r0 at ha
  have hq : (|R|+67/55*|a|)^2 ≤ 1 := by
    nlinarith only [ha,sq_nonneg (67/55*|R|-(2881/3025)/4*|a|)]
  nlinarith

theorem mixed_two {R a : ℝ} (h : R^2 + 2881/3025*a^2/4 ≤ r0^2) :
    |43/55*a-R| ≤ 1 ∧ |67/55*a+R| ≤ 1 := by
  have b := mixed_support h
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self a,neg_le_abs a, le_abs_self R,neg_le_abs R]

private theorem spin_common {R U V : ℝ}
    (p : |43/55*(-2*U)-R| ≤ 1 ∧ |67/55*(-2*U)+R| ≤ 1)
    (q : |43/55*(U-V)-R| ≤ 1 ∧ |67/55*(U-V)+R| ≤ 1)
    (r : |43/55*(U+V)-R| ≤ 1 ∧ |67/55*(U+V)+R| ≤ 1)
    (hr : |R| ≤ 1857/5000) (ha : |3*U+V| ≤ 33/25)
    (hb : |3*U-V| ≤ 33/25) (hc : |2*V| ≤ 33/25) :
    ∃ W : ℝ, |W+2*U| ≤ 33/50 ∧ |W-U+V| ≤ 33/50 ∧ |W-U-V| ≤ 33/50 ∧
      |43/55*W-R| ≤ 121/250 ∧ |67/55*W+R| ≤ 49/250 := by
  simp only [abs_le] at p q r hr ha hb hc
  let W := max (max (-2*U-33/50) (U-V-33/50)) (max (U+V-33/50)
    (max (55/43*(R-121/250)) (55/67*(-R-49/250))))
  have h0 : -2*U-33/50 ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : U-V-33/50 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : U+V-33/50 ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : 55/43*(R-121/250) ≤ W :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 : 55/67*(-R-49/250) ≤ W :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ht : W ≤ -2*U+33/50 ∧ W ≤ U-V+33/50 ∧ W ≤ U+V+33/50 ∧
      W ≤ 55/43*(R+121/250) ∧ W ≤ 55/67*(-R+49/250) := by
    unfold W
    simp only [max_le_iff]
    clear h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [p,ha,hb]
    · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [q,hb,hc]
    · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [r,ha,hc]
    · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [p,q,r,hr]
    · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [p,q,r,hr]
  clear p q r hr ha hb hc
  exact ⟨W,by simp only [abs_le]; exact ⟨by constructor <;> linarith, by constructor <;> linarith,
    by constructor <;> linarith, by constructor <;> linarith, by constructor <;> linarith⟩⟩

theorem spin_intervals {R U V : ℝ}
    (h : R^2 + 2881/3025*(U^2+V^2/3) = r0^2) :
    ∃ W : ℝ, |W+2*U| ≤ 33/50 ∧ |W-U+V| ≤ 33/50 ∧ |W-U-V| ≤ 33/50 ∧
      |43/55*W-R| ≤ 121/250 ∧ |67/55*W+R| ≤ 49/250 := by
  have p := mixed_two (R:=R) (a:=-2*U) (by nlinarith [sq_nonneg V])
  have q := mixed_two (R:=R) (a:=U-V) (by nlinarith [sq_nonneg (3*U+V)])
  have r := mixed_two (R:=R) (a:=U+V) (by nlinarith [sq_nonneg (3*U-V)])
  unfold r0 at h
  have hr : |R| ≤ 1857/5000 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg V, sq_nonneg U]
  have ha : |3*U+V| ≤ 33/25 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg R, sq_nonneg (U-V)]
  have hb : |3*U-V| ≤ 33/25 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg R, sq_nonneg (U+V)]
  have hc : |2*V| ≤ 33/25 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg R, sq_nonneg U]
  exact spin_common p q r hr ha hb hc
end Geometry


namespace Geometry
open Matrix Real
open scoped ComplexOrder
noncomputable section

lemma spin_form {M : Fin 2 → QubitEffect} (h : spinPair M) :
    ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧
      M 0 = bloch (1/2) (x/2) (y/2) (z/2) ∧
      M 1 = bloch (1/2) (-x/2) (-y/2) (-z/2) := by
  obtain ⟨t,x,y,z,e⟩ := as_bloch (h.1.1 0).isHermitian
  have ht := (h.2 0).2
  rw [e,bloch_trace] at ht
  have ht' : t = 1/2 := by
    have hh := congrArg Complex.re ht
    simp at hh
    linarith
  subst t
  have hs := (h.2 0).1
  rw [e,bloch_square] at hs
  have ht := (bloch_inj hs).1
  refine ⟨2*x,2*y,2*z,by nlinarith,?_,?_⟩
  · rw [e]
    congr 1 <;> ring
  · have hh := h.1.2
    rw [Fin.sum_univ_two,e] at hh
    apply add_left_cancel (a:=bloch (1/2) x y z)
    rw [hh,bloch_add,← bloch_one]
    congr 1 <;> ring

def sring := √(2881/3025:ℝ)
def bring := √(3/4*(2881/3025):ℝ)
lemma sring_sq : sring^2 = 2881/3025 := Real.sq_sqrt (by norm_num)
lemma bring_sq : bring^2 = 3/4*(2881/3025) := Real.sq_sqrt (by norm_num)
def weight : Fin 5 → ℝ := ![11/50,11/50,11/50,121/500,49/500]

def direction : Fin 5 → QubitEffect :=
  ![bloch 1 (-12/55) sring 0,
    bloch 1 (-12/55) (-sring/2) bring,
    bloch 1 (-12/55) (-sring/2) (-bring),
    bloch 1 1 0 0, bloch 1 (-1) 0 0]

def mother (j : Fin 5) : QubitEffect := weight j • direction j

lemma weight_pos (i : Fin 5) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

lemma mother_measurement : qubitMeasurement mother := by
  constructor
  · intro i
    have hd : (direction i).PosSemidef := by
      fin_cases i <;> simp [direction] <;> apply direction_pos <;> nlinarith [sring_sq,bring_sq]
    exact hd.smul (weight_pos i).le
  · rw [Fin.sum_univ_five,← bloch_one]
    simp only [mother,weight,direction,Matrix.cons_val_zero,Matrix.cons_val_one,
      bloch_smul,bloch_add]
    norm_num [bloch_smul,bloch_add]
    congr 1
    ring

lemma circle_data {x y z : ℝ} (h : x^2+y^2+z^2=1) :
    ∃ U V : ℝ, (r0*x)^2+2881/3025*(U^2+V^2/3)=r0^2 ∧
      sring*U=r0*y ∧ (2/3)*bring*V=r0*z := by
  have hs : 0 < sring := by unfold sring; positivity
  have hb : 0 < bring := by unfold bring; positivity
  let U := r0*y/sring
  let V := 3*r0*z/(2*bring)
  have hu : sring*U=r0*y := by unfold U; field_simp
  have hv : (2/3)*bring*V=r0*z := by unfold V; field_simp
  refine ⟨U,V,?_,hu,hv⟩
  have h1 := congrArg (fun t => t^2) hu
  have h2 := congrArg (fun t => t^2) hv
  rw [mul_pow,sring_sq] at h1
  rw [mul_pow,mul_pow,bring_sq] at h2
  nlinarith only [h1,h2,congrArg (fun t => t*r0^2) h]
end
end Geometry

open Matrix
namespace Geometry
noncomputable section

def signed (R U V W : ℝ) : Fin 5 → ℝ :=
  ![(W+2*U)/3,(W-U+V)/3,(W-U-V)/3,(R-43/55*W)/2,(-R-67/55*W)/2]

lemma signed_moment (R U V W : ℝ) :
    ∑ i, signed R U V W i • direction i =
    bloch 0 R (sring*U) (2/3*bring*V) := by
  rw [Fin.sum_univ_five]
  norm_num [signed,direction,bloch_smul,bloch_add]
  congr 1 <;> ring

lemma signed_possible {x y z : ℝ} (h : x^2+y^2+z^2=1) :
    ∃ c : Fin 5 → ℝ, (∀ i, |c i| ≤ weight i) ∧
      ∑ i, c i • direction i = bloch 0 (r0*x) (r0*y) (r0*z) := by
  obtain ⟨U,V,hUV,hU,hV⟩ := circle_data h
  obtain ⟨W,h0,h1,h2,h3,h4⟩ := spin_intervals hUV
  refine ⟨signed (r0*x) U V W,?_,?_⟩
  · intro i
    simp only [abs_le] at h0 h1 h2 h3 h4
    rw [abs_le]
    fin_cases i <;> norm_num [weight,signed] <;> constructor <;> linarith
  · rw [signed_moment,hU,hV]

lemma spin_realized : spinBudget r0 5 := by
  refine ⟨mother,mother_measurement,?_⟩
  intro M hm
  obtain ⟨x,y,z,h,h0,h1⟩ := spin_form hm
  obtain ⟨c,hc,hv⟩ := signed_possible h
  let p : Fin 5 → Fin 2 → ℝ := fun i =>
    ![(weight i+c i)/(2*weight i),(weight i-c i)/(2*weight i)]
  refine ⟨p,?_,?_,?_⟩
  · intro i j
    have hw := weight_pos i
    have hb := abs_le.mp (hc i)
    fin_cases j <;> simp [p] <;> apply div_nonneg <;> linarith
  · intro i
    have hw := weight_pos i
    rw [Fin.sum_univ_two]
    simp [p]
    field_simp
    ring
  · intro a
    have hw : ∑ i, mother i = 1 := mother_measurement.2
    fin_cases a
    · have hterm : ∀ i, p i 0 • mother i =
          (1/2:ℝ) • (mother i + c i • direction i) := by
        intro i
        have hp := weight_pos i
        simp [p,mother,← add_smul,smul_smul]
        congr 1
        field_simp
      change noisyQubitEffect r0 (M 0) = ∑ i, p i 0 • mother i
      simp_rw [hterm]
      rw [← Finset.smul_sum,Finset.sum_add_distrib,hw,hv,h0,noisy_bloch,← bloch_one,
          bloch_add,bloch_smul]
      congr 1 <;> ring
    · have hterm : ∀ i, p i 1 • mother i =
          (1/2:ℝ) • (mother i + (-c i) • direction i) := by
        intro i
        have hp := weight_pos i
        simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero,mother,← add_smul,smul_smul]
        congr 1
        field_simp
        ring
      change noisyQubitEffect r0 (M 1) = ∑ i, p i 1 • mother i
      have he : (∑ i, (-c i) • direction i) =
          (-1:ℝ) • (∑ i, c i • direction i) := by simp
      simp_rw [hterm]
      rw [← Finset.smul_sum,Finset.sum_add_distrib,he,hw,hv,h1,noisy_bloch,← bloch_one,
          bloch_smul,bloch_add,bloch_smul]
      congr 1 <;> ring

end
end Geometry
