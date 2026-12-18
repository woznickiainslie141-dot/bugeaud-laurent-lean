module
public import BLSpectrum.Lift
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

variable {N L : ℕ} {η r l x : ℝ} {z : ℚ} {D : Fin m → ℤ[X]} {a : Fin m → ℤ}

def gain (p : Fin m) (N L : ℕ) (η r : ℝ) (u : Slots m L) :=
  ((2:ℝ)*u.2.val - L)*r - (1-r) +
    (if u.1 = p ∧ u.2.val < N then m*(1-r) + η else 0)

theorem gain_continuous (p : Fin m) (N L : ℕ) (η : ℝ) (u : Slots m L) :
    Continuous (fun r => gain p N L η r u) := by
  unfold gain
  split <;> fun_prop

theorem shift_cancel (L : ℕ) (r : ℝ) :
    (∑ j : Fin (L+1), ((2:ℝ)*j.val - L)*r) = 0 := by
  have h : (∑ j : Fin (L+1), (j.val:ℝ))*2 = ((L:ℝ)+1)*L := by
    rw [Fin.sum_univ_eq_sum_range (fun n => (n:ℝ)),← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ Finset.range (L+1), i) * 2 = (L+1)*L by
      simpa using Finset.sum_range_id_mul_two (L+1))
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [mul_comm 2,h,sub_self,zero_mul]

theorem gain_count (h : N ≤ L) (p : Fin m) (u : ℝ) :
    (∑ i, ∑ j : Fin (L+1), if i = p ∧ j.val < N then u else 0) = (N:ℝ)*u := by
  rw [Finset.sum_eq_single p]
  · simp only [true_and]
    rw [Fin.sum_univ_eq_sum_range (fun n => if n < N then u else 0)]
    rw [← Finset.sum_range_add_sum_Ico _ (h.trans (Nat.le_succ L))]
    have h₁ : (∑ n ∈ Finset.range N, if n < N then u else 0) = (N:ℝ)*u := by
      rw [Finset.sum_congr rfl (g := fun _ => u)
        (fun n hn => ite_eq_left_iff.mpr (by simp [Finset.mem_range.mp hn]))]
      simp
    rw [h₁,Finset.sum_eq_zero,add_zero]
    intro j hj
    exact ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)
  · intro i _ hi
    simp [hi]
  · simp

theorem gain_positive (p : Fin m) {d : ℕ} (hη : (m:ℝ)*(d+1) < N*η)
    (hr : 0 ≤ r) :
    0 < ∑ u, gain p N (N+d) η r u := by
  unfold gain
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,shift_cancel,zero_sub]
  rw [gain_count (Nat.le_add_right N d)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [hη,show (0:ℝ) ≤ m*(d+1)*r by positivity]

def clock (z : ℚ) (l : ℝ) := Real.log (z.den:ℝ) + l
def ratio (z : ℚ) (l : ℝ) := Real.log (z.den:ℝ) / clock z l
def target (m : ℕ) (η : ℝ) (z : ℚ) (l : ℝ) :=
  (1-(m:ℝ))*l - η * clock z l

theorem ratio_mem (hl : 0 ≤ l) (hs : 0 < clock z l) : ratio z l ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast z.den_pos)) hs.le,
    (div_le_one hs).mpr (le_add_of_nonneg_right hl)⟩

theorem power_est (hz : |x-z| < 1/(z.den:ℝ)^2) (L j : ℕ) :
    |(z.den:ℝ)^L * (x-z)^j| ≤ Real.exp (((L:ℝ)-2*j) * Real.log z.den) := by
  have hq : (0:ℝ) < z.den := by exact_mod_cast z.den_pos
  rw [abs_mul,abs_pow,abs_of_pos hq,abs_pow]
  calc
    _ ≤ (z.den:ℝ)^L * (1/(z.den:ℝ)^2)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz.le _) (by positivity)
    _ = _ := by
      rw [show ((L:ℝ)-2*j)*Real.log z.den =
          L * Real.log z.den + j * (-(2 * Real.log z.den)) by ring,
        Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_neg,Real.exp_log hq,
        two_mul,Real.exp_add,Real.exp_log hq]
      simp [one_div,sq]

theorem lift_est (p : Fin m) (hd : ∀ i, N + (D i).natDegree ≤ L)
    (hz : |x-z| < 1/(z.den:ℝ)^2) (hs : 0 < clock z l)
    (ha : Small a (Real.exp l)) (h : |rowValue D z a| < Real.exp (target m η z l))
    (u : Slots m L) :
    |rowAt (liftMatrix D p N L) x (liftVector L z a) u| ≤
      Real.exp (-gain p N L η (ratio z l) u * clock z l) := by
  obtain ⟨i,j⟩ := u
  rw [lift_value hd,abs_mul]
  have he : ratio z l * clock z l = Real.log z.den := div_mul_cancel₀ _ hs.ne'
  have he' : (1-ratio z l) * clock z l = l := by
    rw [sub_mul,one_mul,he,clock,add_sub_cancel_left]
  unfold gain
  dsimp only
  split
  · apply (mul_le_mul (power_est hz L j.val) h.le (abs_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    unfold target
    linear_combination (2*(j.val:ℝ) - L)*he + ((m:ℝ)-1)*he'
  · apply (mul_le_mul (power_est hz L j.val) (ha i) (abs_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    linear_combination (2*(j.val:ℝ) - L)*he - he'

end
end BLSpectrum
