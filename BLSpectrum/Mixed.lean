module
public import BLSpectrum.Degree
public import BLSpectrum.Lattice
public import BLSpectrum.Windows
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k d : ℕ}

def evalRow (m : ℕ) (y : ℝ) : Fin m → ℝ := fun i => y ^ i.val

def raw (m : ℕ) (y : ℝ) : Matrix (Option (Fin m)) (Fin m) ℝ :=
  Matrix.of fun i j => match i with
    | none => y ^ j.val
    | some l => if l = j then 1 else 0

def dilation (m : ℕ) (N Z : ℝ) : Option (Fin m) → ℝ
  | none => Real.exp (-N) * Real.exp Z
  | some _ => Real.exp (-N)

def mixed (m : ℕ) (N Z y : ℝ) := scaleRows (dilation m N Z) (raw m y)

theorem degree_mixed (m : ℕ) (N Z : ℝ) : MinorsDegree (mixed m N Z) (m*m) := by
  apply minors_degree
  intro i j
  cases i with
  | none =>
    refine ⟨C (Real.exp (-N) * Real.exp Z) * X^j.val, ?_, ?_⟩
    · apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add,natDegree_X_pow]
      exact j.isLt.le
    · intro y
      simp [mixed,scaleRows,raw,dilation]
  | some l =>
    refine ⟨C (Real.exp (-N) * (if l = j then 1 else 0)), by simp, ?_⟩
    intro y
    simp [mixed,scaleRows,raw,dilation]

theorem eval_dot (a : Fin m → ℤ) (y : ℝ) : evalRow m y ⬝ᵥ vec a = value a y := by
  simp [evalRow,vec,dotProduct,value,mul_comm]

theorem mixed_some (B : Frame m k) (y : ℝ) (l : Fin m) :
    (raw m y * realMat B) (some l) = realMat B l := by
  ext j
  simp [raw, Matrix.mul_apply,ite_mul]

theorem mixed_none (B : Frame m k) (y : ℝ) :
    (raw m y * realMat B) none = evalRow m y ᵥ* realMat B := by
  ext j
  simp [raw,Matrix.mul_apply,vecMul,dotProduct,evalRow]

theorem coeff_minor (N Z y : ℝ) (B : Frame m k) (I : Fin k → Fin m) :
    minor (mixed m N Z y * realMat B) (some ∘ I) =
      Real.exp (-(k:ℝ) * N) * minor (realMat B) I := by
  rw [mixed,scale_mul,scale_minor]
  congr 1
  · rw [show -(k:ℝ) * N = k * -N by ring,Real.exp_nat_mul]
    simp [dilation]
  · unfold minor
    congr 1
    ext i j
    simp only [submatrix_apply,Function.comp_apply,mixed_some]

theorem mixed_minor (N Z y : ℝ) (B : Frame m k) (I : Fin k → Fin m) (i : Fin k) :
    minor (mixed m N Z y * realMat B) (Function.update (some ∘ I) i none) =
      Real.exp (-(k:ℝ) * N + Z) *
        ((realMat B).submatrix I id |>.updateRow i (evalRow m y ᵥ* realMat B)).det := by
  rw [mixed,scale_mul,scale_minor]
  congr 1
  · have he (j : Fin k) :
        dilation m N Z (Function.update (some ∘ I) i none j) =
        Real.exp (-N) * (if j = i then Real.exp Z else 1) := by
      by_cases h : j = i <;> simp [h,dilation]
    simp_rw [he]
    rw [Finset.prod_mul_distrib,Real.exp_add]
    rw [show -(k:ℝ) * N = k * -N by ring,Real.exp_nat_mul]
    simp
  · unfold minor
    congr 1
    ext j l
    by_cases h : j = i <;> simp [h,mixed_some,mixed_none]

theorem size_pos [NeZero m] {B : Frame m k} (hB : Free B) :
    1 ≤ size (realMat B) := by
  obtain ⟨I,hI⟩ := exists_minor hB
  apply le_trans _ (minor_le _ I)
  rw [real_minor_cast] at hI ⊢
  have hne : (B.submatrix I id).det ≠ 0 := by exact_mod_cast hI
  exact_mod_cast Int.one_le_abs hne


def WindowBound (m : ℕ) (w N r a b : ℝ) : Prop :=
  ∀ l : ℝ, 0 ≤ l → l ≤ N → ∀ v : Fin m → ℤ, v ≠ 0 → Small v (m * Real.exp l) →
    ∃ y ∈ Icc a b, Real.exp (-w*l-r) ≤ |value v y|

theorem mixed_bound {N r w l H P : ℝ} (hk : 0 < k) (hkw : (k:ℝ) ≤ w+1)
    (hkr : (k:ℝ) ≤ Real.exp r) (hl : l ≤ N)
    (hv : Real.exp (-w*l-r) ≤ P) (he : Real.exp (k*l) * P ≤ k * (H * Real.exp l)) :
    1 ≤ Real.exp (-(k:ℝ)*N + ((w+1)*N + 2*r)) * H := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hh := (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans he
  apply le_of_mul_le_mul_right _ (show 0 < k * Real.exp l by positivity)
  rw [one_mul]
  calc
    _ ≤ Real.exp r * Real.exp l := mul_le_mul_of_nonneg_right hkr (by positivity)
    _ ≤ Real.exp (-(k:ℝ)*N + ((w+1)*N + 2*r)) *
        (Real.exp (k*l) * Real.exp (-w*l-r)) := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_nonneg (sub_nonneg.mpr hkw) (sub_nonneg.mpr hl)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by ring)

theorem window_minors [NeZero m] {N r w a b : ℝ} (hab : a < b)
    (hw : (m : ℝ) ≤ w+1) (hr : (m : ℝ) ≤ Real.exp r) (h : WindowBound m w N r a b) :
    LargeMinors (mixed m N ((w+1)*N + 2*r)) a b := by
  intro k hk hkm B hB
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkm' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  let D := size (realMat B)
  let Z := (w+1)*N + 2*r
  have hp : 1 ≤ D := size_pos hB
  have hd : 0 < D := by linarith
  obtain ⟨I,hI⟩ := size_attained (realMat B)
  by_cases hbig : Real.exp (k*N) ≤ D
  · refine ⟨a,left_mem_Icc.mpr hab.le,le_trans ?_ (minor_le _ (some ∘ I))⟩
    rw [coeff_minor,abs_mul,abs_of_pos (Real.exp_pos _),← hI]
    apply le_trans _ (mul_le_mul_of_nonneg_left hbig (Real.exp_pos _).le)
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  let l := Real.log D / k
  have hl : 0 ≤ l := div_nonneg (Real.log_nonneg hp) hk'.le
  have hD : D = Real.exp (k*l) := by
    rw [show (k:ℝ)*l = Real.log D by unfold l; field_simp, Real.exp_log hd]
  have hlN : l ≤ N := by
    have hh := not_le.mp hbig
    rw [hD,Real.exp_lt_exp] at hh
    exact (lt_of_mul_lt_mul_left hh hk'.le).le
  have hpow : size (realMat B) ≤ (Real.exp l)^k := by rw [← Real.exp_nat_mul]; exact hD.le
  obtain ⟨v,hv,hv',hrow⟩ := frame_lift B hB hk I hI (Real.exp_pos l).le hpow
  obtain ⟨y,hy,he⟩ := h l hl hlN v hv (fun i => (hv' i).trans
    (mul_le_mul_of_nonneg_right hkm' (Real.exp_pos l).le))
  obtain ⟨i,hi⟩ := hrow (evalRow m y)
  rw [eval_dot,show size (realMat B) = _ from hD] at hi
  refine ⟨y,hy,le_trans ?_ (minor_le _ (Function.update (some ∘ I) i none))⟩
  rw [mixed_minor,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mixed_bound hk (hkm'.trans hw) (hkm'.trans hr) hlN he hi

end
end BLSpectrum
