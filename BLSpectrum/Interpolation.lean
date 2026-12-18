module
public import BLSpectrum.Statement
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Filter Set Topology MeasureTheory Polynomial
open scoped ENNReal
namespace BLSpectrum

theorem separated_samples {S : Set ℝ} {r : ℝ} (hr : 0 < r) (n : ℕ)
    (h : n * (2*r) < volume.real S) :
    ∃ v : Fin n → ℝ, (∀ i, v i ∈ S) ∧ ∀ i j, i ≠ j → r ≤ |v i - v j| := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨v,hv,hsep⟩ := ih (by linarith)
    let I := fun i => Icc (v i-r) (v i+r)
    have hf : volume (⋃ i, I i) ≠ ∞ := by
      have hh := measure_biUnion_lt_top (μ := volume) (f := I)
        (Set.finite_univ (α := Fin n)) (fun _ _ => measure_Icc_lt_top)
      simpa using hh.ne
    have ht : ¬ S ⊆ ⋃ i, I i := by
      intro hs
      have hh := (measureReal_mono hs hf).trans (measureReal_iUnion_fintype_le I)
      have hi (i : Fin n) : volume.real (I i) = 2*r := by
        unfold I
        rw [Real.volume_real_Icc, max_eq_left (by linarith)]
        ring
      simp only [hi, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      linarith
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp ht
    have he (i : Fin n) : r ≤ |x - v i| := by
      by_contra! hh
      rw [abs_lt] at hh
      exact hout (mem_iUnion.mpr ⟨i,by exact ⟨by linarith,by linarith⟩⟩)
    refine ⟨Fin.cons x v, ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hx,hv]
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at hij ⊢
      · exact he _
      · rw [abs_sub_comm]
        exact he _
      · exact hsep _ _ hij

theorem eval_interpolation {D : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ D)
    {x r L B : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (v : Fin (D+1) → ℝ) (hsep : ∀ i j, i ≠ j → r ≤ |v i - v j|)
    (hnear : ∀ i, |x - v i| ≤ L) (hval : ∀ i, |P.eval (v i)| ≤ B) :
    |P.eval x| ≤ (D+1 : ℝ) * (B * (L/r)^D) := by
  have hinj : Function.Injective v := by
    intro i j he
    by_contra hn
    have h := hsep i j hn
    rw [he,sub_self,abs_zero] at h
    exact hr.not_ge h
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (D+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Finset.card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP)
  have hb (i : Fin (D+1)) : |(Lagrange.basis Finset.univ v i).eval x| ≤ (L/r)^D := by
    rw [Lagrange.basis,eval_prod,Finset.abs_prod]
    have hk : (Finset.univ.erase i).card = D := by simp
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (g := fun _ => L/r) ?_) (by rw [Finset.prod_const,hk])
    intro j hj
    have h := hsep i j (Finset.mem_erase.mp hj).1.symm
    simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,abs_div, inv_mul_eq_div]
    exact div_le_div₀ hL (hnear j) hr h
  have he := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate (hinj.injOn) hdeg)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at he
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun _ => B * (L/r)^D) ?_) (by simp)
  intro i _
  rw [eval_mul,eval_C,abs_mul]
  exact mul_le_mul (hval i) (hb i) (abs_nonneg _) hB


/-- Scale-free estimate in the form used by the marking argument. -/
theorem polynomial_good {D : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ D)
    {a b x u h : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hp : 1 ≤ |P.eval x|)
    (hu : 0 ≤ u) (hh : 0 < h) (hu' : (D+1 : ℝ) * u < h^D)
    {S : Set ℝ} (hs : S ⊆ Icc a b) (hl : ∀ y ∈ S, |P.eval y| ≤ u) :
    volume.real S ≤ 2 * (D+1 : ℝ) * h * (b-a) := by
  by_contra! hc
  have hba : 0 < b-a := sub_pos.mpr hab
  obtain ⟨v,hv,hsep⟩ := separated_samples (S := S) (mul_pos hh hba) (D+1)
    (by push_cast; linarith)
  have hn (i) : |x - v i| ≤ b-a := by
    obtain ⟨h₁,h₂⟩ := hs (hv i)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have he := hp.trans (eval_interpolation hP (mul_pos hh hba) hba.le hu v hsep hn
    (fun i => hl _ (hv i)))
  rw [show (b-a) / (h * (b-a)) = h⁻¹ by field_simp, inv_pow, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity),one_mul] at he
  exact hu'.not_ge he

/-- A single fixed interpolation matrix controls every coefficient. -/
theorem interpolation_bounds (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ[X], P.natDegree ≤ D →
      ∀ k ≤ D, ∃ x ∈ Icc (0:ℝ) 1, |P.coeff k| ≤ K * |P.eval x| := by
  let v : Fin (D+1) → ℝ := fun i => (i.val : ℝ) / (D+1)
  have hm : (0:ℝ) < D+1 := by positivity
  have hv (i) : v i ∈ Icc (0:ℝ) 1 := by
    unfold v
    refine ⟨by positivity, (div_le_one hm).mpr ?_⟩
    exact_mod_cast i.isLt.le
  have hinj : Function.Injective v := by
    intro i j h
    unfold v at h
    exact Fin.ext (Nat.cast_injective (div_left_inj' hm.ne' |>.mp h))
  let f (k i : Fin (D+1)) := |(Lagrange.basis Finset.univ v i).coeff k.val|
  let K := ∑ k, ∑ i, f k i
  have hn (k i) : 0 ≤ f k i := abs_nonneg _
  have hk : 0 ≤ K := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hn k i
  refine ⟨K+1, by linarith, ?_⟩
  intro P hP k hk'
  let j : Fin (D+1) := ⟨k,by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => |P.eval (v i)|) Finset.univ_nonempty
  refine ⟨v i,hv i,?_⟩
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (D+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Finset.card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP)
  have he := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate hinj.injOn hdeg)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] at he
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hl : (∑ i, f j i) ≤ K := Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg fun i _ => hn k i) (Finset.mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl.trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl'
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hi l hl') (hn j l)

end BLSpectrum
