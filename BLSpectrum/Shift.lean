module
public import BLSpectrum.Generic
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

variable {L : ℕ} {x : ℝ}

def shifted (x : ℝ) (j : ℕ) (P : ℤ[X]) : ℝ[X] :=
  (C x - X)^j * P.map (Int.castRingHom ℝ)

def shiftEntry (j : ℕ) (P : ℤ[X]) (k : ℕ) : ℤ[X] :=
  (((C X - X)^j * P.map C) : (ℤ[X])[X]).coeff k

theorem shift_eval (x : ℝ) (j : ℕ) (P : ℤ[X]) (k : ℕ) :
    Pev (shiftEntry j P k) x = (shifted x j P).coeff k := by
  let φ := (evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
  have he : φ.comp (C : ℤ →+* ℤ[X]) = Int.castRingHom ℝ := by ext; simp
  have hX : φ X = x := by simp [φ]
  change φ _ = _
  unfold shiftEntry
  rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,
    map_X,hX,Polynomial.map_map,he]
  rfl

theorem shifted_degree {j : ℕ} {P : ℤ[X]} (h : j + P.natDegree ≤ L) :
    (shifted x j P).natDegree ≤ L := by
  apply natDegree_mul_le.trans
  refine le_trans (add_le_add ?_ natDegree_map_le) h
  apply natDegree_pow_le.trans
  calc
    _ ≤ j * 1 := Nat.mul_le_mul_left j ((natDegree_sub_le ..).trans (by simp))
    _ = _ := mul_one _

theorem eval_of_coeff {P : ℝ[X]} (h : P.natDegree ≤ L) (y : ℝ) :
    (∑ i : Fin (L+1), P.coeff i.val * y^i.val) = P.eval y := by
  have he := congrArg (Polynomial.eval y) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j * y^j)]
  simpa [eval_finsetSum] using he.symm

theorem shift_recover {G : Fin (L+1) → ℤ[X]} {c : Fin (L+1) → ℝ}
    (hd : ∀ j, j.val + (G j).natDegree ≤ L) (hne : ∀ j, Pev (G j) x ≠ 0)
    (h : ∀ k : Fin (L+1), ∑ j, c j * Pev (shiftEntry j.val (G j) k.val) x = 0) :
    ∀ j, c j = 0 := by
  classical
  have he : (∑ j, C (c j) * shifted x j.val (G j)) = 0 := by
    ext n
    rw [finsetSum_coeff,coeff_zero]
    simp only [coeff_C_mul]
    by_cases hn : n ≤ L
    · simpa only [shift_eval] using h ⟨n,Nat.lt_succ_of_le hn⟩
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_natDegree_lt ((shifted_degree (x := x) (hd j)).trans_lt
      (lt_of_not_ge hn)),mul_zero]
  have hf := congrArg (fun P : ℝ[X] => P.comp (C x - X)) he
  simp only [Polynomial.sum_comp,shifted,mul_comp,pow_comp,sub_comp,C_comp,
    X_comp,sub_sub_cancel,zero_comp] at hf
  by_contra! hn
  let s := Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image Fin.val hs
  have hz := congrArg (fun P : ℝ[X] => P.coeff j.val) hf
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul',coeff_zero] at hz
  rw [Finset.sum_eq_single j] at hz
  · simp only [le_refl,ite_true,tsub_self,coeff_zero_eq_eval_zero,eval_comp,eval_sub,
      eval_C,eval_X,sub_zero] at hz
    exact mul_ne_zero (Finset.mem_filter.mp hj).2 (hne j) hz
  · intro i hi hij
    by_cases hci : c i = 0
    · rw [hci,zero_mul]
    have hle := hmin i (Finset.mem_filter.mpr ⟨hi,hci⟩)
    have hlt := lt_of_le_of_ne hle (fun he => hij (Fin.ext he.symm))
    rw [ite_eq_right hlt.not_ge,mul_zero]
  · simp
end
end BLSpectrum
