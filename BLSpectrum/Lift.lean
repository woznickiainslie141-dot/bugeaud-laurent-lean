module
public import BLSpectrum.Shift
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

variable {L N : ℕ} {x : ℝ} {D : Fin m → ℤ[X]} {p : Fin m}

abbrev Slots (m L : ℕ) := Fin m × Fin (L+1)

def bundle (D : Fin m → ℤ[X]) (p : Fin m) (N : ℕ) (i : Fin m) (j : ℕ) (r : Fin m) : ℤ[X] :=
  if i = p ∧ j < N then D r else if i = r then 1 else 0

def liftMatrix (D : Fin m → ℤ[X]) (p : Fin m) (N L : ℕ) :
    Matrix (Slots m L) (Slots m L) ℤ[X] :=
  Matrix.of fun u v => shiftEntry u.2.val (bundle D p N u.1 u.2.val v.1) v.2.val

theorem bundle_deg (hd : ∀ i, N + (D i).natDegree ≤ L)
    (i : Fin m) (j : Fin (L+1)) (r : Fin m) :
    j.val + (bundle D p N i j.val r).natDegree ≤ L := by
  unfold bundle
  split
  · have := hd r
    omega
  split <;> simpa using Nat.le_of_lt_succ j.isLt

theorem lift_recover (hx : Pev (D p) x ≠ 0) (hd : ∀ i, N + (D i).natDegree ≤ L)
    (c : Slots m L → ℝ)
    (hc : c ᵥ* (liftMatrix D p N L).map (fun P => Pev P x) = 0)
    (i : Fin m) (ho : i ≠ p → ∀ j, c (p,j) = 0) : ∀ j, c (i,j) = 0 := by
  apply shift_recover (G := fun j => bundle D p N i j.val i) (x := x) (fun j => bundle_deg hd i j i)
  · intro j
    unfold bundle
    split
    · next h => rw [h.1]; exact hx
    · simp [Pev]
  intro k
  have he := congrFun hc (i,k)
  simp only [vecMul,dotProduct,Fintype.sum_prod_type,Matrix.map_apply,liftMatrix,
    Matrix.of_apply,Pi.zero_apply] at he
  rw [Finset.sum_eq_single i] at he
  · exact he
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : r = p
    · subst r
      rw [ho (Ne.symm hr) j,zero_mul]
    simp [bundle,h,hr,shiftEntry,Pev]
  · simp

theorem lift_det (hx : Pev (D p) x ≠ 0) (hd : ∀ i, N + (D i).natDegree ≤ L) :
    ((liftMatrix D p N L).map (fun P => Pev P x)).det ≠ 0 := by
  apply nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  apply vecMul_injective_iff.mp
  intro u v he
  have hz : (u-v) ᵥ* (liftMatrix D p N L).map (fun P => Pev P x) = 0 := by
    rw [sub_vecMul]
    exact sub_eq_zero.mpr he
  have hp := lift_recover hx hd _ hz p (fun h => (h rfl).elim)
  apply sub_eq_zero.mp
  ext ⟨i,j⟩
  exact lift_recover hx hd _ hz i (fun _ => hp) j

def liftVector (L : ℕ) (z : ℚ) (a : Fin m → ℤ) (u : Slots m L) : ℤ :=
  z.num ^ u.2.val * (z.den : ℤ)^(L-u.2.val) * a u.1

theorem lift_cast (L : ℕ) (z : ℚ) (a : Fin m → ℤ) (i : Fin m) (j : Fin (L+1)) :
    (liftVector L z a (i,j) : ℝ) = (z.den : ℝ)^L * (z:ℝ)^j.val * (a i : ℝ) := by
  have hh : (z.num:ℝ) = z.den * (z:ℝ) := by
    rw [mul_comm, ← div_eq_iff (by exact_mod_cast z.den_nz : (z.den:ℝ) ≠ 0)]
    exact_mod_cast z.num_div_den
  simp only [liftVector,Int.cast_mul,Int.cast_pow,Int.cast_natCast,hh,mul_pow]
  rw [mul_right_comm _ ((z:ℝ)^j.val),← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]

def rowValue (D : Fin m → ℤ[X]) (x : ℝ) (a : Fin m → ℤ) : ℝ :=
  ∑ i, Pev (D i) x * (a i : ℝ)

theorem lift_value (hd : ∀ i, N + (D i).natDegree ≤ L)
    (z : ℚ) (a : Fin m → ℤ) (i : Fin m) (j : Fin (L+1)) :
    rowAt (liftMatrix D p N L) x (liftVector L z a) (i,j) =
      (z.den:ℝ)^L * (x-z)^j.val *
        (if i = p ∧ j.val < N then rowValue D z a else (a i : ℝ)) := by
  have h (r : Fin m) :
      (∑ k : Fin (L+1), Pev (shiftEntry j.val (bundle D p N i j.val r) k.val) x *
        (liftVector L z a (r,k) : ℝ)) =
      (z.den:ℝ)^L * (x-z)^j.val * (Pev (bundle D p N i j.val r) z * (a r : ℝ)) := by
    let P := shifted x j.val (bundle D p N i j.val r)
    calc
      _ = (∑ k : Fin (L+1), P.coeff k.val * (z:ℝ)^k.val) * ((z.den:ℝ)^L * (a r:ℝ)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [shift_eval,lift_cast]
        unfold P
        ring
      _ = _ := by
        rw [eval_of_coeff (P := P) (shifted_degree (bundle_deg hd i j r))]
        simp [P,shifted,Pev]
        ring
  simp only [rowAt,liftMatrix,Matrix.of_apply,Fintype.sum_prod_type,h,← Finset.mul_sum]
  by_cases he : i = p ∧ j.val < N
  · simp [bundle,he,rowValue]
  simp [bundle,he,Pev,apply_ite,ite_mul]

def decode (b : Slots m L → ℤ) (i : Fin m) : ℤ[X] :=
  ∑ j : Fin (L+1), C (b (i,j)) * X^j.val

theorem decode_ne {b : Slots m L → ℤ} (hb : b ≠ 0) : ∃ i, decode b i ≠ 0 := by
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hb
  have he : (decode b i).coeff j.val = b (i,j) := by
    simp [decode,finsetSum_coeff,Fin.val_inj]
  exact ⟨i, fun h => hne (by simpa [h] using he.symm)⟩

theorem decode_value {b : Slots m L → ℤ} {z : ℚ} {a : Fin m → ℤ}
    (h : b ⬝ᵥ liftVector L z a = 0) : rowValue (decode b) z a = 0 := by
  have hd : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_nz
  apply (mul_eq_zero.mp (show (z.den:ℝ)^L * rowValue (decode b) z a = 0 from ?_)).resolve_left
    (pow_ne_zero _ hd)
  have h' := congrArg (Int.cast (R := ℝ)) h
  simp only [dotProduct,Fintype.sum_prod_type,Int.cast_sum,Int.cast_mul,lift_cast,Int.cast_zero] at h'
  let φ := (evalRingHom (z:ℝ)).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
  have hx (i : Fin m) : Pev (decode b i) z = ∑ j : Fin (L+1), (b (i,j):ℝ)*(z:ℝ)^j.val := by
    change φ _ = _
    unfold decode
    rw [map_sum]
    simp [φ]
  rw [← h']
  simp only [rowValue,hx,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end BLSpectrum
