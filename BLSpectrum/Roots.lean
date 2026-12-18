module
public import BLSpectrum.Interpolation
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section
open Set Polynomial
namespace BLSpectrum
noncomputable section
variable {n d : ℕ} {P Q : ℤ[X]} {z : ℚ}

def Pev (p : ℤ[X]) (x : ℝ) := (p.map (Int.castRingHom ℝ)).eval x

def CoeffBound (p : ℤ[X]) (H : ℝ) := ∀ i, |(p.coeff i : ℝ)| ≤ H

theorem one_le_of_bound {H : ℝ} (hP : P ≠ 0) (h : CoeffBound P H) : 1 ≤ H := by
  have hn : P.coeff P.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP
  exact le_trans (by exact_mod_cast Int.one_le_abs hn : (1:ℝ) ≤ |(P.coeff P.natDegree : ℝ)|)
    (h _)

def linFac (z : ℚ) : ℤ[X] := C (z.den : ℤ) * X - C z.num

theorem linFac_one (z : ℚ) : (linFac z).coeff 1 = z.den := by
  rw [linFac,coeff_sub,coeff_C_mul,coeff_X_one,coeff_C_of_ne_zero (by decide)]
  simp

theorem linFac_primitive (z : ℚ) : (linFac z).IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff r _).mp hr
  apply z.isCoprime_num_den.isUnit_of_dvd'
  · simpa [linFac,coeff_sub,coeff_C_mul] using h 0
  · simpa [linFac_one] using h 1

theorem linFac_dvd (h : Pev P z = 0) : linFac z ∣ P := by
  have hr : (P.map (Int.castRingHom ℚ)).IsRoot z := by
    rw [IsRoot,eval_map]
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_zero, show ((eval₂ (Int.castRingHom ℚ) z P : ℚ) : ℝ) =
      (Rat.castHom ℝ) (eval₂ (Int.castRingHom ℚ) z P) by rfl,hom_eval₂]
    have he : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
    rw [he]
    simpa [Pev,eval_map] using h
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (linFac_primitive z)).mpr
  have hd : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have he : (linFac z).map (Int.castRingHom ℚ) = C (z.den : ℚ) * (X - C z) := by
    simp only [linFac,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,Int.coe_castRingHom,
      Int.cast_natCast,mul_sub,← map_mul]
    rw [show (z.den : ℚ)*z = z.num from (mul_comm ..).trans
      ((div_eq_iff hd).mp z.num_div_den).symm]
  rw [he]
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr
  refine ⟨C (z.den : ℚ)⁻¹ * Q,?_⟩
  rw [hQ,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hd,map_one,one_mul]

theorem factor_eval (z : ℚ) (Q : ℤ[X]) (x : ℝ) :
    Pev (linFac z * Q) x = (z.den : ℝ) * (x - z) * Pev Q x := by
  have hn : (z.den : ℝ) ≠ 0 := by exact_mod_cast z.den_nz
  simp [Pev,linFac,Rat.cast_def,mul_sub,mul_div_cancel₀ _ hn]

theorem factor_degree (z : ℚ) (hQ : Q ≠ 0) :
    Q.natDegree + 1 ≤ (linFac z * Q).natDegree := by
  have hl : (linFac z).coeff 1 ≠ 0 := by rw [linFac_one]; exact_mod_cast z.den_nz
  have hn : linFac z ≠ 0 := fun e => hl (by rw [e,coeff_zero])
  rw [natDegree_mul hn hQ]
  have := le_natDegree_of_ne_zero hl
  omega

theorem factor_bound {H : ℝ} (hz : |(z : ℝ)| ≤ 1)
    (hdeg : Q.natDegree ≤ d) (hb : CoeffBound (linFac z * Q) H) :
    CoeffBound Q (((d:ℝ)+1)*H / (z.den : ℝ)) := by
  have hd : (0 : ℝ) < z.den := by exact_mod_cast z.pos
  have hnum : |(z.num : ℝ)| ≤ z.den := by
    rw [Rat.cast_def,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul] at hz
    exact hz
  have aux (t i : ℕ) (hi : d < i+t) :
      (z.den : ℝ) * |(Q.coeff i : ℝ)| ≤ t * H := by
    induction t generalizing i with
    | zero =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    | succ t ih =>
      have hp := hb (i+1)
      rw [linFac,sub_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_C_mul] at hp
      push_cast at hp
      have hh := mul_le_mul_of_nonneg_right hnum (abs_nonneg (Q.coeff (i+1) : ℝ))
      have hy := hh.trans (ih (i+1) (by omega))
      rw [← abs_mul] at hy
      have hx := abs_add_le ((z.den:ℝ) * Q.coeff i - (z.num:ℝ) * Q.coeff (i+1))
        ((z.num:ℝ) * Q.coeff (i+1))
      rw [sub_add_cancel] at hx
      rw [← abs_of_pos hd,← abs_mul,Nat.cast_succ]
      linarith
  intro i
  rw [le_div_iff₀ hd,mul_comm]
  simpa using aux (d+1) i (by omega)

theorem sample_away (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℤ[X], P.natDegree ≤ d →
      ∀ z : ℝ, ∀ r : ℝ, 0 < r → ∃ y ∈ Icc (z+r/2) (z+r),
        |Pev P z| ≤ K * |Pev P y| := by
  let D := 8*((d:ℝ)+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨((d:ℝ)+1)*D^d, by positivity,?_⟩
  intro P hd z r hr
  obtain ⟨v,hv,hsep⟩ := separated_samples (S := Icc (z+r/2) (z+r))
    (div_pos hr hD) (d+1) (by
      rw [Real.volume_real_Icc,max_eq_left (by linarith),Nat.cast_add_one]
      unfold D
      field_simp
      linarith)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => |Pev P (v i)|) Finset.univ_nonempty
  have hnear (j) : |z-v j| ≤ r := by
    obtain ⟨h₁,h₂⟩ := hv j
    rw [abs_le]
    constructor <;> linarith
  refine ⟨v i,hv i,?_⟩
  have he := eval_interpolation (P := P.map (Int.castRingHom ℝ))
    (natDegree_map_le.trans hd) (div_pos hr hD) hr.le
    (abs_nonneg (Pev P (v i))) v hsep hnear (fun j => hi j (Finset.mem_univ _))
  rw [show r/(r/D) = D by field_simp] at he
  exact he.trans_eq (by ring)

end
end BLSpectrum
