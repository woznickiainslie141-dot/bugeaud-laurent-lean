module
public import BLSpectrum.Roots
public import BLSpectrum.Typical
@[expose] public section
open Filter Set Polynomial MeasureTheory
namespace BLSpectrum
noncomputable section
variable {n d : ℕ} {x w η : ℝ} {z : ℚ}

def Center (d : ℕ) (η : ℝ) (z : ℚ) : Prop :=
  ∀ l : ℝ, 0 ≤ l → ∀ P : ℤ[X], P.natDegree ≤ d → CoeffBound P (Real.exp l) →
    Pev P z ≠ 0 → Real.exp (-(d:ℝ)*l - η*(Real.log z.den+l)) ≤ |Pev P z|

def CenterEstimates (d : ℕ) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Q : ℕ, ∀ z : ℚ, Q ≤ z.den → (z:ℝ) ∈ Ioo (0:ℝ) 1 →
    |x-z| < 1/(z.den:ℝ)^2 → Center d η z

theorem factor_step {K : ℝ}
    (hs : ∀ P : ℤ[X], P.natDegree ≤ d →
      ∀ z : ℝ, ∀ r : ℝ, 0 < r → ∃ y ∈ Icc (z+r/2) (z+r), |Pev P z| ≤ K * |Pev P y|)
    (hw : (d:ℝ) ≤ w) (hη : 0 < η) (hz : (z:ℝ) ∈ Ioo (0:ℝ) 1)
    (hq : (d:ℝ)+1 ≤ z.den) (h : Center d η z)
    (n : ℕ) (hn : n ≤ d) (P : ℤ[X]) (hp : P ≠ 0) (hd : P.natDegree ≤ n)
    (l : ℝ) (hb : CoeffBound P (Real.exp l)) :
    ∃ y ∈ Icc ((z:ℝ)+(z.den:ℝ)^(-(w+1))/2) ((z:ℝ)+(z.den:ℝ)^(-(w+1))),
      Real.exp (-w*l - η*(Real.log z.den+l) -
        (Real.log 2 + w*Real.log (d+1))*n) ≤ K * |Pev P y| := by
  have hden : (0:ℝ) < z.den := by exact_mod_cast z.pos
  have hw' := (Nat.cast_nonneg d (α := ℝ)).trans hw
  have hc : 0 ≤ Real.log 2 + w*Real.log (d+1) :=
    add_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg hw' (Real.log_nonneg (by simp)))
  induction n using Nat.strong_induction_on generalizing P l with
  | h n ih =>
    by_cases he : Pev P z ≠ 0
    · have hl := Real.one_le_exp_iff.mp (one_le_of_bound hp hb)
      obtain ⟨y,hy,hval⟩ := hs P (hd.trans hn) z _ (Real.rpow_pos_of_pos hden (-(w+1)))
      refine ⟨y,hy,le_trans ?_ ((h l hl P (hd.trans hn) hb he).trans hval)⟩
      rw [Real.exp_le_exp]
      apply le_trans (sub_le_self _ (mul_nonneg hc (by positivity)))
      linarith [mul_le_mul_of_nonneg_right hw hl]
    obtain ⟨Q,rfl⟩ := linFac_dvd (not_ne_iff.mp he)
    have hQ := right_ne_zero_of_mul hp
    have hdeg := factor_degree z hQ
    -- The degree drops even for multiple roots.
    let l' := Real.log (d+1) + l - Real.log z.den
    have hb' : CoeffBound Q (Real.exp l') := by
      unfold l'
      rw [Real.exp_sub,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hden]
      exact factor_bound (by rw [abs_of_pos hz.1];exact hz.2.le) (by omega) hb
    have hle : l' ≤ l := by
      unfold l'
      linarith [Real.log_le_log (by positivity) hq]
    obtain ⟨y,hy,hh⟩ := ih Q.natDegree (by omega) (by omega) Q hQ le_rfl l' hb'
    refine ⟨y,hy,?_⟩
    have hv : Real.exp (-w*Real.log z.den - Real.log 2) ≤ (z.den:ℝ) * |y-z| := by
      have heq : Real.exp (-w*Real.log z.den - Real.log 2) =
          (z.den:ℝ) * ((z.den:ℝ)^(-(w+1))/2) := by
        rw [Real.rpow_def_of_pos hden,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),
          ← mul_div_assoc,show -w*Real.log z.den =
          Real.log z.den + Real.log z.den * (-(w+1)) by ring, Real.exp_add,Real.exp_log hden]
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (le_trans (by linarith [hy.1]) (le_abs_self _)) hden.le
    rw [factor_eval,abs_mul,abs_mul,abs_of_pos hden,mul_left_comm K]
    refine le_trans ?_ (mul_le_mul hv hh (Real.exp_pos _).le (by positivity))
    rw [← Real.exp_add,Real.exp_le_exp]
    have hdn : (Q.natDegree:ℝ)+1 ≤ n := by exact_mod_cast hdeg.trans hd
    have hc' := mul_le_mul_of_nonneg_left hdn hc
    have ht := mul_le_mul_of_nonneg_left hle hη.le
    unfold l' at *
    linarith

def intPoly (a : Fin (d+1) → ℤ) : ℤ[X] := ∑ i, C (a i) * X^i.val

theorem intPoly_spec (a : Fin (d+1) → ℤ) (ha : a ≠ 0) {H : ℝ} (hh : 0 ≤ H)
    (hb : Small a H) : intPoly a ≠ 0 ∧ (intPoly a).natDegree ≤ d ∧
      CoeffBound (intPoly a) H ∧ ∀ x, Pev (intPoly a) x = value a x := by
  have hdeg : (intPoly a).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add,natDegree_X_pow]
    exact Nat.le_of_lt_succ i.isLt
  have hc (i : Fin (d+1)) : (intPoly a).coeff i.val = a i := by
    simp [intPoly,finsetSum_coeff,Fin.val_inj]
  refine ⟨?_,hdeg,?_,?_⟩
  · intro h
    apply ha
    ext i
    rw [← hc,h,coeff_zero,Pi.zero_apply]
  · intro i
    by_cases hi : i ≤ d
    · rw [show (intPoly a).coeff i = _ from hc ⟨i,by omega⟩]
      exact hb _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simpa
  · intro x
    simp [Pev,intPoly,Polynomial.map_sum,eval_finsetSum,value]

theorem linear_budget {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∀ᶠ t : ℕ in atTop, a ≤ b * t :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hb).eventually (eventually_ge_atTop a)

theorem moderate_window {A B ν : ℝ} (hw : (d:ℝ) ≤ w) (ha : 0 < A) (hb : 0 < B)
    (hν : 0 < ν) (hx : CenterEstimates d x) :
    ∃ T Q : ℕ, ∀ z : ℚ, Q ≤ z.den → (z:ℝ) ∈ Ioo (0:ℝ) 1 →
      |x-z| < 1/(z.den:ℝ)^2 → ∀ t ≥ T, Real.log z.den ≤ B*t →
      WindowBound (d+1) w (A*t) (ν*t) ((z:ℝ)-(z.den:ℝ)^(-(w+1)))
        ((z:ℝ)+(z.den:ℝ)^(-(w+1))) := by
  obtain ⟨K,hK,hs⟩ := sample_away d
  let η := ν / (2 * (A+B))
  have he : 0 < η := by unfold η; positivity
  have hη : η * (A+B) = ν/2 := by unfold η; field_simp
  obtain ⟨Q,hQ⟩ := hx η he
  let F := (Real.log 2 + w*Real.log (d+1)) * d
  obtain ⟨T,hT⟩ := eventually_atTop.mp (linear_budget (show 0 < ν/2 by positivity)
    (Real.log K + w*Real.log (d+1) + η*Real.log (d+1) + F))
  refine ⟨T,max Q (d+1),?_⟩
  intro z hq hz hz' t ht hlog l _ hl a hne hsize
  have hd : (d:ℝ)+1 ≤ z.den := by exact_mod_cast (le_max_right Q (d+1)).trans hq
  obtain ⟨hp,hdeg,hbound,heval⟩ := intPoly_spec a hne (by positivity) hsize
  have hbound' : CoeffBound (intPoly a) (Real.exp (Real.log (d+1)+l)) := by
    rw [Real.exp_add,Real.exp_log (by positivity)]
    simpa using hbound
  obtain ⟨y,hy,hh⟩ := factor_step hs hw he hz hd
    (hQ z ((le_max_left ..).trans hq) hz hz') d le_rfl _ hp hdeg _ hbound'
  have hden : (0:ℝ) < z.den := by exact_mod_cast z.pos
  refine ⟨y,⟨by linarith [hy.1, Real.rpow_pos_of_pos hden (-(w+1))],hy.2⟩,?_⟩
  rw [heval] at hh
  apply le_of_mul_le_mul_left _ hK
  apply le_trans _ hh
  conv_lhs => lhs; rw [← Real.exp_log hK]
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx' := mul_le_mul_of_nonneg_left (add_le_add hl hlog) he.le
  have hC := hT t ht
  unfold F at hC
  linarith [congrArg (fun a : ℝ => a * t) hη]

end
end BLSpectrum
