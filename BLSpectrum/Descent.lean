module
public import BLSpectrum.Counter
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

open scoped Topology
variable {x η : ℝ}

def eliminate (D R : Fin (m+1) → ℤ[X]) (i : Fin (m+1)) (j : Fin m) :=
  R i * D (i.succAbove j) - D i * R (i.succAbove j)

theorem eliminate_eval (D R : Fin (m+1) → ℤ[X]) (i : Fin (m+1))
    {a : Fin (m+1) → ℤ} {y : ℝ} (h : rowValue R y a = 0) :
    rowValue (eliminate D R i) y (a ∘ i.succAbove) = Pev (R i) y * rowValue D y a := by
  have h' : rowValue (eliminate D R i) y (a ∘ i.succAbove) =
      Pev (R i) y * rowValue D y a - Pev (D i) y * rowValue R y a := by
    conv_rhs =>
      unfold rowValue
      rw [Fin.sum_univ_succAbove (fun j => Pev (D j) y * (a j : ℝ)) i,
          Fin.sum_univ_succAbove (fun j => Pev (R j) y * (a j : ℝ)) i]
    simp only [rowValue,eliminate,Function.comp_apply,Pev,Polynomial.map_sub,Polynomial.map_mul,
      eval_sub,eval_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    ring
  rw [h',h,mul_zero,sub_zero]

theorem contradict_drop {y : ℚ} {l v w : ℝ} (m : ℕ) (hl : 0 ≤ l)
    (hw : |w| < Real.exp (η/2 * clock y l))
    (hv : |v| < Real.exp (target (m+1) η y l))
    (hb : Real.exp (target m (η/2) y l) ≤ |w*v|) : False := by
  rw [abs_mul] at hb
  apply (lt_irrefl (Real.exp (target m (η/2) y l)))
  refine lt_of_le_of_lt hb ?_
  refine lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw.le (abs_nonneg _))
    (mul_lt_mul_of_pos_left hv (Real.exp_pos _))) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold target
  push_cast
  linarith

theorem center_row_bound (hx : Transcendental ℚ x) (hreg : Regular x)
    (m : ℕ) (D : Fin m → ℤ[X]) (η : ℝ) (hη : 0 < η) : RowBound x D η := by
  induction m generalizing η with
  | zero =>
    refine ⟨0, fun z _ _ l _ a _ hn => ?_⟩
    exact (hn (by simp [rowValue])).elim
  | succ m ih =>
    by_contra h
    obtain ⟨S⟩ := extract_counter h
    obtain ⟨R,⟨i,hi⟩,f,hf,he⟩ := S.relation hx hreg hη
    have hp := trans_eval hx hi
    have hhalf : 0 < η/2 := half_pos hη
    obtain ⟨Q,hQ⟩ := ih (eliminate D R i) (η/2) hhalf
    have ht : Tendsto (fun n => Pev (R i) (S.z n)) atTop (𝓝 (Pev (R i) x)) :=
      ((Pev_continuous _).tendsto x).comp S.centers
    have hg : Tendsto (fun n => Real.exp (η/2 * clock (S.z n) (S.l n))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (S.clock_top.const_mul_atTop hhalf)
    have hu : ∀ᶠ n in atTop,
        |Pev (R i) (S.z n)| < Real.exp (η/2 * clock (S.z n) (S.l n)) := by
      filter_upwards [ht.abs.eventually_lt_const (lt_add_one _),
        hg.eventually (eventually_ge_atTop (|Pev (R i) x|+1))] with n hn hn' using hn.trans_le hn'
    obtain ⟨n,hr,hn,hb,hq⟩ := (he.and (hf.tendsto_atTop.eventually
      ((ht.eventually_ne hp).and (hu.and (S.den_top.eventually (eventually_ge_atTop Q)))))).exists
    have H := hQ (S.z (f n)) hq (S.near _) (S.l (f n)) (S.pos _)
      (S.a (f n) ∘ i.succAbove) (fun j => S.small _ _)
    rw [eliminate_eval D R i hr] at H
    exact contradict_drop m (S.pos _) hb (S.bad _) (H (mul_ne_zero hn (S.nz _)))

theorem center_estimates (hx : Transcendental ℚ x) (hreg : Regular x) (d : ℕ) :
    CenterEstimates d x := by
  intro η hη
  let D : Fin (d+1) → ℤ[X] := fun i => X^i.val
  obtain ⟨Q,hQ⟩ := center_row_bound hx hreg (d+1) D η hη
  refine ⟨Q,fun z hq _ hz l hl P hd ha hn => ?_⟩
  let a : Fin (d+1) → ℤ := fun i => P.coeff i.val
  have he : rowValue D z a = Pev P z := by
    rw [Pev,← eval_of_coeff (natDegree_map_le.trans hd)]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pev,D,a,coeff_map,mul_comm]
  have h := hQ z hq hz l hl a (fun i => ha _) (by rwa [he])
  rw [he,target,clock,Nat.cast_add,Nat.cast_one,show 1-((d:ℝ)+1) = -d by ring] at h
  exact h

theorem bugeaud_laurent : SpectrumProblem := by
  refine spectrum_of_centers fun d _ => ?_
  filter_upwards [ae_transcendental,ae_regular] with x hx hreg
  exact fun hmem => center_estimates hx (hreg hmem) d
end
end BLSpectrum
