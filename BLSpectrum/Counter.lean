module
public import BLSpectrum.Gain
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

open scoped Topology
variable {x η : ℝ} {D : Fin m → ℤ[X]}

theorem trans_eval (hx : Transcendental ℚ x) {P : ℤ[X]} (hp : P ≠ 0) :
    Pev P x ≠ 0 := by
  have h : Transcendental ℤ x := hx.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro he
  rw [Pev,eval_map] at he
  apply hp
  apply (transcendental_iff.mp h) P
  rw [aeval_def]
  exact he

def RowBound (x : ℝ) (D : Fin m → ℤ[X]) (η : ℝ) : Prop :=
  ∃ Q : ℕ, ∀ z : ℚ, Q ≤ z.den → |x-z| < 1/(z.den:ℝ)^2 →
    ∀ l : ℝ, 0 ≤ l → ∀ a : Fin m → ℤ, Small a (Real.exp l) →
      rowValue D z a ≠ 0 → Real.exp (target m η z l) ≤ |rowValue D z a|

structure Counter (x : ℝ) (D : Fin m → ℤ[X]) (η : ℝ) where
  z : ℕ → ℚ
  l : ℕ → ℝ
  a : ℕ → Fin m → ℤ
  den : ∀ n, n + 2 ≤ (z n).den
  near : ∀ n, |x-z n| < 1/((z n).den:ℝ)^2
  pos : ∀ n, 0 ≤ l n
  small : ∀ n, Small (a n) (Real.exp (l n))
  nz : ∀ n, rowValue D (z n) (a n) ≠ 0
  bad : ∀ n, |rowValue D (z n) (a n)| < Real.exp (target m η (z n) (l n))

theorem extract_counter (h : ¬ RowBound x D η) : Nonempty (Counter x D η) := by
  unfold RowBound at h
  push Not at h
  choose z hz hn l hl a ha he hb using fun n => h (n+2)
  exact ⟨⟨z,l,a,hz,hn,hl,ha,he,hb⟩⟩

namespace Counter
variable (S : Counter x D η)

theorem den_top : Tendsto (fun n => (S.z n).den) atTop atTop :=
  tendsto_atTop_mono (f := fun n => n) (fun n => (Nat.le_add_right _ _).trans (S.den n)) tendsto_id

theorem real_top : Tendsto (fun n => ((S.z n).den:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp S.den_top

theorem clock_pos (n : ℕ) : 0 < clock (S.z n) (S.l n) := by
  have h : 1 < (S.z n).den := by have := S.den n; omega
  exact add_pos_of_pos_of_nonneg (Real.log_pos (by exact_mod_cast h)) (S.pos n)

theorem clock_top : Tendsto (fun n => clock (S.z n) (S.l n)) atTop atTop :=
  tendsto_atTop_mono (f := fun n => Real.log (S.z n).den)
    (fun n => le_add_of_nonneg_right (S.pos n)) (Real.tendsto_log_atTop.comp S.real_top)

theorem centers : Tendsto (fun n => (S.z n : ℝ)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => 1/((S.z n).den:ℝ)^2) ?_ ?_
  · intro n
    rw [Real.dist_eq,abs_sub_comm]
    exact (S.near n).le
  simp only [one_div]
  exact ((tendsto_pow_atTop (n := 2) (by decide)).comp S.real_top).inv_tendsto_atTop

theorem pivot (hx : Transcendental ℚ x) (S : Counter x D η) : ∃ i, Pev (D i) x ≠ 0 := by
  by_contra! h
  have hd (i) : D i = 0 := by
    by_contra he
    exact trans_eval hx he (h i)
  exact S.nz 0 (by simp [rowValue,hd,Pev])

theorem relation (hx : Transcendental ℚ x) (hreg : Regular x) (hη : 0 < η)
    (S : Counter x D η) :
    ∃ R : Fin m → ℤ[X], (∃ i, R i ≠ 0) ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ᶠ n in atTop, rowValue R (S.z (f n)) (S.a (f n)) = 0 := by
  obtain ⟨p,hp⟩ := S.pivot hx
  let d := ∑ i, (D i).natDegree
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)*(d+1)/η)
  have hN' := (div_lt_iff₀ hη).mp hN
  let L := N+d
  have hd (i) : N + (D i).natDegree ≤ L :=
    Nat.add_le_add_left (Finset.single_le_sum (f := fun i => (D i).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _
  let ρ := fun n => ratio (S.z n) (S.l n)
  obtain ⟨r,hr,f,hf,ht⟩ := isCompact_Icc.tendsto_subseq (x := ρ)
    (fun n => ratio_mem (S.pos n) (S.clock_pos n))
  let s := fun n => clock (S.z (f n)) (S.l (f n))
  let u := fun n => gain p N L η (ρ (f n))
  let Y := fun n => liftVector L (S.z (f n)) (S.a (f n))
  have hu (i) : Tendsto (fun n => u n i) atTop (𝓝 (gain p N L η r i)) :=
    ((gain_continuous p N L η i).tendsto r).comp ht
  have hY (n) (i) : |rowAt (liftMatrix D p N L) x (Y n) i| ≤ Real.exp (-u n i * s n) :=
    lift_est p hd (S.near _) (S.clock_pos _) (S.small _) (S.bad _) i
  obtain ⟨b,hb,he⟩ := generic_relation (s := s) (Y := Y) (u := u) hreg (lift_det hp hd)
    (S.clock_top.comp hf.tendsto_atTop) hu (gain_positive p hN' hr.1) (Eventually.of_forall hY)
  refine ⟨decode b,decode_ne hb,f,hf,?_⟩
  filter_upwards [he] with n hn using decode_value hn

end Counter
end
end BLSpectrum
