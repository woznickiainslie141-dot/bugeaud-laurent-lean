module
public import BLSpectrum.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section
open Filter
namespace BLSpectrum

variable {d q : ℕ}

theorem residue_relation (hd : 1 ≤ d) (hq : 0 < q) (u : Fin d → ℤ) :
    ∃ (a : Fin d → ℤ) (c : ℤ), a ≠ 0 ∧ (∀ i, |(a i : ℝ)| ≤ (q : ℝ) ^ (d : ℝ)⁻¹) ∧
      ∑ i, a i * u i = (q : ℤ) * c := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let N := ⌊(q : ℝ) ^ (d : ℝ)⁻¹⌋₊
  have hN : q < (N+1)^d := by
    have hh : (q : ℝ) ^ (d : ℝ)⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow := pow_lt_pow_left₀ hh (by positivity) (show d ≠ 0 by omega)
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at hpow
    exact_mod_cast hpow
  let f (v : Fin d → Fin (N+1)) := ∑ i, (v i).val * u i
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v => (f v : ZMod q)) (by simp [ZMod.card, hN])
  have hdvd : (q : ℤ) ∣ f v - f w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨c,hc⟩ := hdvd
  refine ⟨fun i => (v i).val - (w i).val, c, ?_, ?_, ?_⟩
  · intro ha
    apply hne
    ext i
    have h := congrFun ha i
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at h
    exact h
  · intro i
    have hv : ((v i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
    have hw : ((w i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (w i).isLt
    refine le_trans ?_ (show (N : ℝ) ≤ _ from Nat.floor_le (by positivity))
    push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v i).val, Nat.cast_nonneg (α := ℝ) (w i).val]
  · simpa only [sub_mul, Finset.sum_sub_distrib] using hc

def value {n : ℕ} (a : Fin n → ℤ) (x : ℝ) : ℝ := ∑ i, (a i : ℝ) * x ^ i.val

def Small {n : ℕ} (a : Fin n → ℤ) (H : ℝ) : Prop := ∀ i, |(a i : ℝ)| ≤ H

theorem sum_bound (f : Fin d → ℝ) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ (d : ℝ) * B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i))

theorem dual_witness {x t : ℝ} (hd : 1 ≤ d) (hq : 0 < q) (hx : |x| ≤ 1) (ht : 0 ≤ t)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ d → ∃ p : ℤ, |(q : ℝ) * x^i - p| ≤ (q : ℝ)^(-t)) :
    ∃ a : Fin (d+1) → ℤ, a ≠ 0 ∧ Small a (2 * d * (q : ℝ)^(d : ℝ)⁻¹) ∧
      |value a x| ≤ (d : ℝ) * (q : ℝ)^((d : ℝ)⁻¹ - 1 - t) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  choose u hu using (fun i : Fin d => hp (i.val + 1) (by omega) i.isLt)
  have hu' (i : Fin d) : |(u i : ℝ)| ≤ 2 * q := by
    have h₁ := (hu i).trans (Real.rpow_le_one_of_one_le_of_nonpos hq' (neg_nonpos.mpr ht))
    have h₂ : |(q : ℝ) * x^(i.val+1)| ≤ (q : ℝ) := by
      rw [abs_mul, abs_of_pos hpos, abs_pow]
      exact mul_le_of_le_one_right hpos.le (pow_le_one₀ (abs_nonneg x) hx)
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  obtain ⟨a,c,ha,ha',he⟩ := residue_relation hd hq u
  have he' : ∑ i, (a i : ℝ) * (u i : ℝ) = q * (c : ℝ) := by exact_mod_cast he
  let v : Fin (d+1) → ℤ := Fin.cons (-c) a
  have vc : v 0 = -c := by simp [v]
  have va (i : Fin d) : v i.succ = a i := by simp [v]
  refine ⟨v, fun hv => ha (funext fun i => (va i).symm.trans (congrFun hv i.succ)), ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [vc, Int.cast_neg, abs_neg]
      apply le_of_mul_le_mul_left _ hpos
      rw [← abs_of_pos hpos, ← abs_mul, ← he', abs_of_pos hpos]
      convert sum_bound (fun i => (a i : ℝ) * (u i : ℝ))
        (B := (q : ℝ)^(d : ℝ)⁻¹ * (2*q))
        (fun i => by rw [abs_mul]; exact mul_le_mul (ha' i) (hu' i) (abs_nonneg _) (by positivity)) using 1
      ring
    | succ i =>
      rw [va]
      exact (ha' i).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · have heq : (q : ℝ) * value v x =
        ∑ i, (a i : ℝ) * ((q : ℝ) * x^(i.val+1) - (u i : ℝ)) := by
      simp only [value, Fin.sum_univ_succ, vc, va, Fin.val_zero, pow_zero, Fin.val_succ,
        Int.cast_neg, mul_sub, Finset.sum_sub_distrib, he']
      rw [mul_add, Finset.mul_sum]
      simp_rw [mul_left_comm (q : ℝ) (a _ : ℝ)]
      ring
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos, ← abs_mul, heq, abs_of_pos hpos]
    apply le_trans (sum_bound _ (B := (q : ℝ)^(d : ℝ)⁻¹ * (q : ℝ)^(-t)) ?_)
    · rw [← Real.rpow_add hpos, mul_left_comm, show (d : ℝ)⁻¹ + -t = 1 + ((d : ℝ)⁻¹ - 1 - t) by ring,
        Real.rpow_add hpos, Real.rpow_one]
    · intro i
      rw [abs_mul]
      exact mul_le_mul (ha' i) (hu i) (abs_nonneg _) (by positivity)


def PolyAvoid (d : ℕ) (x w : ℝ) : Prop :=
  ∀ r : ℝ, w < r → ∀ᶠ H : ℝ in atTop, ∀ a : Fin (d+1) → ℤ,
    a ≠ 0 → Small a H → H^(-r) < |value a x|

theorem upper_transfer {x t w : ℝ} (hd : 1 ≤ d) (hx : |x| ≤ 1) (h : PolyAvoid d x w)
    (ht : 0 ≤ t) (hw : w < (d : ℝ) * (1+t) - 1) : ¬ Frequent d x t := by
  intro hf
  obtain ⟨r,hr,hr'⟩ := exists_between hw
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let e : ℝ := (d : ℝ)⁻¹ * (-r) - ((d : ℝ)⁻¹ - 1 - t)
  have he : 0 < e := by
    apply pos_of_mul_pos_left _ hd'.le
    unfold e
    field_simp
    linarith
  have hv : Tendsto (fun q : ℕ => (q : ℝ)^(d : ℝ)⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hv' : Tendsto (fun q : ℕ => 2 * (d : ℝ) * (q : ℝ)^(d : ℝ)⁻¹) atTop atTop :=
    hv.const_mul_atTop (by positivity)
  have hlarge : ∀ᶠ q : ℕ in atTop, (d : ℝ) / (2*d : ℝ)^(-r) ≤ (q : ℝ)^e :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hv'.eventually (h r hr)).and hlarge)
  obtain ⟨q,hq,hp⟩ := hf N
  have hq' : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq'
  obtain ⟨a,ha,hsize,hval⟩ := dual_witness hd hq' hx ht hp
  obtain ⟨hl,hg⟩ := hN q hq.le
  apply (hl a ha hsize).not_ge
  refine hval.trans ?_
  have hh := (div_le_iff₀ (by positivity)).mp hg
  calc
    _ ≤ (q : ℝ)^e * (2*d : ℝ)^(-r) * (q : ℝ)^((d : ℝ)⁻¹ - 1 - t) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by
      unfold e
      rw [mul_comm ((q : ℝ)^(_ - _)), mul_assoc, ← Real.rpow_add hqR,
        sub_add_cancel, Real.rpow_mul hqR.le,
        Real.mul_rpow (show (0:ℝ) ≤ 2*d by positivity) (by positivity)]

end BLSpectrum
