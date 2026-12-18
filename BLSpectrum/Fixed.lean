module
public import BLSpectrum.Base
public import Mathlib.Data.Finsupp.Encodable
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

def rowAt {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ[X]) (x : ℝ) (a : ι → ℤ) (i : ι) :=
  ∑ j, Pev (A i j) x * (a j : ℝ)

theorem weighted_row (A : System m) (x : ℝ) (b : Fin m → ℚ) (t : ℕ)
    (a : Fin m → ℤ) (i : Fin m) :
    (weighted A b t x *ᵥ vec a) i = Real.exp ((b i : ℝ)*t) * rowAt A x a i := by
  simp [weighted,scaleRows,realized,rowAt,mulVec,dotProduct,vec,Finset.mul_sum,mul_assoc]

def Short (A : System m) (b : Fin m → ℚ) (c : ℝ) (W : VSpace m) (t : ℕ) :=
  {x : ℝ | x ∈ Ioo (0:ℝ) 1 ∧ ∃ a : Fin m → ℤ, vec a ∉ W ∧
    ∀ i, |(weighted A b t x *ᵥ vec a) i| ≤ Real.exp (-c*t)}

theorem short_meas (A : System m) (b : Fin m → ℚ) (c : ℝ) (W : VSpace m) (t : ℕ) :
    MeasurableSet (Short A b c W t) := by
  classical
  unfold Short
  rw [Set.ofPred_and]
  apply MeasurableSet.inter measurableSet_Ioo
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  by_cases ha : vec a ∈ W
  · simp [ha]
  simp only [ha,not_false_eq_true,true_and,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  simp only [weighted_row]
  apply IsClosed.measurableSet
  apply isClosed_le _ continuous_const
  exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (Pev_continuous _).mul continuous_const)).abs

def Fixed (A : System m) (b : Fin m → ℚ) (c x : ℝ) : Prop :=
  ∃ p : Fin m → ℤ, p ≠ 0 ∧ ∀ᶠ t : ℕ in atTop, ∀ a : Fin m → ℤ,
    (∀ i, |(weighted A b t x *ᵥ vec a) i| ≤ Real.exp (-c*t)) → p ⬝ᵥ a = 0

theorem ae_fixed {A : System m} {b : Fin m → ℚ} {c z : ℝ}
    (hz : (realized A z).det ≠ 0) (hb : 0 < ∑ i, b i) (hc : 0 < c) :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → Fixed A b c x := by
  obtain ⟨W,hw,hd,hl,hg⟩ := maximal_slow hz hb
  have : NeZero m := ⟨(Nat.zero_le _ |>.trans_lt hd).ne'⟩
  obtain ⟨p,hp,hrel⟩ := integer_normal hw hd
  obtain ⟨T,hT,hbase⟩ := slow_bound hl
  obtain ⟨D,hD⟩ := system_degree A
  obtain ⟨f,hf,hev⟩ := summable_relative m (m*D) hc
  have ha : ∀ᵐ x : ℝ, ∀ᶠ t in atTop, x ∉ Short A b c W t := by
    refine ae_avoid hf ?_
    filter_upwards [hev,fast_bound hg T hT] with t he hh
    simpa [Real.volume_Ioo] using he (Fin m) (weighted A b t) 0 1
      (Short A b c W t) zero_lt_one (weighted_degree hD _ _) W T hT hw (hbase t) hh
      (short_meas ..) (fun _ hx => Ioo_subset_Icc_self hx.1) (fun _ hx => hx.2)
  filter_upwards [ha] with x hx
  intro hx'
  refine ⟨p,hp,?_⟩
  filter_upwards [hx] with t ht
  exact fun a h => hrel a (by by_contra hn; exact ht ⟨hx',a,hn,h⟩)

def Regular (x : ℝ) : Prop :=
  ∀ m : ℕ, ∀ A : System m, ∀ b : Fin m → ℚ, ∀ n : ℕ,
    (realized A x).det ≠ 0 → 0 < ∑ i, b i → Fixed A b (slack n) x

theorem ae_regular : ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → Regular x := by
  have h : ∀ᵐ x : ℝ, ∀ m : ℕ, ∀ A : System m, ∀ b : Fin m → ℚ, ∀ n : ℕ,
      x ∈ Ioo (0:ℝ) 1 → (realized A x).det ≠ 0 → 0 < ∑ i, b i → Fixed A b (slack n) x := by
    refine ae_all_iff.mpr fun m => ?_
    have : Countable ℤ[X] := (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
    have : Countable (System m) := Matrix.of.surjective.countable
    refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun b => ae_all_iff.mpr fun n => ?_
    by_cases h : (∃ z, (realized A z).det ≠ 0) ∧ 0 < ∑ i, b i
    · filter_upwards [ae_fixed (Classical.choose_spec h.1) h.2 (slack_pos n)] with x hx
      exact fun hmem _ _ => hx hmem
    exact Eventually.of_forall fun x _ he hb => False.elim (h ⟨⟨x,he⟩,hb⟩)
  filter_upwards [h] with x hx using fun hmem m A b n => hx m A b n hmem
end
end BLSpectrum
