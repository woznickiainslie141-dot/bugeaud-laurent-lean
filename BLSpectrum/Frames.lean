module
public import BLSpectrum.Statement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
@[expose] public section
open Matrix Set Module
open scoped Matrix
namespace BLSpectrum

noncomputable section
variable {m k : ℕ} {R : Type} [Fintype R] [Nonempty R]

abbrev Frame (m k : ℕ) := Matrix (Fin m) (Fin k) ℤ
abbrev Ambient (m : ℕ) := Fin m → ℝ
abbrev VSpace (m : ℕ) := Submodule ℝ (Ambient m)

def realMat (B : Frame m k) : Matrix (Fin m) (Fin k) ℝ := B.map (fun x => (x : ℝ))
def space (B : Frame m k) : VSpace m := Submodule.span ℝ (Set.range (realMat B).col)
def Free (B : Frame m k) : Prop := LinearIndependent ℝ (realMat B).col
def minor {R : Type} (B : Matrix R (Fin k) ℝ) (I : Fin k → R) :=
  (B.submatrix I id).det

def size (B : Matrix R (Fin k) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun I => |minor B I|)

theorem minor_le (B : Matrix R (Fin k) ℝ) (I : Fin k → R) : |minor B I| ≤ size B :=
  Finset.le_sup' (f := fun I => |minor B I|) (Finset.mem_univ _)

theorem size_le {B : Matrix R (Fin k) ℝ} {r : ℝ} (h : ∀ I, |minor B I| ≤ r) :
    size B ≤ r := Finset.sup'_le _ _ (fun i _ => h i)

theorem size_attained (B : Matrix R (Fin k) ℝ) : ∃ I, size B = |minor B I| := by
  obtain ⟨I,_,h⟩ := Finset.exists_max_image Finset.univ (fun I => |minor B I|)
    Finset.univ_nonempty
  exact ⟨I, le_antisymm (size_le fun i => h i (Finset.mem_univ _)) (minor_le B I)⟩

theorem free_dim {B : Frame m k} (hB : Free B) : finrank ℝ (space B) = k := by
  unfold space
  rw [finrank_span_eq_card hB, Fintype.card_fin]

omit [Nonempty R] in
theorem exists_minor {B : Matrix R (Fin k) ℝ} (h : LinearIndependent ℝ B.col) :
    ∃ I, minor B I ≠ 0 := by
  obtain ⟨κ,a,_,hsp,hli⟩ := exists_linearIndependent' ℝ B.row
  have := hli.finite
  let _ := Fintype.ofFinite κ
  have he : Fintype.card κ = Fintype.card (Fin k) := by
    rw [← finrank_span_eq_card hli, hsp, ← rank_eq_finrank_span_row,
      rank_eq_finrank_span_cols, finrank_span_eq_card h]
  let e := (Fintype.equivOfCardEq he).symm
  refine ⟨a ∘ e, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
  exact hli.comp e e.injective

theorem real_minor_cast (B : Frame m k) (I : Fin k → Fin m) :
    minor (realMat B) I = ((B.submatrix I id).det : ℝ) :=
  (Int.cast_det _).symm

omit [Fintype R] [Nonempty R] in
theorem minor_mul (B : Matrix R (Fin k) ℝ) (U : Matrix (Fin k) (Fin k) ℝ) (I : Fin k → R) :
    minor (B * U) I = minor B I * U.det := by
  unfold minor
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul]

theorem change_of_frame {B C : Frame m k} (h : space C ≤ space B) :
    ∃ U : Matrix (Fin k) (Fin k) ℝ, realMat C = realMat B * U := by
  have hh (i : Fin k) : (realMat C).col i ∈ LinearMap.range (realMat B).mulVecLin := by
    rw [range_mulVecLin]
    exact h (Submodule.subset_span (Set.mem_range_self i))
  choose u hu using fun i => LinearMap.mem_range.mp (hh i)
  refine ⟨Matrix.of fun i j => u j i, ?_⟩
  ext i j
  exact (congrFun (hu j) i).symm

def Represents (V : VSpace m) (B : Frame m k) : Prop := space B = V ∧ Free B

def RationalSpace (V : VSpace m) : Prop := ∃ k, ∃ B : Frame m k, Represents V B

theorem minimal_frame {V : VSpace m} (hV : RationalSpace V) :
    ∃ B : Frame m (finrank ℝ V), Represents V B ∧
      ∀ C : Frame m (finrank ℝ V), Represents V C →
      ∃ U : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ,
        realMat C = realMat B * U ∧ 1 ≤ |U.det| := by
  classical
  obtain ⟨k,A,hA⟩ := hV
  have hk : finrank ℝ V = k := hA.1 ▸ free_dim hA.2
  rw [hk]
  obtain ⟨I,hI⟩ := exists_minor hA.2
  let p (n : ℕ) := ∃ B : Frame m k, Represents V B ∧ minor (realMat B) I ≠ 0 ∧
    (B.submatrix I id).det.natAbs = n
  have hp : ∃ n, p n := ⟨_,A,hA,hI,rfl⟩
  obtain ⟨B,hB,hne,hmin⟩ := Nat.find_spec hp
  refine ⟨B,hB,?_⟩
  intro C hC
  obtain ⟨U,hU⟩ := change_of_frame (hC.1.trans hB.1.symm).le
  obtain ⟨J,hJ⟩ := exists_minor hC.2
  rw [hU,minor_mul] at hJ
  have hdet := right_ne_zero_of_mul hJ
  have hc : minor (realMat C) I ≠ 0 := by rw [hU,minor_mul]; exact mul_ne_zero hne hdet
  have hm : (B.submatrix I id).det.natAbs ≤ (C.submatrix I id).det.natAbs := by
    rw [hmin]
    exact Nat.find_min' hp ⟨C,hC,hc,rfl⟩
  have hab : |minor (realMat B) I| ≤ |minor (realMat C) I| := by
    rw [real_minor_cast,real_minor_cast]
    have hh := Int.ofNat_le.mpr hm
    simp only [Int.natCast_natAbs] at hh
    exact_mod_cast hh
  rw [hU,minor_mul,abs_mul] at hab
  exact ⟨U,hU, (le_mul_iff_one_le_right (abs_pos.mpr hne)).mp hab⟩

open scoped Classical in
def chosen (V : VSpace m) : Frame m (finrank ℝ V) :=
  if h : RationalSpace V then (minimal_frame h).choose else 0

theorem chosen_rep {V : VSpace m} (h : RationalSpace V) : Represents V (chosen V) := by
  rw [chosen,dite_eq_left h]
  exact (minimal_frame h).choose_spec.1

theorem chosen_le (g : Matrix R (Fin m) ℝ) {V : VSpace m} {C : Frame m k}
    (hc : Represents V C) :
    size (g * realMat (chosen V)) ≤ size (g * realMat C) := by
  have e : finrank ℝ V = k := hc.1 ▸ free_dim hc.2
  subst k
  have h : RationalSpace V := ⟨_,C,hc⟩
  rw [chosen,dite_eq_left h]
  obtain ⟨U,hu,hd⟩ := (minimal_frame h).choose_spec.2 C hc
  rw [hu, ← Matrix.mul_assoc]
  refine size_le fun I => le_trans ?_ (minor_le _ I)
  rw [minor_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) hd

def vec (a : Fin m → ℤ) : Ambient m := fun i => (a i : ℝ)

def extend (B : Frame m k) (a : Fin m → ℤ) : Frame m (k+1) :=
  Matrix.of fun i j => Fin.cons (α := fun _ : Fin (k+1) => ℤ) (a i) (B i) j

theorem extend_col (B : Frame m k) (a : Fin m → ℤ) :
    (realMat (extend B a)).col = Fin.cons (vec a) (realMat B).col := by
  funext i j
  cases i using Fin.cases
  · rw [Fin.cons_zero]; simp [Matrix.col,realMat,extend,vec]
  · rw [Fin.cons_succ]; simp [Matrix.col,realMat,extend]

theorem extend_free {B : Frame m k} {a : Fin m → ℤ} (hb : Free B)
    (ha : vec a ∉ space B) : Free (extend B a) := by
  rw [Free,extend_col]
  exact LinearIndependent.finCons hb ha

theorem extend_space (B : Frame m k) (a : Fin m → ℤ) :
    space (extend B a) = Submodule.span ℝ {vec a} ⊔ space B := by
  have hr : Set.range (Fin.cons (vec a) (realMat B).col : Fin (k+1) → Ambient m) =
      {vec a} ∪ Set.range (realMat B).col := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => left; simp
      | succ j => right; exact ⟨j,by simp⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨0,by simp⟩
      · exact ⟨j.succ,by simp⟩
  rw [space,extend_col,hr,Submodule.span_union,space]

theorem extend_minor (g : Matrix R (Fin m) ℝ) (B : Frame m k) (a : Fin m → ℤ)
    {θ : ℝ} (ha : ∀ i, |(g *ᵥ vec a) i| ≤ θ) :
    size (g * realMat (extend B a)) ≤ (k+1 : ℝ) * θ * size (g * realMat B) := by
  apply size_le
  intro I
  unfold minor
  rw [det_succ_column_zero]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun _ => θ * size (g * realMat B)) ?_)
    (by simp [mul_assoc])
  intro i _
  have h₁ : (g * realMat (extend B a)).submatrix I id i 0 = (g *ᵥ vec a) (I i) := by
    simp [submatrix_apply,Matrix.mul_apply,realMat,extend,mulVec,dotProduct,vec]
  have h₂ : ((g * realMat (extend B a)).submatrix I id).submatrix i.succAbove Fin.succ =
      (g * realMat B).submatrix (I ∘ i.succAbove) id := by
    ext j l
    simp [submatrix_apply, Matrix.mul_apply,realMat,extend]
  rw [h₁,h₂,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mul_le_mul (ha (I i)) (minor_le (g * realMat B) (I ∘ i.succAbove))
    (abs_nonneg _) ((abs_nonneg _).trans (ha (I i)))

omit [Fintype R] [Nonempty R] in
theorem rational_bot (m : ℕ) : RationalSpace (⊥ : VSpace m) := by
  refine ⟨0,0,?_,?_⟩
  · simp [space,Set.range_eq_empty]
  · exact linearIndependent_empty_type

theorem size_bot (g : Matrix R (Fin m) ℝ) :
    size (g * realMat (chosen (⊥ : VSpace m))) = 1 := by
  obtain ⟨I,hI⟩ := size_attained (g * realMat (chosen (⊥ : VSpace m)))
  have : IsEmpty (Fin (finrank ℝ (⊥ : VSpace m))) := by simp
  rw [hI,minor,Matrix.det_isEmpty,abs_one]

end
end BLSpectrum
