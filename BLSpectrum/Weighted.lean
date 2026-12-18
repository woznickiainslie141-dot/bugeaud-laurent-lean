module
public import BLSpectrum.Large
public import BLSpectrum.Relative
@[expose] public section
open Matrix Set Module Polynomial MeasureTheory Filter
open scoped ENNReal
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

abbrev System (m : ℕ) := Matrix (Fin m) (Fin m) ℤ[X]

def realized (A : System m) (x : ℝ) := A.map (fun p => Pev p x)

def weighted (A : System m) (b : Fin m → ℚ) (t : ℕ) (x : ℝ) :=
  scaleRows (fun i => Real.exp ((b i : ℝ)*t)) (realized A x)

def block (A : System m) (B : Frame m k) (I : Fin k → Fin m) : ℤ[X] :=
  ((A * B.map (fun n => C n)).submatrix I id).det

def wt (b : Fin m → ℚ) (I : Fin k → Fin m) := ∑ i, b (I i)

theorem block_eval (A : System m) (B : Frame m k) (I : Fin k → Fin m) (x : ℝ) :
    Pev (block A B I) x = minor (realized A x * realMat B) I := by
  let φ := (evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
  change φ _ = _
  unfold block minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ ((A * B.map (fun n => C n)) (I i) j) = (realized A x * realMat B) (I i) j
  simp only [Matrix.mul_apply, map_sum, map_mul]
  simp [φ,realized,Pev,realMat]

theorem weighted_minor (A : System m) (b : Fin m → ℚ) (B : Frame m k)
    (I : Fin k → Fin m) (t : ℕ) (x : ℝ) :
    minor (weighted A b t x * realMat B) I =
      Real.exp ((wt b I : ℝ)*t) * Pev (block A B I) x := by
  rw [weighted,scale_mul,scale_minor,block_eval]
  simp [wt, Finset.sum_mul, Real.exp_sum]

def degAtMost (A : System m) (D : ℕ) : Prop := ∀ i j, (A i j).natDegree ≤ D

theorem system_degree (A : System m) : ∃ D, degAtMost A D := by
  let D := ∑ i, ∑ j, (A i j).natDegree
  refine ⟨D,fun i j => ?_⟩
  apply le_trans (Finset.single_le_sum (f := fun l => (A i l).natDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun l => ∑ p, (A l p).natDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem block_degree {A : System m} {D : ℕ} (hd : degAtMost A D)
    (B : Frame m k) (I : Fin k → Fin m) (hk : k ≤ m) :
    (block A B I).natDegree ≤ m * D := by
  refine (degree_det _ (D := D) ?_).trans (Nat.mul_le_mul_right D hk)
  intro i j
  simp only [Matrix.mul_apply,submatrix_apply,Matrix.map_apply]
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact hd _ _)

theorem weighted_degree {A : System m} {D : ℕ} (hd : degAtMost A D)
    (b : Fin m → ℚ) (t : ℕ) : MinorsDegree (weighted A b t) (m * D) := by
  apply minors_degree
  intro i j
  refine ⟨C (Real.exp ((b i : ℝ)*t)) * (A i j).map (Int.castRingHom ℝ), ?_, ?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact natDegree_map_le.trans (hd _ _)
  · intro x
    simp [weighted, scaleRows, realized, Pev]

theorem independent_block {A : System m} {x : ℝ} (hx : (realized A x).det ≠ 0)
    {B : Frame m k} (hb : Free B) :
    LinearIndependent ℝ (realized A x * realMat B).col := by
  apply mulVec_injective_iff.mp
  intro u v he
  rw [← mulVec_mulVec,← mulVec_mulVec] at he
  exact (mulVec_injective_iff.mpr hb) ((mulVec_injective_iff.mpr
    (linearIndependent_cols_of_det_ne_zero hx)) he)

theorem nonzero_block {A : System m} {x : ℝ} (hx : (realized A x).det ≠ 0)
    {B : Frame m k} (hb : Free B) : ∃ I, block A B I ≠ 0 := by
  obtain ⟨I,hI⟩ := exists_minor (independent_block hx hb)
  rw [← block_eval] at hI
  exact ⟨I,fun h => hI (by simp [h,Pev])⟩

theorem full_block {A : System m} {x : ℝ} (hx : (realized A x).det ≠ 0)
    {B : Frame m m} (hb : Free B) : block A B id ≠ 0 := by
  have hn := nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col (independent_block hx hb))
  intro he
  have hh := block_eval A B id x
  rw [minor,submatrix_id_id,he] at hh
  exact hn (by simpa [Pev] using hh.symm)

end
end BLSpectrum
