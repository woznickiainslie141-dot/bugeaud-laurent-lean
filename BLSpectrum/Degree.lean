module
public import BLSpectrum.Nondivergence
@[expose] public section
open Matrix Set Module Polynomial
namespace BLSpectrum
noncomputable section
variable {m k : ℕ} {R : Type} [Fintype R] [Nonempty R]

theorem degree_det {S : Type*} [CommRing S] (A : Matrix (Fin k) (Fin k) S[X])
    {D : ℕ} (hA : ∀ i j, (A i j).natDegree ≤ D) : A.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le ..).trans ((natDegree_prod_le ..).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA (σ i) i))

omit [Fintype R] [Nonempty R] in
theorem minors_degree {g : ℝ → Matrix R (Fin m) ℝ} (D : ℕ)
    (h : ∀ i j, ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∀ x : ℝ, g x i j = P.eval x) :
    MinorsDegree g (m * D) := by
  choose P hd he using h
  intro k hk B I
  let M : Matrix (Fin k) (Fin k) ℝ[X] :=
    Matrix.of fun i j => ∑ l, P (I i) l * C (realMat B l j)
  refine ⟨M.det,?_,?_⟩
  · refine (degree_det M (D := D) ?_).trans (Nat.mul_le_mul_right D hk)
    intro i j
    simp only [M,of_apply]
    apply natDegree_sum_le_of_forall_le
    intro l _
    apply natDegree_mul_le.trans
    simpa using hd (I i) l
  · intro y
    unfold minor
    change _ = evalRingHom y M.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M,Matrix.mul_apply,he, Polynomial.eval_finsetSum]

/-- The row weights factor out of each minor, including repeated row selections. -/
def scaleRows {ι κ : Type} (c : ι → ℝ) (A : Matrix ι κ ℝ) :=
  Matrix.of fun i j => c i * A i j

omit [Fintype R] [Nonempty R] in
theorem scale_mul (c : R → ℝ) (A : Matrix R (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    scaleRows c A * B = scaleRows c (A * B) := by
  ext i j
  simp [scaleRows, Matrix.mul_apply,Finset.mul_sum,mul_assoc]

omit [Fintype R] [Nonempty R] in
theorem scale_minor (c : R → ℝ) (A : Matrix R (Fin k) ℝ) (I : Fin k → R) :
    minor (scaleRows c A) I = (∏ i, c (I i)) * minor A I :=
  Matrix.det_mul_column (c ∘ I) (A.submatrix I id)

end
end BLSpectrum
