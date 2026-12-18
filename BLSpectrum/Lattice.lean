module
public import BLSpectrum.Frames
public import BLSpectrum.Relation
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
@[expose] public section
open Matrix Set Module
open scoped Matrix
namespace BLSpectrum
noncomputable section
variable {m k : ℕ}

theorem image_card (A : Frame k k) (hd : A.det ≠ 0) :
    Nat.card ((Fin k → ℤ) ⧸ A.mulVecLin.range) = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin :=
    mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero hd)
  let e := LinearEquiv.ofInjective A.mulVecLin hinj
  rw [← Submodule.natAbs_det_equiv A.mulVecLin.range e]
  change (LinearMap.det A.mulVecLin).natAbs = _
  rw [← Matrix.toLin'_apply',LinearMap.det_toLin']

theorem small_lattice_member (A : Frame k k) (hd : A.det ≠ 0) {L : ℝ}
    (hL : 0 ≤ L) (hcard : |(A.det : ℝ)| ≤ L^k) (hk : 0 < k) :
    ∃ v : Fin k → ℤ, A *ᵥ v ≠ 0 ∧ Small (A *ᵥ v) L := by
  let N := ⌊L⌋₊
  let Q := (Fin k → ℤ) ⧸ A.mulVecLin.range
  have hq : Nat.card Q = A.det.natAbs := image_card A hd
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hq]; simpa)
  let _ := Fintype.ofFinite Q
  have he : Fintype.card Q < Fintype.card (Fin k → Fin (N+1)) := by
    rw [← Nat.card_eq_fintype_card,hq,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    have h := hcard.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one L) hL hk.ne')
    have he : (A.det.natAbs : ℝ) = |(A.det : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← he] at h
    exact_mod_cast h
  let f (u : Fin k → Fin (N+1)) : Fin k → ℤ := fun i => (u i).val
  obtain ⟨u,w,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u => (Submodule.Quotient.mk (f u) : Q)) he
  obtain ⟨v,hv⟩ := (Submodule.Quotient.eq A.mulVecLin.range).mp heq
  rw [Matrix.mulVecLin_apply] at hv
  refine ⟨v,?_,?_⟩
  · rw [hv,Ne,sub_eq_zero]
    intro h
    apply hne
    ext i
    simpa [f] using congrFun h i
  · rw [hv]
    intro i
    apply le_trans _ (Nat.floor_le hL)
    simp only [Pi.sub_apply,f,Int.cast_sub,Int.cast_natCast]
    have hu : ((u i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (u i).isLt
    have hw : ((w i).val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (w i).isLt
    change |_ - _| ≤ (N : ℝ)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u i).val, Nat.cast_nonneg (α := ℝ) (w i).val]

theorem row_cramer {A : Matrix (Fin k) (Fin k) ℝ} (b v : Fin k → ℝ) :
    A.det * (b ⬝ᵥ v) = ∑ i, (A.updateRow i b).det * (A *ᵥ v) i := by
  have h := mulVec_cramer Aᵀ b
  rw [mulVec_transpose, det_transpose] at h
  have he : A.det * (b ⬝ᵥ v) = (Aᵀ.cramer b) ⬝ᵥ A *ᵥ v := by
    rw [dotProduct_mulVec,h,smul_dotProduct,smul_eq_mul]
  rw [he]
  simp only [dotProduct,cramer_apply,updateCol_transpose,det_transpose]

theorem row_bound {A : Matrix (Fin k) (Fin k) ℝ} {b v : Fin k → ℝ}
    {H D : ℝ} (hd : 0 ≤ D) (hb : ∀ i, |(A.updateRow i b).det| ≤ D)
    (hv : ∀ i, |(A *ᵥ v) i| ≤ H) :
    |A.det| * |b ⬝ᵥ v| ≤ k * (D * H) := by
  rw [← abs_mul,row_cramer]
  apply sum_bound
  intro i
  rw [abs_mul]
  exact mul_le_mul (hb i) (hv i) (abs_nonneg _) hd


theorem vec_mul (B : Frame m k) (v : Fin k → ℤ) :
    vec (B *ᵥ v) = realMat B *ᵥ vec v := by
  ext i
  simp [vec,realMat,mulVec,dotProduct]

theorem minor_update {R : Type} (B : Matrix R (Fin k) ℝ) (I : Fin k → R)
    (i : Fin k) (j : R) :
    (B.submatrix I id).updateRow i (B j) = B.submatrix (Function.update I i j) id := by
  ext t l
  by_cases h : t = i <;> simp [h,updateRow_apply]

/-- One lattice vector controls every possible extra evaluation row simultaneously. -/
theorem frame_lift [NeZero m] (B : Frame m k) (hB : Free B) (hk : 0 < k)
    (I : Fin k → Fin m) (hI : size (realMat B) = |minor (realMat B) I|)
    {L : ℝ} (hL : 0 ≤ L) (hsize : size (realMat B) ≤ L^k) :
    ∃ a : Fin m → ℤ, a ≠ 0 ∧ Small a (k * L) ∧
      ∀ b : Fin m → ℝ, ∃ i : Fin k, size (realMat B) * |b ⬝ᵥ vec a| ≤
        k * (|((realMat B).submatrix I id |>.updateRow i (b ᵥ* realMat B)).det| * L) := by
  let A := B.submatrix I id
  let M := (realMat B).submatrix I id
  obtain ⟨J,hJ⟩ := exists_minor hB
  have hp := (abs_pos.mpr hJ).trans_le (minor_le _ J)
  have hD : size (realMat B) = |(A.det : ℝ)| := hI.trans (congrArg abs (real_minor_cast _ _))
  have hd : A.det ≠ 0 := by
    rw [hD] at hp
    exact_mod_cast abs_pos.mp hp
  obtain ⟨v,hv,hsmall⟩ := small_lattice_member A hd hL (hD ▸ hsize) hk
  have hMv : ∀ i, |(M *ᵥ vec v) i| ≤ L := by
    intro i
    have h : |vec (A *ᵥ v) i| ≤ L := hsmall i
    rw [vec_mul] at h
    exact h
  have hI' : size (realMat B) = |M.det| := hI
  refine ⟨B *ᵥ v, ?_, ?_, ?_⟩
  · intro e
    apply hv
    ext i
    exact congrFun e (I i)
  · intro j
    change |vec (B *ᵥ v) j| ≤ _
    rw [vec_mul]
    have hrow (i : Fin k) : |(M.updateRow i (realMat B j)).det| ≤ size (realMat B) := by
      unfold M
      rw [minor_update]
      exact minor_le _ _
    have hh := row_bound hp.le hrow hMv
    rw [← hI', mul_left_comm (k : ℝ)] at hh
    exact le_of_mul_le_mul_left hh hp
  · intro b
    have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => |(M.updateRow j (b ᵥ* realMat B)).det|) Finset.univ_nonempty
    refine ⟨i,?_⟩
    rw [vec_mul, dotProduct_mulVec,hI']
    exact row_bound (abs_nonneg _) (fun j => hi j (Finset.mem_univ _)) hMv

end
end BLSpectrum
