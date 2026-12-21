import Target
import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix Polynomial

private noncomputable def scale (d : ℕ) (x : ℝ) : ℝ :=
  (x - 1) / ((d : ℝ) - 1)

private theorem scale_mem_unit {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) d) : scale d x ∈ Set.Icc (0 : ℝ) 1 := by
  have denom : 0 < (d : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < d))
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) denom.le,
    (div_le_one₀ denom).mpr (sub_le_sub_right hx.2 1)⟩

theorem giniLower_monotone {d : ℕ} (hd : 2 ≤ d) :
    MonotoneOn (giniLowerFunction d) (Set.Icc (1 : ℝ) d) := by
  intro x hx y hy hxy
  have denom : 0 < (d : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < d))
  have hScale : scale d x ≤ scale d y :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxy 1) denom.le
  have hSquare : (scale d x) ^ 2 ≤ (scale d y) ^ 2 := by
    gcongr
    exact (scale_mem_unit hd hx).1
  change 1 - Real.sqrt (1 - (scale d x) ^ 2) ≤ 1 - Real.sqrt (1 - (scale d y) ^ 2)
  exact sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left hSquare 1)) 1

theorem giniLower_convex {d : ℕ} (hd : 2 ≤ d) :
    ConvexOn ℝ (Set.Icc (1 : ℝ) d) (giniLowerFunction d) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  change giniLowerFunction d (a * x + b * y) ≤
    a * giniLowerFunction d x + b * giniLowerFunction d y
  have hScale : scale d (a * x + b * y) = a * scale d x + b * scale d y := by
    unfold scale
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    congr 1
    linarith only [hab]
  let s : ℝ := scale d x
  let t : ℝ := scale d y
  have hs := scale_mem_unit hd hx
  have ht := scale_mem_unit hd hy
  have hsSquare : s ^ 2 ≤ 1 := by
    have h := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    nlinarith [hs.2]
  have htSquare : t ^ 2 ≤ 1 := by
    have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    nlinarith [ht.2]
  have hSquare : (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
    have hId : (a * s + b * t) ^ 2 + a * b * (s - t) ^ 2 =
        a * s ^ 2 + b * t ^ 2 := by
      calc
        _ = (a + b) * (a * s ^ 2 + b * t ^ 2) := by ring
        _ = _ := by rw [hab, one_mul]
    linarith only [hId, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s - t))]
  have hRadicand : a * (1 - s ^ 2) + b * (1 - t ^ 2) ≤ 1 - (a * s + b * t) ^ 2 := by
    linarith only [hab, hSquare]
  have hSqrt := Real.strictConcaveOn_sqrt.concaveOn.2
    (show 1 - s ^ 2 ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hsSquare)
    (show 1 - t ^ 2 ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr htSquare)
    ha hb hab
  change a * Real.sqrt (1 - s ^ 2) + b * Real.sqrt (1 - t ^ 2) ≤
    Real.sqrt (a * (1 - s ^ 2) + b * (1 - t ^ 2)) at hSqrt
  have hInner := hSqrt.trans (Real.sqrt_le_sqrt hRadicand)
  change 1 - Real.sqrt (1 - (scale d (a * x + b * y)) ^ 2) ≤
    a * (1 - Real.sqrt (1 - s ^ 2)) + b * (1 - Real.sqrt (1 - t ^ 2))
  rw [hScale]
  linarith only [hInner, hab]

theorem density_has_gini_ensemble {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ)
    (hPos : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    (giniEnsembleCosts ρ).Nonempty := by
  classical
  let hρ := hPos.isHermitian
  let U := hρ.eigenvectorUnitary
  let n := Fintype.card (A × B)
  let e : Fin n ≃ (A × B) := (Fintype.equivFin _).symm
  let w : Fin n → ℝ := fun i => hρ.eigenvalues (e i)
  let C : Fin n → Matrix A B ℂ := fun i a b => (U : Matrix (A × B) (A × B) ℂ) (a, b) (e i)
  have hWeights : (∑ i, w i) = 1 := by
    change (∑ i, hρ.eigenvalues (e i)) = 1
    rw [e.sum_comp]
    have h := hρ.trace_eq_sum_eigenvalues
    rw [hTrace] at h
    simpa using (congrArg Complex.re h).symm
  refine ⟨∑ i, w i * pureGini (C i), n, w, C, fun i => hPos.eigenvalues_nonneg (e i),
    hWeights, ?_, ?_, rfl⟩
  · intro i
    unfold normalizedBranch
    let j := e i
    have hU := Unitary.coe_star_mul_self U
    have hEntry := congrArg (fun M : Matrix (A × B) (A × B) ℂ => M j j) hU
    change ((U : Matrix (A × B) (A × B) ℂ).conjTranspose * (U : Matrix (A × B) (A × B) ℂ)) j j = (1 : Matrix (A × B) (A × B) ℂ) j j at hEntry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hEntry
    have hNorm (k : A × B) :
        star ((U : Matrix (A × B) (A × B) ℂ) k j) * U.val k j =
          (Complex.normSq (U.val k j) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, Complex.normSq_apply]
      · simp [Complex.mul_im]
        ring
    simp_rw [hNorm] at hEntry
    have hReal : (∑ k, Complex.normSq (U.val k j)) = 1 := by simpa using congrArg Complex.re hEntry
    change (∑ a, ∑ b, Complex.normSq (U.val (a,b) j)) = 1
    let sqCol : (A × B) → ℝ := fun k => Complex.normSq (U.val k j)
    change (∑ a, ∑ b, sqCol (a, b)) = 1
    rw [← Fintype.sum_prod_type sqCol]
    exact hReal
  · intro a b
    have hSpec : ρ = (U : Matrix (A × B) (A × B) ℂ) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        (U : Matrix (A × B) (A × B) ℂ).conjTranspose := by
      exact hρ.spectral_theorem
    have hEntry := congrArg (fun M : Matrix (A × B) (A × B) ℂ => M a b) hSpec
    rw [Matrix.mul_apply] at hEntry
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hEntry
    let summand : (A × B) → ℂ := fun i =>
      (hρ.eigenvalues i : ℂ) * (U.val a i * star (U.val b i))
    change (∑ i, summand (e i)) = ρ a b
    rw [e.sum_comp, hEntry]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem gini_lower_from_trace_norm_bounds {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ)
    (hPos : ρ.PosSemidef) (hTrace : ρ.trace = 1)
    (d : ℕ) (hd : 2 ≤ d)
    (stateNorm : ℝ) (branchNorm : Matrix A B ℂ → ℝ) (hState : 1 ≤ stateNorm)
    (hBranch : ∀ C, normalizedBranch C → branchNorm C ∈ Set.Icc (1 : ℝ) d)
    (hPure : ∀ C, normalizedBranch C → giniLowerFunction d (branchNorm C) ≤ pureGini C)
    (hAverage : ∀ (n : ℕ) (w : Fin n → ℝ) (C : Fin n → Matrix A B ℂ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, normalizedBranch (C i)) →
      (∀ a b, (∑ i, (w i : ℂ) * branchDensity (C i) a b) = ρ a b) →
      stateNorm ≤ ∑ i, w i * branchNorm (C i)) :
    giniLowerFunction d stateNorm ≤ mixedGini ρ := by
  change giniLowerFunction d stateNorm ≤ sInf (giniEnsembleCosts ρ)
  apply le_csInf (density_has_gini_ensemble ρ hPos hTrace)
  rintro s ⟨n, w, C, hNonneg, hWeights, hNormalized, hDensity, rfl⟩
  let mean := ∑ i, w i * branchNorm (C i)
  have hMean : stateNorm ≤ mean := hAverage n w C hNonneg hWeights hNormalized hDensity
  have hMeanUpper : mean ≤ (d : ℝ) := by
    calc
      mean ≤ ∑ i, w i * (d : ℝ) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hBranch (C i) (hNormalized i)).2 (hNonneg i)
      _ = d := by rw [← Finset.sum_mul, hWeights, one_mul]
  have hJensen := (giniLower_convex hd).map_sum_le
    (t := Finset.univ) (w := w) (p := fun i => branchNorm (C i))
    (fun i _ => hNonneg i) hWeights (fun i _ => hBranch (C i) (hNormalized i))
  calc
    _ ≤ giniLowerFunction d mean := giniLower_monotone hd
      ⟨hState, hMean.trans hMeanUpper⟩ ⟨hState.trans hMean, hMeanUpper⟩ hMean
    _ ≤ _ := hJensen.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hPure (C i) (hNormalized i)) (hNonneg i))

theorem rectangularTraceNorm_hermitian {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    rectangularTraceNorm A = ∑ i, |hA.eigenvalues i| := by
  classical
  let U := hA.eigenvectorUnitary
  let V : Matrix I I ℂ := U
  let D : Matrix I I ℂ := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  let D2 : Matrix I I ℂ := Matrix.diagonal fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)
  have hUnit : V.conjTranspose * V = 1 := Unitary.coe_star_mul_self U
  have hSpec : A = V * D * V.conjTranspose := hA.spectral_theorem
  have hSquare : D * D = D2 := by
    simp [D, D2, Matrix.diagonal_mul_diagonal, pow_two]
  have hImage : A * A.conjTranspose = V * D2 * V.conjTranspose := by
    rw [hA.eq, hSpec]
    calc
      (V * D * V.conjTranspose) * (V * D * V.conjTranspose) =
          V * D * (V.conjTranspose * V) * D * V.conjTranspose := by noncomm_ring
      _ = V * D2 * V.conjTranspose := by
        rw [hUnit, Matrix.mul_one, Matrix.mul_assoc V D D, hSquare]
  have hCharpoly : (A * A.conjTranspose).charpoly = D2.charpoly := by
    rw [hImage, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUnit, Matrix.one_mul]
  let hGram := Matrix.isHermitian_mul_conjTranspose_self A
  have hRoots : (A * A.conjTranspose).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))
        (Finset.univ : Finset I).val := by
    rw [hCharpoly]
    dsimp only [D2]
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.X_sub_C_ne_zero _)
  have hMapped := congrArg (Multiset.map (fun c : ℂ => Real.sqrt c.re))
    (hGram.roots_charpoly_eq_eigenvalues.symm.trans hRoots)
  have hSums := congrArg Multiset.sum hMapped
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq_eq_abs] at hSums
  exact hSums

theorem partialTransposeA_hermitian {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : ρ.IsHermitian) : (partialTransposeA ρ).IsHermitian := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix (A × B) (A × B) ℂ => M (j.1, i.2) (i.1, j.2)) hρ.eq
  exact h

theorem partialTransposeA_norm_ge_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ)
    (hPos : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    1 ≤ rectangularTraceNorm (partialTransposeA ρ) := by
  have hH := partialTransposeA_hermitian ρ hPos.isHermitian
  have hTracePT : (partialTransposeA ρ).trace = 1 := hTrace
  have hEigen := hH.trace_eq_sum_eigenvalues
  rw [hTracePT] at hEigen
  have hSum : (∑ i, hH.eigenvalues i) = 1 := by
    simpa using (congrArg Complex.re hEigen).symm
  rw [rectangularTraceNorm_hermitian _ hH, ← hSum]
  exact Finset.sum_le_sum fun _ _ => le_abs_self _

theorem gini_bound_from_normalized_spectrum {I : Type*} [Fintype I]
    (spectrum : I → ℝ) (hn : 2 ≤ Fintype.card I)
    (hNonneg : ∀ i, 0 ≤ spectrum i) (hSum : (∑ i, spectrum i) = 1) :
    giniLowerFunction (Fintype.card I) ((∑ i, Real.sqrt (spectrum i)) ^ 2) ≤
      giniFromSpectrum spectrum := by
  classical
  let u := fun i => Real.sqrt (spectrum i)
  let d : ℝ := Fintype.card I
  let total : ℝ := ∑ i, u i
  let gap : ℝ := ∑ p : I × I, |spectrum p.1 - spectrum p.2|
  let a : I × I → ℝ := fun p => if p.1 = p.2 then 0 else u p.1 + u p.2
  let b : I × I → ℝ := fun p => |u p.1 - u p.2|
  have hu (i : I) : 0 ≤ u i := Real.sqrt_nonneg _
  have hs (i : I) : (u i) ^ 2 = spectrum i := Real.sq_sqrt (hNonneg i)
  have hSquares : (∑ i, u i ^ 2) = 1 := by simp only [hs, hSum]
  have hProd : (∑ p : I × I, u p.1 * u p.2) = total ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, total, pow_two]
  have hLeft : (∑ p : I × I, u p.1 ^ 2) = d := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hSquares, mul_one]
  have hRight : (∑ p : I × I, u p.2 ^ 2) = d := by
    rw [Fintype.sum_prod_type]
    simp [d, hSquares]
  have hAll (c : ℝ) :
      (∑ p : I × I, (u p.1 ^ 2 + u p.2 ^ 2 + c * (u p.1 * u p.2))) =
        d + d + c * total ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hLeft, hRight, hProd]
  have hDiag : (∑ p : I × I, if p.1 = p.2 then 4 * u p.1 ^ 2 else 0) = 4 := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hSquares]
  have hASquares : (∑ p, a p ^ 2) = 2 * (d - 1) + 2 * (total ^ 2 - 1) := by
    have hPointwise (p : I × I) : a p ^ 2 =
        (u p.1 ^ 2 + u p.2 ^ 2 + 2 * (u p.1 * u p.2)) -
          (if p.1 = p.2 then 4 * u p.1 ^ 2 else 0) := by
      by_cases heq : p.1 = p.2
      · simp [a, heq]
        ring
      · simp [a, heq]
        ring
    simp_rw [hPointwise]
    rw [Finset.sum_sub_distrib, hAll, hDiag]
    ring
  have hBSquares : (∑ p, b p ^ 2) = 2 * (d - 1) - 2 * (total ^ 2 - 1) := by
    have hPointwise (p : I × I) : b p ^ 2 =
        u p.1 ^ 2 + u p.2 ^ 2 + (-2) * (u p.1 * u p.2) := by
      dsimp [b]
      rw [sq_abs]
      ring
    simp_rw [hPointwise]
    rw [hAll]
    ring
  have hGap : (∑ p, a p * b p) = gap := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 = p.2
    · simp [a, b, hp]
    · simp only [a, b, ite_eq_right hp]
      rw [← abs_of_nonneg (add_nonneg (hu p.1) (hu p.2)), ← abs_mul]
      congr 1
      rw [← hs p.1, ← hs p.2]
      ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I)) a b
  rw [hGap, hASquares, hBSquares] at hCS
  have hReduced : (gap / 2) ^ 2 ≤ (d - 1) ^ 2 - (total ^ 2 - 1) ^ 2 := by
    nlinarith only [hCS]
  have hDenom : 0 < d - 1 := by
    have hd : (2 : ℝ) ≤ d := by
      dsimp [d]
      exact_mod_cast hn
    linarith
  have hScaled := div_le_div_of_nonneg_right hReduced (sq_nonneg (d - 1))
  rw [sub_div, div_self (ne_of_gt (sq_pos_of_pos hDenom))] at hScaled
  have hRoot : (gap / 2) / (d - 1) ≤ Real.sqrt (1 - ((total ^ 2 - 1) / (d - 1)) ^ 2) :=
    Real.le_sqrt_of_sq_le (by simpa only [div_pow] using hScaled)
  exact sub_le_sub_left hRoot 1

theorem normalizedSpectrum_sumSqrt_sq_mem {I : Type*} [Fintype I] (values : I → ℝ)
    (hNonneg : ∀ i, 0 ≤ values i) (hSum : (∑ i, values i) = 1) :
    ((∑ i, Real.sqrt (values i)) ^ 2) ∈ Set.Icc (1 : ℝ) (Fintype.card I) := by
  classical
  let u : I → ℝ := fun i => Real.sqrt (values i)
  have hNonnegU (i : I) : 0 ≤ u i := Real.sqrt_nonneg _
  have hNorm : (∑ i, u i ^ 2) = 1 := by
    simpa only [u, Real.sq_sqrt (hNonneg _)]
  change 1 ≤ (∑ i, u i) ^ 2 ∧ (∑ i, u i) ^ 2 ≤ (Fintype.card I : ℝ)
  constructor
  · rw [← hNorm, pow_two, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hNonnegU j) (Finset.mem_univ i)) (hNonnegU i)
  · have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) u (fun _ => (1 : ℝ))
    simpa [hNorm] using h

theorem gram_trace_of_normalized {I J : Type*} [Fintype I] [Fintype J]
    (C : Matrix I J ℂ) (hC : normalizedBranch C) :
    (C * C.conjTranspose).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hNorm (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.normSq_apply]
    · simp [Complex.mul_im]
      ring
  simp_rw [hNorm]
  norm_cast

theorem normalizedBranch_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (C : Matrix I J ℂ) (hC : normalizedBranch C) : normalizedBranch C.conjTranspose := by
  unfold normalizedBranch at *
  simp only [Matrix.conjTranspose_apply]
  have hStar (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
    simp [Complex.normSq_apply]
  simp_rw [hStar]
  rwa [Finset.sum_comm]

noncomputable def schmidtRootSumSquared {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) : ℝ :=
  (if Fintype.card A ≤ Fintype.card B then rectangularTraceNorm C
    else rectangularTraceNorm C.conjTranspose) ^ 2

private theorem gram_spectrum_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix I J ℂ) (hI : 2 ≤ Fintype.card I) (hM : normalizedBranch M) :
    ((rectangularTraceNorm M) ^ 2) ∈ Set.Icc (1 : ℝ) (Fintype.card I) ∧
      giniLowerFunction (Fintype.card I) ((rectangularTraceNorm M) ^ 2) ≤
        giniFromSpectrum (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues := by
  let hg := Matrix.isHermitian_mul_conjTranspose_self M
  have hp : ∀ i, 0 ≤ hg.eigenvalues i := by
    exact eigenvalues_self_mul_conjTranspose_nonneg M
  have hTrace := hg.trace_eq_sum_eigenvalues
  rw [gram_trace_of_normalized M hM] at hTrace
  have hs : (∑ i, hg.eigenvalues i) = 1 := by
    simpa using (congrArg Complex.re hTrace).symm
  exact ⟨normalizedSpectrum_sumSqrt_sq_mem hg.eigenvalues hp hs,
    gini_bound_from_normalized_spectrum hg.eigenvalues hI hp hs⟩

theorem schmidtRootSumSquared_bounds_and_pure_lower
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (C : Matrix A B ℂ) (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B)
    (hC : normalizedBranch C) :
    schmidtRootSumSquared C ∈ Set.Icc (1 : ℝ) (min (Fintype.card A) (Fintype.card B)) ∧
    giniLowerFunction (min (Fintype.card A) (Fintype.card B)) (schmidtRootSumSquared C) ≤
      pureGini C := by
  by_cases h : Fintype.card A ≤ Fintype.card B
  · have hReal : (Fintype.card A : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast h
    simp only [schmidtRootSumSquared, pureGini, ite_eq_left h, min_eq_left h, min_eq_left hReal]
    exact gram_spectrum_bound C hA hC
  · have h' := le_of_lt (Nat.lt_of_not_ge h)
    have hReal : (Fintype.card B : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast h'
    simp only [schmidtRootSumSquared, pureGini, ite_eq_right h, min_eq_right h', min_eq_right hReal]
    exact gram_spectrum_bound C.conjTranspose hB (normalizedBranch_conjTranspose C hC)

def traceNormEnsembleBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (w : Fin n → ℝ) (X : Fin n → Matrix I J ℂ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    rectangularTraceNorm (∑ i, (w i : ℂ) • X i) ≤ ∑ i, w i * rectangularTraceNorm (X i)

def pureBranchTraceNorms : Prop :=
  ∀ (dA dB : ℕ) (C : Matrix (Fin dA) (Fin dB) ℂ),
    normalizedBranch C →
    rectangularTraceNorm (partialTransposeA (branchDensity C)) = schmidtRootSumSquared C ∧
    rectangularTraceNorm (realignment (branchDensity C)) = schmidtRootSumSquared C

theorem mixed_gini_lower_from_norm_theorems
    (hConvex : traceNormEnsembleBound) (hPureNorms : pureBranchTraceNorms) :
    wishpool_target_prop := by
  intro dA dB hA hB ρ hPos hTrace
  have hA' : 2 ≤ Fintype.card (Fin dA) := by simpa
  have hB' : 2 ≤ Fintype.card (Fin dB) := by simpa
  apply gini_lower_from_trace_norm_bounds ρ hPos hTrace (min dA dB) (le_min hA hB)
    _ schmidtRootSumSquared
  · exact (partialTransposeA_norm_ge_one ρ hPos hTrace).trans (le_max_left _ _)
  · intro C hC
    simpa only [Fintype.card_fin, Nat.cast_min] using
      (schmidtRootSumSquared_bounds_and_pure_lower C hA' hB' hC).1
  · intro C hC
    simpa only [Fintype.card_fin, Nat.cast_min] using
      (schmidtRootSumSquared_bounds_and_pure_lower C hA' hB' hC).2
  · intro n w C hNonneg hWeights hNormalized hDensity
    have hPT : (∑ i, (w i : ℂ) • partialTransposeA (branchDensity (C i))) =
        partialTransposeA ρ := by
      ext a b
      simpa [partialTransposeA, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        hDensity (b.1, a.2) (a.1, b.2)
    have hRA : (∑ i, (w i : ℂ) • realignment (branchDensity (C i))) = realignment ρ := by
      ext a b
      simpa [realignment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        hDensity (a.1, b.1) (a.2, b.2)
    have hPT' := hConvex n w (fun i => partialTransposeA (branchDensity (C i))) hNonneg hWeights
    have hRA' := hConvex n w (fun i => realignment (branchDensity (C i))) hNonneg hWeights
    rw [hPT] at hPT'
    rw [hRA] at hRA'
    simp_rw [(hPureNorms dA dB _ (hNormalized _)).1] at hPT'
    simp_rw [(hPureNorms dA dB _ (hNormalized _)).2] at hRA'
    exact max_le hPT' hRA'

private theorem trace_pairing_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Matrix I I ℂ) (hA : A.IsHermitian)
    (V : Matrix I I ℂ) (hV : V = hA.eigenvectorUnitary.val) :
    (K * A).trace.re =
      ∑ i, ((V.conjTranspose * K * V) i i).re * hA.eigenvalues i := by
  let D : Matrix I I ℂ := Matrix.diagonal fun i => (hA.eigenvalues i : ℂ)
  have hSpec : A = V * D * V.conjTranspose := by
    subst V
    exact hA.spectral_theorem
  have hTrace : (K * A).trace = ((V.conjTranspose * K * V) * D).trace := by
    calc
      (K * A).trace = (K * V * D * V.conjTranspose).trace := by
        rw [hSpec]
        congr 1
        noncomm_ring
      _ = ((V.conjTranspose * K * V) * D).trace := by
        rw [Matrix.trace_mul_comm (K * V * D) V.conjTranspose]
        congr 1
        noncomm_ring
  rw [hTrace]
  simp [Matrix.trace, D, Matrix.mul_diagonal, Complex.mul_re]

private theorem unitary_diagonal_re_bound {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℂ) (hPlus : (1 + K).PosSemidef) (hMinus : (1 - K).PosSemidef)
    (U : Matrix.unitaryGroup I ℂ) (i : I) :
    |((U.val.conjTranspose * K * U.val) i i).re| ≤ 1 := by
  have hUnit : U.val.conjTranspose * U.val = 1 := Unitary.coe_star_mul_self U
  have hPlus' := (hPlus.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i)
  have hMinus' := (hMinus.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUnit, Matrix.add_apply,
    Matrix.one_apply_eq] at hPlus'
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUnit, Matrix.sub_apply,
    Matrix.one_apply_eq] at hMinus'
  have hLower : 0 ≤ (1 + (U.val.conjTranspose * K * U.val) i i).re :=
    (Complex.nonneg_iff.mp hPlus').1
  have hUpper : 0 ≤ (1 - (U.val.conjTranspose * K * U.val) i i).re :=
    (Complex.nonneg_iff.mp hMinus').1
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hLower hUpper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem trace_pairing_le_hermitian_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Matrix I I ℂ) (hA : A.IsHermitian)
    (hPlus : (1 + K).PosSemidef) (hMinus : (1 - K).PosSemidef) :
    (K * A).trace.re ≤ rectangularTraceNorm A := by
  rw [rectangularTraceNorm_hermitian A hA,
    trace_pairing_diagonal A K hA hA.eigenvectorUnitary.val rfl]
  apply Finset.sum_le_sum
  intro i _
  let c := ((hA.eigenvectorUnitary.val.conjTranspose * K * hA.eigenvectorUnitary.val) i i).re
  have h := unitary_diagonal_re_bound K hPlus hMinus hA.eigenvectorUnitary i
  change c * hA.eigenvalues i ≤ |hA.eigenvalues i|
  calc
    _ ≤ |c * hA.eigenvalues i| := le_abs_self _
    _ = |c| * |hA.eigenvalues i| := abs_mul _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h (abs_nonneg (hA.eigenvalues i))

theorem hermitian_traceNorm_has_witness {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ K : Matrix I I ℂ, (1 + K).PosSemidef ∧ (1 - K).PosSemidef ∧
      (K * A).trace.re = rectangularTraceNorm A := by
  classical
  let U := hA.eigenvectorUnitary
  let V : Matrix I I ℂ := U
  let s : I → ℝ := fun i => if 0 ≤ hA.eigenvalues i then 1 else -1
  let D : Matrix I I ℂ := Matrix.diagonal fun i => (s i : ℂ)
  let K := V * D * V.conjTranspose
  have hUnitL : V.conjTranspose * V = 1 := Unitary.coe_star_mul_self U
  have hUnitR : V * V.conjTranspose = 1 := Unitary.coe_mul_star_self U
  have hPlus : (1 + D).PosSemidef := by
    change ((1 : Matrix I I ℂ) + Matrix.diagonal (fun i => (s i : ℂ))).PosSemidef
    have eq : Matrix.diagonal (fun i => 1 + (s i : ℂ)) = 1 + D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    change (1 + D).PosSemidef
    rw [← eq]
    apply Matrix.PosSemidef.diagonal
    intro i
    unfold s
    by_cases hi : 0 ≤ hA.eigenvalues i <;> norm_num [hi, Complex.nonneg_iff]
  have hMinus : (1 - D).PosSemidef := by
    change ((1 : Matrix I I ℂ) - Matrix.diagonal (fun i => (s i : ℂ))).PosSemidef
    have eq : Matrix.diagonal (fun i => 1 - (s i : ℂ)) = 1 - D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    change (1 - D).PosSemidef
    rw [← eq]
    apply Matrix.PosSemidef.diagonal
    intro i
    unfold s
    by_cases hi : 0 ≤ hA.eigenvalues i <;> norm_num [hi, Complex.nonneg_iff]
  have hPlus' := hPlus.mul_mul_conjTranspose_same V
  have hMinus' := hMinus.mul_mul_conjTranspose_same V
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUnitR] at hPlus'
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUnitR] at hMinus'
  refine ⟨K, hPlus', hMinus', ?_⟩
  have hDiag : V.conjTranspose * K * V = D := by
    calc
      _ = (V.conjTranspose * V) * D * (V.conjTranspose * V) := by
        unfold K
        noncomm_ring
      _ = D := by rw [hUnitL, Matrix.one_mul, Matrix.mul_one]
  rw [trace_pairing_diagonal A K hA V rfl, hDiag, rectangularTraceNorm_hermitian A hA]
  apply Finset.sum_congr rfl
  intro i _
  simp only [D, Matrix.diagonal_apply_eq, Complex.ofReal_re, s]
  by_cases hi : 0 ≤ hA.eigenvalues i
  · simp [hi, abs_of_nonneg hi]
  · simp [hi, abs_of_neg (lt_of_not_ge hi)]

theorem hermitian_traceNorm_add_le {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    rectangularTraceNorm (A + B) ≤ rectangularTraceNorm A + rectangularTraceNorm B := by
  obtain ⟨K, hPlus, hMinus, hK⟩ := hermitian_traceNorm_has_witness (A + B) (hA.add hB)
  rw [← hK, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (trace_pairing_le_hermitian_traceNorm A K hA hPlus hMinus)
    (trace_pairing_le_hermitian_traceNorm B K hB hPlus hMinus)

def hermitianDilation {I J : Type*} (A : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.fromBlocks 0 A A.conjTranspose 0

theorem hermitianDilation_isHermitian {I J : Type*} (A : Matrix I J ℂ) :
    (hermitianDilation A).IsHermitian := by
  unfold IsHermitian hermitianDilation
  simp [Matrix.fromBlocks_conjTranspose]

noncomputable def sqrtRootsSum (p : Polynomial ℂ) : ℝ :=
  (p.roots.map (fun z => Real.sqrt z.re)).sum

private theorem sqrtRootsSum_mul {p q : Polynomial ℂ} (h : p * q ≠ 0) :
    sqrtRootsSum (p * q) = sqrtRootsSum p + sqrtRootsSum q := by
  unfold sqrtRootsSum
  rw [Polynomial.roots_mul h, Multiset.map_add, Multiset.sum_add]

private theorem sqrtRootsSum_X_pow (n : ℕ) :
    sqrtRootsSum ((Polynomial.X : Polynomial ℂ) ^ n) = 0 := by
  unfold sqrtRootsSum
  rw [Polynomial.roots_X_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]; simp

theorem traceNorm_eq_sqrtRootsSum {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (A : Matrix I J ℂ) :
    rectangularTraceNorm A = sqrtRootsSum (A * A.conjTranspose).charpoly := by
  unfold sqrtRootsSum rectangularTraceNorm
  have hA := Matrix.isHermitian_mul_conjTranspose_self A
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

theorem rectangularTraceNorm_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ) :
    rectangularTraceNorm A.conjTranspose = rectangularTraceNorm A := by
  rw [traceNorm_eq_sqrtRootsSum, traceNorm_eq_sqrtRootsSum, Matrix.conjTranspose_conjTranspose]
  have hLeft := (A * A.conjTranspose).charpoly_monic.ne_zero
  have hRight := (A.conjTranspose * A).charpoly_monic.ne_zero
  rcases le_total (Fintype.card I) (Fintype.card J) with hCard | hCard
  · rw [Matrix.charpoly_mul_comm_of_le A.conjTranspose A hCard,
      sqrtRootsSum_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hLeft), sqrtRootsSum_X_pow, zero_add]
  · rw [Matrix.charpoly_mul_comm_of_le A A.conjTranspose hCard,
      sqrtRootsSum_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hRight), sqrtRootsSum_X_pow, zero_add]

theorem hermitianDilation_traceNorm {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ) :
    rectangularTraceNorm (hermitianDilation A) = 2 * rectangularTraceNorm A := by
  rw [traceNorm_eq_sqrtRootsSum, (hermitianDilation_isHermitian A).eq]
  have hSquare : hermitianDilation A * hermitianDilation A =
      Matrix.fromBlocks (A * A.conjTranspose) 0 0 (A.conjTranspose * A) := by
    simp [hermitianDilation, Matrix.fromBlocks_multiply]
  rw [hSquare, Matrix.charpoly_fromBlocks_zero₂₁,
    sqrtRootsSum_mul (mul_ne_zero (A * A.conjTranspose).charpoly_monic.ne_zero
      (A.conjTranspose * A).charpoly_monic.ne_zero)]
  rw [← traceNorm_eq_sqrtRootsSum A]
  have hRight : sqrtRootsSum (A.conjTranspose * A).charpoly = rectangularTraceNorm A := by
    rw [← rectangularTraceNorm_conjTranspose A, traceNorm_eq_sqrtRootsSum,
      Matrix.conjTranspose_conjTranspose]
  rw [hRight]
  ring

theorem hermitianDilation_add {I J : Type*} (A B : Matrix I J ℂ) :
    hermitianDilation (A + B) = hermitianDilation A + hermitianDilation B := by
  simp [hermitianDilation, Matrix.fromBlocks_add]

theorem rectangularTraceNorm_add_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A B : Matrix I J ℂ) :
    rectangularTraceNorm (A + B) ≤ rectangularTraceNorm A + rectangularTraceNorm B := by
  have h := hermitian_traceNorm_add_le (hermitianDilation A) (hermitianDilation B)
    (hermitianDilation_isHermitian A) (hermitianDilation_isHermitian B)
  rw [← hermitianDilation_add, hermitianDilation_traceNorm, hermitianDilation_traceNorm,
    hermitianDilation_traceNorm] at h
  linarith only [h]

theorem hermitian_traceNorm_nonneg_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (r : ℝ) (hr : 0 ≤ r) :
    rectangularTraceNorm ((r : ℂ) • A) = r * rectangularTraceNorm A := by
  have hScaled : ((r : ℂ) • A).IsHermitian := hA.smul (show IsSelfAdjoint (r : ℂ) from by
    simp [IsSelfAdjoint])
  have hPair (K : Matrix I I ℂ) : (K * ((r : ℂ) • A)).trace.re = r * (K * A).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [smul_eq_mul, Complex.mul_re]
  apply le_antisymm
  · obtain ⟨K, hPlus, hMinus, hK⟩ := hermitian_traceNorm_has_witness _ hScaled
    rw [← hK, hPair]
    exact mul_le_mul_of_nonneg_left (trace_pairing_le_hermitian_traceNorm A K hA hPlus hMinus) hr
  · obtain ⟨K, hPlus, hMinus, hK⟩ := hermitian_traceNorm_has_witness A hA
    rw [← hK, ← hPair]
    exact trace_pairing_le_hermitian_traceNorm _ K hScaled hPlus hMinus

theorem rectangularTraceNorm_nonneg_smul {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ) (r : ℝ) (hr : 0 ≤ r) :
    rectangularTraceNorm ((r : ℂ) • A) = r * rectangularTraceNorm A := by
  have hDilation : hermitianDilation ((r : ℂ) • A) = (r : ℂ) • hermitianDilation A := by
    simp [hermitianDilation, Matrix.fromBlocks_smul, Matrix.conjTranspose_smul]
  have h := hermitian_traceNorm_nonneg_smul (hermitianDilation A)
    (hermitianDilation_isHermitian A) r hr
  rw [← hDilation, hermitianDilation_traceNorm, hermitianDilation_traceNorm] at h
  nlinarith only [h]

theorem rectangularTraceNorm_zero {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    rectangularTraceNorm (0 : Matrix I J ℂ) = 0 := by
  simpa using rectangularTraceNorm_nonneg_smul (0 : Matrix I J ℂ) 0 le_rfl

theorem rectangularTraceNorm_ensemble_bound : traceNormEnsembleBound := by
  intro I J _ _ _ n w X hw _
  classical
  have bound (s : Finset (Fin n)) :
      rectangularTraceNorm (∑ i ∈ s, (w i : ℂ) • X i) ≤
        ∑ i ∈ s, w i * rectangularTraceNorm (X i) := by
    induction s using Finset.induction_on with
    | empty => simp [rectangularTraceNorm_zero]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (rectangularTraceNorm_add_le _ _).trans
        (add_le_add ((rectangularTraceNorm_nonneg_smul (X i) (w i) (hw i)).le) ih)
  exact bound Finset.univ

private theorem square_sqrtRootsSum_eq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    sqrtRootsSum A.charpoly = ∑ i, Real.sqrt (hA.eigenvalues i) := by
  unfold sqrtRootsSum
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

private theorem sqrtRootsSum_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) :
    sqrtRootsSum (Matrix.diagonal f).charpoly = ∑ i, Real.sqrt (f i).re := by
  unfold sqrtRootsSum
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (f i))

theorem sqrtRootsSum_kronecker_of_posSemidef
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sqrtRootsSum (A ⊗ₖ B).charpoly =
      sqrtRootsSum A.charpoly * sqrtRootsSum B.charpoly := by
  let U : Matrix I I ℂ := hA.isHermitian.eigenvectorUnitary
  let V : Matrix J J ℂ := hB.isHermitian.eigenvectorUnitary
  let a : I → ℝ := hA.isHermitian.eigenvalues
  let b : J → ℝ := hB.isHermitian.eigenvalues
  let W := U ⊗ₖ V
  let D : Matrix (I × J) (I × J) ℂ :=
    Matrix.diagonal fun p => ((a p.1 * b p.2 : ℝ) : ℂ)
  have hU : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hV : V.conjTranspose * V = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hW : W.conjTranspose * W = 1 := by
    unfold W
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]
  have hSpecA : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * U.conjTranspose :=
    hA.isHermitian.spectral_theorem
  have hSpecB : B = V * Matrix.diagonal (fun i => (b i : ℂ)) * V.conjTranspose :=
    hB.isHermitian.spectral_theorem
  have hSpec : A ⊗ₖ B = W * D * W.conjTranspose := by
    rw [hSpecA, hSpecB, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal]
    simp [W, D, Matrix.conjTranspose_kronecker]
  have hChar : (A ⊗ₖ B).charpoly = D.charpoly := by
    rw [hSpec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [hChar, square_sqrtRootsSum_eq A hA.isHermitian, square_sqrtRootsSum_eq B hB.isHermitian]
  unfold D
  rw [sqrtRootsSum_diagonal]
  simp only [Complex.ofReal_re]
  rw [Fintype.sum_prod_type]
  have hSqrt (i : I) (j : J) : Real.sqrt (a i * b j) = Real.sqrt (a i) * Real.sqrt (b j) :=
    Real.sqrt_mul (hA.eigenvalues_nonneg i) _
  simp_rw [hSqrt, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

theorem partialTranspose_branch_gram {A B : Type*} [Fintype A] [Fintype B]
    (C : Matrix A B ℂ) :
    partialTransposeA (branchDensity C) * (partialTransposeA (branchDensity C)).conjTranspose =
      (C * C.conjTranspose)ᵀ ⊗ₖ (C.conjTranspose * C)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, partialTransposeA, branchDensity, star_mul, star_star]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem realignment_branch_gram {A B : Type*} [Fintype A] [Fintype B]
    (C : Matrix A B ℂ) :
    realignment (branchDensity C) * (realignment (branchDensity C)).conjTranspose =
      (C * C.conjTranspose) ⊗ₖ (C * C.conjTranspose)ᵀ := by
  have hR : realignment (branchDensity C) = C ⊗ₖ (C.conjTranspose)ᵀ := by
    ext i j
    rfl
  have hC : ((C.conjTranspose)ᵀ).conjTranspose = Cᵀ := by
    ext i j
    simp
  rw [hR, Matrix.conjTranspose_kronecker, hC, ← Matrix.mul_kronecker_mul,
    Matrix.transpose_mul]

theorem branch_partialTranspose_traceNorm {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) :
    rectangularTraceNorm (partialTransposeA (branchDensity C)) = rectangularTraceNorm C ^ 2 := by
  rw [traceNorm_eq_sqrtRootsSum, partialTranspose_branch_gram,
    sqrtRootsSum_kronecker_of_posSemidef _ _
      (Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_self_mul_conjTranspose C))
      (Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_conjTranspose_mul_self C)),
    Matrix.charpoly_transpose, Matrix.charpoly_transpose, ← traceNorm_eq_sqrtRootsSum C]
  have hNorm : sqrtRootsSum (C.conjTranspose * C).charpoly = rectangularTraceNorm C := by
    rw [← rectangularTraceNorm_conjTranspose C, traceNorm_eq_sqrtRootsSum,
      Matrix.conjTranspose_conjTranspose]
  rw [hNorm, pow_two]

theorem branch_realignment_traceNorm {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) :
    rectangularTraceNorm (realignment (branchDensity C)) = rectangularTraceNorm C ^ 2 := by
  rw [traceNorm_eq_sqrtRootsSum, realignment_branch_gram,
    sqrtRootsSum_kronecker_of_posSemidef _ _ (Matrix.posSemidef_self_mul_conjTranspose C)
      (Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_self_mul_conjTranspose C)),
    Matrix.charpoly_transpose, ← traceNorm_eq_sqrtRootsSum C, pow_two]

theorem pure_branch_traceNorms : pureBranchTraceNorms := by
  intro dA dB C _
  have hSchmidt : schmidtRootSumSquared C = rectangularTraceNorm C ^ 2 := by
    unfold schmidtRootSumSquared
    rw [rectangularTraceNorm_conjTranspose, ite_self]
  rw [hSchmidt]
  exact ⟨branch_partialTranspose_traceNorm C, branch_realignment_traceNorm C⟩

theorem wishpool_solution : wishpool_target_prop :=
  mixed_gini_lower_from_norm_theorems rectangularTraceNorm_ensemble_bound pure_branch_traceNorms
