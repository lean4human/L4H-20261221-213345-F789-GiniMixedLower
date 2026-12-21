import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators ComplexOrder MatrixOrder

noncomputable def giniFromSpectrum {I : Type*} [Fintype I] (spectrum : I → ℝ) : ℝ :=
  1 - ((∑ p : I × I, |spectrum p.1 - spectrum p.2|) / 2) / ((Fintype.card I : ℝ) - 1)

noncomputable def rectangularTraceNorm {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (A : Matrix I J ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

noncomputable def pureGini {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) : ℝ :=
  if Fintype.card A ≤ Fintype.card B then
    giniFromSpectrum (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues
  else
    giniFromSpectrum (Matrix.isHermitian_mul_conjTranspose_self C.conjTranspose).eigenvalues

def normalizedBranch {A B : Type*} [Fintype A] [Fintype B]
    (C : Matrix A B ℂ) : Prop :=
  (∑ a, ∑ b, Complex.normSq (C a b)) = 1

def branchDensity {A B : Type*} (C : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => C i.1 i.2 * star (C j.1 j.2)

def giniEnsembleCosts {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  { cost | ∃ (n : ℕ) (w : Fin n → ℝ) (C : Fin n → Matrix A B ℂ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, normalizedBranch (C i)) ∧
    (∀ a b, (∑ i, (w i : ℂ) * branchDensity (C i) a b) = ρ a b) ∧
    cost = ∑ i, w i * pureGini (C i) }

noncomputable def mixedGini {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf (giniEnsembleCosts ρ)

def partialTransposeA {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  fun i j => ρ (j.1, i.2) (i.1, j.2)

def realignment {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × A) (B × B) ℂ :=
  fun i j => ρ (i.1, j.1) (i.2, j.2)

noncomputable def giniLowerFunction (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.sqrt (1 - ((x - 1) / ((d : ℝ) - 1))^2)

def wishpool_target_prop : Prop :=
  ∀ (dA dB : ℕ), 2 ≤ dA → 2 ≤ dB →
  ∀ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    ρ.PosSemidef → Matrix.trace ρ = 1 →
    giniLowerFunction (min dA dB)
      (max (rectangularTraceNorm (partialTransposeA ρ))
        (rectangularTraceNorm (realignment ρ))) ≤ mixedGini ρ
