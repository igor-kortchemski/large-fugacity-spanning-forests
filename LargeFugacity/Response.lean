module

public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
A polynomial route to the single-index comparison in Proposition 4.2.
Apply with A = ℝ[X], x = X. The dotted terms are the derivatives in the
marked weight. The graph and determinant parts are still to be supplied.
-/

@[expose] public section
namespace LargeFugacity
variable {A : Type*} [CommRing A]

/-- Numerator of the derivative of N/M. -/
def wr (M dM N dN : A) : A := M * dN - dM * N

/-- Adjoin an index of weight t independent of the differentiated mark.
N, S and U are the numerators for R, the new list and their concatenation. -/
theorem wr_insert (M dM N dN S dS U dU t : A) :
    M * (wr (M + t*S) (dM + t*dS) (N + t*U) (dN + t*dU) - wr M dM N dN) =
      t * (M * wr M dM U dU + S * wr M dM N dN - N * wr M dM S dS) +
      t^2 * (S * wr M dM U dU - U * wr M dM S dS) := by
  unfold wr
  ring

/-- If the three old responses are known through degree r, the difference
is determined through degree r+1. The input equality is wr_insert at t=x*a. -/
theorem wr_insert_leading (r : ℕ) (x a M N S U W Wnew WS WU n₀ s₀ vN vS vU : A)
    (hM : x ∣ M - 1) (hN : x ∣ N - n₀) (hS : x ∣ S - s₀)
    (hW : x^(r+1) ∣ W - x^r*vN) (hWS : x^(r+1) ∣ WS - x^r*vS)
    (hWU : x^(r+1) ∣ WU - x^r*vU)
    (h : M * (Wnew - W) =
      x*a * (M*WU + S*W - N*WS) + (x*a)^2 * (S*WU - U*WS)) :
    x^(r+2) ∣ Wnew - W - x^(r+1)*a * (vU + s₀*vN - n₀*vS) := by
  obtain ⟨m, hm⟩ := hM
  have hc : IsCoprime x M := ⟨-m, 1, by rw [sub_eq_iff_eq_add.mp hm]; ring⟩
  apply hc.pow_left.dvd_of_dvd_mul_left
  obtain ⟨n, hn⟩ := hN
  obtain ⟨s, hs⟩ := hS
  obtain ⟨b, hb⟩ := hW
  obtain ⟨c, hc'⟩ := hWS
  obtain ⟨d, hd⟩ := hWU
  refine ⟨a * (M*d + S*b - N*c + (s-m*s₀)*vN - (n-m*n₀)*vS +
    a * (S*(vU+x*d) - U*(vS+x*c))), ?_⟩
  rw [mul_sub, h, sub_eq_iff_eq_add.mp hb, sub_eq_iff_eq_add.mp hc',
    sub_eq_iff_eq_add.mp hd, sub_eq_iff_eq_add.mp hm, sub_eq_iff_eq_add.mp hn,
    sub_eq_iff_eq_add.mp hs]
  ring

/-- Applying the Ward and probe identities and their first variations.
P denotes Z(z)/z. The right-hand side uses its two marked derivatives. -/
theorem wr_probe (x T dT M dM N dN P Pe Pf Pef : A)
    (hm : T * M = (1+x) * P) (hdm : dT * M + T * dM = (1+x) * Pe)
    (hn : T * N = P + Pf) (hdn : dT * N + T * dN = Pe + Pef) :
    -(T^2 * wr M dM N dN) = (1+x) * (Pe*Pf - P*Pef) := by
  calc
    _ = (dT*M + T*dM) * (T*N) - (T*M) * (dT*N + T*dN) := by unfold wr; ring
    _ = _ := by rw [hdm, hdn, hm, hn]; ring

/-- In particular, if the voltage squares sum to C at the first successful
step, the reflected Rayleigh polynomial begins with T² C at that grade. -/
theorem wr_to_grade (r : ℕ) (x T W H C : A)
    (hprobe : -(T^2 * W) = (1+x) * H) (hw : x^(r+1) ∣ W + x^r*C) :
    x^(r+1) ∣ H - x^r * (T^2*C) := by
  have hc : IsCoprime x (1+x) := ⟨-1, 1, by ring⟩
  apply hc.pow_left.dvd_of_dvd_mul_left
  obtain ⟨b, hb⟩ := hw
  refine ⟨-T^2 * (b+C), ?_⟩
  rw [mul_sub, ← hprobe, eq_sub_of_add_eq hb]
  ring

/-- Clear both squared denominators to pass from wr_insert_leading to the
paper's difference of normalized responses. The sign of s₀*vN changes. -/
theorem wr_normalized (r : ℕ) (x a M S W Wnew n₀ s₀ vN vS vU : A)
    (hM : x ∣ M - 1) (hS : x ∣ S - s₀)
    (hW : x^(r+1) ∣ W - x^r*vN)
    (hstep : x^(r+2) ∣ Wnew - W - x^(r+1)*a * (vU + s₀*vN - n₀*vS)) :
    x^(r+2) ∣ M^2*Wnew - (M+x*a*S)^2*W - x^(r+1)*a * (vU - s₀*vN - n₀*vS) := by
  obtain ⟨m, hm⟩ := hM
  obtain ⟨s, hs⟩ := hS
  obtain ⟨b, hb⟩ := hW
  obtain ⟨d, hd⟩ := hstep
  refine ⟨M^2*d + a * (m*(M+1)*(vU + s₀*vN - n₀*vS) -
    (2*(m*S+s) + a*S^2)*vN - (2*M + x*a*S)*S*b), ?_⟩
  rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hd), sub_eq_iff_eq_add.mp hb,
    sub_eq_iff_eq_add.mp hm, sub_eq_iff_eq_add.mp hs]
  ring

end LargeFugacity
