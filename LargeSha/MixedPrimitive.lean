/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import LargeSha.Primitive

/-!
For distinct cyclic factors of degrees e,f and a projection of degree
D = m e f, the mixed exponent is m times a bilinear expression.
-/

namespace LargeSha

variable {e f s t w u : ℕ}

/-- The two middle variables t,w are independent coordinates of the
middle argument of the three-cochain. -/
theorem mixed_exponent (m : ℕ) :
    (m:ℤ)*t*u - (m:ℤ)*((s+t)%e : ℕ)*u + (m:ℤ)*s*((w+u)%f : ℕ) - (m:ℤ)*s*w =
    (m:ℤ)*e*carry e s t*u - (m:ℤ)*f*s*carry f w u := by
  rw [residue_expansion e, residue_expansion f]
  ring

theorem mixed_primitive {A : Type*} [CommGroup A] (c : A) (m : ℕ) :
    (c ^ ((m:ℤ)*t*u) / c ^ ((m:ℤ)*((s+t)%e : ℕ)*u)) *
      c ^ ((m:ℤ)*s*((w+u)%f : ℕ)) / c ^ ((m:ℤ)*s*w) =
    c ^ ((m:ℤ)*e*carry e s t*u - (m:ℤ)*f*s*carry f w u) := by
  rw [← mixed_exponent, zpow_sub, zpow_add, zpow_sub]
  simp only [div_eq_mul_inv]

end LargeSha
