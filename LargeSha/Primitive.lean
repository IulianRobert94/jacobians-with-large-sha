/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
An integral primitive of the exponents in the Poonen–Stoll three-cochain.
This works for even and odd d and does not extract any d-th roots.
-/

namespace LargeSha

def carry (d i j : ℕ) : ℤ := ((i+j)/d : ℕ)
def liftExp (d i j : ℕ) : ℤ := carry d i j * ((i+j)%d : ℕ)

variable {d s t u : ℕ}

theorem residue_expansion (d : ℕ) (i j : ℕ) :
    (((i+j)%d : ℕ):ℤ) = i+j-(d:ℤ)*carry d i j := by
  have h := Nat.mod_add_div (i+j) d
  have a : (((i+j)%d : ℕ):ℤ) + (d:ℤ)*carry d i j = i+j := by
    unfold carry
    exact_mod_cast h
  omega

private def quad (d i : ℕ) : ℤ := (i:ℤ)*(i-d)

private theorem local_primitive (hs : s < d) (ht : t < d) :
    2*(d:ℤ)*liftExp d s t =
      2*(s:ℤ)*t + quad d s + quad d t - quad d ((s+t)%d) := by
  have h : carry d s t = 0 ∨ carry d s t = 1 := by
    unfold carry
    by_cases h : s+t < d
    · left; simp [Nat.div_eq_of_lt h]
    right
    rw [show (s+t)/d=1 by rw [Nat.div_eq_of_lt_le] <;> omega]
    norm_num
  unfold liftExp quad
  rw [residue_expansion d]
  rcases h with h|h <;> rw [h] <;> ring

/-- Inhomogeneous differential for the trivial action on the exponents. -/
theorem lift_identity (hd : 0 < d) (hs : s < d) (ht : t < d) (hu : u < d) :
    liftExp d t u - liftExp d ((s+t)%d) u + liftExp d s ((t+u)%d) - liftExp d s t =
    carry d s t * u - (s:ℤ) * carry d t u := by
  apply mul_left_cancel₀ (show 2*(d:ℤ) ≠ 0 by positivity)
  rw [mul_sub,mul_add,mul_sub,local_primitive ht hu,
    local_primitive (Nat.mod_lt _ hd) hu,
    local_primitive hs (Nat.mod_lt _ hd),local_primitive hs ht]
  have e : ((s+t)%d+u)%d = (s+(t+u)%d)%d := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  rw [e,residue_expansion d s t,residue_expansion d t u]
  ring

/-- The cocycle formula with the cross ratio c in any commutative
multiplicative group, in particular the multiplicative group of Q. -/
theorem primitive (hd : 0 < d) (hs : s < d) (ht : t < d) (hu : u < d)
    {A : Type*} [CommGroup A] (c : A) :
    (c ^ liftExp d t u / c ^ liftExp d ((s+t)%d) u) *
    c ^ liftExp d s ((t+u)%d) / c ^ liftExp d s t =
    c ^ (carry d s t * u - (s:ℤ) * carry d t u) := by
  rw [← lift_identity hd hs ht hu,zpow_sub,zpow_add,zpow_sub]
  simp only [div_eq_mul_inv]

end LargeSha
