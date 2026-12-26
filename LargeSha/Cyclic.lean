/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
Cyclic sums on divisors and divisor classes.
This part is adapted from the author's earlier generic-jacobians project.
The norm in the divisor group is the divisor of the symbol function.
It is zero after passing to classes.
-/

namespace LargeSha

open Finset

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def transfer (σ : AddMonoid.End G) (D : G) (i : ℕ) :=
  ∑ r ∈ range i, (σ^r) D

theorem transfer_add (σ : AddMonoid.End G) (D : G) (i j : ℕ) :
    transfer σ D (i+j) = transfer σ D i + (σ^i) (transfer σ D j) := by
  unfold transfer
  rw [sum_range_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [pow_add]
  rfl

theorem transfer_carry (σ : AddMonoid.End G) (D : G)
    (action : σ^n = 1) {i j : ℕ} (hi : i < n) (hj : j < n) :
    transfer σ D i + (σ^i) (transfer σ D j) - transfer σ D ((i+j)%n) =
    ((i+j)/n) • transfer σ D n := by
  rw [← transfer_add]
  by_cases h : i+j < n
  · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_smul,sub_self]
  have hdiv : (i+j)/n = 1 := by rw [Nat.div_eq_of_lt_le] <;> omega
  have sum : i+j = n+(i+j)%n := by
    have := Nat.mod_add_div (i+j) n
    rw [hdiv,mul_one] at this
    omega
  have e : transfer σ D (i+j) = transfer σ D n + transfer σ D ((i+j)%n) :=
    calc
      _ = transfer σ D (n+(i+j)%n) := congrArg _ sum
      _ = _ := by rw [transfer_add,action]; rfl
  rw [e,hdiv,one_smul,add_sub_cancel_right]

theorem transfer_cocycle [NeZero n] (σ : AddMonoid.End G) (D : G)
    (action : σ^n = 1) (norm : transfer σ D n = 0) (i j : ZMod n) :
    transfer σ D (i+j).val = transfer σ D i.val + (σ^i.val) (transfer σ D j.val) := by
  have e := transfer_carry σ D action i.val_lt j.val_lt
  rw [norm,smul_zero,sub_eq_zero] at e
  rw [ZMod.val_add,e]

theorem transfer_torsion [NeZero n] (σ : AddMonoid.End G) (D : G)
    (action : σ^n = 1) (norm : transfer σ D n = 0) :
    ∃ B : G, ∀ i : ZMod n, n • transfer σ D i.val = B - (σ^i.val) B := by
  let f : ZMod n → G := fun j => transfer σ D j.val
  refine ⟨∑ j, f j, ?_⟩
  intro i
  have e : ∑ j : ZMod n, f (i+j) = ∑ j, f j := Equiv.sum_comp (Equiv.addLeft i) f
  simp only [f,transfer_cocycle σ D action norm,Finset.sum_add_distrib,Finset.sum_const,
    card_univ,ZMod.card] at e
  rw [eq_sub_iff_add_eq,map_sum]
  exact e

end LargeSha
