/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
Coordinates for characters with values in the d-torsion of Q/Z.
Adapted from the author's earlier generic-jacobians project.
-/

namespace LargeSha

open Function

abbrev Values := AddCircle (1 : ℚ)

variable {G : Type*} [AddCommGroup G] {n : ℕ}

noncomputable def cyclic (x : G) (h : n • x = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G x, by simpa using h⟩

@[simp] theorem cyclic_int (x : G) (h : n • x = 0) (k : ℤ) :
    cyclic x h (k:ZMod n) = k • x := by
  rw [cyclic, ZMod.lift_coe]
  rfl

@[simp] theorem cyclic_one (x : G) (h : n • x = 0) : cyclic x h 1 = x := by
  simpa using cyclic_int x h 1

theorem cyclic_injective {x : G} (h : n • x = 0) (o : addOrderOf x = n) :
    Injective (cyclic x h) := by
  unfold cyclic
  apply (ZMod.lift_injective n).mpr
  intro m hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← o, addOrderOf_dvd_iff_zsmul_eq_zero]
  exact hm

theorem cyclic_all (hn : 0 < n) {x : Values} (h : n • x = 0) (o : addOrderOf x = n) :
    Set.range (cyclic x h) = {y : Values | n • y = 0} := by
  let _ : NeZero n := ⟨hn.ne'⟩
  apply (Set.finite_range _).eq_of_subset_of_encard_le
  · rintro _ ⟨y,rfl⟩
    change n • cyclic x h y = 0
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  have e := Equiv.ofInjective _ (cyclic_injective h o)
  have he : (Set.range (cyclic x h)).encard=n := by
    rw [Set.encard, ← ENat.card_congr e, ENat.card_eq_coe_fintype_card, ZMod.card]
  rw [he]
  refine AddCircle.card_torsion_le_of_isSMulRegular _ n hn.ne' ?_
  exact .of_right_eq_zero_of_smul (fun y hy => by simpa [nsmul_eq_mul, hn.ne'] using hy)

/-- Express all values of a character in units of one fixed generator of order n. -/
theorem coordinate (hn : 0 < n) {x : Values} (h : n • x = 0) (o : addOrderOf x = n)
    (A : G →+ Values) (torsion : ∀ a, n • A a = 0) :
    ∃ B : G →+ ZMod n, ∀ a, cyclic x h (B a) = A a := by
  have inj := cyclic_injective h o
  have has : ∀ a, ∃ y, cyclic x h y = A a := by
    intro a
    change A a ∈ Set.range (cyclic x h)
    rw [cyclic_all hn h o]
    exact torsion a
  choose b hb using has
  refine ⟨⟨⟨b,?_⟩,?_⟩,hb⟩
  · apply inj
    rw [hb,map_zero,map_zero]
  · intro a a'
    change b (a+a') = b a + b a'
    apply inj
    rw [hb,map_add,map_add,hb,hb]

theorem map_cyclic {x : G} (h : n • x = 0) (A : G →+ ZMod n) (i : ZMod n) :
    A (cyclic x h i) = i*A x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective i
  rw [cyclic_int,map_zsmul,zsmul_eq_mul]


end LargeSha
