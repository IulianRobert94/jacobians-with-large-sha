/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import LargeSha.Coordinates

/-!
Direct summands of arbitrary rank from a matrix of pairings. The second
diagonal block of the matrix need not be known. G need not be finite.
-/

namespace LargeSha
open Function Finset

variable {G : Type*} [AddCommGroup G] {d : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def combine (a : I → G) (ha : ∀ i, d • a i = 0) :
    (I → ZMod d) →+ G where
  toFun x := ∑ i, cyclic (a i) (ha i) (x i)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem combine_one (a : I → G) (ha : ∀ i, d • a i = 0) (i : I) :
    combine a ha (Pi.single i 1) = a i := by
  simp [combine,Pi.single_apply,apply_ite]

theorem combine_read (a : I → G) (ha : ∀ i, d • a i = 0)
    (A : I → G →+ ZMod d)
    (diag : ∀ i j, A i (a j) = if i=j then 1 else 0) (x : I → ZMod d) :
    (AddMonoidHom.pi A) (combine a ha x) = x := by
  ext i
  change A i (∑ j, cyclic (a j) (ha j) (x j)) = _
  simp [map_sum,map_cyclic,diag,mul_ite]

omit [DecidableEq I] in
theorem combine_zero (a : I → G) (ha : ∀ i, d • a i = 0)
    (A : I → G →+ ZMod d)
    (van : ∀ i j, A i (a j) = 0) (x : I → ZMod d) :
    (AddMonoidHom.pi A) (combine a ha x) = 0 := by
  ext i
  change A i (∑ j, cyclic (a j) (ha j) (x j)) = 0
  simp [map_sum,map_cyclic,van]

theorem rank_split (hd : 0 < d) (a b : I → G)
    (ha : ∀ i, d • a i = 0) (hb : ∀ i, d • b i = 0)
    (P : G →+ G →+ Values) (u : Values) (ord : addOrderOf u = d)
    (van : ∀ i j, P (a i) (a j) = 0)
    (diag : ∀ i j, P (a i) (b j) = if i=j then u else 0) :
    ∃ (E : (I → ZMod d) × (I → ZMod d) →+ G)
      (R : G →+ (I → ZMod d) × (I → ZMod d)),
      (∀ i, E (Pi.single i 1,0) = a i) ∧ (∀ i, E (0,Pi.single i 1) = b i) ∧
      LeftInverse R E := by
  have hu : d • u = 0 := by rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ord]
  have inj := cyclic_injective hu ord
  have fa (i : I) (x : G) : d • (P.flip (b i)) x = 0 := by
    change d • P x (b i) = 0
    rw [← map_nsmul,hb,map_zero]
  have fb (i : I) (x : G) : d • (P (a i)) x = 0 := by
    change d • P.flip x (a i) = 0
    rw [← map_nsmul,ha,map_zero]
  choose A hA using fun i => coordinate hd hu ord _ (fa i)
  choose B hB using fun i => coordinate hd hu ord _ (fb i)
  have DA (i j : I) : A i (a j) = if i=j then 1 else 0 := by
    apply inj
    rw [hA]
    change P (a j) (b i) = _
    rw [diag]
    by_cases h : i=j <;> simp [h, Ne.symm]
  have DB (i j : I) : B i (b j) = if i=j then 1 else 0 := by
    apply inj
    rw [hB,diag]
    split <;> simp
  have Z (i j : I) : B i (a j) = 0 := by
    apply inj
    rw [hB,van,map_zero]
  let X := combine a ha
  let Y := combine b hb
  let readA := AddMonoidHom.pi A
  let readB := AddMonoidHom.pi B
  let E := X.coprod Y
  let R := (readA.comp (AddMonoidHom.id G - Y.comp readB)).prod readB
  refine ⟨E,R,?_,?_,?_⟩
  · intro i
    simp [E,X,combine_one]
  · intro i
    simp [E,Y,combine_one]
  · rintro ⟨x,y⟩
    change (readA (X x + Y y - Y (readB (X x + Y y))), readB (X x + Y y)) = (x,y)
    have h : readB (X x + Y y) = y := by
      rw [map_add,show readB (X x) = 0 from combine_zero _ _ _ Z x,
        show readB (Y y) = y from combine_read _ _ _ DB y,zero_add]
    rw [h,add_sub_cancel_right,show readA (X x) = x from combine_read _ _ _ DA x]

end LargeSha
