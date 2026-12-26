/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import LargeSha.Summand

/-!
A triangular array suffices for splitting. The unspecified entries can
take any values, even when d is composite or the group is infinite.
-/

namespace LargeSha
open Function Finset

variable {G : Type*} [AddCommGroup G] {d : ℕ}
variable {I : Type*} [Fintype I]

theorem triangular_read (hd : 0 < d) (a : I → G) (ha : ∀ i, d • a i = 0)
    (A : I → G →+ ZMod d) (level : I → ℕ)
    (diag : ∀ i, A i (a i) = 1)
    (van : ∀ i j, i ≠ j → level i ≤ level j → A i (a j) = 0) :
    ∃ C : (I → ZMod d) →+ (I → ZMod d),
      ∀ x, C ((AddMonoidHom.pi A) (combine a ha x)) = x := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let M := (AddMonoidHom.pi A).comp (combine a ha)
  have hi : Injective M := by
    refine (injective_iff_map_eq_zero M).mpr ?_
    intro x hx
    have step : ∀ l : ℕ, ∀ i, level i = l → x i = 0 := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro i hi
        have h := congrFun hx i
        change A i (∑ j, cyclic (a j) (ha j) (x j)) = 0 at h
        rw [map_sum, sum_eq_single_of_mem i (mem_univ i)] at h
        · rwa [map_cyclic, diag, mul_one] at h
        · intro j _ hji
          rw [map_cyclic]
          rcases lt_or_ge (level j) (level i) with hj | hj
          · rw [ih _ (hj.trans_eq hi) j rfl, zero_mul]
          · rw [van i j (Ne.symm hji) hj, mul_zero]
    exact funext fun i => step _ i rfl
  let e := AddEquiv.ofBijective M (Finite.injective_iff_bijective.mp hi)
  exact ⟨e.symm.toAddMonoidHom, fun x => e.symm_apply_apply x⟩

theorem triangular_split {r : ℕ} (hd : 0 < d) (a b : Fin r → G)
    (ha : ∀ i, d • a i = 0) (hb : ∀ i, d • b i = 0)
    (P : G →+ G →+ Values) (u : Values) (ord : addOrderOf u = d)
    (van : ∀ i j, P (a i) (a j) = 0)
    (diag : ∀ i, P (a i) (b i) = u)
    (tri : ∀ i j, j < i → P (a i) (b j) = 0) :
    ∃ (E : (Fin r → ZMod d) × (Fin r → ZMod d) →+ G)
      (R : G →+ (Fin r → ZMod d) × (Fin r → ZMod d)),
      (∀ i, E (Pi.single i 1,0) = a i) ∧ (∀ i, E (0,Pi.single i 1) = b i) ∧
      LeftInverse R E ∧
      (∀ z, (∀ i, P z (b i) = 0) → (∀ i, P (a i) z = 0) → R z = 0) := by
  have hu : d • u = 0 := by rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ord]
  have inj := cyclic_injective hu ord
  have fa (i : Fin r) (x : G) : d • (P.flip (b i)) x = 0 := by
    change d • P x (b i) = 0
    rw [← map_nsmul,hb,map_zero]
  have fb (i : Fin r) (x : G) : d • (P (a i)) x = 0 := by
    change d • P.flip x (a i) = 0
    rw [← map_nsmul,ha,map_zero]
  choose A hA using fun i => coordinate hd hu ord _ (fa i)
  choose B hB using fun i => coordinate hd hu ord _ (fb i)
  have DA (i : Fin r) : A i (a i) = 1 := by
    apply inj
    rw [hA, cyclic_one]
    exact diag i
  have DB (i : Fin r) : B i (b i) = 1 := by
    apply inj
    rw [hB, diag, cyclic_one]
  have TA (i j : Fin r) (hne : i ≠ j) (h : i.val ≤ j.val) : A i (a j) = 0 := by
    apply inj
    rw [hA, map_zero]
    exact tri j i (by omega)
  have TB (i j : Fin r) (hne : i ≠ j) (h : i.rev.val ≤ j.rev.val) : B i (b j) = 0 := by
    apply inj
    rw [hB, map_zero]
    exact tri i j (Fin.rev_lt_rev.mp (show i.rev < j.rev by
      exact lt_of_le_of_ne h (fun e => hne (Fin.rev_injective e))))
  have Z (i j : Fin r) : B i (a j) = 0 := by
    apply inj
    rw [hB,van,map_zero]
  obtain ⟨CA,CAX⟩ := triangular_read hd a ha A Fin.val DA TA
  obtain ⟨CB,CBY⟩ := triangular_read hd b hb B (fun i => i.rev.val) DB TB
  let X := combine a ha
  let Y := combine b hb
  let readA := CA.comp (AddMonoidHom.pi A)
  let readB := CB.comp (AddMonoidHom.pi B)
  let E := X.coprod Y
  let R := (readA.comp (AddMonoidHom.id G - Y.comp readB)).prod readB
  refine ⟨E,R,?_,?_,?_,?_⟩
  · intro i
    simp [E,X,combine_one]
  · intro i
    simp [E,Y,combine_one]
  · rintro ⟨x,y⟩
    change (readA (X x + Y y - Y (readB (X x + Y y))), readB (X x + Y y)) = (x,y)
    have h : readB (X x + Y y) = y := by
      rw [map_add,show readB (X x) = 0 by
        change CB ((AddMonoidHom.pi B) (combine a ha x)) = 0
        rw [combine_zero a ha B Z, map_zero],
        show readB (Y y) = y from CBY y,zero_add]
    rw [h,add_sub_cancel_right,show readA (X x) = x from CAX x]

  · intro z hz h'z
    have hzA : AddMonoidHom.pi A z = 0 := by
      funext i
      apply inj
      change cyclic u hu (A i z) = cyclic u hu 0
      rw [hA, map_zero]
      exact hz i
    have hzB : AddMonoidHom.pi B z = 0 := by
      funext i
      apply inj
      change cyclic u hu (B i z) = cyclic u hu 0
      rw [hB, map_zero]
      exact h'z i
    have fzA : readA z = 0 := by change CA _ = 0; rw [hzA, map_zero]
    have fzB : readB z = 0 := by change CB _ = 0; rw [hzB, map_zero]
    change (readA (z - Y (readB z)), readB z) = 0
    rw [fzB, map_zero, sub_zero, fzA]
    rfl

end LargeSha
