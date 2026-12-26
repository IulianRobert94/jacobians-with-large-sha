/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import LargeSha.Triangular

/-!
Summing split copies of homocyclic groups of distinct prime-power exponents.
No compatibility of their retractions is assumed. The proof tests for a
vector of prime order in the kernel, dual to the argument modulo p in the paper.
-/

namespace LargeSha
open Function Finset

abbrev Block (d r : ℕ) := (Fin r → ZMod d) × (Fin r → ZMod d)

variable {I : Type*} [Fintype I] {G : Type*} [AddCommGroup G]
variable {p a b d r : ℕ}

theorem block_killed (x : Block d r) : d • x = 0 := by
  ext <;> simp [nsmul_eq_mul]

theorem prime_element {H : Type*} [AddCommGroup H] [Finite H]
    (x : H) (hx : x ≠ 0) :
    ∃ (q m : ℕ), q.Prime ∧ q • (m • x) = 0 ∧ m • x ≠ 0 := by
  have hn := addOrderOf_pos x
  have hn1 : addOrderOf x ≠ 1 := by
    intro h
    exact hx (by simpa [h] using addOrderOf_nsmul_eq_zero x)
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd hn1
  refine ⟨q,addOrderOf x / q,hq,?_,?_⟩
  · rw [smul_smul,Nat.mul_div_cancel' h,addOrderOf_nsmul_eq_zero]
  · intro hm
    have hm' := Nat.div_pos (Nat.le_of_dvd hn h) hq.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self hn hq.one_lt))
      (Nat.le_of_dvd hm' (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm))

theorem prime_on_block {x : Block d r} (hx : x ≠ 0)
    (hp : p.Prime) (ht : p • x = 0) : p ∣ d := by
  have hm := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (block_killed x)
  rcases (Nat.dvd_prime hp).mp hm with h | h
  · exact (hx (by simpa [h] using addOrderOf_nsmul_eq_zero x)).elim
  · rwa [h] at hd

private theorem multiple_zmod (hp : p.Prime) (h : a < b)
    (x : ZMod (p^b)) (hx : p • x = 0) :
    ∃ w : ZMod (p^b), (p^a : ℕ) • w = x := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : p^b ∣ p * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hx
  have hsub : p*p^a ∣ p^b := by
    rw [mul_comm, ← pow_succ]
    exact pow_dvd_pow p h
  have he := Nat.dvd_of_mul_dvd_mul_left hp.pos (hsub.trans hdiv)
  refine ⟨((x.val / p^a : ℕ) : ZMod (p^b)), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' he, ZMod.natCast_zmod_val]

theorem multiple_block (hp : p.Prime) (h : a < b)
    (x : Block (p^b) r) (hx : p • x = 0) :
    ∃ w : Block (p^b) r, (p^a : ℕ) • w = x := by
  choose v hv using fun i => multiple_zmod hp h (x.1 i)
    (show p • x.1 i = 0 from congrFun (congrArg Prod.fst hx) i)
  choose w hw using fun i => multiple_zmod hp h (x.2 i)
    (show p • x.2 i = 0 from congrFun (congrArg Prod.snd hx) i)
  exact ⟨(v,w), Prod.ext (funext hv) (funext hw)⟩

noncomputable def pack {H : I → Type*} [∀ i, AddCommGroup (H i)]
    (E : ∀ i, H i →+ G) : (∀ i, H i) →+ G where
  toFun x := ∑ i, E i (x i)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem separate_orthogonal {H : I → Type*} [∀ i, AddCommGroup (H i)]
    (E : ∀ i, H i →+ G) (R : ∀ i, G →+ H i)
    (diag : ∀ i, LeftInverse (R i) (E i))
    (cross : ∀ i j, j ≠ i → ∀ y, R i (E j y) = 0) :
    LeftInverse (AddMonoidHom.pi R) (pack E) := by
  intro x
  funext i
  change R i (∑ j, E j (x j)) = _
  rw [map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · exact diag i _
  · intro j _ hj
    exact cross i j hj _

/-- All component retractions may interact. Only their diagonal entries
are prescribed. Distinct prime powers force triangularity on p-torsion. -/
theorem separate_prime_powers (q a r : I → ℕ)
    (pr : ∀ i, (q i).Prime)
    (distinct : ∀ i j, q i = q j → a i = a j → i = j)
    (E : ∀ i, Block ((q i)^(a i)) (r i) →+ G)
    (R : ∀ i, G →+ Block ((q i)^(a i)) (r i))
    (diag : ∀ i, LeftInverse (R i) (E i)) :
    ∃ S : G →+ (∀ i, Block ((q i)^(a i)) (r i)), LeftInverse S (pack E) := by
  classical
  let _ : ∀ i, NeZero ((q i)^(a i)) := fun i => ⟨pow_ne_zero _ (pr i).ne_zero⟩
  let H := fun i => Block ((q i)^(a i)) (r i)
  let M := (AddMonoidHom.pi R).comp (pack E)
  have hi : Injective M := by
    refine (injective_iff_map_eq_zero M).mpr ?_
    intro x hx
    by_contra hn
    obtain ⟨p,m,hp,ht,hy⟩ := prime_element x hn
    let y : ∀ i, H i := m • x
    have hm : M y = 0 := by rw [show y = m • x from rfl, map_nsmul, hx, smul_zero]
    have hn' : (univ.filter fun i => y i ≠ 0).Nonempty := by
      by_contra h
      apply hy
      funext i
      by_contra h'
      exact h ⟨i,mem_filter.mpr ⟨mem_univ i,h'⟩⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image _ a hn'
    have hne := (mem_filter.mp hi).2
    have hq (j : I) (hj : y j ≠ 0) : q j = p := by
      have hpt : p • y j = 0 := congrFun ht j
      exact ((Nat.prime_dvd_prime_iff_eq hp (pr j)).mp
        (hp.dvd_of_dvd_pow (prime_on_block hj hp hpt))).symm
    have h0 := congrFun hm i
    change R i (∑ j, E j (y j)) = 0 at h0
    rw [map_sum, sum_eq_single_of_mem i (mem_univ i)] at h0
    · exact hne ((diag i _).symm.trans h0)
    · intro j _ hj
      by_cases hjz : y j = 0
      · rw [hjz,map_zero,map_zero]
      have hqi := hq i hne
      have hqj := hq j hjz
      have hlt : a i < a j :=
        lt_of_le_of_ne (hmin j (mem_filter.mpr ⟨mem_univ j,hjz⟩))
          (fun he => hj (distinct i j (hqi.trans hqj.symm) he).symm)
      have hpt : q j • y j = 0 := by
        rw [← hqj] at ht
        exact congrFun ht j
      obtain ⟨w, hw⟩ := multiple_block (pr j) hlt (y j) hpt
      rw [← hw,map_nsmul,map_nsmul]
      exact (congrArg (fun t : ℕ => t ^ a i • R i (E j w))
        (hqj.trans hqi.symm)).trans (block_killed _)
  let f := AddEquiv.ofBijective M (Finite.injective_iff_bijective.mp hi)
  exact ⟨f.symm.toAddMonoidHom.comp (AddMonoidHom.pi R), fun x => f.symm_apply_apply x⟩

/-- The arithmetic input from one group of marks. Entries above the
diagonal and all values on pairs from the second list may be arbitrary. -/
def TriangularData (P : G →+ G →+ Values) (d : ℕ) {r : ℕ} (a b : Fin r → G) : Prop :=
  (∀ i, d • a i = 0) ∧ (∀ i, d • b i = 0) ∧
  (∀ i j, P (a i) (a j) = 0) ∧
  ∃ u : Values, addOrderOf u = d ∧ (∀ i, P (a i) (b i) = u) ∧
    ∀ i j, j < i → P (a i) (b j) = 0

/-- Combining the individual triangular inputs at every prime power,
without imposing conditions on pairings between different orders. -/
theorem prescribed_from_pairings (P : G →+ G →+ Values)
    (q a r : I → ℕ) (pr : ∀ i, (q i).Prime)
    (distinct : ∀ i j, q i = q j → a i = a j → i = j)
    (A B : ∀ i, Fin (r i) → G)
    (data : ∀ i, TriangularData P (q i ^ a i) (A i) (B i)) :
    ∃ (E : ∀ i, Block ((q i)^(a i)) (r i) →+ G)
      (S : G →+ (∀ i, Block ((q i)^(a i)) (r i))),
      (∀ i j, E i (Pi.single j 1,0) = A i j) ∧
      (∀ i j, E i (0,Pi.single j 1) = B i j) ∧ LeftInverse S (pack E) := by
  have one (i : I) := triangular_split (pow_pos (pr i).pos (a i)) (A i) (B i)
    (data i).1 (data i).2.1 P _ (data i).2.2.2.choose_spec.1 (data i).2.2.1
    (data i).2.2.2.choose_spec.2.1 (data i).2.2.2.choose_spec.2.2
  choose E R hA hB hR _ using one
  obtain ⟨S,hS⟩ := separate_prime_powers q a r pr distinct E R hR
  exact ⟨E,S,hA,hB,hS⟩

end LargeSha
