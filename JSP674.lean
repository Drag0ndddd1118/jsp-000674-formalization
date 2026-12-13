/-
JSP-000674 / Erdős Problem #817 (Erdős–Sárközy Question on 3-AP-Free Subset Sums)

Complete, self-contained Lean 4 formalization of:
  Simone Costa, "A negative answer to the Erdős–Sárkőzy question",
  arXiv:2609.06303 (September 2026).

Includes:
- Proposition 2.1 (Korsky, arXiv:2606.24139, Corollary 4.2): equivalence between
  3-AP-free subset sums and ternary `{0, 1, 2}`-injectivity.
- Proposition 2.2 (cyclic lattice family bridge via `JSP674.CyclicLattice`).
- Section 3 base-three digit expansion.
- Theorem 1.1 (`costa_theorem_1_1`): for every `ε > 0`, there exists `d ≥ 2` such that
  `g 3 (d * ℓ) ≤ ε * 3 ^ (d * ℓ)` for all sufficiently large `ℓ`.
- Corollary 1.2 (`costa_corollary_1_2`): `liminf g 3 n / 3 ^ n = 0`.
- `erdos_817`: `¬ (fun n => (3 ^ n : ℝ)) =O[atTop] fun n => (g 3 n : ℝ)`,
  matching `FormalConjectures/ErdosProblems/817.lean`.
-/
import Mathlib
import JSP674.CyclicLattice

open Filter Finset
open scoped Topology Real

namespace JSP674

/-- A set `s ⊆ ℕ` is `k`-AP-free if it contains no non-trivial `k`-term arithmetic progression
`a, a + d, ..., a + (k - 1) * d` with `d ≠ 0`. -/
def IsAPOfLengthFree (s : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, d ≠ 0 → ¬ ∀ i < k, a + i * d ∈ s

/-- The set `H(A) = { ∑ a ∈ B, a | B ⊆ A }` of all subset sums of a finite set `A ⊆ ℕ`. -/
def subsetSums (A : Finset ℕ) : Set ℕ :=
  { m : ℕ | ∃ B ∈ A.powerset, ∑ a ∈ B, a = m }

/-- `g k n` is the least `N : ℕ` for which there exists an `n`-element subset `A ⊆ {1, ..., N}`
whose subset-sum set `H(A)` (and every subset thereof) contains no non-trivial `k`-term
arithmetic progression. Matches `FormalConjectures/ErdosProblems/817.lean`. -/
noncomputable def g (k : ℕ) (n : ℕ) : ℕ :=
  sInf { N : ℕ | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
    ∀ s, s ⊆ subsetSums A → IsAPOfLengthFree s k }

/-- Monotonicity of `IsAPOfLengthFree`: subsets of a `k`-AP-free set are `k`-AP-free. -/
lemma isAPOfLengthFree_mono {s t : Set ℕ} {k : ℕ} (hst : s ⊆ t)
    (ht : IsAPOfLengthFree t k) : IsAPOfLengthFree s k := by
  intro a d hd hmem
  exact ht a d hd (fun i hi => hst (hmem i hi))

/-- Characterization of 3-AP-freeness in `ℕ`: `s` is 3-AP-free iff every solution to
`x + z = 2 * y` in `s` is trivial (`x = y ∧ y = z`). -/
lemma isAPOfLengthFree_three_iff (s : Set ℕ) :
    IsAPOfLengthFree s 3 ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + z = 2 * y → x = y ∧ y = z := by
  constructor
  · intro h x hx y hy z hz hsum
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exfalso
      have hd : y - x ≠ 0 := by omega
      apply h x (y - x) hd
      intro i hi
      interval_cases i
      · simpa using hx
      · convert hy using 1; omega
      · convert hz using 1; omega
    · exact ⟨rfl, by omega⟩
    · exfalso
      have hd : x - y ≠ 0 := by omega
      apply h z (x - y) hd
      intro i hi
      interval_cases i
      · simpa using hz
      · convert hy using 1; omega
      · convert hx using 1; omega
  · intro h a d hd hmem
    have h0 : a ∈ s := by simpa using hmem 0 (by omega)
    have h1 : a + d ∈ s := by simpa using hmem 1 (by omega)
    have h2 : a + 2 * d ∈ s := by simpa using hmem 2 (by omega)
    have htriv := h a h0 (a + d) h1 (a + 2 * d) h2 (by omega)
    omega

/-!
### Section 2.1: Korsky's Equivalence (Proposition 2.1 in arXiv:2609.06303)
-/

section Korsky

variable {α : Type} [Fintype α] [DecidableEq α]

lemma boxDistinct_three_pos {b : α → ℕ} (hb : Erdos1DigitBoxes.BoxDistinct 3 b) (i : α) :
    0 < b i := by
  by_contra h
  have hbi : b i = 0 := by omega
  let x : α → Fin 3 := fun _ => ⟨0, by omega⟩
  let y : α → Fin 3 := fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hsum : (∑ j, (x j).val * b j) = ∑ j, (y j).val * b j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst hj; simp [x, y, hbi]
    · simp [x, y, hj]
  have hxy := congrArg Fin.val (congrFun (hb hsum) i)
  simp [x, y] at hxy

lemma boxDistinct_three_injective {b : α → ℕ} (hb : Erdos1DigitBoxes.BoxDistinct 3 b) :
    Function.Injective b := by
  intro i j hij
  by_contra hne
  let x : α → Fin 3 := fun k => if k = i then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let y : α → Fin 3 := fun k => if k = j then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hsum : (∑ k, (x k).val * b k) = ∑ k, (y k).val * b k := by
    have hx : (∑ k, (x k).val * b k) = b i := by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro k _ hk; simp [x, hk]
      · simp
    have hy : (∑ k, (y k).val * b k) = b j := by
      rw [Finset.sum_eq_single j]
      · simp [y]
      · intro k _ hk; simp [y, hk]
      · simp
    rw [hx, hy, hij]
  have hxy := congrArg Fin.val (congrFun (hb hsum) i)
  simp [x, y, hne] at hxy

/-- Forward direction of Proposition 2.1 (Korsky, arXiv:2606.24139, Corollary 4.2):
if `ε ↦ ∑ i, ε_i b_i` is injective on `{0, 1, 2}^α`, then the subset sums of `image b univ`
contain no non-trivial 3-term arithmetic progression. -/
theorem boxDistinct_three_imp_threeAPFree {b : α → ℕ}
    (hb : Erdos1DigitBoxes.BoxDistinct 3 b) :
    IsAPOfLengthFree (subsetSums (Finset.univ.image b)) 3 := by
  rw [isAPOfLengthFree_three_iff]
  intro x hx y hy z hz hsum
  obtain ⟨S, hS, rfl⟩ := hx
  obtain ⟨T, hT, rfl⟩ := hy
  obtain ⟨U, hU, rfl⟩ := hz
  obtain ⟨P, -, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hS)
  obtain ⟨Q, -, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hT)
  obtain ⟨R, -, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hU)
  have hinj := boxDistinct_three_injective hb
  rw [Finset.sum_image hinj.injOn, Finset.sum_image hinj.injOn, Finset.sum_image hinj.injOn] at hsum ⊢
  let ε₁ : α → Fin 3 := fun i =>
    ⟨(if i ∈ P then 1 else 0) + (if i ∈ R then 1 else 0), by split_ifs <;> omega⟩
  let ε₂ : α → Fin 3 := fun i =>
    ⟨if i ∈ Q then 2 else 0, by split_ifs <;> omega⟩
  have hε : (∑ i, (ε₁ i).val * b i) = ∑ i, (ε₂ i).val * b i := by
    have h1 : (∑ i, (ε₁ i).val * b i) = (∑ i ∈ P, b i) + ∑ i ∈ R, b i := by
      simp only [ε₁, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : (∑ i, (ε₂ i).val * b i) = 2 * ∑ i ∈ Q, b i := by
      simp only [ε₂, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [h1, h2, hsum]
  have heq := hb hε
  have hPQ : P = Q := by
    ext i
    have hi := congrArg Fin.val (congrFun heq i)
    dsimp [ε₁, ε₂] at hi
    by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> by_cases hr : i ∈ R <;> simp_all
  have hRQ : R = Q := by
    ext i
    have hi := congrArg Fin.val (congrFun heq i)
    dsimp [ε₁, ε₂] at hi
    by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> by_cases hr : i ∈ R <;> simp_all
  rw [hPQ, hRQ]
  exact ⟨rfl, rfl⟩

/-- Reverse direction of Proposition 2.1 (Korsky, arXiv:2606.24139, Corollary 4.2):
for positive distinct weights `b : α → ℕ`, if the subset sums of `image b univ` are 3-AP-free,
then `ε ↦ ∑ i, ε_i b_i` is injective on `{0, 1, 2}^α`. -/
theorem threeAPFree_imp_boxDistinct_three {b : α → ℕ}
    (hpos : ∀ i, 0 < b i) (hinj : Function.Injective b)
    (hfree : IsAPOfLengthFree (subsetSums (Finset.univ.image b)) 3) :
    Erdos1DigitBoxes.BoxDistinct 3 b := by
  have h3 := (isAPOfLengthFree_three_iff _).mp hfree
  have hmem (S : Finset α) : (∑ i ∈ S, b i) ∈ subsetSums (Finset.univ.image b) := by
    refine ⟨S.image b, Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ S)), ?_⟩
    exact Finset.sum_image hinj.injOn
  intro ε₁ ε₂ hε
  by_contra hne
  let d : α → ℤ := fun i => ((ε₁ i).val : ℤ) - ((ε₂ i).val : ℤ)
  have hd_range (i : α) : -2 ≤ d i ∧ d i ≤ 2 := by
    have h1 := (ε₁ i).isLt
    have h2 := (ε₂ i).isLt
    dsimp [d]; omega
  have hsumZ : (∑ i, d i * (b i : ℤ)) = 0 := by
    have h1 : (∑ i, ((ε₁ i).val : ℤ) * (b i : ℤ)) = ∑ i, ((ε₂ i).val : ℤ) * (b i : ℤ) := by
      exact_mod_cast hε
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    omega
  let U : Finset α := Finset.univ.filter (fun i => d i = 2 ∨ d i = 1 ∨ d i = -1)
  let W : Finset α := Finset.univ.filter (fun i => d i = 2)
  let V : Finset α := Finset.univ.filter (fun i => d i = -1 ∨ d i = -2)
  have hUWV : (∑ i ∈ U, b i) + (∑ i ∈ W, b i) = 2 * ∑ i ∈ V, b i := by
    have hcoeff (i : α) :
        ((if i ∈ U then (1 : ℤ) else 0) + (if i ∈ W then 1 else 0) -
          2 * (if i ∈ V then 1 else 0)) = d i := by
      have hr := hd_range i
      simp only [U, W, V, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcases : d i = -2 ∨ d i = -1 ∨ d i = 0 ∨ d i = 1 ∨ d i = 2 := by omega
      rcases hcases with h | h | h | h | h <;> simp [h]
    have hZ : ((∑ i ∈ U, (b i : ℤ)) + (∑ i ∈ W, (b i : ℤ)) - 2 * ∑ i ∈ V, (b i : ℤ)) = 0 := by
      have hrewrite :
          (∑ i ∈ U, (b i : ℤ)) + (∑ i ∈ W, (b i : ℤ)) - 2 * ∑ i ∈ V, (b i : ℤ) =
            ∑ i, ((if i ∈ U then (1 : ℤ) else 0) + (if i ∈ W then 1 else 0) -
              2 * (if i ∈ V then 1 else 0)) * (b i : ℤ) := by
        simp only [sub_mul, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrewrite]
      simpa only [hcoeff] using hsumZ
    have hZ' : (∑ i ∈ U, (b i : ℤ)) + (∑ i ∈ W, (b i : ℤ)) = 2 * ∑ i ∈ V, (b i : ℤ) := by omega
    exact_mod_cast hZ'
  have htriv1 := h3 _ (hmem U) _ (hmem V) _ (hmem W) hUWV
  have hUW_eq : ∑ i ∈ U, b i = ∑ i ∈ W, b i := htriv1.1.trans htriv1.2
  have hWU : W ⊆ U := by
    intro i hi
    simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Or.inl hi
  have hno_one : ∀ i : α, d i ≠ 1 ∧ d i ≠ -1 := by
    intro i
    by_contra hi
    have hiU : i ∈ U \ W := by
      simp only [Finset.mem_sdiff, U, W, Finset.mem_filter, Finset.mem_univ, true_and]
      push Not at hi
      omega
    have hsplit : ∑ j ∈ U, b j = (∑ j ∈ W, b j) + ∑ j ∈ U \ W, b j := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hWU]
    have hpos_diff : 0 < ∑ j ∈ U \ W, b j :=
      Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, hiU, hpos i⟩
    omega
  let P : Finset α := Finset.univ.filter (fun i => d i = 2)
  let Q : Finset α := Finset.univ.filter (fun i => d i = -2)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hiP hiQ
    omega
  have hPQ_sum : ∑ i ∈ P, b i = ∑ i ∈ Q, b i := by
    have hcoeff2 (i : α) :
        2 * ((if i ∈ P then (1 : ℤ) else 0) - (if i ∈ Q then 1 else 0)) = d i := by
      have hr := hd_range i
      have h1 := hno_one i
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcases : d i = -2 ∨ d i = 0 ∨ d i = 2 := by omega
      rcases hcases with h | h | h <;> simp [h]
    have hZ : 2 * ((∑ i ∈ P, (b i : ℤ)) - ∑ i ∈ Q, (b i : ℤ)) = 0 := by
      have hrewrite :
          2 * ((∑ i ∈ P, (b i : ℤ)) - ∑ i ∈ Q, (b i : ℤ)) =
            ∑ i, (2 * ((if i ∈ P then (1 : ℤ) else 0) - (if i ∈ Q then 1 else 0))) * (b i : ℤ) := by
        simp only [mul_sub, sub_mul, mul_assoc, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrewrite]
      simpa only [hcoeff2] using hsumZ
    have hZ' : (∑ i ∈ P, (b i : ℤ)) = ∑ i ∈ Q, (b i : ℤ) := by omega
    exact_mod_cast hZ'
  have hPQ_nonempty : (P ∪ Q).Nonempty := by
    have hex : ∃ i, ε₁ i ≠ ε₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hdi : d i ≠ 0 := by
      dsimp [d]
      intro h0
      apply hi
      apply Fin.ext
      omega
    have hr := hd_range i
    have h1 := hno_one i
    refine ⟨i, ?_⟩
    simp only [Finset.mem_union, P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h0_mem : 0 ∈ subsetSums (Finset.univ.image b) := by
    simpa using hmem ∅
  have hunion_sum : ∑ i ∈ P ∪ Q, b i = 2 * ∑ i ∈ P, b i := by
    rw [Finset.sum_union hdisj, hPQ_sum]; ring
  have htriv2 := h3 0 h0_mem (∑ i ∈ P, b i) (hmem P) (∑ i ∈ P ∪ Q, b i) (hmem (P ∪ Q)) (by omega)
  have hpos_union : 0 < ∑ i ∈ P ∪ Q, b i := by
    obtain ⟨i, hi⟩ := hPQ_nonempty
    exact Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, hi, hpos i⟩
  omega

/-- Full equivalence of Proposition 2.1 (Korsky, arXiv:2606.24139, Corollary 4.2). -/
theorem proposition_2_1 {b : α → ℕ} (hpos : ∀ i, 0 < b i) (hinj : Function.Injective b) :
    IsAPOfLengthFree (subsetSums (Finset.univ.image b)) 3 ↔
      Erdos1DigitBoxes.BoxDistinct 3 b :=
  ⟨threeAPFree_imp_boxDistinct_three hpos hinj, boxDistinct_three_imp_threeAPFree⟩

/-- Consequence of Proposition 2.1 for `g 3`: any ternary-distinct family `b : α → ℕ` bounded
by `N` yields `g 3 (Fintype.card α) ≤ N`. -/
lemma g_three_le_of_boxDistinct_three {b : α → ℕ} {N : ℕ}
    (hb : Erdos1DigitBoxes.BoxDistinct 3 b) (hN : ∀ i, b i ≤ N) :
    g 3 (Fintype.card α) ≤ N := by
  apply Nat.sInf_le
  refine ⟨Finset.univ.image b, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨boxDistinct_three_pos hb i, hN i⟩
  · rw [Finset.card_image_of_injective _ (boxDistinct_three_injective hb), Finset.card_univ]
  · intro s hs
    exact isAPOfLengthFree_mono hs (boxDistinct_three_imp_threeAPFree hb)

end Korsky

/-!
### Section 3: Base-Three Digit Expansion (Section 3 in arXiv:2609.06303)
-/

section BaseThree

lemma base3_sum_lt : ∀ (ℓ : ℕ) (f : Fin ℓ → Fin 3),
    (∑ j : Fin ℓ, (f j).val * 3 ^ j.val) < 3 ^ ℓ
  | 0, _ => by simp
  | ℓ + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := base3_sum_lt ℓ (fun j => f j.castSucc)
    have hlast : (f (Fin.last ℓ)).val ≤ 2 := Nat.lt_succ_iff.mp (f (Fin.last ℓ)).isLt
    have hmul : (f (Fin.last ℓ)).val * 3 ^ ℓ ≤ 2 * 3 ^ ℓ := Nat.mul_le_mul_right _ hlast
    have hpow : 3 ^ (ℓ + 1) = 3 ^ ℓ + 2 * 3 ^ ℓ := by rw [pow_succ]; ring
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    omega

lemma base3_injective : ∀ (ℓ : ℕ),
    Function.Injective (fun f : Fin ℓ → Fin 3 => ∑ j : Fin ℓ, (f j).val * 3 ^ j.val)
  | 0 => fun f g _ => funext (fun i => Fin.elim0 i)
  | ℓ + 1 => by
    intro f g hfg
    dsimp only at hfg
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hfg
    have hfactor (h : Fin (ℓ + 1) → Fin 3) :
        (∑ j : Fin ℓ, (h j.succ).val * 3 ^ j.succ.val) =
          3 * ∑ j : Fin ℓ, (h j.succ).val * 3 ^ j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [hfactor f, hfactor g] at hfg
    simp only [Fin.val_zero, pow_zero, mul_one] at hfg
    have hf0 := (f 0).isLt
    have hg0 := (g 0).isLt
    have h0 : (f 0).val = (g 0).val := by omega
    have htail_sum :
        (∑ j : Fin ℓ, (f j.succ).val * 3 ^ j.val) =
          ∑ j : Fin ℓ, (g j.succ).val * 3 ^ j.val := by omega
    have htail := base3_injective ℓ htail_sum
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail j) i
    exact Fin.ext h0

/-- If `a : α → ℕ` is `BoxDistinct (3 ^ ℓ)`, then the base-3 expanded family
`(i, j) ↦ 3 ^ j * a i` is `BoxDistinct 3` (ternary-distinct). -/
theorem boxDistinct_ternary_expansion {α : Type} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} {a : α → ℕ} (ha : Erdos1DigitBoxes.BoxDistinct (3 ^ ℓ) a) :
    Erdos1DigitBoxes.BoxDistinct 3 (fun p : α × Fin ℓ => 3 ^ p.2.val * a p.1) := by
  intro ε₁ ε₂ hε
  let d₁ : α → Fin (3 ^ ℓ) := fun i =>
    ⟨∑ j : Fin ℓ, (ε₁ (i, j)).val * 3 ^ j.val, base3_sum_lt ℓ (fun j => ε₁ (i, j))⟩
  let d₂ : α → Fin (3 ^ ℓ) := fun i =>
    ⟨∑ j : Fin ℓ, (ε₂ (i, j)).val * 3 ^ j.val, base3_sum_lt ℓ (fun j => ε₂ (i, j))⟩
  have hsum (ε : α × Fin ℓ → Fin 3) :
      (∑ i : α, (∑ j : Fin ℓ, (ε (i, j)).val * 3 ^ j.val) * a i) =
        ∑ p : α × Fin ℓ, (ε p).val * (3 ^ p.2.val * a p.1) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hd : d₁ = d₂ := ha (by
    dsimp only at hε
    change (∑ i : α, (∑ j : Fin ℓ, (ε₁ (i, j)).val * 3 ^ j.val) * a i) =
      ∑ i : α, (∑ j : Fin ℓ, (ε₂ (i, j)).val * 3 ^ j.val) * a i
    rw [hsum ε₁, hsum ε₂, hε])
  funext p
  have hpi := congrArg Fin.val (congrFun hd p.1)
  have hfun := base3_injective ℓ hpi
  exact congrFun hfun p.2

/-- Consequence for `g 3`: if `a : α → ℕ` is `BoxDistinct (3 ^ ℓ)` with `ℓ ≥ 1` and
`∀ i, a i ≤ M`, then `g 3 (Fintype.card α * ℓ) ≤ 3 ^ (ℓ - 1) * M`. -/
lemma g_three_le_of_boxDistinct_pow_three {α : Type} [Fintype α] [DecidableEq α]
    {ℓ M : ℕ} {a : α → ℕ} (ha : Erdos1DigitBoxes.BoxDistinct (3 ^ ℓ) a)
    (hM : ∀ i, a i ≤ M) :
    g 3 (Fintype.card α * ℓ) ≤ 3 ^ (ℓ - 1) * M := by
  have h3 := boxDistinct_ternary_expansion ha
  have hbound (p : α × Fin ℓ) : 3 ^ p.2.val * a p.1 ≤ 3 ^ (ℓ - 1) * M := by
    apply Nat.mul_le_mul _ (hM p.1)
    exact Nat.pow_le_pow_right (by omega : 0 < 3) (by have := p.2.isLt; omega)
  have hg := g_three_le_of_boxDistinct_three h3 hbound
  simpa only [Fintype.card_prod, Fintype.card_fin] using hg

end BaseThree

/-!
### Section 2.2 & Main Theorems (Proposition 2.2, Theorem 1.1, Corollary 1.2, `erdos_817`)
-/

/-- **Theorem 1.1** (Simone Costa, arXiv:2609.06303):
For every `ε > 0`, there exists an integer `d ≥ 2` such that `g 3 (d * ℓ) ≤ ε * 3 ^ (d * ℓ)`
for all sufficiently large `ℓ`. -/
theorem costa_theorem_1_1 :
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 2 ≤ d ∧
      ∀ᶠ ℓ : ℕ in atTop, (g 3 (d * ℓ) : ℝ) ≤ ε * (3 : ℝ) ^ (d * ℓ) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (4 / (3 * ε)))
  have hk1 : (1 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkε : 4 / (3 * ε) < (k : ℝ) := (le_max_right _ _).trans_lt hk
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨n, r, D, B, htri, hD, hdet, hR, hsmall⟩ :=
    Erdos1CyclicLatticeConstruction.low_determinant_family k
  have hBne : B.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    have : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
    omega
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn
    simp at hsmall
    have : 1 ≤ k * D := Nat.mul_pos hk_pos hD
    omega
  refine ⟨n + 1, by omega, ?_⟩
  let R : ℕ := 2 ^ r
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_real_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  let u : ℕ → ℕ := fun ℓ => 3 ^ ℓ / R + 1
  have hu_tendsto : Tendsto (fun ℓ : ℕ => (u ℓ : ℝ)) atTop atTop := by
    have h3 : Tendsto (fun ℓ : ℕ => (3 : ℝ) ^ ℓ) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hdiv : Tendsto (fun ℓ : ℕ => (3 : ℝ) ^ ℓ / (R : ℝ)) atTop atTop :=
      h3.atTop_div_const hR_real_pos
    refine tendsto_atTop_mono (fun ℓ => ?_) hdiv
    dsimp [u]
    have hlt : 3 ^ ℓ < R * (3 ^ ℓ / R + 1) := by
      have hmod := Nat.mod_lt (3 ^ ℓ) hR_pos
      have hdm := Nat.div_add_mod (3 ^ ℓ) R
      nlinarith
    have hltR : (3 : ℝ) ^ ℓ < (R : ℝ) * ((3 ^ ℓ / R + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    exact ((div_lt_iff₀ hR_real_pos).mpr (by linarith)).le
  have hdetR : (-1 : ℝ) ^ n * (B.det : ℝ) = (D : ℝ) := by exact_mod_cast hdet
  have hDR : (0 : ℝ) < (-1 : ℝ) ^ n * (B.det : ℝ) := by rw [hdetR]; exact_mod_cast hD
  have hbounds := hu_tendsto.eventually
    (Erdos1LatticeReduction.eventual_shifted_bounds B (Erdos1LatticeStability.errorCost B) hDR)
  have hratio : Tendsto (fun ℓ : ℕ => (1 + (R : ℝ) / (3 : ℝ) ^ ℓ) ^ n) atTop (𝓝 1) := by
    have hinv : Tendsto (fun ℓ : ℕ => (R : ℝ) / (3 : ℝ) ^ ℓ) atTop (𝓝 0) := by
      have h3 : Tendsto (fun ℓ : ℕ => (3 : ℝ) ^ ℓ) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (R : ℝ))).mul (tendsto_inv_atTop_zero.comp h3)
    have h1 : Tendsto (fun ℓ : ℕ => 1 + (R : ℝ) / (3 : ℝ) ^ ℓ) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    simpa using h1.pow n
  have hratio_le : ∀ᶠ ℓ : ℕ in atTop, (1 + (R : ℝ) / (3 : ℝ) ^ ℓ) ^ n ≤ 2 :=
    ((tendsto_order.mp hratio).2 2 (by norm_num)).mono (fun _ h => h.le)
  filter_upwards [hbounds, hratio_le, eventually_ge_atTop 1] with ℓ hℓ hrat hℓ1
  let t : ℤ := (u ℓ : ℤ) + Erdos1LatticeStability.errorCost B
  let c : Fin (n + 1) → ℤ := fun i =>
    Erdos1LatticePrimitive.coefficient (Erdos1LatticePrimitive.perturb B t)
      (Erdos1LatticePrimitive.perturb_unit htri t) i
  have hc_bounds (i : Fin (n + 1)) :
      0 < c i ∧ c i ≤ 2 * (D : ℤ) * ((u ℓ : ℤ)) ^ n := by
    have hcr : (c i : ℝ) =
        Erdos1LatticeAsymptotic.normalReal B
          ((u ℓ : ℝ) + (Erdos1LatticeStability.errorCost B : ℝ)) i := by
      simpa [c, t] using Erdos1LatticeAsymptotic.coefficient_real B htri t i
    have hi := hℓ i
    rw [← hcr, hdetR] at hi
    exact_mod_cast hi
  let a : Fin (n + 1) → ℕ := fun i => (c i).toNat
  have ha_cast (i : Fin (n + 1)) : (a i : ℤ) = c i :=
    Int.toNat_of_nonneg (hc_bounds i).1.le
  have ht_ge : Erdos1LatticeStability.errorCost B ≤ t := by
    dsimp [t]; omega
  have hq_le : ((3 ^ ℓ : ℕ) : ℤ) ≤
      (t - Erdos1LatticeStability.errorCost B) * ((2 : ℤ) ^ r) := by
    have hlt : 3 ^ ℓ ≤ u ℓ * R := by
      dsimp [u]
      have hmod := Nat.mod_lt (3 ^ ℓ) hR_pos
      have hdm := Nat.div_add_mod (3 ^ ℓ) R
      nlinarith
    have hltZ : ((3 ^ ℓ : ℕ) : ℤ) ≤ (u ℓ : ℤ) * ((2 : ℤ) ^ r) := by
      dsimp [R] at hlt
      exact_mod_cast hlt
    have hsub : t - Erdos1LatticeStability.errorCost B = (u ℓ : ℤ) := by dsimp [t]; omega
    rw [hsub]
    exact hltZ
  have hbox : Erdos1DigitBoxes.BoxDistinct (3 ^ ℓ) a :=
    Erdos1LatticeStability.perturb_box B htri hBne hR ht_ge hq_le a ha_cast
  have ha_le (i : Fin (n + 1)) : a i ≤ 2 * D * (u ℓ) ^ n := by
    have hi : (a i : ℤ) ≤ 2 * (D : ℤ) * ((u ℓ : ℤ)) ^ n := by
      rw [ha_cast]; exact (hc_bounds i).2
    exact_mod_cast hi
  have hg_le : g 3 ((n + 1) * ℓ) ≤ 3 ^ (ℓ - 1) * (2 * D * (u ℓ) ^ n) := by
    simpa only [Fintype.card_fin] using g_three_le_of_boxDistinct_pow_three hbox ha_le
  have hu_le : (u ℓ : ℝ) ≤ (3 : ℝ) ^ ℓ / (R : ℝ) * (1 + (R : ℝ) / (3 : ℝ) ^ ℓ) := by
    have hdiv_le : ((3 ^ ℓ / R : ℕ) : ℝ) ≤ (3 : ℝ) ^ ℓ / (R : ℝ) := by
      rw [le_div_iff₀ hR_real_pos]
      exact_mod_cast Nat.div_mul_le_self (3 ^ ℓ) R
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ ℓ := by positivity
    have hident : (3 : ℝ) ^ ℓ / (R : ℝ) * (1 + (R : ℝ) / (3 : ℝ) ^ ℓ) =
        (3 : ℝ) ^ ℓ / (R : ℝ) + 1 := by
      field_simp
    rw [hident]
    dsimp [u]
    push_cast
    linarith
  have hu_pow : ((u ℓ : ℝ)) ^ n ≤ 2 * ((3 : ℝ) ^ ℓ) ^ n / (R : ℝ) ^ n := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (u ℓ : ℝ)) hu_le n
    rw [mul_pow, div_pow] at h1
    have h2 : ((3 : ℝ) ^ ℓ) ^ n / (R : ℝ) ^ n * (1 + (R : ℝ) / (3 : ℝ) ^ ℓ) ^ n ≤
        ((3 : ℝ) ^ ℓ) ^ n / (R : ℝ) ^ n * 2 :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    exact (h1.trans h2).trans_eq (by ring)
  have hRn_eq : (R : ℝ) ^ n = (2 : ℝ) ^ (n * r) := by
    dsimp [R]
    push_cast
    rw [← pow_mul, mul_comm]
  have hD_over_Rn : (D : ℝ) / (R : ℝ) ^ n < (k : ℝ)⁻¹ := by
    rw [hRn_eq]
    have hsmallR : (k : ℝ) * (D : ℝ) < (2 : ℝ) ^ (n * r) := by exact_mod_cast hsmall
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n * r) := by positivity
    rw [div_lt_iff₀ h2pos, inv_mul_eq_div, lt_div_iff₀ hkR]
    linarith
  have h43k : 4 / (3 * (k : ℝ)) < ε := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (k : ℝ))]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp hkε
    linarith
  have h3pow : (3 : ℝ) ^ (ℓ - 1) * 3 = (3 : ℝ) ^ ℓ := by
    rw [← pow_succ]
    congr 1
    omega
  have h3_total : (3 : ℝ) ^ (ℓ - 1) * ((3 : ℝ) ^ ℓ) ^ n = (3 : ℝ) ^ ((n + 1) * ℓ) / 3 := by
    have hmul3 : 3 * ((3 : ℝ) ^ (ℓ - 1) * ((3 : ℝ) ^ ℓ) ^ n) = (3 : ℝ) ^ ((n + 1) * ℓ) := by
      calc
        3 * ((3 : ℝ) ^ (ℓ - 1) * ((3 : ℝ) ^ ℓ) ^ n)
            = ((3 : ℝ) ^ (ℓ - 1) * 3) * (3 : ℝ) ^ (ℓ * n) := by rw [← pow_mul]; ring
        _ = (3 : ℝ) ^ ℓ * (3 : ℝ) ^ (ℓ * n) := by rw [h3pow]
        _ = (3 : ℝ) ^ (ℓ + ℓ * n) := by rw [← pow_add]
        _ = (3 : ℝ) ^ ((n + 1) * ℓ) := by congr 1; ring
    linarith
  have hgR : (g 3 ((n + 1) * ℓ) : ℝ) ≤ (3 : ℝ) ^ (ℓ - 1) * (2 * (D : ℝ) * ((u ℓ : ℝ)) ^ n) := by
    exact_mod_cast hg_le
  calc
    (g 3 ((n + 1) * ℓ) : ℝ)
        ≤ (3 : ℝ) ^ (ℓ - 1) * (2 * (D : ℝ) * ((u ℓ : ℝ)) ^ n) := hgR
    _ ≤ (3 : ℝ) ^ (ℓ - 1) * (2 * (D : ℝ) * (2 * ((3 : ℝ) ^ ℓ) ^ n / (R : ℝ) ^ n)) := by
          gcongr
    _ = 4 * ((D : ℝ) / (R : ℝ) ^ n) * ((3 : ℝ) ^ (ℓ - 1) * ((3 : ℝ) ^ ℓ) ^ n) := by ring
    _ = (4 / 3) * ((D : ℝ) / (R : ℝ) ^ n) * (3 : ℝ) ^ ((n + 1) * ℓ) := by
          rw [h3_total]; ring
    _ ≤ (4 / 3) * (k : ℝ)⁻¹ * (3 : ℝ) ^ ((n + 1) * ℓ) := by
          gcongr
    _ = (4 / (3 * (k : ℝ))) * (3 : ℝ) ^ ((n + 1) * ℓ) := by ring
    _ ≤ ε * (3 : ℝ) ^ ((n + 1) * ℓ) := by
          gcongr

/-- **Corollary 1.2** (Simone Costa, arXiv:2609.06303):
`liminf_{n → ∞} g_3(n) / 3^n = 0`; equivalently, for every `c > 0` and every `N₀`,
there exists `n ≥ N₀` with `g 3 n < c * 3 ^ n`. -/
theorem costa_corollary_1_2 :
    ∀ c : ℝ, 0 < c → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ (g 3 n : ℝ) < c * (3 : ℝ) ^ n := by
  intro c hc N₀
  obtain ⟨d, hd, hfreq⟩ := costa_theorem_1_1 (c / 2) (by linarith)
  rw [Filter.eventually_atTop] at hfreq
  obtain ⟨L, hL⟩ := hfreq
  let ℓ := max L N₀
  have hℓL : L ≤ ℓ := le_max_left _ _
  have hℓN : N₀ ≤ ℓ := le_max_right _ _
  refine ⟨d * ℓ, by nlinarith, ?_⟩
  have hle := hL ℓ hℓL
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (d * ℓ) := by positivity
  nlinarith

/-- **Erdős Problem #817 (JSP-000674)** — negative answer to the Erdős–Sárközy question:
`3 ^ n` is NOT `O(g 3 n)` as `n → ∞`. Matches `FormalConjectures/ErdosProblems/817.lean`. -/
theorem erdos_817 :
    ¬ (fun n => (3 ^ n : ℝ)) =O[atTop] fun n => (g 3 n : ℝ) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hCC' : C ≤ C' := le_max_left C 1
  obtain ⟨n, hn, hgn⟩ := costa_corollary_1_2 C'⁻¹ (inv_pos.mpr hC'_pos) N₀
  have hbound := hN₀ n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have h1 : (3 : ℝ) ^ n ≤ C' * (g 3 n : ℝ) :=
    hbound.trans (mul_le_mul_of_nonneg_right hCC' (Nat.cast_nonneg _))
  have h2 : C' * (g 3 n : ℝ) < C' * (C'⁻¹ * (3 : ℝ) ^ n) :=
    mul_lt_mul_of_pos_left hgn hC'_pos
  rw [← mul_assoc, mul_inv_cancel₀ hC'_pos.ne', one_mul] at h2
  linarith

/-!
### Verbatim `FormalConjectures/ErdosProblems/817.lean` alignment

`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` defines `Set.IsAPOfLengthFree` via
`Set.IsAPOfLengthWith` and `ENat.card`. Below we mirror those definitions verbatim and show
that for `k = 3`, the resulting function `g_fc 3` agrees identically with `g 3`.
-/

/-- Verbatim mirror of `Set.IsAPOfLengthWith` from `FormalConjecturesForMathlib`. -/
def IsAPOfLengthWithFC (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < l)}

/-- Verbatim mirror of `Set.IsAPOfLength` from `FormalConjecturesForMathlib`. -/
def IsAPOfLengthFC (s : Set ℕ) (l : ℕ∞) : Prop :=
  ∃ a d : ℕ, IsAPOfLengthWithFC s l a d

/-- Verbatim mirror of `Set.IsAPOfLengthFree` from `FormalConjecturesForMathlib`. -/
def IsAPOfLengthFreeFC (s : Set ℕ) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, IsAPOfLengthFC t l → l ≤ 1

/-- Verbatim mirror of `Erdos817.g` from `FormalConjectures/ErdosProblems/817.lean`. -/
noncomputable def g_fc (k : ℕ) (n : ℕ) : ℕ :=
  sInf { N : ℕ | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
    ∀ s, s ⊆ subsetSums A → IsAPOfLengthFreeFC s (k : ℕ∞) }

/-- For `k = 3`, `IsAPOfLengthFreeFC s 3` is equivalent to `IsAPOfLengthFree s 3`. -/
lemma isAPOfLengthFreeFC_three_iff (s : Set ℕ) :
    IsAPOfLengthFreeFC s 3 ↔ IsAPOfLengthFree s 3 := by
  constructor
  · intro hFC a d hd hmem
    let t : Set ℕ := {a, a + d, a + 2 * d}
    have hts : t ⊆ s := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · simpa using hmem 0 (by omega)
      · simpa using hmem 1 (by omega)
      · simpa using hmem 2 (by omega)
    have hcard : ENat.card t = 3 := by
      have hne1 : a ≠ a + d := by omega
      have hne2 : a ≠ a + 2 * d := by omega
      have hne3 : a + d ≠ a + 2 * d := by omega
      have hfin : (({a, a + d, a + 2 * d} : Finset ℕ) : Set ℕ) = t := by
        ext x; simp [t]
      rw [← hfin, ENat.card_coe_set_eq]
      norm_cast
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have hteq : t = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < 3)} := by
      ext x
      constructor
      · intro hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        have hn' : n < 3 := by exact_mod_cast hn
        interval_cases n <;> simp [t]
    have h3le1 : (3 : ℕ∞) ≤ 1 := hFC t hts ⟨a, d, hcard, hteq⟩
    norm_num at h3le1
  · intro h t hts ⟨a, d, hcard, hteq⟩
    by_cases hd : d = 0
    · subst hd
      have hsub : t = {a} := by
        rw [hteq]
        ext x
        constructor
        · rintro ⟨n, _, rfl⟩; simp
        · rintro rfl; exact ⟨0, by norm_num, by simp⟩
      rw [hsub] at hcard
      simp at hcard
    · exfalso
      apply h a d hd
      intro i hi
      apply hts
      rw [hteq]
      exact ⟨i, by exact_mod_cast hi, by simp⟩

/-- `g_fc 3 n = g 3 n` for all `n : ℕ`. -/
lemma g_three_eq_g_fc (n : ℕ) : g_fc 3 n = g 3 n := by
  unfold g_fc g
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, Nat.cast_ofNat, isAPOfLengthFreeFC_three_iff]

/-- **Erdős Problem #817 (JSP-000674)** stated using the verbatim `FormalConjectures`
definition `g_fc` / `IsAPOfLengthFreeFC`. -/
theorem erdos_817_fc :
    ¬ (fun n => (3 ^ n : ℝ)) =O[atTop] fun n => (g_fc 3 n : ℝ) := by
  have heq : (fun n => (g_fc 3 n : ℝ)) = fun n => (g 3 n : ℝ) := by
    funext n
    rw [g_three_eq_g_fc]
  rw [heq]
  exact erdos_817

/-!
### Non-vacuity and sanity theorems for `g_fc 3`

These top-level lemmas make the non-emptiness of the admissible set in `g_fc 3 n`
immediately visible (without chasing internal helper calls), ruling out the
`sInf ∅ = 0` degeneracy trap.
-/

private lemma pow3_boxDistinct_three (n : ℕ) :
    Erdos1DigitBoxes.BoxDistinct 3 (fun j : Fin n => 3 ^ j.val) := by
  intro ε₁ ε₂ hε
  exact base3_injective n hε

/-- The admissible set in `g_fc 3 n` is nonempty for every `n : ℕ` (witnessed by `{1, 3, ..., 3^(n-1)} ⊆ [1, 3^n]`). -/
theorem g_fc_adm_nonempty (n : ℕ) :
    { N : ℕ | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧
      ∀ s, s ⊆ subsetSums A → IsAPOfLengthFreeFC s (3 : ℕ∞) }.Nonempty := by
  refine ⟨3 ^ n, Finset.univ.image (fun j : Fin n => 3 ^ j.val), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow j.val 3 (by decide),
      Nat.pow_le_pow_right (by decide) j.isLt.le⟩
  · rw [Finset.card_image_of_injective _ (boxDistinct_three_injective (pow3_boxDistinct_three n)),
      Finset.card_univ, Fintype.card_fin]
  · intro s hs
    rw [isAPOfLengthFreeFC_three_iff]
    exact isAPOfLengthFree_mono hs (boxDistinct_three_imp_threeAPFree (pow3_boxDistinct_three n))

/-- Powers-of-three upper bound: `g_fc 3 n ≤ 3 ^ n` for all `n : ℕ`. -/
theorem g_fc_three_le_pow (n : ℕ) : g_fc 3 n ≤ 3 ^ n := by
  obtain ⟨A, hsub, hcard, hfree⟩ := (g_fc_adm_nonempty n).some_mem
  have : ∃ A ⊆ Finset.Icc 1 (3 ^ n), A.card = n ∧
      ∀ s, s ⊆ subsetSums A → IsAPOfLengthFreeFC s (3 : ℕ∞) := by
    refine ⟨Finset.univ.image (fun j : Fin n => 3 ^ j.val), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow j.val 3 (by decide),
        Nat.pow_le_pow_right (by decide) j.isLt.le⟩
    · rw [Finset.card_image_of_injective _ (boxDistinct_three_injective (pow3_boxDistinct_three n)),
        Finset.card_univ, Fintype.card_fin]
    · intro s hs
      rw [isAPOfLengthFreeFC_three_iff]
      exact isAPOfLengthFree_mono hs (boxDistinct_three_imp_threeAPFree (pow3_boxDistinct_three n))
  exact Nat.sInf_le this

/-- Non-degeneracy lower bound: `n ≤ g_fc 3 n` for all `n : ℕ`. -/
theorem le_g_fc_three (n : ℕ) : n ≤ g_fc 3 n := by
  apply le_csInf (g_fc_adm_nonempty n)
  rintro N ⟨A, hsub, hcard, _⟩
  calc n = A.card := hcard.symm
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

/-- Exact small-case evaluation: `g_fc 3 1 = 1` (witnessed by `A = {1} ⊆ [1, 1]`). -/
theorem g_fc_three_one : g_fc 3 1 = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Finset.univ.image (fun j : Fin 1 => 3 ^ j.val), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      fin_cases j
      simp
    · rw [Finset.card_image_of_injective _ (boxDistinct_three_injective (pow3_boxDistinct_three 1)),
        Finset.card_univ, Fintype.card_fin]
    · intro s hs
      simp only [Nat.cast_ofNat, isAPOfLengthFreeFC_three_iff]
      exact isAPOfLengthFree_mono hs (boxDistinct_three_imp_threeAPFree (pow3_boxDistinct_three 1))
  · exact le_g_fc_three 1

end JSP674
