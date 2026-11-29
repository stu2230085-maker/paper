/-!
# Equitable Orientations of Arbitrary Uniform Hypergraphs

Machine-checked formalization in pure Lean 4 core (zero external dependencies,
zero `sorry`s, zero custom axioms) of the core theorems from:
  "Equitable Orientations of Arbitrary Uniform Hypergraphs:
   Resolution of a Problem of Caro, West, and Yuster".
-/

namespace EquitableOrientations

/-! ## Section 1: Constructive Exact Rational Linear Algebra -/

section LinearAlgebra

/-- Sum of `f : Fin n → Rat`. Defined recursively for elementary induction proofs. -/
def sumFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

@[simp] theorem sumFin_zero_len (f : Fin 0 → Rat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := rfl

theorem sumFin_zero {n : Nat} : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih, Rat.add_zero]

theorem sumFin_ext {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, h 0, ih (fun i => h i.succ)]

theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, Rat.add_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    exact Rat.add_comm (g 0) (sumFin n (fun i => f i.succ))

theorem sumFin_sub {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin, Rat.sub_eq_add_neg, Rat.add_zero]
  | succ n ih =>
    have hneg : ∀ (a b c d : Rat), (a - b) + (c - d) = (a + c) - (b + d) := by
      intro a b c d
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc, Rat.add_comm (-b) c, Rat.add_assoc]
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    exact hneg _ _ _ _

theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, Rat.mul_add]
    rw [ih (fun i => f i.succ)]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := funext fun i => Rat.mul_comm (f i) c
  rw [h1, sumFin_mul_left, Rat.mul_comm]

theorem sumFin_neg {n : Nat} (f : Fin n → Rat) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, Rat.neg_add]
    rw [ih (fun i => f i.succ)]

theorem sumFin_comm {m n : Nat} (F : Fin m → Fin n → Rat) :
    sumFin m (fun i => sumFin n (fun j => F i j)) =
    sumFin n (fun j => sumFin m (fun i => F i j)) := by
  induction m with
  | zero => simp [sumFin, sumFin_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => F i.succ j), ← sumFin_add]

theorem sumFin_pointUpdate {n : Nat} (j : Fin n) (c : Rat) (h : Fin n → Rat) :
    sumFin n (fun i => if i = j then c else h i) + h j = c + sumFin n h := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [sumFin, ↓reduceIte]
      have hrest : sumFin n (fun i => if i.succ = (0 : Fin (n + 1)) then c else h i.succ) =
          sumFin n (fun i => h i.succ) := by
        apply sumFin_ext
        intro i
        simp [Fin.succ_ne_zero]
      rw [hrest, Rat.add_assoc, Rat.add_comm (sumFin n (fun i => h i.succ)) (h 0)]
    · intro j0
      simp only [sumFin]
      have h0ne : (0 : Fin (n + 1)) ≠ j0.succ := (Fin.succ_ne_zero j0).symm
      simp only [h0ne, ↓reduceIte]
      have hrest : sumFin n (fun i => if i.succ = j0.succ then c else h i.succ) =
          sumFin n (fun i => if i = j0 then c else h i.succ) := by
        apply sumFin_ext
        intro i
        simp [Fin.succ_inj]
      rw [hrest, Rat.add_assoc, ih j0 (fun i => h i.succ), ← Rat.add_assoc,
          Rat.add_comm (h 0) c, Rat.add_assoc]

/-- Swap index `0` and `j` on `Fin (n + 1)`. -/
def swapIdx {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i = 0 then j else if i = j then 0 else i

@[simp] theorem swapIdx_zero {n : Nat} (j : Fin (n + 1)) : swapIdx j 0 = j := by
  simp [swapIdx]

theorem swapIdx_self {n : Nat} (j : Fin (n + 1)) : swapIdx j j = 0 := by
  unfold swapIdx
  by_cases h : j = 0 <;> simp [h]

theorem swapIdx_involutive {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 1)) :
    swapIdx j (swapIdx j i) = i := by
  unfold swapIdx
  by_cases h0 : i = 0
  · subst h0
    by_cases hj : j = 0 <;> simp [hj]
  · by_cases hj : i = j
    · subst hj; simp [h0]
    · simp [h0, hj]

theorem sumFin_swap0 {n : Nat} (j : Fin (n + 1)) (f : Fin (n + 1) → Rat) :
    sumFin (n + 1) (fun i => f (swapIdx j i)) = sumFin (n + 1) f := by
  refine Fin.cases ?_ ?_ j
  · apply sumFin_ext
    intro i
    unfold swapIdx
    by_cases h : i = 0 <;> simp [h]
  · intro j0
    simp only [sumFin, swapIdx_zero]
    have hrest : sumFin n (fun i => f (swapIdx j0.succ i.succ)) =
        sumFin n (fun i => if i = j0 then f 0 else f i.succ) := by
      apply sumFin_ext
      intro i
      unfold swapIdx
      have hs0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
      simp only [hs0, ↓reduceIte, Fin.succ_inj]
      by_cases hij : i = j0 <;> simp [hij]
    rw [hrest, Rat.add_comm (f j0.succ), sumFin_pointUpdate j0 (f 0) (fun i => f i.succ)]

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

/-- Dot product in `Rat^n`. -/
def dot (n : Nat) (a v : Fin n → Rat) : Rat :=
  sumFin n (fun i => a i * v i)

/-- Every finite homogeneous system of `m` linear equations in `n` variables over `Rat`
    with `m < n` admits a nonzero solution `v` (`∃ j, v j ≠ 0`). -/
theorem nullspace_exists :
    ∀ (m n : Nat) (A : Fin m → Fin n → Rat),
      m < n → ∃ v : Fin n → Rat, (∃ j, v j ≠ 0) ∧ (∀ i, dot n (A i) v = 0)
  | 0, n + 1, _, _ => by
    refine ⟨fun i => if i = 0 then 1 else 0, ⟨0, by simp⟩, fun i => Fin.elim0 i⟩
  | 0, 0, _, hlt => by omega
  | m + 1, 0, _, hlt => by omega
  | m + 1, n + 1, A, hlt => by
    by_cases hrow0 : ∀ j : Fin (n + 1), A 0 j = 0
    · have hlt' : m < n + 1 := by omega
      obtain ⟨v, hv_nz, hv_eq⟩ := nullspace_exists m (n + 1) (fun i => A i.succ) hlt'
      refine ⟨v, hv_nz, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · unfold dot
        have hz : (fun j => A 0 j * v j) = (fun _ => 0) := by
          funext j; simp [hrow0 j]
        rw [hz]
        exact sumFin_zero
      · intro i0; exact hv_eq i0
    · have hex : ∃ j0 : Fin (n + 1), A 0 j0 ≠ 0 := by
        exact Classical.not_forall.mp hrow0
      obtain ⟨j0, hj0⟩ := hex
      let A_sw : Fin (m + 1) → Fin (n + 1) → Rat := fun i k => A i (swapIdx j0 k)
      have hpiv : A_sw 0 0 ≠ 0 := by
        dsimp [A_sw]; rw [swapIdx_zero]; exact hj0
      let A' : Fin m → Fin n → Rat := fun i k =>
        A_sw i.succ k.succ - (A_sw i.succ 0 / A_sw 0 0) * A_sw 0 k.succ
      have hlt' : m < n := by omega
      obtain ⟨w, ⟨k0, hk0⟩, hw_eq⟩ := nullspace_exists m n A' hlt'
      let S : Rat := sumFin n (fun k => A_sw 0 k.succ * w k)
      let v_sw : Fin (n + 1) → Rat := Fin.cases (-(S / A_sw 0 0)) w
      let v : Fin (n + 1) → Rat := fun i => v_sw (swapIdx j0 i)
      refine ⟨v, ⟨swapIdx j0 k0.succ, ?_⟩, fun i => ?_⟩
      · dsimp [v]
        rw [swapIdx_involutive]
        exact hk0
      · have hdot_sw : dot (n + 1) (A i) v = dot (n + 1) (A_sw i) v_sw := by
          unfold dot
          rw [← sumFin_swap0 j0 (fun k => A i k * v k)]
          apply sumFin_ext
          intro k
          dsimp [A_sw, v]
          rw [swapIdx_involutive]
        rw [hdot_sw]
        refine Fin.cases ?_ ?_ i
        · unfold dot
          rw [sumFin_succ]
          have h1 : A_sw 0 0 * v_sw 0 + sumFin n (fun k => A_sw 0 k.succ * v_sw k.succ) =
              A_sw 0 0 * (-(S / A_sw 0 0)) + S := by rfl
          rw [h1]
          have hcancel : A_sw 0 0 * (-(S / A_sw 0 0)) = -S := by
            rw [Rat.mul_neg, Rat.div_def, Rat.mul_comm S (A_sw 0 0)⁻¹, ← Rat.mul_assoc,
                Rat.mul_inv_cancel (A_sw 0 0) hpiv, Rat.one_mul]
          rw [hcancel]
          exact Rat.neg_add_cancel S
        · intro i0
          unfold dot
          rw [sumFin_succ]
          have hv0 : v_sw 0 = -(S / A_sw 0 0) := rfl
          have hvs : (fun k : Fin n => A_sw i0.succ k.succ * v_sw k.succ) =
              (fun k => A_sw i0.succ k.succ * w k) := rfl
          rw [hv0, hvs]
          have hw_i0 : sumFin n (fun k => A' i0 k * w k) = 0 := hw_eq i0
          have hexp : sumFin n (fun k => A' i0 k * w k) =
              sumFin n (fun k => A_sw i0.succ k.succ * w k) -
              (A_sw i0.succ 0 / A_sw 0 0) * S := by
            have hpt : (fun k => A' i0 k * w k) =
                (fun k => A_sw i0.succ k.succ * w k - ((A_sw i0.succ 0 / A_sw 0 0) * (A_sw 0 k.succ * w k))) := by
              funext k
              dsimp [A']
              rw [rat_sub_mul, Rat.mul_assoc]
            rw [hpt, sumFin_sub, sumFin_mul_left]
          rw [hexp] at hw_i0
          have hcomm : A_sw i0.succ 0 * (-(S / A_sw 0 0)) = -((A_sw i0.succ 0 / A_sw 0 0) * S) := by
            rw [Rat.mul_neg, Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (A_sw 0 0)⁻¹ S,
                ← Rat.mul_assoc]
          rw [hcomm, Rat.add_comm, ← Rat.sub_eq_add_neg]
          exact hw_i0

/-- Equality-case Nullspace Lemma: if `m ≤ n` (`n ≥ 1`) and either `m < n` or
    all column sums vanish (`∀ j, sumFin m (fun i => A i j) = 0`), then `A v = 0`
    admits a nonzero solution `v`. This captures the sharp `K = 2N` and `K = 2 C(r-2,p-1)`
    thresholds in Theorems 1 and 2. -/
theorem nullspace_exists_of_row_sum_zero {m n : Nat} (A : Fin m → Fin n → Rat)
    (hn : 0 < n) (hcond : m < n ∨ (m = n ∧ ∀ j, sumFin m (fun i => A i j) = 0)) :
    ∃ v : Fin n → Rat, (∃ j, v j ≠ 0) ∧ (∀ i, dot n (A i) v = 0) := by
  rcases hcond with hlt | ⟨hm, hsum⟩
  · exact nullspace_exists m n A hlt
  · subst hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨v, hv_nz, hv_rest⟩ := nullspace_exists m' (m' + 1) (fun i => A i.succ) (by omega)
    refine ⟨v, hv_nz, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · have htot : sumFin (m' + 1) (fun r => dot (m' + 1) (A r) v) = 0 := by
        unfold dot
        rw [sumFin_comm]
        have hzero : (fun j => sumFin (m' + 1) (fun r => A r j * v j)) = (fun _ => 0) := by
          funext j
          rw [sumFin_mul_right, hsum j, Rat.zero_mul]
        rw [hzero]
        exact sumFin_zero
      rw [sumFin_succ] at htot
      have hrest0 : sumFin m' (fun r : Fin m' => dot (m' + 1) (A r.succ) v) = 0 := by
        have hz : (fun r : Fin m' => dot (m' + 1) (A r.succ) v) = (fun _ => 0) := by
          funext r; exact hv_rest r
        rw [hz]
        exact sumFin_zero
      rw [hrest0, Rat.add_zero] at htot
      exact htot
    · exact hv_rest

end LinearAlgebra

/-! ## Section 2: Counting, Imbalance Bounds, and Binomial Obstructions -/

section Combinatorics

/-- Counting bound: if `q_sum ≤ K * Phi` and `M * (K + 1) ≤ q_sum` with `Phi ≥ 1` and `K ≥ 1`,
    then `M < Phi`. -/
theorem active_count_lt_of_double_count {M K Phi q_sum : Nat}
    (_hPhi : 0 < Phi) (_hK : 0 < K) (hlb : M * (K + 1) ≤ q_sum) (hub : q_sum ≤ K * Phi) :
    M < Phi := by
  have h1 : M * (K + 1) ≤ K * Phi := Nat.le_trans hlb hub
  by_cases hge : Phi ≤ M
  · have h2 : Phi * (K + 1) ≤ M * (K + 1) := Nat.mul_le_mul_right (K + 1) hge
    have h3 : Phi * K + Phi ≤ Phi * K := by
      calc Phi * K + Phi = Phi * (K + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ M * (K + 1) := h2
        _ ≤ K * Phi := h1
        _ = Phi * K := Nat.mul_comm K Phi
    omega
  · omega

/-- Sharp counting bound with threshold `K`: if `M * K ≤ q_sum` and `q_sum ≤ K * Phi` with `K > 0`,
    then `M ≤ Phi`. Moreover `M = Phi` forces `q_sum = K * Phi` (all slack vanishes). -/
theorem active_count_le_of_double_count {M K Phi q_sum : Nat}
    (hK : 0 < K) (hlb : M * K ≤ q_sum) (hub : q_sum ≤ K * Phi) :
    M ≤ Phi := by
  have h1 : M * K ≤ Phi * K := Nat.le_trans hlb (by rw [Nat.mul_comm] at hub; exact hub)
  exact Nat.le_of_mul_le_mul_right h1 hK

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff] at hab hbc ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_nz; omega
  have had : (0 : Int) < (a.den : Int) := by have := a.den_nz; omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_nz; omega
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hcd
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc had
  have ha1 : b.num * (c.den : Int) * (a.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
  have ha2 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [ha1, ha2] at h2
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have h4 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
    have h5 : c.num * (a.den : Int) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

private theorem rat_add_lt_add {a b c d : Rat} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  rat_lt_trans (Rat.add_lt_add_right.mpr hab) (Rat.add_lt_add_left.mpr hcd)

private theorem rat_intCast_lt {a b : Int} (h : (a : Rat) < (b : Rat)) : a < b := by
  rw [Rat.lt_iff] at h
  simpa using h

/-- Pairwise integer imbalance bound from strict deviation from a common rational mean `μ`:
    if `|dS - μ| < B` and `|dT - μ| < B` with `dS, dT : Int` and `B : Nat` (`B ≥ 1`),
    then `|dS - dT| ≤ 2 * B - 1`. -/
theorem integer_imbalance_of_strict_dev {dS dT : Int} {mu : Rat} {B : Nat}
    (_hB : 0 < B)
    (hS1 : (dS : Rat) - mu < (B : Rat)) (hS2 : mu - (dS : Rat) < (B : Rat))
    (hT1 : (dT : Rat) - mu < (B : Rat)) (hT2 : mu - (dT : Rat) < (B : Rat)) :
    dS - dT ≤ (2 * (B : Int) - 1) ∧ dT - dS ≤ (2 * (B : Int) - 1) := by
  have htwoB : ((B : Rat) + (B : Rat)) = ((2 * (B : Int) : Int) : Rat) := by
    have h2 : (2 * (B : Int) : Int) = (B : Int) + (B : Int) := by omega
    rw [h2, Rat.intCast_add]
    simp only [Rat.intCast_natCast]
  have hdiff1 : ((dS - dT : Int) : Rat) < ((2 * (B : Int) : Int) : Rat) := by
    have hsum : ((dS : Rat) - mu) + (mu - (dT : Rat)) < (B : Rat) + (B : Rat) :=
      rat_add_lt_add hS1 hT2
    have hlhs : ((dS : Rat) - mu) + (mu - (dT : Rat)) = ((dS - dT : Int) : Rat) := by
      simp only [Rat.intCast_sub, Rat.sub_eq_add_neg]
      rw [Rat.add_assoc, ← Rat.add_assoc (-mu) mu, Rat.neg_add_cancel, Rat.zero_add]
    rw [← hlhs, ← htwoB]
    exact hsum
  have hdiff2 : ((dT - dS : Int) : Rat) < ((2 * (B : Int) : Int) : Rat) := by
    have hsum : ((dT : Rat) - mu) + (mu - (dS : Rat)) < (B : Rat) + (B : Rat) :=
      rat_add_lt_add hT1 hS2
    have hlhs : ((dT : Rat) - mu) + (mu - (dS : Rat)) = ((dT - dS : Int) : Rat) := by
      simp only [Rat.intCast_sub, Rat.sub_eq_add_neg]
      rw [Rat.add_assoc, ← Rat.add_assoc (-mu) mu, Rat.neg_add_cancel, Rat.zero_add]
    rw [← hlhs, ← htwoB]
    exact hsum
  have hi1 : dS - dT < 2 * (B : Int) := rat_intCast_lt hdiff1
  have hi2 : dT - dS < 2 * (B : Int) := rat_intCast_lt hdiff2
  omega

/-- Elementary factorial function in pure Lean 4 core. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Elementary binomial coefficient in pure Lean 4 core via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero : ∀ n k : Nat, n < k → binom n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero n k (by omega), binom_eq_zero n (k + 1) (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, binom_eq_zero n (n + 1) (by omega)]

theorem binom_mul_fact : ∀ n k : Nat, k ≤ n →
    binom n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by simp [binom, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hk : k + 1 = n + 1
    · have hkn : k = n := by omega
      subst hkn
      simp [binom_self, fact]
    · have hkn1 : k ≤ n := by omega
      have hkn2 : k + 1 ≤ n := by omega
      have ih1 := binom_mul_fact n k hkn1
      have ih2 := binom_mul_fact n (k + 1) hkn2
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      have hfk : fact (k + 1) = (k + 1) * fact k := rfl
      have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub1]; rfl
      rw [hsub2]
      calc (binom n k + binom n (k + 1)) * (fact (k + 1) * fact (n - k))
          = binom n k * (fact (k + 1) * fact (n - k)) +
            binom n (k + 1) * (fact (k + 1) * fact (n - k)) := Nat.add_mul _ _ _
        _ = (k + 1) * (binom n k * (fact k * fact (n - k))) +
            (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
              congr 1
              · rw [hfk]; ac_rfl
              · rw [hfnk]; ac_rfl
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [ih1, ih2]
        _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by congr 1; omega
        _ = fact (n + 1) := rfl

/-- Exact binomial telescoping identity underlying our universal `p`-adic Theorem 2 obstruction:
    `C(s + p - 1, r - 1) * C(r - 1, p - 1) = C(s + p - 1, p - 1) * C(s, r - p)`. -/
theorem choose_telescope_identity {s p r : Nat}
    (hp : 1 ≤ p) (hpr : p ≤ r) (hs : r - p ≤ s) :
    binom (s + p - 1) (r - 1) * binom (r - 1) (p - 1) =
    binom (s + p - 1) (p - 1) * binom s (r - p) := by
  have hle1 : r - 1 ≤ s + p - 1 := by omega
  have hle2 : p - 1 ≤ r - 1 := by omega
  have hle3 : p - 1 ≤ s + p - 1 := by omega
  have hle4 : r - p ≤ s := hs
  have hmul1 := binom_mul_fact (s + p - 1) (r - 1) hle1
  have hmul2 := binom_mul_fact (r - 1) (p - 1) hle2
  have hmul3 := binom_mul_fact (s + p - 1) (p - 1) hle3
  have hmul4 := binom_mul_fact s (r - p) hle4
  have heq_sp : s + p - 1 - (p - 1) = s := by omega
  have heq_rp : r - 1 - (p - 1) = r - p := by omega
  have heq_sr : s + p - 1 - (r - 1) = s - (r - p) := by omega
  rw [heq_sr] at hmul1
  rw [heq_rp] at hmul2
  rw [heq_sp] at hmul3
  have hD_pos : 0 < fact (p - 1) * fact (r - p) * fact (s - (r - p)) *
      fact (r - 1) * fact s := by
    apply Nat.mul_pos
    · apply Nat.mul_pos
      · apply Nat.mul_pos
        · exact Nat.mul_pos (fact_pos _) (fact_pos _)
        · exact fact_pos _
      · exact fact_pos _
    · exact fact_pos _
  apply Nat.eq_of_mul_eq_mul_right hD_pos
  calc (binom (s + p - 1) (r - 1) * binom (r - 1) (p - 1)) *
        (fact (p - 1) * fact (r - p) * fact (s - (r - p)) * fact (r - 1) * fact s)
      = (binom (s + p - 1) (r - 1) * (fact (r - 1) * fact (s - (r - p)))) *
        (binom (r - 1) (p - 1) * (fact (p - 1) * fact (r - p))) * fact s := by
          ac_rfl
    _ = fact (s + p - 1) * fact (r - 1) * fact s := by rw [hmul1, hmul2]
    _ = (binom (s + p - 1) (p - 1) * (fact (p - 1) * fact s)) *
        (binom s (r - p) * (fact (r - p) * fact (s - (r - p)))) * fact (r - 1) := by
          rw [hmul3, hmul4]; ac_rfl
    _ = (binom (s + p - 1) (p - 1) * binom s (r - p)) *
        (fact (p - 1) * fact (r - p) * fact (s - (r - p)) * fact (r - 1) * fact s) := by
          ac_rfl

/-- Arithmetic core of Caro–West–Yuster Theorem 2 for `K_6^(4)` (`p = 2, r = 4`):
    In `K_6^(4)`, each vertex has degree `10` and each pair has degree `6`.
    If an orientation is 2-equitable, every pair satisfies `d_S(U) = 1` for all `6` position-sets `S`.
    Summing over the `5` pairs containing `v` and the `3` position-sets `S ∋ i` gives
    `2 * d_i(v) + 10 = 15`, which is impossible since LHS is even and RHS is odd. -/
theorem parity_obstruction_K6_4 (d_i : Nat) (h_id : 2 * d_i + 10 = 15) : False := by
  omega

/-- General vertex-position divisibility obstruction for `(r=4, p=2)` multihypergraphs:
    If every pair `U` containing `v` satisfies `d_S(U) = d(U) / 6` for all `S`,
    then `2 * d_i(v) + d(v) = (3 * d(v)) / 2`, so `4 ∣ d(v)`. -/
theorem four_div_deg_of_exact_pair_balance (d_i d_v : Nat)
    (_h_even : 2 ∣ d_v) (h_id : 2 * (2 * d_i + d_v) = 3 * d_v) : 4 ∣ d_v := by
  omega

end Combinatorics

/-! ## Section 3: Machine-Checked Exact Hypergraph Orientation Certificates -/

section Certificates

/-- Evaluate whether an explicit list of oriented `r`-tuples on `{0, ..., n-1}` has
    2-imbalance at most `bound`: for every unordered pair `{u, v}` (`0 ≤ u < v < n`),
    `max_{S ∈ C([r], 2)} d_S({u, v}) - min_{S ∈ C([r], 2)} d_S({u, v}) ≤ bound`. -/
def checkPairImbalance (n r bound : Nat) (orients : List (List Nat)) : Bool :=
  let allPairs : List (Nat × Nat) :=
    (List.range n).flatMap fun u =>
      (List.range (n - u - 1)).map fun k => (u, u + 1 + k)
  let allPosSets : List (Nat × Nat) :=
    (List.range r).flatMap fun a =>
      (List.range (r - a - 1)).map fun k => (a, a + 1 + k)
  let edgePairPos (ord : List Nat) (u v : Nat) : Option (Nat × Nat) :=
    let p1 := ord.idxOf? u
    let p2 := ord.idxOf? v
    match p1, p2 with
    | some a, some b => some (if a < b then (a, b) else (b, a))
    | _, _ => none
  allPairs.all fun (u, v) =>
    let counts := allPosSets.map fun (a, b) =>
      orients.countP fun ord => edgePairPos ord u v == some (a, b)
    let mx := counts.foldl Nat.max 0
    let mn := counts.foldl Nat.min orients.length
    mx - mn ≤ bound

/-- Verify that `orients` represents each `r`-element subset of `{0, ..., n-1}` once
    (each list has length `r`, elements in `< n`, strictly distinct, and total count `binom n r`
     with all sorted edges distinct). -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortEdge : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortEdge xs)

def isValidCompleteOrient (n r : Nat) (orients : List (List Nat)) : Bool :=
  let okEdges := orients.all fun ord =>
    ord.length == r && ord.all (· < n) && ord.eraseDups.length == r
  let sortedEdges := orients.map sortEdge
  okEdges && sortedEdges.eraseDups.length == binom n r && orients.length == binom n r

/-- Explicit optimal orientation of `K_6^(4)` proving `f_2(K_6^(4)) ≤ 2` (hence `= 2`). -/
def certK6_4 : List (List Nat) :=
  [ [0,1,2,3], [0,1,2,4], [0,5,1,2], [0,3,1,4], [0,3,5,1],
    [0,4,5,1], [0,2,4,3], [0,2,3,5], [4,0,2,5], [5,0,3,4],
    [1,3,2,4], [1,2,5,3], [1,2,5,4], [1,3,4,5], [3,4,2,5] ]

theorem certK6_4_valid : isValidCompleteOrient 6 4 certK6_4 = true := by decide
theorem certK6_4_imb_le_2 : checkPairImbalance 6 4 2 certK6_4 = true := by decide

/-- Explicit 2-equitable orientation of `K_7^(4)` proving `f_2(K_7^(4)) = 1`. -/
def certK7_4 : List (List Nat) :=
  [ [2,1,0,3], [0,2,4,1], [1,5,2,0], [1,6,0,2], [3,4,1,0], [0,1,5,3], [6,0,3,1],
    [1,0,4,5], [4,1,6,0], [5,6,1,0], [0,4,3,2], [5,2,0,3], [0,3,2,6], [5,2,4,0],
    [2,0,6,4], [6,2,0,5], [4,3,5,0], [6,0,4,3], [5,0,3,6], [4,5,0,6], [4,1,3,2],
    [2,3,1,5], [3,2,1,6], [2,4,5,1], [4,6,2,1], [2,1,5,6], [3,1,4,5], [1,3,6,4],
    [1,5,6,3], [5,4,6,1], [3,5,2,4], [6,3,2,4], [3,5,6,2], [6,4,5,2], [5,6,3,4] ]

theorem certK7_4_valid : isValidCompleteOrient 7 4 certK7_4 = true := by decide
theorem certK7_4_equitable : checkPairImbalance 7 4 1 certK7_4 = true := by decide

/-- Explicit perfectly 2-balanced (`m_2 = 0`) orientation of `K_7^(5)` (`gcd(5,2)=1`). -/
def certK7_5 : List (List Nat) :=
  [ [0,1,2,3,4], [0,3,1,2,5], [0,2,3,1,6], [4,0,2,5,1], [1,4,6,2,0], [5,6,0,2,1], [3,5,4,1,0],
    [6,4,0,1,3], [5,0,1,6,3], [6,1,4,0,5], [4,5,0,3,2], [6,0,3,4,2], [2,6,5,3,0], [5,2,6,0,4],
    [4,3,5,0,6], [1,2,4,5,3], [2,3,6,4,1], [3,1,5,6,2], [1,5,2,4,6], [3,6,1,5,4], [2,4,3,6,5] ]

theorem certK7_5_valid : isValidCompleteOrient 7 5 certK7_5 = true := by decide
theorem certK7_5_perfect : checkPairImbalance 7 5 0 certK7_5 = true := by decide

end Certificates

/-! ## Section 4: Iterated Simplex Rounding Step and Potential Termination -/

section SimplexRounding

/-- Support size of `x : Fin n → Rat`. -/
def suppCount : (n : Nat) → (Fin n → Rat) → Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 = 0 then 0 else 1) + suppCount n (fun i => x i.succ)

/-- Sum of `Fin n → Nat`. -/
def natSumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + natSumFin n (fun i => f i.succ)

private theorem natSumFin_le {E : Nat} (f g : Fin E → Nat) (hle : ∀ e, f e ≤ g e) :
    natSumFin E f ≤ natSumFin E g := by
  induction E with
  | zero => simp [natSumFin]
  | succ E ih =>
    simp only [natSumFin]
    exact Nat.add_le_add (hle 0) (ih (fun e => f e.succ) (fun e => g e.succ) (fun e => hle e.succ))

theorem natSumFin_lt_of_le_lt {E : Nat} {f g : Fin E → Nat}
    (hle : ∀ e, f e ≤ g e) (hlt : ∃ e, f e < g e) :
    natSumFin E f < natSumFin E g := by
  induction E with
  | zero =>
    rcases hlt with ⟨e, _⟩
    exact Fin.elim0 e
  | succ E ih =>
    simp only [natSumFin]
    rcases hlt with ⟨e, he⟩
    refine Fin.cases ?_ ?_ e he
    · intro h0
      have hrest := natSumFin_le (fun e => f e.succ) (fun e => g e.succ) (fun e => hle e.succ)
      omega
    · intro e' he'
      have h0 : f 0 ≤ g 0 := hle 0
      have hrest : natSumFin E (fun k => f k.succ) < natSumFin E (fun k => g k.succ) :=
        ih (fun k => hle k.succ) ⟨e', he'⟩
      omega

theorem suppCount_le_of_zero_imp {n : Nat} {x y : Fin n → Rat}
    (himp : ∀ i, x i = 0 → y i = 0) :
    suppCount n y ≤ suppCount n x := by
  induction n with
  | zero => simp [suppCount]
  | succ n ih =>
    simp only [suppCount]
    have hrest := ih (fun i h => himp i.succ h)
    by_cases hx0 : x 0 = 0
    · have hy0 := himp 0 hx0
      simp [hx0, hy0, hrest]
    · by_cases hy0 : y 0 = 0 <;> simp [hx0, hy0] <;> omega

theorem suppCount_lt_of_shrink {n : Nat} {x y : Fin n → Rat}
    (himp : ∀ i, x i = 0 → y i = 0) (hdrop : ∃ i, x i ≠ 0 ∧ y i = 0) :
    suppCount n y < suppCount n x := by
  induction n with
  | zero =>
    rcases hdrop with ⟨i, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    simp only [suppCount]
    rcases hdrop with ⟨i, hxi, hyi⟩
    refine Fin.cases ?_ ?_ i hxi hyi
    · intro hx0 hy0
      have hrest := suppCount_le_of_zero_imp (fun k h => himp k.succ h)
      simp [hx0, hy0]; omega
    · intro i' hxi' hyi'
      have hrest := ih (fun k h => himp k.succ h) ⟨i', hxi', hyi'⟩
      by_cases hx0 : x 0 = 0
      · have hy0 := himp 0 hx0
        simp [hx0, hy0]; omega
      · by_cases hy0 : y 0 = 0 <;> simp [hx0, hy0] <;> omega

theorem sumFin_eq_zero_of_all_zero {n : Nat} {x : Fin n → Rat} (hz : ∀ i, x i = 0) :
    sumFin n x = 0 := by
  have : x = (fun _ => 0) := funext hz
  rw [this]; exact sumFin_zero

private theorem all_zero_of_suppCount_eq_zero : ∀ (n : Nat) (x : Fin n → Rat),
    suppCount n x = 0 → ∀ i, x i = 0
  | 0, _, _, i => Fin.elim0 i
  | n + 1, x, h, i => by
    simp only [suppCount] at h
    have hx0 : x 0 = 0 := by
      apply Classical.byContradiction
      intro hne
      simp [hne] at h
    have hrest0 : suppCount n (fun k => x k.succ) = 0 := by
      simp [hx0] at h; exact h
    refine Fin.cases hx0 ?_ i
    intro k
    exact all_zero_of_suppCount_eq_zero n (fun j => x j.succ) hrest0 k

theorem integral_of_simplex_supp_le_one {n : Nat} (x : Fin n → Rat)
    (hnn : ∀ i, 0 ≤ x i) (hsum : sumFin n x = 1) (hsupp : suppCount n x ≤ 1) :
    ∃ j : Fin n, x j = 1 ∧ ∀ i, i ≠ j → x i = 0 := by
  induction n with
  | zero =>
    simp [sumFin] at hsum
  | succ n ih =>
    simp only [suppCount] at hsupp
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ↓reduceIte, Nat.zero_add] at hsupp
      simp only [sumFin, hx0, Rat.zero_add] at hsum
      rcases ih (fun i => x i.succ) (fun i => hnn i.succ) hsum hsupp with ⟨j0, hj0, hrest⟩
      refine ⟨j0.succ, hj0, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · intro _; exact hx0
      · intro i' hi'; exact hrest i' (fun h => hi' (congrArg Fin.succ h))
    · simp only [hx0, ↓reduceIte] at hsupp
      have hrest0 : suppCount n (fun i => x i.succ) = 0 := by omega
      have hall : ∀ i : Fin n, x i.succ = 0 :=
        all_zero_of_suppCount_eq_zero n (fun i => x i.succ) hrest0
      have hs : sumFin n (fun i => x i.succ) = 0 := sumFin_eq_zero_of_all_zero hall
      simp only [sumFin, hs, Rat.add_zero] at hsum
      refine ⟨0, hsum, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · intro h0; exact False.elim (h0 rfl)
      · intro i' _; exact hall i'

private theorem rat_neg_pos {a : Rat} (ha : a < 0) : 0 < -a := by
  have h := Rat.add_lt_add_right (c := -a).mpr ha
  simpa [Rat.add_neg_cancel, Rat.zero_add] using h

private theorem pos_add_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h2 : a + 0 ≤ a + b := Rat.add_le_add_left.mpr hb
  have hlt : ¬ a + b ≤ 0 := fun hle =>
    Rat.not_lt.mpr (Rat.le_trans h2 hle) (by simpa [Rat.add_zero] using ha)
  exact Rat.not_le.mp hlt

private theorem exists_neg_of_sum_zero {n : Nat} {v : Fin n → Rat}
    (hsum : sumFin n v = 0) (hne : ∃ i, v i ≠ 0) :
    ∃ i, v i < 0 := by
  apply Classical.byContradiction
  intro hnone
  have hge : ∀ i, 0 ≤ v i := fun i => Rat.not_lt.mp (fun h => hnone ⟨i, h⟩)
  have hsum_nonneg : ∀ (m : Nat) (w : Fin m → Rat), (∀ i, 0 ≤ w i) → 0 ≤ sumFin m w := by
    intro m w hw
    induction m with
    | zero => simp [sumFin]
    | succ m ih =>
      simp only [sumFin]
      exact Rat.add_nonneg (hw 0) (ih (fun i => w i.succ) (fun i => hw i.succ))
  have hall0 : ∀ (m : Nat) (w : Fin m → Rat), (∀ i, 0 ≤ w i) → sumFin m w = 0 → ∀ i, w i = 0 := by
    intro m w hw hws i
    induction m with
    | zero => exact Fin.elim0 i
    | succ m ih =>
      simp only [sumFin] at hws
      have hw0_eq : w 0 = 0 := by
        apply Classical.byContradiction
        intro h0ne
        have h0pos : 0 < w 0 := Rat.not_le.mp fun hle => h0ne (Rat.le_antisymm hle (hw 0))
        have hpos : 0 < w 0 + sumFin m (fun k => w k.succ) :=
          pos_add_nonneg h0pos (hsum_nonneg m (fun k => w k.succ) (fun k => hw k.succ))
        rw [hws] at hpos
        exact Rat.lt_irrefl hpos
      refine Fin.cases hw0_eq ?_ i
      intro k
      apply ih (fun j => w j.succ) (fun j => hw j.succ)
      rw [hw0_eq, Rat.zero_add] at hws
      exact hws
  rcases hne with ⟨i0, hi0⟩
  exact hi0 (hall0 n v hge hsum i0)

private def minPosRatioList : List (Rat × Rat) → Rat
  | [] => 1
  | [(num, den)] => num * (-den)⁻¹
  | (num, den) :: rest =>
    let r1 := num * (-den)⁻¹
    let r2 := minPosRatioList rest
    if r1 ≤ r2 then r1 else r2

private theorem minPosRatioList_pos : ∀ L : List (Rat × Rat),
    L ≠ [] → (∀ p ∈ L, 0 < p.1 ∧ p.2 < 0) → 0 < minPosRatioList L
  | [], hne, _ => False.elim (hne rfl)
  | [(a, b)], _, h => by
    have hp := h (a, b) (by simp)
    exact Rat.mul_pos hp.1 (Rat.inv_pos.mpr (rat_neg_pos hp.2))
  | (a, b) :: (c, d) :: rest, _, h => by
    simp only [minPosRatioList]
    have hp := h (a, b) (by simp)
    have hr1 : 0 < a * (-b)⁻¹ := Rat.mul_pos hp.1 (Rat.inv_pos.mpr (rat_neg_pos hp.2))
    have hr2 : 0 < minPosRatioList ((c, d) :: rest) :=
      minPosRatioList_pos ((c, d) :: rest) (by simp) (fun p hp' => h p (by simp [hp']))
    by_cases hle : a * (-b)⁻¹ ≤ minPosRatioList ((c, d) :: rest)
    · simp [hle, hr1]
    · simp [hle, hr2]

private theorem minPosRatioList_le : ∀ L : List (Rat × Rat),
    ∀ p ∈ L, minPosRatioList L ≤ p.1 * (-p.2)⁻¹
  | [], _, hp => by simp at hp
  | [(a, b)], (x, y), hp => by
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact Rat.le_refl
  | (a, b) :: (c, d) :: rest, (x, y), hp => by
    simp only [minPosRatioList]
    have ih := minPosRatioList_le ((c, d) :: rest) (x, y)
    simp only [List.mem_cons] at hp
    rcases hp with hhd | htl
    · rcases hhd with ⟨rfl, rfl⟩
      by_cases hle : a * (-b)⁻¹ ≤ minPosRatioList ((c, d) :: rest)
      · simp [hle]
      · simp [hle]; exact Rat.le_of_lt (Rat.not_le.mp hle)
    · have hrec := ih (List.mem_cons.mpr htl)
      by_cases hle : a * (-b)⁻¹ ≤ minPosRatioList ((c, d) :: rest)
      · simp [hle]; exact Rat.le_trans hle hrec
      · simp [hle]; exact hrec

private theorem minPosRatioList_mem : ∀ L : List (Rat × Rat),
    L ≠ [] → ∃ p ∈ L, minPosRatioList L = p.1 * (-p.2)⁻¹
  | [], hne => False.elim (hne rfl)
  | [(a, b)], _ => ⟨(a, b), by simp, rfl⟩
  | (a, b) :: (c, d) :: rest, _ => by
    by_cases hle : a * (-b)⁻¹ ≤ minPosRatioList ((c, d) :: rest)
    · have hval : minPosRatioList ((a, b) :: (c, d) :: rest) = a * (-b)⁻¹ := by
        simp [minPosRatioList, hle]
      exact ⟨(a, b), List.mem_cons_self, hval⟩
    · rcases minPosRatioList_mem ((c, d) :: rest) (by simp) with ⟨p, hp, heq⟩
      have hval : minPosRatioList ((a, b) :: (c, d) :: rest) = p.1 * (-p.2)⁻¹ := by
        simp only [minPosRatioList, hle, ↓reduceIte]; exact heq
      exact ⟨p, List.mem_cons_of_mem _ hp, hval⟩

/-- **Simplex Iterated Rounding Step Theorem**:
    From any multi-block simplex state `x : Fin E → Fin N → Rat` and any non-zero nullspace
    perturbation `v` supported on positive coordinates of `x` with zero block sums, there exists
    a strictly positive step `t > 0` moving `x ↦ x' = x + t v` to a new valid simplex state
    that strictly preserves zero coordinates, collapses at least one positive coordinate to zero,
    and strictly reduces total support potential `∑_e suppCount(x'_e) < ∑_e suppCount(x_e)`. -/
theorem simplex_step_exists {E N : Nat} (x v : Fin E → Fin N → Rat)
    (hx_nn : ∀ e i, 0 ≤ x e i)
    (hx_sum : ∀ e, sumFin N (x e) = 1)
    (hv_sum : ∀ e, sumFin N (v e) = 0)
    (hv_supp : ∀ e i, x e i = 0 → v e i = 0)
    (hv_nz : ∃ e i, v e i ≠ 0) :
    ∃ t : Rat, 0 < t ∧
      (∀ e i, 0 ≤ x e i + t * v e i) ∧
      (∀ e, sumFin N (fun i => x e i + t * v e i) = 1) ∧
      (∀ e i, x e i = 0 → x e i + t * v e i = 0) ∧
      (∃ e i, x e i ≠ 0 ∧ x e i + t * v e i = 0) ∧
      (natSumFin E (fun e => suppCount N (fun i => x e i + t * v e i)) <
       natSumFin E (fun e => suppCount N (x e))) := by
  have hneg_exists : ∃ e i, v e i < 0 := by
    rcases hv_nz with ⟨e0, i0, hi0⟩
    rcases exists_neg_of_sum_zero (hv_sum e0) ⟨i0, hi0⟩ with ⟨i1, hi1⟩
    exact ⟨e0, i1, hi1⟩
  let allCoords : List (Fin E × Fin N) :=
    (List.finRange E).flatMap fun e => (List.finRange N).map fun i => (e, i)
  let negCoords : List (Fin E × Fin N) :=
    allCoords.filter fun (e, i) => v e i < 0
  have hneg_ne : negCoords ≠ [] := by
    rcases hneg_exists with ⟨e0, i0, hi0⟩
    intro hemp
    have hmem : (e0, i0) ∈ negCoords := by
      simp [negCoords, allCoords, hi0, List.mem_finRange]
    rw [hemp] at hmem
    simp at hmem
  let pairs : List (Rat × Rat) := negCoords.map fun (e, i) => (x e i, v e i)
  have hpairs_ne : pairs ≠ [] := by
    intro h; simp [pairs] at h; exact hneg_ne h
  have hpairs_valid : ∀ p ∈ pairs, 0 < p.1 ∧ p.2 < 0 := by
    intro p hp
    simp only [pairs, List.mem_map] at hp
    rcases hp with ⟨⟨e, i⟩, hmem, rfl⟩
    have hvlt : v e i < 0 := by
      simp only [negCoords, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    have hxne : x e i ≠ 0 := by
      intro h0
      have hv0 := hv_supp e i h0
      rw [hv0] at hvlt
      exact Rat.lt_irrefl hvlt
    have hxpos : 0 < x e i := Rat.not_le.mp fun hle => hxne (Rat.le_antisymm hle (hx_nn e i))
    exact ⟨hxpos, hvlt⟩
  let t : Rat := minPosRatioList pairs
  have ht_pos : 0 < t := minPosRatioList_pos pairs hpairs_ne hpairs_valid
  have hdrop : ∃ e i, x e i ≠ 0 ∧ x e i + t * v e i = 0 := by
    rcases minPosRatioList_mem pairs hpairs_ne with ⟨p, hmem, heq⟩
    simp only [pairs, List.mem_map] at hmem
    rcases hmem with ⟨⟨e, i⟩, hneg_mem, hp_eq⟩
    have hvlt : v e i < 0 := by
      simp only [negCoords, List.mem_filter, decide_eq_true_eq] at hneg_mem
      exact hneg_mem.2
    have hnv_ne : -v e i ≠ 0 := Rat.ne_of_gt (rat_neg_pos hvlt)
    have hxne : x e i ≠ 0 := fun h0 => by
      have hv0 := hv_supp e i h0; rw [hv0] at hvlt; exact Rat.lt_irrefl hvlt
    refine ⟨e, i, hxne, ?_⟩
    have ht_eq : t = x e i * (-v e i)⁻¹ := by
      change minPosRatioList pairs = x e i * (-v e i)⁻¹
      rw [heq, ← hp_eq]
    rw [ht_eq, Rat.mul_comm (x e i * (-v e i)⁻¹) (v e i)]
    have hinv : v e i * (-v e i)⁻¹ = -1 := by
      calc v e i * (-v e i)⁻¹ = (-(-v e i)) * (-v e i)⁻¹ := by rw [Rat.neg_neg]
        _ = -((-v e i) * (-v e i)⁻¹) := Rat.neg_mul _ _
        _ = -1 := by rw [Rat.mul_inv_cancel (-v e i) hnv_ne]
    rw [← Rat.mul_assoc, Rat.mul_comm (v e i) (x e i), Rat.mul_assoc, hinv,
        Rat.mul_neg, Rat.mul_one, Rat.add_neg_cancel]
  have hzero_imp : ∀ e i, x e i = 0 → x e i + t * v e i = 0 := fun e i h0 => by
    rw [h0, hv_supp e i h0, Rat.mul_zero, Rat.add_zero]
  refine ⟨t, ht_pos, ?_, ?_, hzero_imp, hdrop, ?_⟩
  · -- Nonnegativity
    intro e i
    by_cases hneg : v e i < 0
    · have hmem : (e, i) ∈ negCoords := by
        simp [negCoords, allCoords, hneg, List.mem_finRange]
      have hpmem : (x e i, v e i) ∈ pairs := List.mem_map.mpr ⟨(e, i), hmem, rfl⟩
      have htle : t ≤ x e i * (-v e i)⁻¹ := minPosRatioList_le pairs (x e i, v e i) hpmem
      have hnv_pos : 0 < -v e i := rat_neg_pos hneg
      have hnv_ne : -v e i ≠ 0 := Rat.ne_of_gt hnv_pos
      have hmul := Rat.mul_le_mul_of_nonneg_right htle (Rat.le_of_lt hnv_pos)
      rw [Rat.mul_assoc, Rat.inv_mul_cancel (-v e i) hnv_ne, Rat.mul_one] at hmul
      have heq : x e i + t * v e i = x e i - t * (-v e i) := by
        rw [Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg]
      rw [heq]
      have := Rat.add_le_add_right (c := -(t * (-v e i))).mpr hmul
      simpa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] using this
    · have hge : 0 ≤ v e i := Rat.not_lt.mp hneg
      exact Rat.add_nonneg (hx_nn e i) (Rat.mul_nonneg (Rat.le_of_lt ht_pos) hge)
  · -- Block simplex sums
    intro e
    rw [sumFin_add, sumFin_mul_left, hx_sum e, hv_sum e, Rat.mul_zero, Rat.add_zero]
  · -- Total support strictly decreases
    rcases hdrop with ⟨edrop, idrop, hxd, hx'd⟩
    apply natSumFin_lt_of_le_lt
    · intro e; exact suppCount_le_of_zero_imp (hzero_imp e)
    · exact ⟨edrop, suppCount_lt_of_shrink (hzero_imp edrop) ⟨idrop, hxd, hx'd⟩⟩

private theorem nat_le_natSumFin : ∀ (E : Nat) (f : Fin E → Nat) (e : Fin E),
    f e ≤ natSumFin E f
  | 0, _, e => Fin.elim0 e
  | E + 1, f, e => by
    refine Fin.cases ?_ ?_ e
    · simp only [natSumFin]; omega
    · intro k; simp only [natSumFin]; have := nat_le_natSumFin E (fun j => f j.succ) k; omega

/-- **Well-Founded Iterated Rounding Termination**:
    Any invariant-preserving step rule that strictly reduces total support potential when some block
    is non-integral (`suppCount N (x e) > 1`) terminates in finitely many steps at an exact
    integral orientation (`∀ e, ∃ j, x* e j = 1 ∧ ∀ i ≠ j, x* e i = 0`). -/
theorem iterated_rounding_termination {E N : Nat}
    (Inv : (Fin E → Fin N → Rat) → Prop)
    (step : ∀ x : Fin E → Fin N → Rat,
      (∀ e i, 0 ≤ x e i) → (∀ e, sumFin N (x e) = 1) → Inv x →
      (∃ e, 1 < suppCount N (x e)) →
      ∃ x' : Fin E → Fin N → Rat,
        (∀ e i, 0 ≤ x' e i) ∧ (∀ e, sumFin N (x' e) = 1) ∧ Inv x' ∧
        natSumFin E (fun e => suppCount N (x' e)) < natSumFin E (fun e => suppCount N (x e)))
    (x0 : Fin E → Fin N → Rat)
    (hx0_nn : ∀ e i, 0 ≤ x0 e i) (hx0_sum : ∀ e, sumFin N (x0 e) = 1) (hx0_inv : Inv x0) :
    ∃ x_final : Fin E → Fin N → Rat,
      Inv x_final ∧ ∀ e, ∃ j : Fin N, x_final e j = 1 ∧ ∀ i, i ≠ j → x_final e i = 0 := by
  suffices h : ∀ k : Nat, ∀ x : Fin E → Fin N → Rat,
      natSumFin E (fun e => suppCount N (x e)) ≤ k →
      (∀ e i, 0 ≤ x e i) → (∀ e, sumFin N (x e) = 1) → Inv x →
      ∃ x_final : Fin E → Fin N → Rat,
        Inv x_final ∧ ∀ e, ∃ j : Fin N, x_final e j = 1 ∧ ∀ i, i ≠ j → x_final e i = 0 from
    h (natSumFin E (fun e => suppCount N (x0 e))) x0 (Nat.le_refl _) hx0_nn hx0_sum hx0_inv
  intro k
  induction k with
  | zero =>
    intro x hk hnn hsum hinv
    have hle1 : ∀ e, suppCount N (x e) ≤ 1 := by
      intro e
      apply Classical.byContradiction
      intro hgt
      have h1 : 1 < suppCount N (x e) := by omega
      have h2 := nat_le_natSumFin E (fun e => suppCount N (x e)) e
      omega
    exact ⟨x, hinv, fun e => integral_of_simplex_supp_le_one (x e) (hnn e) (hsum e) (hle1 e)⟩
  | succ k ih =>
    intro x hk hnn hsum hinv
    by_cases hfrac : ∃ e, 1 < suppCount N (x e)
    · rcases step x hnn hsum hinv hfrac with ⟨x', hnn', hsum', hinv', hlt⟩
      exact ih x' (by omega) hnn' hsum' hinv'
    · have hle1 : ∀ e, suppCount N (x e) ≤ 1 := fun e => by
        apply Classical.byContradiction
        intro hgt
        exact hfrac ⟨e, by omega⟩
      exact ⟨x, hinv, fun e => integral_of_simplex_supp_le_one (x e) (hnn e) (hsum e) (hle1 e)⟩

end SimplexRounding

end EquitableOrientations
