import Target

private def ds (k : ℕ) : ℕ := (Nat.digits 10 k).sum

private lemma ds_zero : ds 0 = 0 := by
  simp [ds]

private lemma ds_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < ds k := by
  unfold ds
  have hne : Nat.digits 10 k ≠ [] := by
    intro h
    have := Nat.ofDigits_digits 10 k
    rw [h] at this
    simp at this
    omega
  have hlast : (Nat.digits 10 k).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (by omega)
  have hmem : (Nat.digits 10 k).getLast hne ∈ Nat.digits 10 k := List.getLast_mem hne
  have hle : (Nat.digits 10 k).getLast hne ≤ (Nat.digits 10 k).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  omega

private lemma ds_eq_mod_add_div {k : ℕ} (hk : 0 < k) :
    ds k = k % 10 + ds (k / 10) := by
  unfold ds
  rw [Nat.digits_def' (by omega : 1 < 10) hk]
  simp

private lemma ds_mod_nine (k : ℕ) : ds k % 9 = k % 9 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ds]
    · rw [ds_eq_mod_add_div hk]
      have hlt : k / 10 < k := Nat.div_lt_self hk (by omega)
      have hih := ih (k / 10) hlt
      omega

private lemma ds_add_ten_mul {d b : ℕ} (hd : d < 10) :
    ds (d + 10 * b) = d + ds b := by
  rcases Nat.eq_zero_or_pos (d + 10 * b) with h0 | hpos
  · have hd0 : d = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hd0; subst hb0; simp [ds]
  · rw [ds_eq_mod_add_div hpos]
    have hm : (d + 10 * b) % 10 = d := by omega
    have hq : (d + 10 * b) / 10 = b := by omega
    rw [hm, hq]

private lemma ds_add_pow_mul (c : ℕ) : ∀ {a b : ℕ}, a < 10 ^ c →
    ds (a + 10 ^ c * b) = ds a + ds b := by
  induction c with
  | zero =>
    intro a b ha
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [ds_zero]
  | succ c ih =>
    intro a b ha
    have ha_div : a / 10 < 10 ^ c := by
      rw [pow_succ'] at ha
      omega
    have hsplit : a + 10 ^ (c + 1) * b = a % 10 + 10 * (a / 10 + 10 ^ c * b) := by
      have hdiv : a = a % 10 + 10 * (a / 10) := by omega
      rw [pow_succ']
      linarith
    rw [hsplit, ds_add_ten_mul (Nat.mod_lt a (by omega)), ih ha_div]
    have ha_eq : a = a % 10 + 10 * (a / 10) := by omega
    conv_rhs => rw [ha_eq, ds_add_ten_mul (Nat.mod_lt a (by omega))]
    omega

private lemma ds_le_of_lt_pow (L : ℕ) : ∀ {k : ℕ}, k < 10 ^ L → ds k ≤ 9 * L := by
  induction L with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [ds]
  | succ L ih =>
    intro k hk
    have hdiv : k / 10 < 10 ^ L := by
      rw [pow_succ'] at hk
      omega
    have hih := ih hdiv
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [ds]
    · rw [ds_eq_mod_add_div hkpos]
      have hmod : k % 10 ≤ 9 := by omega
      omega

private lemma ds_le_of_lt_mul_pow {k d L : ℕ} (hk : k < d * 10 ^ L) (hd : 0 < d) (hd10 : d ≤ 10) :
    ds k ≤ (d - 1) + 9 * L := by
  have hq : k / 10 ^ L < d := Nat.div_lt_of_lt_mul (by linarith)
  have hrem : k % 10 ^ L < 10 ^ L := Nat.mod_lt k (by positivity)
  have hsplit : k = k % 10 ^ L + 10 ^ L * (k / 10 ^ L) := by
    have := Nat.div_add_mod k (10 ^ L)
    linarith
  rw [hsplit, ds_add_pow_mul L hrem]
  have h1 : ds (k % 10 ^ L) ≤ 9 * L := ds_le_of_lt_pow L hrem
  have h2 : ds (k / 10 ^ L) = k / 10 ^ L := by
    have hlt10 : k / 10 ^ L < 10 := by omega
    have := ds_add_ten_mul (b := 0) hlt10
    simpa [ds_zero] using this
  omega

private lemma ds_le_eleven_of_lt_37 : ∀ x < 37, ds x ≤ 11 := by
  decide

private lemma ds_le_of_lt_37_mul_pow {k L : ℕ} (hk : k < 37 * 10 ^ L) :
    ds k ≤ 11 + 9 * L := by
  have hq : k / 10 ^ L < 37 := Nat.div_lt_of_lt_mul (by linarith)
  have hrem : k % 10 ^ L < 10 ^ L := Nat.mod_lt k (by positivity)
  have hsplit : k = k % 10 ^ L + 10 ^ L * (k / 10 ^ L) := by
    have := Nat.div_add_mod k (10 ^ L)
    linarith
  rw [hsplit, ds_add_pow_mul L hrem]
  have h1 : ds (k % 10 ^ L) ≤ 9 * L := ds_le_of_lt_pow L hrem
  have h2 : ds (k / 10 ^ L) ≤ 11 := ds_le_eleven_of_lt_37 _ hq
  omega

private def rep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => d + 10 * rep d c

private lemma rep_lt_pow {d : ℕ} (hd : d < 10) (c : ℕ) : rep d c < 10 ^ c := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    simp only [rep, pow_succ']
    omega

private lemma ds_rep {d : ℕ} (hd : d < 10) (c : ℕ) : ds (rep d c) = d * c := by
  induction c with
  | zero => simp [rep, ds]
  | succ c ih =>
    simp only [rep]
    rw [ds_add_ten_mul hd, ih]
    ring

private lemma nine_mul_rep (d c : ℕ) :
    (9 : ℤ) * (rep d c : ℤ) = (d : ℤ) * ((10 : ℤ) ^ c - 1) := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    simp only [rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have : (9 : ℤ) * ((d : ℤ) + 10 * (rep d c : ℤ)) = 9 * (d : ℤ) + 10 * ((9 : ℤ) * (rep d c : ℤ)) := by ring
    rw [this, ih, pow_succ']
    ring

private def evalBlocks : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (d, c) :: rest => rep d c + 10 ^ c * evalBlocks rest

private def nineEvalBlocks : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (d, c) :: rest => (d : ℤ) * ((10 : ℤ) ^ c - 1) + (10 : ℤ) ^ c * nineEvalBlocks rest

private lemma nine_mul_evalBlocks (L : List (ℕ × ℕ)) :
    (9 : ℤ) * (evalBlocks L : ℤ) = nineEvalBlocks L := by
  induction L with
  | nil => simp [evalBlocks, nineEvalBlocks]
  | cons p rest ih =>
    rcases p with ⟨d, c⟩
    simp only [evalBlocks, nineEvalBlocks, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (9 : ℤ) * ((rep d c : ℤ) + (10 : ℤ) ^ c * (evalBlocks rest : ℤ))
          = (9 : ℤ) * (rep d c : ℤ) + (10 : ℤ) ^ c * ((9 : ℤ) * (evalBlocks rest : ℤ)) := by ring
      _ = (d : ℤ) * ((10 : ℤ) ^ c - 1) + (10 : ℤ) ^ c * nineEvalBlocks rest := by
        rw [nine_mul_rep, ih]

private lemma ds_evalBlocks : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 < 10) →
    ds (evalBlocks L) = (L.map (fun p => p.1 * p.2)).sum
  | [], _ => by simp [evalBlocks, ds]
  | (d, c) :: rest, h => by
    have hd : d < 10 := h (d, c) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < 10 := fun p hp => h p (by simp [hp])
    simp only [evalBlocks, List.map_cons, List.sum_cons]
    rw [ds_add_pow_mul c (rep_lt_pow hd c), ds_rep hd c, ds_evalBlocks rest hrest]

private lemma evalBlocks_lt_pow : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 < 10) →
    evalBlocks L < 10 ^ (L.map Prod.snd).sum
  | [], _ => by simp [evalBlocks]
  | (d, c) :: rest, h => by
    have hd : d < 10 := h (d, c) (by simp)
    have hrest : ∀ p ∈ rest, p.1 < 10 := fun p hp => h p (by simp [hp])
    simp only [evalBlocks, List.map_cons, List.sum_cons, pow_add]
    have h1 : rep d c < 10 ^ c := rep_lt_pow hd c
    have h2 : evalBlocks rest < 10 ^ (rest.map Prod.snd).sum := evalBlocks_lt_pow rest hrest
    nlinarith

private lemma evalBlocks_append (L1 L2 : List (ℕ × ℕ)) :
    evalBlocks (L1 ++ L2) = evalBlocks L1 + 10 ^ (L1.map Prod.snd).sum * evalBlocks L2 := by
  induction L1 with
  | nil => simp [evalBlocks]
  | cons p rest ih =>
    rcases p with ⟨d, c⟩
    simp only [List.cons_append, evalBlocks, List.map_cons, List.sum_cons, pow_add]
    rw [ih]
    ring

private lemma evalBlocks_sq_eq {Lk Lsq : List (ℕ × ℕ)}
    (h : (nineEvalBlocks Lk) ^ 2 = 9 * nineEvalBlocks Lsq) :
    (evalBlocks Lk) ^ 2 = evalBlocks Lsq := by
  have h1 := nine_mul_evalBlocks Lk
  have h2 := nine_mul_evalBlocks Lsq
  have h3 : (81 : ℤ) * ((evalBlocks Lk : ℤ) ^ 2) = (81 : ℤ) * (evalBlocks Lsq : ℤ) := by
    calc
      (81 : ℤ) * ((evalBlocks Lk : ℤ) ^ 2) = ((9 : ℤ) * (evalBlocks Lk : ℤ)) ^ 2 := by ring
      _ = (nineEvalBlocks Lk) ^ 2 := by rw [h1]
      _ = 9 * nineEvalBlocks Lsq := h
      _ = 9 * ((9 : ℤ) * (evalBlocks Lsq : ℤ)) := by rw [h2]
      _ = (81 : ℤ) * (evalBlocks Lsq : ℤ) := by ring
  have h4 : ((evalBlocks Lk : ℤ) ^ 2) = (evalBlocks Lsq : ℤ) := by linarith
  exact_mod_cast h4

private lemma evalBlocks_pos_of_ds_pos {L : List (ℕ × ℕ)} (h : 0 < ds (evalBlocks L)) :
    0 < evalBlocks L := by
  by_contra h0
  push Not at h0
  have heq : evalBlocks L = 0 := by omega
  rw [heq, ds_zero] at h
  omega

-- The 10 explicit block families
private def k_r0 (s : ℕ) : List (ℕ × ℕ) := [(9, s + 1)]
private def sq_r0 (s : ℕ) : List (ℕ × ℕ) := [(1, 1), (0, s), (8, 1), (9, s)]

private def k_r1 (s : ℕ) : List (ℕ × ℕ) := [(9, s + 1), (1, 1)]
private def sq_r1 (s : ℕ) : List (ℕ × ℕ) := [(1, 1), (0, s), (6, 1), (9, s), (3, 1)]

private def k_r2 (s : ℕ) : List (ℕ × ℕ) := [(2, 1), (0, s + 1), (9, s + 1)]
private def sq_r2 (s : ℕ) : List (ℕ × ℕ) := [(4, 1), (0, s + 1), (6, 1), (9, s), (3, 1), (1, 1), (0, s), (8, 1), (9, s)]

private def k_r3 (s : ℕ) : List (ℕ × ℕ) := [(3, 1), (3, s + 2), (6, s + 2), (4, 1), (5, 1)]
private def sq_r3 (s : ℕ) : List (ℕ × ℕ) := [(9, 1), (8, s + 2), (6, s + 2), (4, 1), (6, 1), (9, s + 1), (7, 1), (0, 1), (4, s), (8, 2), (9, 1), (2, 1)]

private def k_r4e (s : ℕ) : List (ℕ × ℕ) := [(3, 3 * s + 6), (0, s + 2), (3, 1), (6, s + 2), (3, s + 2), (1, 1)]
private def sq_r4e (s : ℕ) : List (ℕ × ℕ) := [(9, 1), (8, 3 * s + 5), (0, 1), (1, s + 1), (9, 1), (6, s + 2), (8, s + 1), (7, 1), (5, 1), (6, s), (8, 1), (0, 1), (1, s), (0, 1), (6, 1), (4, s + 1), (8, 1), (9, s + 1), (7, 1), (5, 1), (6, s + 1), (8, 1), (7, s + 1), (1, 1)]

private def k_r4o (s : ℕ) : List (ℕ × ℕ) := [(3, 1), (3, 3 * s + 6), (0, s + 2), (3, s + 2), (8, 1), (6, s + 2), (1, 2)]
private def sq_r4o (s : ℕ) : List (ℕ × ℕ) := [(9, 1), (8, 3 * s + 6), (0, 1), (1, s + 1), (9, 1), (8, s + 2), (9, s + 2), (8, 1), (5, 1), (6, s), (8, s + 2), (7, 1), (6, s + 2), (7, 1), (0, s), (5, 1), (2, 1), (9, s + 2), (4, 1), (1, s + 1), (6, 1), (3, 1), (1, 1)]

private def k_r5 (s : ℕ) : List (ℕ × ℕ) := [(9, 2 * s + 1), (1, 1)]
private def sq_r5 (s : ℕ) : List (ℕ × ℕ) := [(1, 1), (0, 2 * s), (6, 1), (9, 2 * s), (3, 1)]

private def k_r6 (s : ℕ) : List (ℕ × ℕ) := [(3, 1), (3, s + 1), (6, s), (6, 1), (3, 1)]
private def sq_r6 (s : ℕ) : List (ℕ × ℕ) := [(9, 1), (8, s + 1), (6, s + 1), (8, 1), (9, s + 1), (1, 1), (4, s), (3, 1), (1, 1)]

private def k_r7 (s : ℕ) : List (ℕ × ℕ) := [(9, s + 2), (4, 1), (9, s + 1), (1, 1)]
private def sq_r7 (s : ℕ) : List (ℕ × ℕ) := [(1, 1), (0, s + 2), (1, 1), (0, s), (1, 1), (2, 1), (0, s + 1), (8, 1), (9, s), (3, 1)]

private def k_r8 (s : ℕ) : List (ℕ × ℕ) := [(3, 1), (7, 1), (6, s + 2), (3, s + 2), (0, s + 2), (9, s + 2), (6, 1)]
private def sq_r8 (s : ℕ) : List (ℕ × ℕ) := [(9, 1), (2, 1), (9, 1), (8, s + 1), (0, 1), (7, 1), (6, s), (8, 1), (4, 1), (3, s), (7, 1), (8, 1), (7, s), (9, 2), (6, s + 2), (0, 1), (7, 1), (6, s), (5, 1), (0, s + 1), (6, 1), (8, 1), (9, s), (8, 1), (4, 1)]

private lemma sq_eq_r0 (s : ℕ) : (evalBlocks (k_r0 s)) ^ 2 = evalBlocks (sq_r0 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r0, sq_r0, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r1 (s : ℕ) : (evalBlocks (k_r1 s)) ^ 2 = evalBlocks (sq_r1 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r1, sq_r1, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r2 (s : ℕ) : (evalBlocks (k_r2 s)) ^ 2 = evalBlocks (sq_r2 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r2, sq_r2, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r3 (s : ℕ) : (evalBlocks (k_r3 s)) ^ 2 = evalBlocks (sq_r3 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r3, sq_r3, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r4e (s : ℕ) : (evalBlocks (k_r4e s)) ^ 2 = evalBlocks (sq_r4e s) := by
  apply evalBlocks_sq_eq
  simp only [k_r4e, sq_r4e, nineEvalBlocks, pow_add, pow_mul']; ring

private lemma sq_eq_r4o (s : ℕ) : (evalBlocks (k_r4o s)) ^ 2 = evalBlocks (sq_r4o s) := by
  apply evalBlocks_sq_eq
  simp only [k_r4o, sq_r4o, nineEvalBlocks, pow_add, pow_mul']; ring

private lemma sq_eq_r5 (s : ℕ) : (evalBlocks (k_r5 s)) ^ 2 = evalBlocks (sq_r5 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r5, sq_r5, nineEvalBlocks, pow_add, pow_mul']; ring

private lemma sq_eq_r6 (s : ℕ) : (evalBlocks (k_r6 s)) ^ 2 = evalBlocks (sq_r6 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r6, sq_r6, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r7 (s : ℕ) : (evalBlocks (k_r7 s)) ^ 2 = evalBlocks (sq_r7 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r7, sq_r7, nineEvalBlocks, pow_add]; ring

private lemma sq_eq_r8 (s : ℕ) : (evalBlocks (k_r8 s)) ^ 2 = evalBlocks (sq_r8 s) := by
  apply evalBlocks_sq_eq
  simp only [k_r8, sq_r8, nineEvalBlocks, pow_add]; ring

private def wit (n : ℕ) : Set ℕ := {k | 0 < k ∧ n ∣ ds k ∧ n ∣ ds (k ^ 2)}

private def ratio (r : ℕ) : ℕ :=
  if r = 5 ∨ r = 7 ∨ r = 8 then 2 else 1

private lemma has_least_of_bound {n B R : ℕ}
    (hex : ∃ k, k ∈ wit n ∧ k < B)
    (hforce : ∀ u, u ∈ wit n → u < B → ds u = R) :
    ∃ u, IsLeast (wit n) u ∧ ds u = R := by
  classical
  rcases hex with ⟨k, hk, hkB⟩
  have hne : (wit n).Nonempty := ⟨k, hk⟩
  let u := Nat.find hne
  have hu_mem : u ∈ wit n := Nat.find_spec hne
  have hu_le : ∀ x ∈ wit n, u ≤ x := fun x hx => Nat.find_min' hne hx
  have huB : u < B := lt_of_le_of_lt (hu_le k hk) hkB
  exact ⟨u, ⟨hu_mem, hu_le⟩, hforce u hu_mem huB⟩

-- Helper for mod 9 constraint on witnesses
private lemma mod_nine_sq {n u t c : ℕ} (ht : ds u = n * t) (hc : ds (u ^ 2) = n * c) :
    ((n % 9) * (c % 9)) % 9 = (((n % 9) * (t % 9)) * ((n % 9) * (t % 9))) % 9 := by
  have h1 : (n * c) % 9 = (u ^ 2) % 9 := by rw [← hc]; exact ds_mod_nine (u ^ 2)
  have h2 : (n * t) % 9 = u % 9 := by rw [← ht]; exact ds_mod_nine u
  have h3 : (n * c) % 9 = ((n * t) * (n * t)) % 9 := by
    rw [h1, sq, Nat.mul_mod, ← h2, ← Nat.mul_mod]
  rw [Nat.mul_mod n c 9] at h3
  have h4 : (n * t * (n * t)) % 9 = (((n % 9) * (t % 9)) * ((n % 9) * (t % 9))) % 9 := by
    rw [Nat.mul_mod (n * t) (n * t) 9, Nat.mul_mod n t 9, ← Nat.mul_mod]
  rwa [h4] at h3

private lemma ds_eq_of_blocks (k : ℕ) (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.1 < 10)
    (hk : k = evalBlocks L) : ds k = (L.map (fun p => p.1 * p.2)).sum := by
  rw [hk]; exact ds_evalBlocks L hL

-- Residue 0: n = 9 * m, m >= 1
private lemma main_r0 (m : ℕ) (hm : 1 ≤ m) :
    ∃ u, IsLeast (wit (9 * m)) u ∧ ds u = ratio ((9 * m) % 9) * (9 * m) := by
  have hrat : ratio ((9 * m) % 9) = 1 := by simp [ratio]
  rw [hrat, one_mul]
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  apply has_least_of_bound (B := 10 ^ (s + 1))
  · refine ⟨evalBlocks (k_r0 s), ?_, ?_⟩
    · have hds : ds (evalBlocks (k_r0 s)) = 9 * (s + 1) := by
        rw [ds_evalBlocks _ (by simp [k_r0])]; simp [k_r0]
      have hdssq : ds ((evalBlocks (k_r0 s)) ^ 2) = 9 * (s + 1) := by
        rw [sq_eq_r0, ds_evalBlocks _ (by simp [sq_r0])]; simp [sq_r0]; ring
      refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨1, by omega⟩, ⟨1, by omega⟩⟩
    · have hlt := evalBlocks_lt_pow (k_r0 s) (by simp [k_r0])
      simpa [k_r0] using hlt
  · intro u ⟨hupos, ⟨t, ht⟩, _⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 9 * (s + 1) := ds_le_of_lt_pow (s + 1) huB
    have ht1 : t = 1 := by nlinarith
    rw [ht, ht1]; ring

-- Residue 1: n = 9 * m + 1
private lemma main_r1 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 1)) u ∧ ds u = ratio ((9 * m + 1) % 9) * (9 * m + 1) := by
  have hrat : ratio ((9 * m + 1) % 9) = 1 := by
    have : (9 * m + 1) % 9 = 1 := by omega
    simp [ratio, this]
  rw [hrat, one_mul]
  apply has_least_of_bound (B := 2 * 10 ^ m)
  · rcases m with _ | s
    · refine ⟨1, ?_, by norm_num⟩
      refine ⟨by norm_num, ?_, ?_⟩ <;> decide
    · refine ⟨evalBlocks (k_r1 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r1 s)) = 9 * (s + 1) + 1 := by
          rw [ds_evalBlocks _ (by simp [k_r1])]; simp [k_r1]
        have hdssq : ds ((evalBlocks (k_r1 s)) ^ 2) = 9 * (s + 1) + 1 := by
          rw [sq_eq_r1, ds_evalBlocks _ (by simp [sq_r1])]; simp [sq_r1]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨1, by omega⟩, ⟨1, by omega⟩⟩
      · have hsplit : k_r1 s = [(9, s + 1)] ++ [(1, 1)] := rfl
        rw [hsplit, evalBlocks_append]
        have h1 := evalBlocks_lt_pow [(9, s + 1)] (by simp)
        have h2 : evalBlocks [(1, 1)] = 1 := by simp [evalBlocks, rep]
        simp at h1
        rw [h2]; simp; omega
  · intro u ⟨hupos, ⟨t, ht⟩, _⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 1 + 9 * m := ds_le_of_lt_mul_pow huB (by omega) (by omega)
    have ht1 : t = 1 := by nlinarith
    rw [ht, ht1]; ring

-- Residue 2: n = 9 * m + 2
private lemma main_r2 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 2)) u ∧ ds u = ratio ((9 * m + 2) % 9) * (9 * m + 2) := by
  have hrat : ratio ((9 * m + 2) % 9) = 1 := by
    have : (9 * m + 2) % 9 = 2 := by omega
    simp [ratio, this]
  rw [hrat, one_mul]
  rcases m with _ | s
  · apply has_least_of_bound (B := 3)
    · exact ⟨2, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    · intro u ⟨hupos, ⟨t, ht⟩, _⟩ huB
      have hds_pos : 0 < ds u := ds_pos_of_pos hupos
      have : ds u ≤ 2 := by interval_cases u <;> decide
      omega
  · apply has_least_of_bound (B := 10 ^ (2 * (s + 1) + 1))
    · refine ⟨evalBlocks (k_r2 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r2 s)) = 9 * (s + 1) + 2 := by
          rw [ds_evalBlocks _ (by simp [k_r2])]; simp [k_r2]; ring
        have hdssq : ds ((evalBlocks (k_r2 s)) ^ 2) = 2 * (9 * (s + 1) + 2) := by
          rw [sq_eq_r2, ds_evalBlocks _ (by simp [sq_r2])]; simp [sq_r2]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨1, by omega⟩, ⟨2, by omega⟩⟩
      · have hlt := evalBlocks_lt_pow (k_r2 s) (by simp [k_r2])
        have hlen : ((k_r2 s).map Prod.snd).sum = 2 * (s + 1) + 1 := by simp [k_r2]; ring
        rwa [hlen] at hlt
    · intro u ⟨hupos, ⟨t, ht⟩, ⟨c, hc⟩⟩ huB
      have hds_pos : 0 < ds u := ds_pos_of_pos hupos
      have hds_le : ds u ≤ 9 * (2 * (s + 1) + 1) := ds_le_of_lt_pow _ huB
      have ht_lt : t < 3 := by nlinarith
      have ht_pos : 1 ≤ t := by nlinarith
      have hsqB : u ^ 2 < 10 ^ (4 * (s + 1) + 2) := by
        have : u ^ 2 < (10 ^ (2 * (s + 1) + 1)) ^ 2 := Nat.pow_lt_pow_left huB (by omega)
        rwa [← pow_mul, show (2 * (s + 1) + 1) * 2 = 4 * (s + 1) + 2 by ring] at this
      have hdssq_le : ds (u ^ 2) ≤ 9 * (4 * (s + 1) + 2) := ds_le_of_lt_pow _ hsqB
      have hdssq_pos : 0 < ds (u ^ 2) := ds_pos_of_pos (by positivity)
      have hc_pos : 1 ≤ c := by nlinarith
      have hmod := mod_nine_sq ht hc
      have hnm : (9 * (s + 1) + 2) % 9 = 2 := by omega
      rw [hnm] at hmod
      have ht1 : t = 1 := by
        by_contra hne
        have ht2 : t = 2 := by omega
        subst ht2
        have hc8 : c % 9 = 8 := by omega
        have hcge : 8 ≤ c := by omega
        nlinarith
      rw [ht, ht1]; ring

-- Residue 3: n = 9 * m + 3
private lemma main_r3 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 3)) u ∧ ds u = ratio ((9 * m + 3) % 9) * (9 * m + 3) := by
  have hrat : ratio ((9 * m + 3) % 9) = 1 := by
    have : (9 * m + 3) % 9 = 3 := by omega
    simp [ratio, this]
  rw [hrat, one_mul]
  apply has_least_of_bound (B := 6 * 10 ^ (2 * m))
  · match m with
    | 0 => exact ⟨3, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | 1 => exact ⟨264, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | 2 => exact ⟨9417, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | s + 3 =>
      refine ⟨evalBlocks (k_r3 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r3 s)) = 9 * (s + 3) + 3 := by
          rw [ds_evalBlocks _ (by simp [k_r3])]; simp [k_r3]; ring
        have hdssq : ds ((evalBlocks (k_r3 s)) ^ 2) = 3 * (9 * (s + 3) + 3) := by
          rw [sq_eq_r3, ds_evalBlocks _ (by simp [sq_r3])]; simp [sq_r3]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨1, by omega⟩, ⟨3, by omega⟩⟩
      · have hsplit : k_r3 s = [(3, 1), (3, s + 2), (6, s + 2), (4, 1)] ++ [(5, 1)] := rfl
        rw [hsplit, evalBlocks_append]
        have h1 := evalBlocks_lt_pow [(3, 1), (3, s + 2), (6, s + 2), (4, 1)] (by simp)
        have hlen : ([(3, 1), (3, s + 2), (6, s + 2), (4, 1)].map Prod.snd).sum = 2 * (s + 3) := by
          simp; ring
        rw [hlen] at h1 ⊢
        have h2 : evalBlocks [(5, 1)] = 5 := by simp [evalBlocks, rep]
        rw [h2]; omega
  · intro u ⟨hupos, ⟨t, ht⟩, _⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 5 + 9 * (2 * m) := ds_le_of_lt_mul_pow huB (by omega) (by omega)
    have ht1 : t = 1 := by nlinarith
    rw [ht, ht1]; ring

private lemma witness_r4e (s : ℕ) :
    evalBlocks (k_r4e s) ∈ wit (9 * (2 * s + 4) + 4) ∧
      evalBlocks (k_r4e s) < 3 * 10 ^ (3 * (2 * s + 4) + 1) := by
  have hds : ds (evalBlocks (k_r4e s)) = 9 * (2 * s + 4) + 4 := by
    rw [ds_evalBlocks _ (by simp only [k_r4e, List.forall_mem_cons]; norm_num)]
    simp only [k_r4e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hdssq : ds ((evalBlocks (k_r4e s)) ^ 2) = 4 * (9 * (2 * s + 4) + 4) := by
    rw [sq_eq_r4e, ds_evalBlocks _ (by simp only [sq_r4e, List.forall_mem_cons]; norm_num)]
    simp only [sq_r4e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  refine ⟨⟨evalBlocks_pos_of_ds_pos (by rw [hds]; omega), ⟨1, by rw [hds]; ring⟩, ⟨4, by rw [hdssq]; ring⟩⟩, ?_⟩
  have hsplit : k_r4e s = [(3, 3 * s + 6), (0, s + 2), (3, 1), (6, s + 2), (3, s + 2)] ++ [(1, 1)] := rfl
  rw [hsplit, evalBlocks_append]
  have h1 := evalBlocks_lt_pow [(3, 3 * s + 6), (0, s + 2), (3, 1), (6, s + 2), (3, s + 2)] (by simp)
  have hlen : ([(3, 3 * s + 6), (0, s + 2), (3, 1), (6, s + 2), (3, s + 2)].map Prod.snd).sum = 3 * (2 * s + 4) + 1 := by
    simp; ring
  rw [hlen] at h1 ⊢
  have h2 : evalBlocks [(1, 1)] = 1 := by simp [evalBlocks, rep]
  rw [h2]; omega

private lemma witness_r4o (s : ℕ) :
    evalBlocks (k_r4o s) ∈ wit (9 * (2 * s + 5) + 4) ∧
      evalBlocks (k_r4o s) < 3 * 10 ^ (3 * (2 * s + 5) + 1) := by
  have hds : ds (evalBlocks (k_r4o s)) = 9 * (2 * s + 5) + 4 := by
    rw [ds_evalBlocks _ (by simp only [k_r4o, List.forall_mem_cons]; norm_num)]
    simp only [k_r4o, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hdssq : ds ((evalBlocks (k_r4o s)) ^ 2) = 4 * (9 * (2 * s + 5) + 4) := by
    rw [sq_eq_r4o, ds_evalBlocks _ (by simp only [sq_r4o, List.forall_mem_cons]; norm_num)]
    simp only [sq_r4o, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  refine ⟨⟨evalBlocks_pos_of_ds_pos (by rw [hds]; omega), ⟨1, by rw [hds]; ring⟩, ⟨4, by rw [hdssq]; ring⟩⟩, ?_⟩
  have hlt := evalBlocks_lt_pow (k_r4o s) (by simp only [k_r4o, List.forall_mem_cons]; norm_num)
  have hlen : ((k_r4o s).map Prod.snd).sum = 3 * (2 * s + 5) + 1 := by
    simp only [k_r4o, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hlen] at hlt
  have hpos : 0 < 10 ^ (3 * (2 * s + 5) + 1) := by positivity
  linarith

-- Residue 4: n = 9 * m + 4
private lemma main_r4 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 4)) u ∧ ds u = ratio ((9 * m + 4) % 9) * (9 * m + 4) := by
  have hrat : ratio ((9 * m + 4) % 9) = 1 := by
    have : (9 * m + 4) % 9 = 4 := by omega
    simp [ratio, this]
  rw [hrat, one_mul]
  apply has_least_of_bound (B := 3 * 10 ^ (3 * m + 1))
  · match m with
    | 0 => exact ⟨13, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | 1 => exact ⟨2236, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | 2 =>
      refine ⟨812083, ⟨by norm_num, ?_, ?_⟩, by norm_num⟩
      · have h1 := ds_eq_of_blocks 812083 [(3, 1), (8, 1), (0, 1), (2, 1), (1, 1), (8, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h1; exact ⟨1, by omega⟩
      · have h2 := ds_eq_of_blocks (812083 ^ 2) [(9, 1), (8, 1), (8, 1), (8, 1), (9, 1), (7, 1), (8, 1), (7, 1), (4, 1), (9, 1), (5, 1), (6, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h2; exact ⟨4, by omega⟩
    | 3 =>
      refine ⟨1224703228, ⟨by norm_num, ?_, ?_⟩, by norm_num⟩
      · have h1 := ds_eq_of_blocks 1224703228 [(8, 1), (2, 1), (2, 1), (3, 1), (0, 1), (7, 1), (4, 1), (2, 1), (2, 1), (1, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h1; exact ⟨1, by omega⟩
      · have h2 := ds_eq_of_blocks (1224703228 ^ 2) [(4, 1), (8, 1), (9, 1), (9, 1), (1, 1), (6, 1), (3, 1), (7, 1), (6, 1), (6, 1), (9, 1), (9, 1), (7, 1), (9, 1), (8, 1), (9, 1), (9, 1), (4, 1), (1, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h2; exact ⟨4, by omega⟩
    | m' + 4 =>
      rcases Nat.even_or_odd m' with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hm : m' + 4 = 2 * s + 4 := by omega
        rw [hm]
        exact ⟨evalBlocks (k_r4e s), witness_r4e s⟩
      · have hm : m' + 4 = 2 * s + 5 := by omega
        rw [hm]
        exact ⟨evalBlocks (k_r4o s), witness_r4o s⟩
  · intro u ⟨hupos, ⟨t, ht⟩, ⟨c, hc⟩⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 2 + 9 * (3 * m + 1) := ds_le_of_lt_mul_pow huB (by omega) (by omega)
    have ht_lt : t < 3 := by nlinarith
    have ht_pos : 1 ≤ t := by nlinarith
    have hsqB : u ^ 2 < 10 ^ (6 * m + 3) := by
      have h1 : u ^ 2 < (3 * 10 ^ (3 * m + 1)) ^ 2 := Nat.pow_lt_pow_left huB (by omega)
      have h2 : (3 * 10 ^ (3 * m + 1)) ^ 2 = 9 * 10 ^ (6 * m + 2) := by
        rw [mul_pow, ← pow_mul]; ring
      have h3 : 9 * 10 ^ (6 * m + 2) < 10 ^ (6 * m + 3) := by
        have hpos : 0 < 10 ^ (6 * m + 2) := by positivity
        calc 9 * 10 ^ (6 * m + 2) < 10 * 10 ^ (6 * m + 2) := by linarith
          _ = 10 ^ (6 * m + 3) := by rw [← pow_succ']
      omega
    have hdssq_le : ds (u ^ 2) ≤ 9 * (6 * m + 3) := ds_le_of_lt_pow _ hsqB
    have hdssq_pos : 0 < ds (u ^ 2) := ds_pos_of_pos (by positivity)
    have hc_pos : 1 ≤ c := by nlinarith
    have hmod := mod_nine_sq ht hc
    have hnm : (9 * m + 4) % 9 = 4 := by omega
    rw [hnm] at hmod
    have ht1 : t = 1 := by
      by_contra hne
      have ht2 : t = 2 := by omega
      subst ht2
      have hc7 : c % 9 = 7 := by omega
      have hcge : 7 ≤ c := by omega
      nlinarith
    rw [ht, ht1]; ring

-- Residue 5: n = 9 * m + 5
private lemma main_r5 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 5)) u ∧ ds u = ratio ((9 * m + 5) % 9) * (9 * m + 5) := by
  have hrat : ratio ((9 * m + 5) % 9) = 2 := by
    have : (9 * m + 5) % 9 = 5 := by omega
    simp [ratio, this]
  rw [hrat]
  apply has_least_of_bound (B := 2 * 10 ^ (2 * m + 1))
  · refine ⟨evalBlocks (k_r5 m), ?_, ?_⟩
    · have hds : ds (evalBlocks (k_r5 m)) = 2 * (9 * m + 5) := by
        rw [ds_evalBlocks _ (by simp [k_r5])]; simp [k_r5]; ring
      have hdssq : ds ((evalBlocks (k_r5 m)) ^ 2) = 2 * (9 * m + 5) := by
        rw [sq_eq_r5, ds_evalBlocks _ (by simp [sq_r5])]; simp [sq_r5]; ring
      refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨2, by omega⟩, ⟨2, by omega⟩⟩
    · have hsplit : k_r5 m = [(9, 2 * m + 1)] ++ [(1, 1)] := rfl
      rw [hsplit, evalBlocks_append]
      have h1 := evalBlocks_lt_pow [(9, 2 * m + 1)] (by simp)
      have h2 : evalBlocks [(1, 1)] = 1 := by simp [evalBlocks, rep]
      simp at h1
      rw [h2]; simp; omega
  · intro u ⟨hupos, ⟨t, ht⟩, ⟨c, hc⟩⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 1 + 9 * (2 * m + 1) := ds_le_of_lt_mul_pow huB (by omega) (by omega)
    have ht_lt : t < 3 := by nlinarith
    have ht_pos : 1 ≤ t := by nlinarith
    have hsqB : u ^ 2 < 4 * 10 ^ (4 * m + 2) := by
      have h1 : u ^ 2 < (2 * 10 ^ (2 * m + 1)) ^ 2 := Nat.pow_lt_pow_left huB (by omega)
      have h2 : (2 * 10 ^ (2 * m + 1)) ^ 2 = 4 * 10 ^ (4 * m + 2) := by
        rw [mul_pow, ← pow_mul]; ring
      omega
    have hdssq_le : ds (u ^ 2) ≤ 3 + 9 * (4 * m + 2) := ds_le_of_lt_mul_pow hsqB (by omega) (by omega)
    have hdssq_pos : 0 < ds (u ^ 2) := ds_pos_of_pos (by positivity)
    have hc_pos : 1 ≤ c := by nlinarith
    have hmod := mod_nine_sq ht hc
    have hnm : (9 * m + 5) % 9 = 5 := by omega
    rw [hnm] at hmod
    have ht2 : t = 2 := by
      by_contra hne
      have ht1 : t = 1 := by omega
      subst ht1
      have hc5 : c % 9 = 5 := by omega
      have hcge : 5 ≤ c := by omega
      nlinarith
    rw [ht, ht2]; ring

-- Residue 6: n = 9 * m + 6
private lemma main_r6 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 6)) u ∧ ds u = ratio ((9 * m + 6) % 9) * (9 * m + 6) := by
  have hrat : ratio ((9 * m + 6) % 9) = 1 := by
    have : (9 * m + 6) % 9 = 6 := by omega
    simp [ratio, this]
  rw [hrat, one_mul]
  apply has_least_of_bound (B := 37 * 10 ^ (2 * m))
  · rcases m with _ | s
    · exact ⟨24, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    · refine ⟨evalBlocks (k_r6 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r6 s)) = 9 * (s + 1) + 6 := by
          rw [ds_evalBlocks _ (by simp [k_r6])]; simp [k_r6]; ring
        have hdssq : ds ((evalBlocks (k_r6 s)) ^ 2) = 3 * (9 * (s + 1) + 6) := by
          rw [sq_eq_r6, ds_evalBlocks _ (by simp [sq_r6])]; simp [sq_r6]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨1, by omega⟩, ⟨3, by omega⟩⟩
      · have hsplit : k_r6 s = [(3, 1), (3, s + 1), (6, s)] ++ [(6, 1), (3, 1)] := rfl
        rw [hsplit, evalBlocks_append]
        have h1 := evalBlocks_lt_pow [(3, 1), (3, s + 1), (6, s)] (by simp)
        have hlen : ([(3, 1), (3, s + 1), (6, s)].map Prod.snd).sum = 2 * (s + 1) := by simp; ring
        rw [hlen] at h1 ⊢
        have h2 : evalBlocks [(6, 1), (3, 1)] = 36 := by simp [evalBlocks, rep]
        rw [h2]; omega
  · intro u ⟨hupos, ⟨t, ht⟩, _⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 11 + 9 * (2 * m) := ds_le_of_lt_37_mul_pow huB
    have ht1 : t = 1 := by nlinarith
    rw [ht, ht1]; ring

-- Residue 7: n = 9 * m + 7
private lemma main_r7 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 7)) u ∧ ds u = ratio ((9 * m + 7) % 9) * (9 * m + 7) := by
  have hrat : ratio ((9 * m + 7) % 9) = 2 := by
    have : (9 * m + 7) % 9 = 7 := by omega
    simp [ratio, this]
  rw [hrat]
  apply has_least_of_bound (B := 2 * 10 ^ (2 * m + 2))
  · rcases m with _ | s
    · exact ⟨149, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    · refine ⟨evalBlocks (k_r7 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r7 s)) = 2 * (9 * (s + 1) + 7) := by
          rw [ds_evalBlocks _ (by simp [k_r7])]; simp [k_r7]; ring
        have hdssq : ds ((evalBlocks (k_r7 s)) ^ 2) = 9 * (s + 1) + 7 := by
          rw [sq_eq_r7, ds_evalBlocks _ (by simp [sq_r7])]; simp [sq_r7]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨2, by omega⟩, ⟨1, by omega⟩⟩
      · have hsplit : k_r7 s = [(9, s + 2), (4, 1), (9, s + 1)] ++ [(1, 1)] := rfl
        rw [hsplit, evalBlocks_append]
        have h1 := evalBlocks_lt_pow [(9, s + 2), (4, 1), (9, s + 1)] (by simp)
        have hlen : ([(9, s + 2), (4, 1), (9, s + 1)].map Prod.snd).sum = 2 * (s + 1) + 2 := by
          simp; ring
        rw [hlen] at h1 ⊢
        have h2 : evalBlocks [(1, 1)] = 1 := by simp [evalBlocks, rep]
        rw [h2]; omega
  · intro u ⟨hupos, ⟨t, ht⟩, ⟨c, hc⟩⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 1 + 9 * (2 * m + 2) := ds_le_of_lt_mul_pow huB (by omega) (by omega)
    have ht_lt : t < 3 := by nlinarith
    have ht_pos : 1 ≤ t := by nlinarith
    have hsqB : u ^ 2 < 4 * 10 ^ (4 * m + 4) := by
      have h1 : u ^ 2 < (2 * 10 ^ (2 * m + 2)) ^ 2 := Nat.pow_lt_pow_left huB (by omega)
      have h2 : (2 * 10 ^ (2 * m + 2)) ^ 2 = 4 * 10 ^ (4 * m + 4) := by
        rw [mul_pow, ← pow_mul]; ring
      omega
    have hdssq_le : ds (u ^ 2) ≤ 3 + 9 * (4 * m + 4) := ds_le_of_lt_mul_pow hsqB (by omega) (by omega)
    have hdssq_pos : 0 < ds (u ^ 2) := ds_pos_of_pos (by positivity)
    have hc_pos : 1 ≤ c := by nlinarith
    have hmod := mod_nine_sq ht hc
    have hnm : (9 * m + 7) % 9 = 7 := by omega
    rw [hnm] at hmod
    have ht2 : t = 2 := by
      by_contra hne
      have ht1 : t = 1 := by omega
      subst ht1
      have hc7 : c % 9 = 7 := by omega
      have hcge : 7 ≤ c := by omega
      nlinarith
    rw [ht, ht2]; ring

-- Residue 8: n = 9 * m + 8
private lemma main_r8 (m : ℕ) :
    ∃ u, IsLeast (wit (9 * m + 8)) u ∧ ds u = ratio ((9 * m + 8) % 9) * (9 * m + 8) := by
  have hrat : ratio ((9 * m + 8) % 9) = 2 := by
    have : (9 * m + 8) % 9 = 8 := by omega
    simp [ratio, this]
  rw [hrat]
  apply has_least_of_bound (B := 10 ^ (4 * m + 3))
  · match m with
    | 0 => exact ⟨583, ⟨by norm_num, by decide, by decide⟩, by norm_num⟩
    | 1 =>
      refine ⟨299833, ⟨by norm_num, ?_, ?_⟩, by norm_num⟩
      · have h1 := ds_eq_of_blocks 299833 [(3, 1), (3, 1), (8, 1), (9, 1), (9, 1), (2, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h1; exact ⟨2, by omega⟩
      · have h2 := ds_eq_of_blocks (299833 ^ 2) [(9, 1), (8, 1), (8, 1), (7, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1), (9, 1), (8, 1)] (by simp) (by norm_num [evalBlocks, rep])
        norm_num at h2; exact ⟨5, by omega⟩
    | s + 2 =>
      refine ⟨evalBlocks (k_r8 s), ?_, ?_⟩
      · have hds : ds (evalBlocks (k_r8 s)) = 2 * (9 * (s + 2) + 8) := by
          rw [ds_evalBlocks _ (by simp [k_r8])]; simp [k_r8]; ring
        have hdssq : ds ((evalBlocks (k_r8 s)) ^ 2) = 5 * (9 * (s + 2) + 8) := by
          rw [sq_eq_r8, ds_evalBlocks _ (by simp only [sq_r8, List.forall_mem_cons]; norm_num)]; simp only [sq_r8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
        refine ⟨evalBlocks_pos_of_ds_pos (by omega), ⟨2, by omega⟩, ⟨5, by omega⟩⟩
      · have hlt := evalBlocks_lt_pow (k_r8 s) (by simp [k_r8])
        have hlen : ((k_r8 s).map Prod.snd).sum = 4 * (s + 2) + 3 := by simp [k_r8]; ring
        rwa [hlen] at hlt
  · intro u ⟨hupos, ⟨t, ht⟩, ⟨c, hc⟩⟩ huB
    have hds_pos : 0 < ds u := ds_pos_of_pos hupos
    have hds_le : ds u ≤ 9 * (4 * m + 3) := ds_le_of_lt_pow _ huB
    have ht_lt : t < 4 := by nlinarith
    have ht_pos : 1 ≤ t := by nlinarith
    have hsqB : u ^ 2 < 10 ^ (8 * m + 6) := by
      have h1 : u ^ 2 < (10 ^ (4 * m + 3)) ^ 2 := Nat.pow_lt_pow_left huB (by omega)
      rwa [← pow_mul, show (4 * m + 3) * 2 = 8 * m + 6 by ring] at h1
    have hdssq_le : ds (u ^ 2) ≤ 9 * (8 * m + 6) := ds_le_of_lt_pow _ hsqB
    have hdssq_pos : 0 < ds (u ^ 2) := ds_pos_of_pos (by positivity)
    have hc_pos : 1 ≤ c := by nlinarith
    have hmod := mod_nine_sq ht hc
    have hnm : (9 * m + 8) % 9 = 8 := by omega
    rw [hnm] at hmod
    have ht2 : t = 2 := by
      by_contra hne
      have hcases : t = 1 ∨ t = 3 := by omega
      rcases hcases with rfl | rfl
      · have hc8 : c % 9 = 8 := by omega
        have hcge : 8 ≤ c := by omega
        nlinarith
      · have hc0 : c % 9 = 0 := by omega
        have hcge : 9 ≤ c := by omega
        nlinarith
    rw [ht, ht2]; ring

private lemma main_all (n : ℕ) (hn : 0 < n) :
    ∃ u, IsLeast (wit n) u ∧ ds u = ratio (n % 9) * n := by
  have hdiv : n = 9 * (n / 9) + n % 9 := by omega
  have hmod : n % 9 < 9 := Nat.mod_lt n (by omega)
  generalize hr : n % 9 = r at hdiv hmod
  generalize hq : n / 9 = m at hdiv
  subst hdiv
  interval_cases r
  · have hm : 1 ≤ m := by omega
    simpa using main_r0 m hm
  · have h := main_r1 m; rwa [show (9 * m + 1) % 9 = 1 by omega] at h
  · have h := main_r2 m; rwa [show (9 * m + 2) % 9 = 2 by omega] at h
  · have h := main_r3 m; rwa [show (9 * m + 3) % 9 = 3 by omega] at h
  · have h := main_r4 m; rwa [show (9 * m + 4) % 9 = 4 by omega] at h
  · have h := main_r5 m; rwa [show (9 * m + 5) % 9 = 5 by omega] at h
  · have h := main_r6 m; rwa [show (9 * m + 6) % 9 = 6 by omega] at h
  · have h := main_r7 m; rwa [show (9 * m + 7) % 9 = 7 by omega] at h
  · have h := main_r8 m; rwa [show (9 * m + 8) % 9 = 8 by omega] at h

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn hmod
  rcases main_all m hm with ⟨u, hu_least, hu_ds⟩
  rcases main_all n hn with ⟨v, hv_least, hv_ds⟩
  refine ⟨u, v, hu_least, hv_least, ?_⟩
  change ds u * n = ds v * m
  rw [hu_ds, hv_ds, hmod]
  ring
