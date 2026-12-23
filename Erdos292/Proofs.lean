import Erdos292.Defs

namespace Erdos292

/-- **Stage 1: proved.** If `A` contains some `n > 1`, then `2 * n ∈ A`.
Witness set: `S' = {2} ∪ {2m | m ∈ S}`. -/
theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  intro n hn h1n
  rcases hn with ⟨S, hSsub, hSn, hSsum⟩
  -- Step 1: 1 ∉ S (otherwise the sum would exceed 1).
  have hne : (1 : ℕ) ≠ n := by omega
  have h1S : (1 : ℕ) ∉ S := by
    intro h1
    have hle : (∑ m ∈ ({1, n} : Finset ℕ), (1 : ℚ) / m) ≤ ∑ m ∈ S, (1 : ℚ) / m :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        (fun _ _ _ => by positivity)
    rw [Finset.sum_pair hne] at hle
    rw [hSsum] at hle
    have : (0 : ℚ) < 1 / n := div_pos zero_lt_one (by exact_mod_cast Nat.zero_lt_of_lt h1n)
    linarith
  -- Step 2: build the new witness set S' = {2} ∪ {2m | m ∈ S}.
  use ({2} : Finset ℕ) ∪ Finset.image (fun m : ℕ => (2 * m : ℕ)) S
  constructor
  · -- S' ⊆ Icc 1 (2n)
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx
    rcases hx with ⟨rfl⟩ | ⟨m, hm, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨by norm_num, by nlinarith⟩
    · have := hSsub hm
      simp only [Finset.mem_Icc] at this ⊢
      constructor <;> nlinarith
  · constructor
    · -- 2n ∈ S'
      rw [Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨n, hSn, rfl⟩)
    · -- The sum over S' equals 1.
      have hdisj : Disjoint ({2} : Finset ℕ) (Finset.image (fun m : ℕ => (2 * m : ℕ)) S) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_singleton] at hx1
        subst hx1
        rcases Finset.mem_image.mp hx2 with ⟨m, hm, h2m⟩
        have hm1 : m = 1 := by omega
        exact absurd (hm1 ▸ hm) h1S
      rw [Finset.sum_union hdisj]
      -- Sum over {2} is 1/2; sum over the image is 1/2.
      have himage : ∑ x ∈ Finset.image (fun m : ℕ => (2 * m : ℕ)) S, (1 : ℚ) / x = 1 / 2 := by
        rw [Finset.sum_image]
        · -- the rewritten sum equals 1/2
          have hterm : ∀ m ∈ S, (1 : ℚ) / ((2 * m : ℕ) : ℚ)
              = ((1 : ℚ) / 2) * ((1 : ℚ) / (m : ℚ)) := by
            intro m _
            push_cast
            field_simp
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hSsum]
          norm_num
        · -- injectivity of (2 * ·)
          intro a ha b hb hab
          dsimp at hab
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) hab
      have hsing : ∑ x ∈ ({2} : Finset ℕ), (1 : ℚ) / x = 1 / 2 := by norm_num
      linarith

/-- **Stage 2: proved.** `A` is closed under multiplication.
Witness set: `U = S.erase m ∪ {m*b | b ∈ T}`. -/
theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  intro m hm n hn
  rcases hm with ⟨S, hSsub, hSm, hSsum⟩
  rcases hn with ⟨T, hTsub, hTn, hTsum⟩
  -- Both witnesses are at least 1 (they lie in their Icc).
  have hm1 : 1 ≤ m := by
    have := (hSsub hSm); simp only [Finset.mem_Icc] at this; exact this.1
  have hn1 : 1 ≤ n := by
    have := (hTsub hTn); simp only [Finset.mem_Icc] at this; exact this.1
  use (S.erase m) ∪ Finset.image (fun b : ℕ => (m * b : ℕ)) T
  constructor
  · -- U ⊆ Icc 1 (m*n)
    intro x hx
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image] at hx
    rcases hx with ⟨hxne, hxaS⟩ | ⟨b, hxbT, rfl⟩
    · have hxI := hSsub hxaS
      simp only [Finset.mem_Icc] at hxI ⊢
      exact ⟨hxI.1, le_trans hxI.2 (Nat.le_mul_of_pos_right _ (by omega))⟩
    · have hbI := hTsub hxbT
      simp only [Finset.mem_Icc] at hbI ⊢
      refine ⟨by nlinarith, Nat.mul_le_mul_left m ?_⟩
      exact hbI.right
  · constructor
    · -- m*n ∈ U: it is the image of n.
      rw [Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨n, hTn, rfl⟩)
    · -- The sum over U equals 1.
      have hdisj : Disjoint (S.erase m)
          (Finset.image (fun b : ℕ => (m * b : ℕ)) T) := by
        rw [Finset.disjoint_left]
        intro x hxU hxI
        rcases Finset.mem_image.mp hxI with ⟨b, hbT, hxb⟩
        have hxb1 : 1 ≤ b := by
          have := (hTsub hbT); simp only [Finset.mem_Icc] at this; exact this.1
        rcases Finset.mem_erase.mp hxU with ⟨hxne, hxS⟩
        have hxl : x < m := by
          have hxImI : x ∈ Finset.Icc 1 m := hSsub hxS
          simp only [Finset.mem_Icc] at hxImI
          omega
        -- But x = m * b ≥ m, contradiction.
        rw [← hxb] at hxl
        nlinarith
      rw [Finset.sum_union hdisj]
      have hesase : ∑ a ∈ S.erase m, (1 : ℚ) / a = 1 - 1 / m := by
        have hadd := Finset.add_sum_erase S (fun k => (1 : ℚ) / k) hSm
        rw [hSsum] at hadd
        linarith
      have himage : ∑ x ∈ Finset.image (fun b : ℕ => (m * b : ℕ)) T, (1 : ℚ) / x = 1 / m := by
        rw [Finset.sum_image]
        · -- the rewritten sum equals 1/m
          have hterm : ∀ b ∈ T, (1 : ℚ) / ((m * b : ℕ) : ℚ)
              = ((1 : ℚ) / m) * ((1 : ℚ) / (b : ℚ)) := by
            intro b _
            push_cast
            field_simp
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hTsum]
          ring
        · -- injectivity of (m * ·)
          intro a ha b hb hab
          dsimp at hab
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab
      rw [hesase, himage]
      have hmne : (m : ℚ) ≠ 0 := by positivity
      field_simp
      ring

/-- **Stage 3: proved.** No prime power is in `A`.
Proof: assume `p^k ∈ A` with witness set `S`. Every element of `S.erase (p^k)` is `< p^k`,
so its p-adic valuation is `< k`; hence the sum of reciprocals over `S.erase (p^k)` has
valuation `≥ -(k-1)` (by induction, using the ultrametric bound). But that sum equals
`1 - 1/p^k = (p^k - 1)/p^k`, whose valuation is exactly `-k`. Contradiction. -/
theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  intro n hn hppow
  rcases hn with ⟨S, hSsub, hSn, hSsum⟩
  -- Unpack the prime power: n = p^k with k ≥ 1.
  obtain ⟨p, k, hpNat, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hppow
  have hpF : Fact p.Prime := ⟨hpNat⟩
  haveI := hpF
  have hk1 : 1 ≤ k := by omega
  -- Every element of S.erase (p^k) is strictly below p^k, hence has valuation < k.
  have hterm : ∀ m ∈ S.erase (p ^ k), padicValRat p ((1 : ℚ) / m) ≥ -(k - 1) := by
    intro m hmE
    rw [Finset.mem_erase] at hmE
    obtain ⟨hne, hmS⟩ := hmE
    have hml : 1 ≤ m ∧ m ≤ p ^ k := Finset.mem_Icc.mp (hSsub hmS)
    -- m < p^k, and if multiplicity were ≥ k then p^k ∣ m so m ≥ p^k: contradiction.
    have hmlt : m < p ^ k := lt_of_le_of_ne hml.2 hne
    have hmult : multiplicity p m < k := by
      by_contra hcon
      push_neg at hcon
      have hdvd : p ^ k ∣ m :=
        (multiplicity_dvd_iff_le (p := p) (a := m) (n := k)
          (Nat.pos_iff_ne_zero.mp hml.1)).mpr hcon
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (Nat.not_le.mpr hmlt)
    -- v_p(1/m) = -v_p(m) ≥ -(k-1).
    have hv : padicValRat p ((m : ℚ)) ≤ k - 1 := by
      rw [padicValRat.of_nat]
      have hk' : (multiplicity p m : ℤ) < (k : ℤ) := by exact_mod_cast hmult
      omega
    have hne' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hml.1)
    rw [one_div, padicValRat.inv]
    linarith
  -- The sum over S.erase (p^k) has valuation ≥ -(k-1): induction via ultrametric bound.
  have hsum_bound : ∀ s : Finset ℕ, (∀ m ∈ s, padicValRat p ((1 : ℚ) / m) ≥ -(k - 1)) →
      (∀ m ∈ s, 1 ≤ m) → padicValRat p (∑ i ∈ s, (1 : ℚ) / i) ≥ -(k - 1) := by
    intro s
    refine Finset.induction_on s ?base ?step
    · intro _ _; simp only [Finset.sum_empty]; have h0 := @padicValRat.zero p; linarith
    · intro a s has ih hbound hpos
      have ha : padicValRat p ((1 : ℚ) / a) ≥ -(k - 1) := hbound a (Finset.mem_insert_self a s)
      have hs : ∀ m ∈ s, padicValRat p ((1 : ℚ) / m) ≥ -(k - 1) :=
        fun m hm => hbound m (Finset.mem_insert_of_mem hm)
      have hpos' : ∀ m ∈ s, 1 ≤ m := fun m hm => hpos m (Finset.mem_insert_of_mem hm)
      rw [Finset.sum_insert has]
      by_cases hz : ∑ i ∈ s, (1 : ℚ) / i = 0
      · rw [hz]; simpa using ha
      · -- All terms are positive, so the sum is nonzero.
        have hpos_a : (0 : ℚ) < (1 : ℚ) / a :=
          one_div_pos.mpr (by exact_mod_cast hpos a (Finset.mem_insert_self a s))
        have hge0 : (0 : ℚ) ≤ ∑ i ∈ s, (1 : ℚ) / i :=
          Finset.sum_nonneg fun i _ => le_of_lt
            (one_div_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hpos' i ‹i ∈ s›)))
        have hsumne : ((1 : ℚ) / a + ∑ i ∈ s, (1 : ℚ) / i) ≠ 0 := by linarith
        have hmin := padicValRat.min_le_padicValRat_add (p := p) hsumne
        rcases le_total (padicValRat p ((1:ℚ)/a))
            (padicValRat p (∑ i ∈ s, (1:ℚ) / i)) with hle | hle
        · rw [min_eq_left hle] at hmin; linarith [ih hs hpos']
        · rw [min_eq_right hle] at hmin; linarith [ih hs hpos']
  -- The sum over S.erase (p^k) equals 1 - 1/p^k.
  have hTsum : ∑ i ∈ S.erase (p ^ k), (1 : ℚ) / i = 1 - (1 : ℚ) / p ^ k := by
    have hadd := Finset.add_sum_erase S (fun x => (1 : ℚ) / x) hSn
    rw [hSsum] at hadd
    push_cast at hadd ⊢
    linarith
  -- But v_p(1 - 1/p^k) = v_p((p^k - 1)/p^k) = -k, since p ∤ p^k - 1.
  have hval_rhs : padicValRat p (1 - (1 : ℚ) / p ^ k) = -(k : ℤ) := by
    have hpow_ne : (0 : ℕ) < p ^ k := pow_pos hpNat.pos k
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hpNat.pos
    -- p ∤ p^k - 1: since p ∣ p^k, divisibility of the difference forces p ∣ 1.
    have hcop : ¬ p ∣ (p ^ k - 1) := by
      intro hdvd
      have hpowdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
      have h1 : p ∣ 1 :=
        (Nat.dvd_sub_iff_right hpk1 hpowdvd).mp hdvd
      exact Nat.Prime.not_dvd_one hpNat h1
    -- Hence multiplicity of p in p^k - 1 is zero.
    have hmult0 : multiplicity p (p ^ k - 1) = 0 := by
      by_contra hne
      have hdvd : p ∣ p ^ k - 1 :=
        dvd_of_one_le_multiplicity (Nat.one_le_iff_ne_zero.mpr hne)
      exact hcop hdvd
    have hkey : padicValRat p ((((p ^ k - 1 : ℕ) : ℚ)) / ((p ^ k : ℕ) : ℚ)) = -(k : ℤ) := by
      have hnum : ((p ^ k - 1 : ℕ) : ℚ) ≠ 0 := by
        have hlt : 1 < p ^ k := Nat.one_lt_pow (by omega) hpNat.one_lt
        exact_mod_cast (by omega : p ^ k - 1 ≠ 0)
      rw [padicValRat.div hnum (Nat.cast_ne_zero.mpr hpow_ne.ne'),
        padicValRat.of_nat, padicValRat.of_nat,
        show multiplicity p (p ^ k) = k from
          multiplicity_pow_self_of_prime hpNat.prime k,
        hmult0]
      push_cast
      ring
    have hrewrite : (1 : ℚ) - (1 : ℚ) / p ^ k = ((p ^ k - 1 : ℕ) : ℚ) / ((p ^ k : ℕ) : ℚ) := by
      have hpnz : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpNat.ne_zero)
      have hsub : ((p ^ k - 1 : ℕ) : ℚ) = ((p ^ k : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hpow_ne), Nat.cast_one]
      rw [hsub]
      push_cast
      rw [eq_div_iff hpnz]
      field_simp
    rw [hrewrite, hkey]
  -- Contradiction: the sum has valuation ≥ -(k-1), but its value has valuation exactly -k.
  have hge := hsum_bound (S.erase (p ^ k)) (fun m hm => hterm m hm) fun m hm => by
    have := hSsub (Finset.mem_of_mem_erase hm)
    simp only [Finset.mem_Icc] at this ⊢
    exact this.1
  rw [hTsum] at hge
  linarith

end Erdos292