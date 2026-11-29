import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2
-- Credit: @jeffreywong7
-- H1 := ∀ p e : ℕ,     (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧     ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H1 := by
  intro p e
  have even_power (k : ℕ) : (2 : ℕ) ^ (2 * k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  constructor
  · rintro ⟨hp, ⟨k, hk⟩⟩
    have hpow : p ^ e % 3 = 2 := by
      rw [Nat.pow_mod, hp, hk, Nat.pow_add, Nat.pow_one, Nat.mul_mod, even_power]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
  · rintro (hp | ⟨hp, ⟨k, hk⟩⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, Nat.one_pow]
      decide
    · have he : e = 2 * k := hk.trans (Nat.two_mul k).symm
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, he, even_power]
      decide
