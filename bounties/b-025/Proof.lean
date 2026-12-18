import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · have hr0 := (hempty hs).1
    have hr1 := (hempty hs).2
    simp only [addLiq, hs, ite_true, removeLiq, hr0, hr1, Nat.zero_add,
      Nat.min_self]
    by_cases hm : Nat.sqrt (a0 * a1) = 0
    · simp [hm]
    · have hpos := Nat.pos_of_ne_zero hm
      rw [Nat.mul_div_cancel_left a0 hpos,
        Nat.mul_div_cancel_left a1 hpos]
      exact ⟨Nat.le_refl a0, Nat.le_refl a1⟩
  · -- Non-empty pool: minted shares are min-proportional, so for the
    -- minted amount m we have m * r0 ≤ a0 * shares and m * r1 ≤ a1 * shares,
    -- which is exactly what bounds each payout by the deposit.
    have hmain : ∀ m : Nat, m * p.r0 ≤ a0 * p.shares →
        m * p.r1 ≤ a1 * p.shares →
        m * (p.r0 + a0) / (p.shares + m) ≤ a0 ∧
          m * (p.r1 + a1) / (p.shares + m) ≤ a1 := by
      intro m hm0 hm1
      refine ⟨?_, ?_⟩
      · apply Nat.div_le_of_le_mul
        have e1 : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
        have e2 : (p.shares + m) * a0 = p.shares * a0 + m * a0 :=
          Nat.add_mul p.shares m a0
        rw [e1, e2, Nat.mul_comm p.shares a0]
        exact Nat.add_le_add hm0 (Nat.le_refl _)
      · apply Nat.div_le_of_le_mul
        have e1 : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
        have e2 : (p.shares + m) * a1 = p.shares * a1 + m * a1 :=
          Nat.add_mul p.shares m a1
        rw [e1, e2, Nat.mul_comm p.shares a1]
        exact Nat.add_le_add hm1 (Nat.le_refl _)
    have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ a0 * p.shares :=
      Nat.le_trans
        (Nat.mul_le_mul_right p.r0
          (Nat.min_le_left (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)))
        (Nat.div_mul_le_self _ _)
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ a1 * p.shares :=
      Nat.le_trans
        (Nat.mul_le_mul_right p.r1
          (Nat.min_le_right (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)))
        (Nat.div_mul_le_self _ _)
    have hmin : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      Nat.min_eq_left (Nat.le_add_left _ _)
    simp only [addLiq, hs, ite_false, removeLiq, hmin]
    exact hmain _ hm0 hm1
